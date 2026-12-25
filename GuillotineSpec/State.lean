import Std.Data.HashMap.Basic
import GuillotineSpec.Hex
import GuillotineSpec.Word256
import GuillotineSpec.Gas
import GuillotineSpec.Bytecode
import GuillotineSpec.Keccak

namespace GuillotineSpec
namespace Evm

/-! ### World state -/

structure Account where
  balance : Nat := 0
  nonce : Nat := 0
  code : Bytes := ByteArray.empty

/-- EIP-161 emptiness: no balance, no nonce, no code. -/
def Account.isEmpty (a : Account) : Bool := a.balance == 0 && a.nonce == 0 && a.code.size == 0

structure Log where
  address : Nat
  topics : List Nat
  data : Bytes

abbrev SlotMap := List ((Nat × Nat) × Nat)

structure AccountRow where
  addr : Nat := 0
  account : Option Account := none
  warm : Bool := false
  touched : Bool := false
  created : Bool := false
  destruct : Bool := false
  deriving Inhabited

structure Slot where
  addr : Nat := 0
  key : Nat := 0
  original : Nat := 0
  value : Nat := 0
  transient : Nat := 0
  warm : Bool := false
  deriving Inhabited

inductive Undo where
  | account (index : Nat) (old : AccountRow)
  | slot (index : Nat) (old : Slot)
  | log
  | refund (old : Int)
  deriving Inhabited

structure State where
  accountRows : Array AccountRow := #[]
  accountIndex : Std.HashMap Nat Nat := {}
  slots : Array Slot := #[]
  slotIndex : Std.HashMap (Nat × Nat) Nat := {}
  /-- Positions in `slots`, grouped by account. Rows are only ever appended, and
      `rollback` keeps them, so this index needs no journal entry. -/
  accountSlots : Std.HashMap Nat (Array Nat) := {}
  journal : Array Undo := #[]
  logs : Array Log := #[]
  refund : Int := 0

namespace State

@[inline] def row (st : State) (a : Nat) : AccountRow :=
  match st.accountIndex[a]? with
  | some i => st.accountRows[i]!
  | none => { addr := a }

@[inline] def slot (st : State) (a k : Nat) : Slot :=
  match st.slotIndex[(a,k)]? with
  | some i => st.slots[i]!
  | none => { addr := a, key := k }

private def updateRow (st : State) (a : Nat) (change : AccountRow → AccountRow) : State :=
  match st.accountIndex[a]? with
  | some i =>
    let old := st.accountRows[i]!
    { st with accountRows := st.accountRows.set! i (change old), journal := st.journal.push (.account i old) }
  | none =>
    let old : AccountRow := { addr := a }
    let i := st.accountRows.size
    { st with accountRows := st.accountRows.push (change old), journal := st.journal.push (.account i old),
              accountIndex := st.accountIndex.insert a i }

private def updateSlot (st : State) (a k : Nat) (change : Slot → Slot) : State :=
  match st.slotIndex[(a,k)]? with
  | some i =>
    let old := st.slots[i]!
    { st with slots := st.slots.set! i (change old), journal := st.journal.push (.slot i old) }
  | none =>
    let old : Slot := { addr := a, key := k }
    let i := st.slots.size
    { st with slots := st.slots.push (change old), journal := st.journal.push (.slot i old),
              slotIndex := st.slotIndex.insert (a,k) i,
              accountSlots := st.accountSlots.alter a fun is => some ((is.getD #[]).push i) }

/-- Everything SLOAD and SSTORE need from one hash probe. -/
structure Probe where
  st : State
  index : Nat
  present : Bool
  value : Nat
  original : Nat
  cold : Bool

/-- Find the slot once. With `warm`, mark it accessed and report whether it was cold. -/
def probeSlot (st : State) (a k : Nat) (warm : Bool) : Probe :=
  match st.slotIndex[(a,k)]? with
  | some i =>
    let s := st.slots[i]!
    if warm && !s.warm then
      ⟨{ st with slots := st.slots.set! i { s with warm := true }, journal := st.journal.push (.slot i s) },
       i, true, s.value, s.original, true⟩
    else ⟨st, i, true, s.value, s.original, false⟩
  | none =>
    if warm then
      -- Read the position before the update. Reading it afterwards keeps the old
      -- state alive, and appending the row then copies every loaded slot.
      let i := st.slots.size
      ⟨st.updateSlot a k fun r => { r with warm := true }, i, true, 0, 0, true⟩
    else ⟨st, 0, false, 0, 0, false⟩

/-- Write a slot located by `probeSlot` without probing again. -/
def storeAt (st : State) (present : Bool) (i a k v : Nat) : State :=
  if present then
    let old := st.slots[i]!
    { st with slots := st.slots.set! i { old with value := v }, journal := st.journal.push (.slot i old) }
  else st.updateSlot a k fun r => { r with value := v }

def ofLists (accts : List (Nat × Account)) (storage : SlotMap) : State := Id.run do
  let mut st : State := {}
  for (a, v) in accts do
    st := st.updateRow a fun r => { r with account := some v }
  for ((a,k),v) in storage do
    st := st.updateSlot a k fun r => { r with original := v, value := v }
  return { st with journal := #[] }

def accounts (st : State) : List (Nat × Account) :=
  st.accountRows.foldr (fun r xs => match r.account with | some a => (r.addr,a) :: xs | none => xs) []

def storage (st : State) : SlotMap :=
  st.slots.foldr (fun r xs => if r.value == 0 then xs else ((r.addr,r.key),r.value) :: xs) []

def account? (st : State) (a : Nat) : Option Account := (st.row a).account
def balance (st : State) (a : Nat) : Nat := ((st.account? a).getD {}).balance
def code (st : State) (a : Nat) : Bytes := ((st.account? a).getD {}).code
def sload (st : State) (a k : Nat) : Nat := (st.slot a k).value
/-- The loaded slots of one account, in load order. -/
def slotsOf (st : State) (a : Nat) : Array Slot :=
  (st.accountSlots.getD a #[]).map fun i => st.slots[i]!
def tload (st : State) (a k : Nat) : Nat := (st.slot a k).transient

def setAccount (st : State) (a : Nat) (v : Option Account) : State :=
  st.updateRow a fun r => { r with account := v, touched := true }
def setBalance (st : State) (a b : Nat) : State :=
  st.setAccount a (some { (st.account? a).getD {} with balance := b })
def markCreated (st : State) (a : Nat) : State :=
  st.updateRow a fun r => { r with created := true }
def touch (st : State) (a : Nat) : State :=
  if (st.row a).touched then st else st.updateRow a fun r => { r with touched := true }
def sstore (st : State) (a k v : Nat) : State :=
  st.updateSlot a k fun r => { r with value := v }
def tstore (st : State) (a k v : Nat) : State :=
  st.updateSlot a k fun r => { r with transient := v }
def isWarmAddr (st : State) (f : Fork) (a : Nat) : Bool := (st.row a).warm || Gas.isPrecompile f a
def warmAddr (st : State) (a : Nat) : State :=
  if (st.row a).warm then st else st.updateRow a fun r => { r with warm := true }
def isWarmSlot (st : State) (a k : Nat) : Bool := (st.slot a k).warm
def warmSlot (st : State) (a k : Nat) : State :=
  if st.isWarmSlot a k then st else st.updateSlot a k fun r => { r with warm := true }
def addDestruct (st : State) (a : Nat) : State :=
  st.updateRow a fun r => { r with destruct := true }
def addLog (st : State) (l : Log) : State := { st with journal := st.journal.push .log, logs := st.logs.push l }
def setRefund (st : State) (v : Int) : State :=
  { st with refund := v, journal := st.journal.push (.refund st.refund) }

@[inline] def checkpoint (st : State) : Nat := st.journal.size

def rollback (st : State) (cp : Nat) : State := Id.run do
  let mut s := st
  for _ in [:st.checkpoint - cp] do
    let e := s.journal.back!
    s := { s with journal := s.journal.pop }
    s := match e with
      | .slot i old => { s with slots := s.slots.set! i old }
      | .account i old => { s with accountRows := s.accountRows.set! i old }
      | .refund old => { s with refund := old }
      | .log => { s with logs := s.logs.pop }
  return s

/-- The RIPEMD-160 touch survives rollback of a nested message (mainnet
    block 2,675,119), but rolls back normally at transaction scope. -/
def rollbackNested (st : State) (cp : Nat) : State :=
  let kept := (st.row 3).touched
  let restored := st.rollback cp
  if kept then restored.touch 3 else restored
end State

def finalizeTxState (fork : Fork) (st : State) : State := Id.run do
  let mut s := st
  for r in st.accountRows do
    if r.destruct || (fork.atLeast .spuriousDragon && r.touched && (r.account.any Account.isEmpty)) then
      s := s.setAccount r.addr none
      for slot in st.slotsOf r.addr do
        if slot.value != 0 then s := s.sstore r.addr slot.key 0
  return s

end Evm
end GuillotineSpec
