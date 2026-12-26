import GuillotineSpec.Rlp
import GuillotineSpec.Keccak
import GuillotineSpec.State

namespace Guillotine.Trie

open GuillotineSpec Evm

/-- Encoded nodes shorter than 32 bytes are embedded directly in their parent. -/
private def reference (node : ByteArray) : ByteArray :=
  if node.size < 32 then node else Rlp.encodeBytes (Keccak.hash node)

def list (items : Array ByteArray) : ByteArray :=
  let payload := items.foldl (· ++ ·) ByteArray.empty
  Rlp.encodeLength payload.size 0xc0 ++ payload

private def nibble (key : Nat) (depth : Nat) : UInt8 :=
  UInt8.ofNat ((key >>> (4 * (63 - depth))) &&& 15)

private def compactPath (key start stop : Nat) (leaf : Bool) : ByteArray := Id.run do
  let odd := (stop - start) % 2
  let flag : UInt8 := if leaf then 0x20 else 0
  let first := if odd == 1 then flag ||| 0x10 ||| nibble key start else flag
  let mut bytes := ByteArray.empty.push first
  let mut i := start + odd
  while i < stop do
    bytes := bytes.push ((nibble key i <<< 4) ||| nibble key (i + 1))
    i := i + 2
  return Rlp.encodeBytes bytes

abbrev Entries := Array (Nat × ByteArray)

-- Secure-trie paths are 64 nibbles long. The slice is nonempty, sorted, and
-- contains distinct Keccak keys. The caller hashes the root unconditionally.
private partial def node (entries : Entries) (lo hi depth : Nat) : ByteArray := Id.run do
  let (key, value) := entries[lo]!
  if hi == lo + 1 || depth >= 64 then
    return list #[compactPath key depth 64 true, Rlp.encodeBytes value]
  let last := entries[hi - 1]!.1
  let mut stop := depth
  while stop < 64 && nibble key stop == nibble last stop do
    stop := stop + 1
  if depth < stop then
    return list #[compactPath key depth stop false, reference (node entries lo hi stop)]
  let mut children := Array.emptyWithCapacity 17
  let mut cursor := lo
  for digit in [0:16] do
    let start := cursor
    while cursor < hi && nibble entries[cursor]!.1 depth == digit.toUInt8 do
      cursor := cursor + 1
    children := children.push (if cursor == start then Rlp.encodeNat 0
      else reference (node entries start cursor (depth + 1)))
  return list (children.push (Rlp.encodeNat 0))

def emptyRoot := Keccak.hash (Rlp.encodeNat 0)

private def fromMap (values : Std.HashMap Nat ByteArray) : ByteArray :=
  let entries := values.toArray
  if entries.isEmpty then emptyRoot
  else node (entries.qsort (fun a b => a.1 < b.1)) 0 entries.size 0 |> Keccak.hash

/-- Paths are 256-bit words. Resolve repeated writes in input order before sorting,
    including aliases of the same low 64 nibbles. Fixture input is range checked. -/
def root (entries : Entries) : ByteArray :=
  fromMap <| entries.foldl (init := ({} : Std.HashMap Nat ByteArray)) fun values (key, value) =>
    values.insert (key % Word256.size) value

/-- A zero write removes the slot, even if the same slot was written earlier. -/
def storageRoot (slots : Array (Nat × Nat)) : ByteArray :=
  fromMap <| slots.foldl (init := ({} : Std.HashMap Nat ByteArray)) fun values (slot, value) =>
    let key := Keccak.hashWord (Bytes.ofNatBE slot 32)
    if value == 0 then values.erase key else values.insert key (Rlp.encodeNat value)

def accountEntry (address nonce balance : Nat) (code storageHash : ByteArray) : Nat × ByteArray :=
  (Keccak.hashWord (Bytes.ofNatBE address 20), list #[
    Rlp.encodeNat nonce, Rlp.encodeNat balance, Rlp.encodeBytes storageHash,
    Rlp.encodeBytes (Keccak.hash code)])

def stateRoot (st : State) : Bytes := Id.run do
  let mut groups : Std.HashMap Nat (Array (Nat × Nat)) := {}
  for ((addr, key), value) in st.storage do
    groups := groups.insert addr ((groups.getD addr #[]).push (key, value))
  return root <| st.accounts.toArray.map fun (addr, account) =>
    accountEntry addr account.nonce account.balance account.code (storageRoot (groups.getD addr #[]))

def encodeLog (address : Nat) (topics : List Nat) (data : ByteArray) : ByteArray :=
  list #[Rlp.encodeBytes (Bytes.ofNatBE address 20),
    list (topics.toArray.map fun topic => Rlp.encodeBytes (Bytes.ofNatBE topic 32)),
    Rlp.encodeBytes data]

end Guillotine.Trie
