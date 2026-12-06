import Guillotine.Precompile

open GuillotineSpec Guillotine

namespace Guillotine.PrecompileTests

private def hex (s : String) : ByteArray := (Hex.parseBytes s).get!
private def zeros (n : Nat) := Bytes.zeros n
private def word (x : Nat) := Bytes.ofNatBE x 32

private def expect (name : String) (p : Bool) : IO Unit :=
  unless p do throw (IO.userError s!"precompile test failed: {name}")

private def valid (id cost : Nat) (input : ByteArray) (fork := Fork.osaka) : IO ByteArray := do
  let some (ok, left, out) := Precompile.run fork id (cost + 123) input
    | throw (IO.userError s!"inactive precompile {id}")
  expect s!"{id} success and gas" (ok && left == 123)
  if cost > 0 then
    expect s!"{id} insufficient gas" (Precompile.run fork id (cost - 1) input == some (false, 0, ByteArray.empty))
  return out

private def check (id cost : Nat) (input output : ByteArray) (fork := Fork.osaka) : IO Unit := do
  expect s!"{id} output" ((← valid id cost input fork) == output)

private def invalid (id : Nat) (input : ByteArray) : IO Unit :=
  expect s!"{id} invalid input" (Precompile.run .osaka id 100000000 input == some (false, 0, ByteArray.empty))

private def testKeccak : IO Unit := do
  -- Inputs exercise the two ABI word sizes and both edges of the 136-byte rate.
  let vectors : Array (Nat × String) := #[
    (0, "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
    (32, "aeefd1d1e5dc61d6a055294bd2fc3c6d8d8f19af86f47eff4252fedc0f5d6066"),
    (64, "bfa8cf63887314ad55720b628292caf1caabe62813d84c2ddb2515347c4aeb24"),
    (135, "0aa15667395c6d436cedef1590a0de6468435db092409258db0c2efa00b25388"),
    (136, "7c8f681cb11256a3ad13e174f4a76d93e6fe70e269e2e976597d1e406d5505ef"),
    (137, "13573495501e53a7dd9f67a0541dc450042e34d385d5d43528a2f581877c4bb1"),
    (272, "dcc794388ba6b9e11ba60351ee2f5ff6bca38c57d9b947f9e80b4ae30cec198b")]
  for (len, digest) in vectors do
    let mut input := ByteArray.emptyWithCapacity len
    for i in [:len] do input := input.push ((17 * i + 137).toUInt8)
    let expected := hex digest
    expect s!"Keccak-256 {len} bytes" (Keccak.hash input == expected)
    expect s!"Keccak-256 big-endian result {len}" (Keccak.hashWord input == Bytes.toNat expected)
  let leadBytes := hex "aabb"
  for n in [0, 1, 31, 4095, 4096, 4097, 10000] do
    let padded := Bytes.appendZeros leadBytes n
    expect "zero slab size" (padded.size == 2 + n)
    expect "zero slab bytes" (padded.extract 0 2 == leadBytes && padded.extract 2 padded.size == Bytes.zeros n)
  expect "zero-sized huge range" ((Bytes.sliceZ leadBytes (2^256-1) 0).isEmpty)
  expect "slice crosses end" (Bytes.sliceZ leadBytes 1 3 == hex "bb0000")

def run : IO Unit := do
  testKeccak
  for (f, id) in [(Fork.frontier,5),(.byzantium,9),(.istanbul,10),(.cancun,11),(.prague,256),(.osaka,0),(.osaka,18)] do
    expect s!"{f.name} inactive {id}" (Precompile.run f id 999999 ByteArray.empty).isNone
  let abc := "abc".toUTF8
  let r := hex "79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
  check 1 3000 (word 0 ++ word 27 ++ r ++ r) (zeros 12 ++ hex "7e5f4552091a69125d5dfcb7b8c2659029395bdf")
  check 1 3000 (word 0 ++ word 29 ++ r ++ r) ByteArray.empty
  check 2 72 abc (hex "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  check 3 720 abc (zeros 12 ++ hex "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc")
  let long := "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8
  check 2 84 long (hex "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
  check 3 840 long (zeros 12 ++ hex "12a053384a9c0c88e405a06c27dcf49ada62eb2b")
  check 4 18 abc abc
  let modexp := word 1 ++ word 1 ++ word 1 ++ hex "03050d"
  for (fork,cost) in [(Fork.byzantium,0),(.berlin,200),(.osaka,500)] do
    check 5 cost modexp (hex "09") fork
  check 5 200 (word 0 ++ word (2^256 - 1) ++ word 0) ByteArray.empty .berlin
  invalid 5 (word 1025)
  let g := word 1 ++ word 2
  check 6 150 g g
  check 6 500 g g .byzantium
  check 7 6000 (g ++ word 1) g
  check 8 45000 ByteArray.empty (word 1)
  check 8 79000 (g ++ zeros 128) (word 1)
  invalid 6 (word 2 ++ word 2)
  invalid 8 (zeros 191)
  let blakeInput := hex "0000000c" ++
    hex "48c9bdf267e6096a3ba7ca8485ae67bb2bf894fe72f36e3cf1361d5f3af54fa5d182e6ad7f520e511f6c3e2b8c68059b6bbd41fbabd9831f79217e1319cde05b" ++
    abc ++ zeros 125 ++ hex "0300000000000000000000000000000001"
  check 9 12 blakeInput (hex "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923")
  invalid 9 ByteArray.empty
  let infinity := (zeros 48).set! 0 0xc0
  let versioned := (Digests.sha256 infinity).set! 0 1
  check 10 50000 (versioned ++ zeros 64 ++ infinity ++ infinity)
    (word 4096 ++ hex "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001")
  invalid 10 (zeros 192)
  let g1 ← valid 16 5500 (zeros 64)
  let g2 ← valid 17 23800 (zeros 128)
  expect "G1 map" (g1.size == 128 && g1 != zeros 128)
  expect "G2 map" (g2.size == 256 && g2 != zeros 256)
  check 11 375 (g1 ++ zeros 128) g1
  check 12 12000 (g1 ++ word 1) g1
  check 13 600 (g2 ++ zeros 256) g2
  check 14 22500 (g2 ++ word 1) g2
  check 15 70300 (g1 ++ g2) (word 0)
  check 15 70300 (g1 ++ zeros 256) (word 1)
  for id in [11:18] do invalid id ByteArray.empty
  let x := hex "6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296"
  let y := hex "4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5"
  check 256 6900 (word 0 ++ x ++ x ++ x ++ y) (word 1)
  check 256 6900 (zeros 160) ByteArray.empty
  IO.println "precompile vectors passed (0x01–0x11, 0x100)"

end Guillotine.PrecompileTests

def main : IO Unit := Guillotine.PrecompileTests.run
