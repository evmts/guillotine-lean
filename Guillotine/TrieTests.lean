import Guillotine.Trie

namespace Guillotine.TrieTests

open GuillotineSpec

private def expect (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"trie test failed: {name}")

def run : IO Unit := do
  expect "empty trie" (Hex.ofBytes Trie.emptyRoot == "56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421")
  expect "empty logs" (Hex.ofBytes (Keccak.hash (Trie.list #[])) == "1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347")
  let zeroKey := Bytes.zeros 32
  -- One even-length leaf path, 64 zero nibbles. Its value is the byte 0x01.
  let leaf := ByteArray.mk #[0xe3, 0xa1, 0x20] ++ zeroKey ++ ByteArray.mk #[1]
  expect "leaf" (Trie.root #[(0, ByteArray.mk #[1])] == Keccak.hash leaf)
  for key in [0, Word256.size] do
    expect "last write to a 64-nibble path wins"
      (Trie.root #[(key, ByteArray.mk #[2]), (0, ByteArray.mk #[1])] == Keccak.hash leaf)
  -- Keys differing only at the last nibble share a 63-nibble extension.
  -- The two 3-byte child nodes are inlined as RLP lists in the short branch.
  let path := ByteArray.mk #[0xa0, 0x10] ++ Bytes.zeros 31
  let branch := ByteArray.mk #[0xd5, 0xc2, 0x20, 1, 0xc2, 0x20, 2] ++ ByteArray.mk (Array.replicate 15 0x80)
  let ext := ByteArray.mk #[0xf7] ++ path ++ branch
  expect "extension with inline siblings"
    (Trie.root #[(1, ByteArray.mk #[2]), (0, ByteArray.mk #[1])] == Keccak.hash ext)
  expect "zero storage omitted" (Trie.storageRoot #[(99, 0)] == Trie.emptyRoot)
  expect "repeated slot" (Trie.storageRoot #[(99, 1), (99, 2)] == Trie.storageRoot #[(99, 2)])
  expect "deleted slot" (Trie.storageRoot #[(99, 1), (99, 0)] == Trie.emptyRoot)

end Guillotine.TrieTests
