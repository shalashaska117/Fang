/- Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
   SHA-256 (FIPS 180-4) of a byte array, printed as 64 lowercase hexadecimal digits. The model exporter compares the
   hashes of the bytes it reads with those of the checker's acceptance record; no theorem depends on this module. -/

namespace Fang.Sha256

/-- The eight working words. -/
structure Words where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def initial : Words :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotateRight (value count : UInt32) : UInt32 := (value >>> count) ||| (value <<< (32 - count))

def byteAt (message : ByteArray) (index : Nat) : UInt32 := (message[index]?.getD 0).toUInt32

/-- The big-endian word at `offset`. -/
def word (message : ByteArray) (offset : Nat) : UInt32 :=
  (byteAt message offset <<< 24) ||| (byteAt message (offset + 1) <<< 16) |||
    (byteAt message (offset + 2) <<< 8) ||| byteAt message (offset + 3)

/-- The 64 words of the message schedule of the block at `offset`. -/
def schedule (message : ByteArray) (offset : Nat) : Array UInt32 :=
  let first := (List.range 16).foldl (fun words index => words.push (word message (offset + 4 * index))) #[]
  (List.range 48).foldl (fun words step =>
    let index := step + 16
    let early := words.getD (index - 15) 0
    let late := words.getD (index - 2) 0
    let small0 := rotateRight early 7 ^^^ rotateRight early 18 ^^^ (early >>> 3)
    let small1 := rotateRight late 17 ^^^ rotateRight late 19 ^^^ (late >>> 10)
    words.push (words.getD (index - 16) 0 + small0 + words.getD (index - 7) 0 + small1)) first

def round (words : Array UInt32) (state : Words) (index : Nat) : Words :=
  let big1 := rotateRight state.e 6 ^^^ rotateRight state.e 11 ^^^ rotateRight state.e 25
  let choose := (state.e &&& state.f) ^^^ (~~~state.e &&& state.g)
  let first := state.h + big1 + choose + roundConstants.getD index 0 + words.getD index 0
  let big0 := rotateRight state.a 2 ^^^ rotateRight state.a 13 ^^^ rotateRight state.a 22
  let majority := (state.a &&& state.b) ^^^ (state.a &&& state.c) ^^^ (state.b &&& state.c)
  ⟨first + big0 + majority, state.a, state.b, state.c, state.d + first, state.e, state.f, state.g⟩

def block (message : ByteArray) (state : Words) (offset : Nat) : Words :=
  let final := (List.range 64).foldl (round (schedule message offset)) state
  ⟨state.a + final.a, state.b + final.b, state.c + final.c, state.d + final.d, state.e + final.e,
    state.f + final.f, state.g + final.g, state.h + final.h⟩

/-- The message, a 1 bit, zeros up to 56 bytes modulo 64, and the bit length as eight big-endian bytes. -/
def pad (data : ByteArray) : ByteArray :=
  let bits := data.size * 8
  let filled := (List.range ((119 - data.size % 64) % 64)).foldl (fun bytes _ => bytes.push 0) (data.push 0x80)
  (List.range 8).foldl (fun bytes index => bytes.push ((bits >>> (8 * (7 - index))) % 256).toUInt8) filled

def digest (data : ByteArray) : Words :=
  let message := pad data
  (List.range (message.size / 64)).foldl (fun state index => block message state (64 * index)) initial

def hexDigit (value : Nat) : Char := if value < 10 then Char.ofNat (48 + value) else Char.ofNat (87 + value)

def wordHex (value : UInt32) : String :=
  String.ofList ((List.range 8).map fun index => hexDigit ((value.toNat >>> (4 * (7 - index))) % 16))

/-- The SHA-256 of `data` in lowercase hexadecimal. -/
def hex (data : ByteArray) : String :=
  let words := digest data
  String.join ([words.a, words.b, words.c, words.d, words.e, words.f, words.g, words.h].map wordHex)

end Fang.Sha256
