module

public import EthLib.Cryptography.Hash.Padding

/-!
# SHA-256

SHA-256, as FIPS 180-4 defines it, for messages of whole bytes.

Each step of the standard is one definition, from the padding of §5.1.1 to the hash of §6.2.

BLS hash-to-curve, the Fiat-Shamir challenges of KZG and SSZ merkleization use it.

None of them needs constant time.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Sha256

/-! ## Words -/

/-- The size `w` of a word, in bits, FIPS 180-4 §1 and §2.2.1. -/
def WORD_BITS : UInt32 := 32

/-- Rotation right by `n` bits, ROTR of FIPS 180-4 §3.2. -/
@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 :=
  -- The word moved down by `n` bits, which drops its low `n` bits.
  (x >>> n) |||
  -- Those low `n` bits, moved up to the top of the word.
  (x <<< (WORD_BITS - n))

/-- Shift right by `n` bits, SHR of FIPS 180-4 §3.2. -/
@[inline] def shr (x : UInt32) (n : UInt32) : UInt32 := x >>> n

/-- Ch of FIPS 180-4 §4.1.2 (4.2): each bit of `y` where `x` is set, and of `z` where it is not. -/
@[inline] def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ ((~~~x) &&& z)

/-- Maj of FIPS 180-4 §4.1.2 (4.3): each bit that at least two of the three words share. -/
@[inline] def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- Σ_0^{256} of FIPS 180-4 §4.1.2 (4.4). -/
@[inline] def bigSigma0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22

/-- Σ_1^{256} of FIPS 180-4 §4.1.2 (4.5). -/
@[inline] def bigSigma1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

/-- σ_0^{256} of FIPS 180-4 §4.1.2 (4.6). -/
@[inline] def smallSigma0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ shr x 3

/-- σ_1^{256} of FIPS 180-4 §4.1.2 (4.7). -/
@[inline] def smallSigma1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ shr x 10

/-! ## Constants -/

/--
The round constants K_0^{256} to K_63^{256}, FIPS 180-4 §4.2.2.

Each is the first 32 bits of the fractional part of the cube root of one of the first 64 primes.
-/
def K : Vector UInt32 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

/--
The initial hash value H^(0), FIPS 180-4 §5.3.3.

Each is the first 32 bits of the fractional part of the square root of one of the first 8 primes.
-/
def IV : Vector UInt32 8 := #v[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19 ]

/-! ## Padding -/

/-- The size `m` of a message block, 512 bits, in bytes, FIPS 180-4 §1 and §2.2.1. -/
def BLOCK_SIZE_BYTES : Nat := 64

/--
The length of a message in bits, as eight big-endian bytes.

FIPS 180-4 §5.1.1 admits fewer than 2^64 bits, so the length of an admitted message fits.

It is irreducible, so proofs rewrite it with the lemma that states it as an array.
-/
@[irreducible] def lengthBytes (size : Nat) : ByteArray :=
  let bits : UInt64 := UInt64.ofNat size * 8
  -- Bits 63 to 56 first, then each next eight bits, down to bits 7 to 0.
  (ByteArray.emptyWithCapacity 8).push (bits >>> 56).toUInt8 |>.push (bits >>> 48).toUInt8
    |>.push (bits >>> 40).toUInt8 |>.push (bits >>> 32).toUInt8 |>.push (bits >>> 24).toUInt8
    |>.push (bits >>> 16).toUInt8 |>.push (bits >>> 8).toUInt8 |>.push bits.toUInt8

/-! ## Words of four bytes -/

/--
Four bytes read as one big-endian word, FIPS 180-4 §3.1.

The first byte is the most significant.
-/
@[inline] def big32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  -- The first byte fills bits 31 to 24.
  b0.toUInt32 <<< 24 |||
  -- The second byte fills bits 23 to 16.
  b1.toUInt32 <<< 16 |||
  -- The third byte fills bits 15 to 8.
  b2.toUInt32 <<< 8 |||
  -- The last byte fills bits 7 to 0.
  b3.toUInt32

/-! ## One block

The words of the state and of the schedule are record fields. -/

/-- The eight words `a` to `h` of the working variables, or of a hash value. -/
structure State where
  (a b c d e f g h : UInt32)

/-- The initial hash value as a state. -/
def initial : State := ⟨IV[0], IV[1], IV[2], IV[3], IV[4], IV[5], IV[6], IV[7]⟩

/-- Sixteen consecutive words `W_t` to `W_(t+15)` of the message schedule. -/
structure Window where
  (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32)

/--
The first sixteen words of the schedule, from the bytes of the block at the head of a list,
FIPS 180-4 §6.2.2, step 1.

Word `j` is the bytes `4j` to `4j + 3` of the list, read big-endian.

A list shorter than a block gives zero words; the loop over the blocks never passes one.

The kernel reads the block by matching the head of the list, not by indexing the message.
-/
def Window.ofList : List UInt8 → Window
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 ::
    b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 ::
    b28 :: b29 :: b30 :: b31 :: b32 :: b33 :: b34 :: b35 :: b36 :: b37 :: b38 :: b39 :: b40 ::
    b41 :: b42 :: b43 :: b44 :: b45 :: b46 :: b47 :: b48 :: b49 :: b50 :: b51 :: b52 :: b53 ::
    b54 :: b55 :: b56 :: b57 :: b58 :: b59 :: b60 :: b61 :: b62 :: b63 :: _ =>
    ⟨big32 b0 b1 b2 b3, big32 b4 b5 b6 b7, big32 b8 b9 b10 b11, big32 b12 b13 b14 b15,
      big32 b16 b17 b18 b19, big32 b20 b21 b22 b23, big32 b24 b25 b26 b27, big32 b28 b29 b30 b31,
      big32 b32 b33 b34 b35, big32 b36 b37 b38 b39, big32 b40 b41 b42 b43, big32 b44 b45 b46 b47,
      big32 b48 b49 b50 b51, big32 b52 b53 b54 b55, big32 b56 b57 b58 b59, big32 b60 b61 b62 b63⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/--
The schedule sixteen words later, FIPS 180-4 §6.2.2, step 1.

From the words `W_t` to `W_(t+15)`, it gives the words `W_(t+16)` to `W_(t+31)`.

The rounds use one window for sixteen rounds.
-/
def Window.next (w : Window) : Window :=
  -- Each new word is `W_u = W_(u-16) + σ_0^{256}(W_(u-15)) + W_(u-7) + σ_1^{256}(W_(u-2))`.
  --
  -- The later new words read the earlier new words, so they are computed in order.
  --
  -- `n_i` is `W_(t+16+i)`; an operand past `W_(t+15)` is an earlier `n`.
  let n0 := w.w0 + smallSigma0 w.w1 + w.w9 + smallSigma1 w.w14
  let n1 := w.w1 + smallSigma0 w.w2 + w.w10 + smallSigma1 w.w15
  let n2 := w.w2 + smallSigma0 w.w3 + w.w11 + smallSigma1 n0
  let n3 := w.w3 + smallSigma0 w.w4 + w.w12 + smallSigma1 n1
  let n4 := w.w4 + smallSigma0 w.w5 + w.w13 + smallSigma1 n2
  let n5 := w.w5 + smallSigma0 w.w6 + w.w14 + smallSigma1 n3
  let n6 := w.w6 + smallSigma0 w.w7 + w.w15 + smallSigma1 n4
  let n7 := w.w7 + smallSigma0 w.w8 + n0 + smallSigma1 n5
  let n8 := w.w8 + smallSigma0 w.w9 + n1 + smallSigma1 n6
  let n9 := w.w9 + smallSigma0 w.w10 + n2 + smallSigma1 n7
  let n10 := w.w10 + smallSigma0 w.w11 + n3 + smallSigma1 n8
  let n11 := w.w11 + smallSigma0 w.w12 + n4 + smallSigma1 n9
  let n12 := w.w12 + smallSigma0 w.w13 + n5 + smallSigma1 n10
  let n13 := w.w13 + smallSigma0 w.w14 + n6 + smallSigma1 n11
  let n14 := w.w14 + smallSigma0 w.w15 + n7 + smallSigma1 n12
  let n15 := w.w15 + smallSigma0 n0 + n8 + smallSigma1 n13
  ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩

/--
Round `t` on the working variables a to h, FIPS 180-4 §6.2.2, step 3.

It takes the constant `K_t^{256}` and the schedule word `W_t`, and adds modulo 2^32.
-/
@[inline] def round (s : State) (K_t W_t : UInt32) : State :=
  -- `T1 = h + Σ_1^{256}(e) + Ch(e, f, g) + K_t^{256} + W_t`.
  let T1 := s.h + bigSigma1 s.e + ch s.e s.f s.g + K_t + W_t
  -- `T2 = Σ_0^{256}(a) + Maj(a, b, c)`.
  let T2 := bigSigma0 s.a + maj s.a s.b s.c
  -- `h = g`, `g = f`, `f = e`, `e = d + T1`, then `d = c`, `c = b`, `b = a`, `a = T1 + T2`.
  { h := s.g, g := s.f, f := s.e, e := s.d + T1, d := s.c, c := s.b, b := s.a, a := T1 + T2 }

/--
Rounds `t` to `t + 15` of FIPS 180-4 §6.2.2, step 3.

The window holds `W_t` to `W_(t+15)`, and round `t + j` takes `K_(t+j)^{256}` and `W_(t+j)`.
-/
@[inline] def rounds (s : State) (w : Window) (t : Nat) (inside : t + 16 ≤ 64) : State :=
  let s := round s (K[t + 0]'(by omega)) w.w0
  let s := round s (K[t + 1]'(by omega)) w.w1
  let s := round s (K[t + 2]'(by omega)) w.w2
  let s := round s (K[t + 3]'(by omega)) w.w3
  let s := round s (K[t + 4]'(by omega)) w.w4
  let s := round s (K[t + 5]'(by omega)) w.w5
  let s := round s (K[t + 6]'(by omega)) w.w6
  let s := round s (K[t + 7]'(by omega)) w.w7
  let s := round s (K[t + 8]'(by omega)) w.w8
  let s := round s (K[t + 9]'(by omega)) w.w9
  let s := round s (K[t + 10]'(by omega)) w.w10
  let s := round s (K[t + 11]'(by omega)) w.w11
  let s := round s (K[t + 12]'(by omega)) w.w12
  let s := round s (K[t + 13]'(by omega)) w.w13
  let s := round s (K[t + 14]'(by omega)) w.w14
  let s := round s (K[t + 15]'(by omega)) w.w15
  s

/--
The hash value `H^(i)` after a block, FIPS 180-4 §6.2.2, steps 1 to 4, from its first window.

`w0` holds the sixteen words of the block, and `H` is `H^(i-1)`.
-/
def compressWindow (H : State) (w0 : Window) : State :=
  -- Step 1: the schedule starts with the sixteen words of the block.
  --
  -- It is computed sixteen words at a time.
  let w1 := w0.next
  let w2 := w1.next
  let w3 := w2.next
  -- Step 2: the working variables a to h are set to `H_0^(i-1)` to `H_7^(i-1)`.
  --
  -- Step 3: the 64 rounds run on them, sixteen on each window.
  let r := rounds (rounds (rounds (rounds H w0 0 (by omega)) w1 16 (by omega)) w2 32 (by omega))
    w3 48 (by omega)
  -- Step 4: `H_0^(i) = a + H_0^(i-1)`, and so on to `H_7^(i) = h + H_7^(i-1)`, modulo 2^32.
  --
  -- Each word of `H^(i)` is a working variable plus the same word of `H^(i-1)`.
  { a := r.a + H.a, b := r.b + H.b, c := r.c + H.c, d := r.d + H.d,
    e := r.e + H.e, f := r.f + H.f, g := r.g + H.g, h := r.h + H.h }

/--
The loop over the blocks of FIPS 180-4 §6.2.2, over the bytes of the message as a list.

It takes the `count` blocks of `m / 8` bytes at the head of `bytes`, one after another.

Each block is the head of the list that is left, so no step reads past it.

The step is the compression of a first window, `compressWindow`.

It is an argument because, with the compression inside, the equations overflow the kernel.

The proofs show it is the loop over a byte array, block by block, on the same bytes.
-/
def chainList (step : State → Window → State) : (count : Nat) → (bytes : List UInt8) → State → State
  -- No block is left, so the hash value is the last one computed.
  | 0, _, H => H
  | count + 1, bytes, H =>
    -- The block `M^(i)` is the first `m / 8` bytes, and the rest start after it.
    chainList step count (bytes.drop BLOCK_SIZE_BYTES)
      (step H (Window.ofList bytes))

/--
The padded message as a list of bytes, FIPS 180-4 §5.1.1.

It has four parts, in order:

- The message itself, of `l` bits.
- The byte `0b10000000`: the bit 1, then seven zero bits, since `l` is a multiple of 8.
- The fewest zero bits that bring the size to 448 modulo 512.
- The 64-bit block that holds `l`, big-endian, which completes the last 512-bit block.
-/
def padList (message : List UInt8) : List UInt8 :=
  message ++ 0x80 :: (List.replicate (Padding.paddingZeros BLOCK_SIZE_BYTES 8 message.length) 0 ++
    (lengthBytes message.length).data.toList)

/-! ## The hash -/

/-- The byte of a word that a right shift brings to the low eight bits. -/
@[inline] def byteAt (w : UInt32) (shift : UInt32) : UInt8 := (w >>> shift).toUInt8

/-- The size of a message digest, 256 bits, in bytes, FIPS 180-4 §1. -/
def DIGEST_SIZE_BYTES : Nat := 32

/--
The message digest `H_0^(N) ‖ H_1^(N) ‖ ... ‖ H_7^(N)`, FIPS 180-4 §6.2.2, as 32 bytes.

Each word is written big-endian, as FIPS 180-4 §3.1 does.

It is irreducible, so proofs rewrite it with the lemma that states it as an array.
-/
@[irreducible] def digest (H : State) : ByteArray :=
  -- One byte array of 32 bytes, written in place.
  let out := ByteArray.emptyWithCapacity DIGEST_SIZE_BYTES
  -- `H_0^(N)` to `H_7^(N)`, each most significant byte first.
  let out := out.push (byteAt H.a 24) |>.push (byteAt H.a 16) |>.push (byteAt H.a 8)
    |>.push (byteAt H.a 0)
  let out := out.push (byteAt H.b 24) |>.push (byteAt H.b 16) |>.push (byteAt H.b 8)
    |>.push (byteAt H.b 0)
  let out := out.push (byteAt H.c 24) |>.push (byteAt H.c 16) |>.push (byteAt H.c 8)
    |>.push (byteAt H.c 0)
  let out := out.push (byteAt H.d 24) |>.push (byteAt H.d 16) |>.push (byteAt H.d 8)
    |>.push (byteAt H.d 0)
  let out := out.push (byteAt H.e 24) |>.push (byteAt H.e 16) |>.push (byteAt H.e 8)
    |>.push (byteAt H.e 0)
  let out := out.push (byteAt H.f 24) |>.push (byteAt H.f 16) |>.push (byteAt H.f 8)
    |>.push (byteAt H.f 0)
  let out := out.push (byteAt H.g 24) |>.push (byteAt H.g 16) |>.push (byteAt H.g 8)
    |>.push (byteAt H.g 0)
  out.push (byteAt H.h 24) |>.push (byteAt H.h 16) |>.push (byteAt H.h 8) |>.push (byteAt H.h 0)

/--
SHA-256 of a message, FIPS 180-4 §6.2.

§6.2.1: the message is padded (§5.1.1) and parsed into `N` blocks of `m / 8` bytes (§5.2.1).

The padded message is a list, and each block is taken from its head, so no read walks the message.

§6.2.2: for `i` from 1 to `N`, the compression of the block `M^(i)` gives `H^(i)`.

§6.2.2: the message digest is `H^(N)`, as bytes.
-/
def hash (message : ByteArray) : ByteArray :=
  let padded := padList message.data.toList
  -- All `N` blocks from `H^(0)`, then the digest of `H^(N)`.
  digest (chainList compressWindow (padded.length / BLOCK_SIZE_BYTES) padded initial)

/-- SHA-256 of a message, as its 32 bytes. -/
def hash32 (message : ByteArray) : Vector UInt8 32 :=
  ⟨(hash message).data, by simp [hash, digest]; rfl⟩

end EthLib.Cryptography.Hash.Sha256

namespace EthLib.Cryptography.Hash

/--
SHA-256 of a byte string shorter than 2^61 bytes, the bound of FIPS 180-4 §1.

A longer input wraps its bit length modulo 2^64, and the result is not SHA-256.
-/
@[inline] def sha256 (data : ByteArray) : ByteArray := Sha256.hash data

end EthLib.Cryptography.Hash
