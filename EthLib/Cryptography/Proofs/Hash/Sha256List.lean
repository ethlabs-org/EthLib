module

public import EthLib.Cryptography.Hash.Sha256

/-!
# SHA-256 over lists, for the kernel

The kernel reads a `ByteArray` as a list, so reading byte `i` walks `i` cells from the head.

The library's `hash` reads each block of the padded message by offset, which costs the offset.

`hashList` computes the same hash over the message as a list, consuming each block at the head.

It is cheap to reduce with `decide +kernel`; the library keeps `hash`, which is fast compiled.

`hash_eq_hashList` proves the two equal, so a witness may decide on `hashList` and transfer.

The library never imports this module.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Sha256

/-! ## The list form -/

/--
The first sixteen words of the schedule, from the block at the head of a list (FIPS 180-4 §6.2.2).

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
- The low 64 bits of `l`, big-endian, which complete the last 512-bit block.

FIPS 180-4 §6.2 specifies messages shorter than 2^64 bits.

Equality with the library hash holds for every `ByteArray`.
-/
def padList (message : List UInt8) : List UInt8 :=
  message ++ 0x80 :: (List.replicate (Padding.paddingZeros BLOCK_SIZE_BYTES 8 message.length) 0 ++
    (lengthBytes message.length).data.toList)

/--
SHA-256 of a message, FIPS 180-4 §6.2, computed over lists for the kernel.

It equals the library's `hash` (`hash_eq_hashList`).

§6.2.1: the message is padded (§5.1.1) and parsed into `N` blocks of `m / 8` bytes (§5.2.1).

The padded message is a list, and each block is taken from its head, so no read walks the message.

§6.2.1: the hash value starts as `H^(0)` (§5.3.3).

§6.2.2: for `i` from 1 to `N`, the compression of the block `M^(i)` gives `H^(i)`.

§6.2.2: the message digest is `H^(N)`, as bytes.
-/
def hashList (message : ByteArray) : ByteArray :=
  let padded := padList message.data.toList
  -- All `N` blocks from `H^(0)`, then the digest of `H^(N)`.
  digest (chainList compressWindow (padded.length / BLOCK_SIZE_BYTES) padded initial)

/-! ## It is the library's hash -/

/-- The words of a block read from an array of its bytes, a byte past the end reading as zero.

It links `Window.ofBlock`, which reads by index, to `Window.ofList`, which matches the head. -/
private def Window.ofChunk (chunk : Array UInt8) : Window :=
  -- Byte `i` of the block.
  let b (i : Nat) : UInt8 := chunk.getD i 0
  -- The words `W_0` to `W_15`, in order.
  ⟨big32 (b 0) (b 1) (b 2) (b 3), big32 (b 4) (b 5) (b 6) (b 7),
    big32 (b 8) (b 9) (b 10) (b 11), big32 (b 12) (b 13) (b 14) (b 15),
    big32 (b 16) (b 17) (b 18) (b 19), big32 (b 20) (b 21) (b 22) (b 23),
    big32 (b 24) (b 25) (b 26) (b 27), big32 (b 28) (b 29) (b 30) (b 31),
    big32 (b 32) (b 33) (b 34) (b 35), big32 (b 36) (b 37) (b 38) (b 39),
    big32 (b 40) (b 41) (b 42) (b 43), big32 (b 44) (b 45) (b 46) (b 47),
    big32 (b 48) (b 49) (b 50) (b 51), big32 (b 52) (b 53) (b 54) (b 55),
    big32 (b 56) (b 57) (b 58) (b 59), big32 (b 60) (b 61) (b 62) (b 63)⟩

/-- Byte `i` of a block's 64 bytes, taken from a list, is byte `start + i` of the array. -/
private theorem chunk_getD (bytes : ByteArray) (start : Nat) (i : Nat)
    (inside : start + i < bytes.size)
    (small : i < BLOCK_SIZE_BYTES) :
    ((bytes.data.toList.drop start).take BLOCK_SIZE_BYTES).toArray.getD i 0 = bytes[start + i] := by
  unfold BLOCK_SIZE_BYTES at small ⊢
  have sizeData : bytes.data.size = bytes.size := rfl
  have h1 : i < ((bytes.data.toList.drop start).take 64).length := by
    simp only [List.length_take, List.length_drop, Array.length_toList]
    omega
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem h1]
  simp [List.getElem_take, List.getElem_drop, ByteArray.getElem_eq_getElem_data]

/-- A whole block read at `start` is the block read from its 64 bytes, taken from a list. -/
private theorem ofBlock_eq_ofChunk (bytes : ByteArray) (start : Nat)
    (whole : start + BLOCK_SIZE_BYTES ≤ bytes.size) :
    Window.ofBlock bytes start whole =
      Window.ofChunk ((bytes.data.toList.drop start).take BLOCK_SIZE_BYTES).toArray := by
  unfold BLOCK_SIZE_BYTES at whole
  have g (i : Nat) (h : i < 64) :=
    chunk_getD bytes start i (by omega) (by unfold BLOCK_SIZE_BYTES; exact h)
  simp only [Window.ofBlock, Window.ofChunk]
  rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide),
    g 5 (by decide), g 6 (by decide), g 7 (by decide), g 8 (by decide), g 9 (by decide),
    g 10 (by decide), g 11 (by decide), g 12 (by decide), g 13 (by decide), g 14 (by decide),
    g 15 (by decide), g 16 (by decide), g 17 (by decide), g 18 (by decide), g 19 (by decide),
    g 20 (by decide), g 21 (by decide), g 22 (by decide), g 23 (by decide), g 24 (by decide),
    g 25 (by decide), g 26 (by decide), g 27 (by decide), g 28 (by decide), g 29 (by decide),
    g 30 (by decide), g 31 (by decide), g 32 (by decide), g 33 (by decide), g 34 (by decide),
    g 35 (by decide), g 36 (by decide), g 37 (by decide), g 38 (by decide), g 39 (by decide),
    g 40 (by decide), g 41 (by decide), g 42 (by decide), g 43 (by decide), g 44 (by decide),
    g 45 (by decide), g 46 (by decide), g 47 (by decide), g 48 (by decide), g 49 (by decide),
    g 50 (by decide), g 51 (by decide), g 52 (by decide), g 53 (by decide), g 54 (by decide),
    g 55 (by decide), g 56 (by decide), g 57 (by decide), g 58 (by decide), g 59 (by decide),
    g 60 (by decide), g 61 (by decide), g 62 (by decide), g 63 (by decide)]
  -- Each byte of a word is the same byte, at an index written two ways.
  rfl

/-- A list of at least 64 bytes gives the words of its first 64, read from an array of them. -/
private theorem ofList_eq_ofChunk (l : List UInt8) (long : BLOCK_SIZE_BYTES ≤ l.length) :
    Window.ofList l = Window.ofChunk (l.take BLOCK_SIZE_BYTES).toArray := by
  unfold BLOCK_SIZE_BYTES at long ⊢
  -- The list starts with 64 bytes.
  iterate 64
    rcases l with _ | ⟨_, l⟩
    · simp at long
    simp only [List.length_cons] at long
  rfl

/-- A whole block read at `start` is the block at the head of the list of the bytes from `start`. -/
theorem ofBlock_eq_ofList (bytes : ByteArray) (start : Nat)
    (whole : start + BLOCK_SIZE_BYTES ≤ bytes.size) :
    Window.ofBlock bytes start whole = Window.ofList (bytes.data.toList.drop start) := by
  have long : BLOCK_SIZE_BYTES ≤ (bytes.data.toList.drop start).length := by
    have sizeData : bytes.data.size = bytes.size := rfl
    simp only [List.length_drop, Array.length_toList]
    omega
  rw [ofBlock_eq_ofChunk, ofList_eq_ofChunk _ long]

/-- The library's compression is the compression of the first window of its block. -/
theorem compress_eq_compressWindow (H : State) (bytes : ByteArray) (start : Nat)
    (whole : start + BLOCK_SIZE_BYTES ≤ bytes.size) :
    compress H bytes start whole = compressWindow H (Window.ofBlock bytes start whole) := rfl

/-- The loop over a byte array from `start` is the loop over the list of its bytes from `start`. -/
theorem chain_eq_chainList (bytes : ByteArray) :
    ∀ count start (whole : start + BLOCK_SIZE_BYTES * count ≤ bytes.size) (H : State),
      chain compress bytes count start whole H =
        chainList compressWindow count (bytes.data.toList.drop start) H := by
  intro count
  induction count with
  | zero => intro start whole H; rfl
  | succ count ih =>
    intro start whole H
    -- The compression of the block at `start` reads the block from its 64 bytes.
    have block : ∀ inside, compress H bytes start inside = compressWindow H
        (Window.ofList (bytes.data.toList.drop start)) := fun inside =>
      (compress_eq_compressWindow H bytes start inside).trans
        (congrArg (compressWindow H) (ofBlock_eq_ofList bytes start inside))
    rw [chain, chainList, ih, block, List.drop_drop]

/-- The padding of the list of a message is the list of its padding. -/
theorem padList_eq (message : ByteArray) :
    padList message.data.toList = (pad message).data.toList := by
  simp [padList, pad, Padding.pad, ByteArray.data_append, ByteArray.data_push, -pad.eq_1]

/-- **The library's SHA-256 is the hash over lists.** -/
theorem hash_eq_hashList (message : ByteArray) : hash message = hashList message := by
  have len : (padList message.data.toList).length = (pad message).size := by
    rw [padList_eq, Array.length_toList]
    rfl
  simp only [hash, hashList]
  rw [chain_eq_chainList, List.drop_zero, ← padList_eq, len]

end EthLib.Cryptography.Hash.Sha256
