module

public import EthLib.Consensus.DataAvailability.Custody
public import EthLib.Consensus.Shuffle
public import EthLib.Networking.Gossip.Subnet
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the shuffle moves each index on its own

A round hashes each bucket of positions once, for all indices.

It gives each index the value that one round of swap-or-not gives it alone.

So the shuffled list holds, at each index, the result of every round on that index.

The shuffle, custody and subnet errors share one Python class, and no two of them share a code.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- Two errors with one code come from one constructor. -/
theorem ShuffleError.code_injective (e₁ e₂ : ShuffleError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective ShuffleError.code

/-- A shuffle error never has the code of a custody error, which shares its Python class. -/
theorem ShuffleError.code_ne_custody (e : ShuffleError)
    (c : DataAvailability.CustodyError) : e.code ≠ c.code := by
  cases e <;> cases c <;> simp only [ShuffleError.code, DataAvailability.CustodyError.code] <;>
    decide

/-- A shuffle error never has the code of a subnet error, which shares its Python class. -/
theorem ShuffleError.code_ne_subnet {ε : Type} (e : ShuffleError)
    (s : Networking.Gossip.SubnetError ε) : e.code ≠ s.code := by
  cases e <;> cases s <;> simp only [ShuffleError.code, Networking.Gossip.SubnetError.code] <;>
    decide

/-- A custody error never has the code of a subnet error, which shares its Python class. -/
theorem _root_.EthLib.Consensus.DataAvailability.CustodyError.code_ne_subnet {ε : Type}
    (c : DataAvailability.CustodyError) (s : Networking.Gossip.SubnetError ε) :
    c.code ≠ s.code := by
  cases c <;> cases s <;>
    simp only [DataAvailability.CustodyError.code, Networking.Gossip.SubnetError.code] <;> decide

namespace Shuffle

/-- The 32 bytes of the bits of a bucket are the SHA-256 digest of its input. -/
theorem bytesOfVector_bucketBits (seed : Bytes32) (round bucket : Nat) :
    bytesOfVector (bucketBits seed round bucket) =
      Cryptography.Hash.Sha256.hash (bucketInput seed round bucket) := rfl

/-- A bit reads the same from 32 bytes as from their byte array, for every position. -/
theorem bitAt_eq_byteRead (bits : Bytes32) (position : Nat) :
    bitAt bits position =
      (((bytesOfVector bits)[position % 256 / 8]?.getD 0) >>>
        (position % 8).toUInt8 &&& 1 == 1) := by
  have h : position % 256 / 8 < 32 := by
    have := Nat.mod_lt position (by decide : 0 < 256)
    omega
  have hb : position % 256 / 8 < (bytesOfVector bits).size := by
    simpa [bytesOfVector, ByteArray.size] using h
  rw [getElem?_pos (bytesOfVector bits) (position % 256 / 8) hb]
  rfl

/-- An all-zero bucket has no set bit, for every position. -/
theorem bitAt_replicate_zero (position : Nat) :
    bitAt (Vector.replicate 32 0) position = false := by
  simp [bitAt]

/-- A round that hashes each bucket once agrees with byte-array buckets, for every index.

A position whose bucket is absent reads a zero bit in both forms. -/
theorem round_eq_byteArray (seed : Bytes32) (count roundNumber : Nat) (indices : Array Nat) :
    round seed count roundNumber indices =
      let buckets := Array.ofFn (n := count / 256 + 1) fun bucket =>
        Cryptography.Hash.Sha256.hash (bucketInput seed roundNumber bucket.val)
      let bit position :=
        (buckets.getD (position / 256) ByteArray.empty)[position % 256 / 8]?.getD 0 >>>
          (position % 8).toUInt8 &&& 1 == 1
      indices.map (swapOrNot count (pivot seed roundNumber count) bit) := by
  unfold round
  dsimp only
  apply Array.map_congr_left
  intro index _
  unfold swapOrNot
  dsimp only
  by_cases h : max index ((pivot seed roundNumber count + count - index) % count) / 256 <
      count / 256 + 1
  · simp [Array.getD_eq_getD_getElem?, h, bitAt_eq_byteRead,
      bytesOfVector_bucketBits]
  · simp [Array.getD_eq_getD_getElem?, h, bitAt_replicate_zero]

/-- A round on one index reads each bit from the SHA-256 digest of the input of its bucket. -/
theorem indexRound_eq_byteArray (seed : Bytes32) (count roundNumber index : Nat) :
    indexRound seed count roundNumber index =
      swapOrNot count (pivot seed roundNumber count)
        (fun position =>
          (Cryptography.Hash.Sha256.hash
            (bucketInput seed roundNumber (position / 256)))[position % 256 / 8]?.getD 0 >>>
              (position % 8).toUInt8 &&& 1 == 1) index := by
  simp [indexRound, bitAt_eq_byteRead, bytesOfVector_bucketBits]

/-- Swap-or-not keeps an index below the count. -/
theorem swapOrNot_lt {count pivot index : Nat} {bit : Nat → Bool} (lt : index < count) :
    swapOrNot count pivot bit index < count := by
  unfold swapOrNot
  dsimp only
  split
  · exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  · exact lt

/-- One round of an index below the count keeps it below the count. -/
theorem indexRound_lt {seed : Bytes32} {count roundNumber index : Nat} (lt : index < count) :
    indexRound seed count roundNumber index < count :=
  swapOrNot_lt lt

/-- A round on indices below the count is the round of each index on its own. -/
theorem round_eq_map {seed : Bytes32} {count roundNumber : Nat} {indices : Array Nat}
    (bounded : ∀ index ∈ indices, index < count) :
    round seed count roundNumber indices = indices.map (indexRound seed count roundNumber) := by
  unfold round indexRound
  apply Array.map_congr_left
  intro index mem
  have lt := bounded index mem
  unfold swapOrNot
  dsimp only
  -- The position read is below the count, so its bucket is one of the hashed buckets.
  have flipLt : (pivot seed roundNumber count + count - index) % count < count :=
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
  have bucketLt : max index ((pivot seed roundNumber count + count - index) % count) / 256 <
      count / 256 + 1 := by
    have : max index ((pivot seed roundNumber count + count - index) % count) < count :=
      Nat.max_lt.mpr ⟨lt, flipLt⟩
    have := Nat.div_le_div_right (c := 256) (Nat.le_of_lt this)
    omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, bucketLt, dite_true,
    Option.getD_some]

/-- A round keeps every index below the count. -/
theorem round_bounded {seed : Bytes32} {count roundNumber : Nat} {indices : Array Nat}
    (bounded : ∀ index ∈ indices, index < count) :
    ∀ index ∈ round seed count roundNumber indices, index < count := by
  rw [round_eq_map bounded]
  intro index mem
  obtain ⟨original, member, rfl⟩ := Array.mem_map.mp mem
  exact indexRound_lt (bounded original member)

/-- Rounds on indices below the count are the rounds of each index on its own. -/
theorem foldl_round_eq_map {seed : Bytes32} {count : Nat} (rounds : List Nat)
    {indices : Array Nat} (bounded : ∀ index ∈ indices, index < count) :
    rounds.foldl (fun indices roundNumber => round seed count roundNumber indices) indices =
      indices.map fun index =>
        rounds.foldl (fun index roundNumber => indexRound seed count roundNumber index) index := by
  induction rounds generalizing indices with
  | nil => simp
  | cons first rest ih =>
    simp only [List.foldl_cons]
    rw [ih (round_bounded bounded), round_eq_map bounded, Array.map_map]
    rfl

/-- A fold gives the same result with two steps that agree on each element of the list. -/
theorem foldl_congr_mem {α β : Type} {f g : α → β → α} :
    ∀ (list : List β) (init : α), (∀ b ∈ list, ∀ a, f a b = g a b) →
      list.foldl f init = list.foldl g init
  | [], _, _ => rfl
  | b :: rest, init, agree => by
    rw [List.foldl_cons, List.foldl_cons, agree b List.mem_cons_self init]
    exact foldl_congr_mem rest _ fun b' mem => agree b' (List.mem_cons_of_mem _ mem)

/-- The shuffle of one index with the pivots computed first is each round in turn on that index.

Each round there hashes its pivot again, as the rule for one index does. -/
theorem shuffledIndex_eq_foldl (rounds : Nat) (seed : Bytes32) (count index : Nat) :
    shuffledIndex rounds seed count index =
      (List.range rounds).foldl (fun index roundNumber => indexRound seed count roundNumber index)
        index := by
  unfold shuffledIndex shuffledIndexBy
  rw [pivots, Array.size_ofFn]
  apply foldl_congr_mem
  intro roundNumber mem position
  have lt := List.mem_range.mp mem
  simp [indexRound, Array.getD_eq_getD_getElem?, lt]

/-- The batch holds, at each index below the count, every round applied to that index. -/
theorem shuffledPositions_getElem {rounds : Nat} {seed : Bytes32} {count index : Nat}
    (lt : index < count) :
    (shuffledPositions rounds seed count)[index]? =
      some (UInt64.ofNat (shuffledIndex rounds seed count index)) := by
  unfold shuffledPositions
  rw [foldl_round_eq_map _ (fun i mem => Array.mem_range.mp mem)]
  simp [lt, shuffledIndex_eq_foldl]

/-- The batch has one entry for each index below the count. -/
theorem shuffledPositions_size (rounds : Nat) (seed : Bytes32) (count : Nat) :
    (shuffledPositions rounds seed count).size = count := by
  unfold shuffledPositions
  rw [foldl_round_eq_map _ (fun i mem => Array.mem_range.mp mem)]
  simp

end Shuffle

/-- The preset has at most 256 rounds, so each round number fits in its byte.

The specification raises above it, at the round number 256. -/
def Preset.ShuffleRoundsFit (preset : Preset) : Prop :=
  preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256

/-- The mainnet and minimal presets have 90 and 10 rounds, so their round numbers fit. -/
theorem shuffleRoundsFit_presets :
    Preset.mainnet.ShuffleRoundsFit ∧ Preset.minimal.ShuffleRoundsFit := by
  unfold Preset.ShuffleRoundsFit
  decide

/-- A count of at most `2^40` has the batch of every round on each index below it.

The preset has at most 256 rounds. -/
theorem computeShuffledPermutation_eq {preset : Preset} {count : UInt64} {seed : Bytes32}
    (rounds : preset.ShuffleRoundsFit) (fits : count.toNat ≤ 2 ^ 40) :
    computeShuffledPermutation preset count seed =
      .ok (Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed count.toNat) := by
  unfold Preset.ShuffleRoundsFit at rounds
  simp only [computeShuffledPermutation, fits, rounds, ↓reduceIte]

/-- A count above `2^40` has no permutation. -/
theorem computeShuffledPermutation_countTooLarge {preset : Preset} {count : UInt64}
    {seed : Bytes32} (large : 2 ^ 40 < count.toNat) :
    computeShuffledPermutation preset count seed = .error (.countTooLarge count) := by
  simp [computeShuffledPermutation, Nat.not_le.mpr large]

/-- No count has a permutation when the preset has more than 256 rounds.

It holds for every count of at most `2^40`, whatever the seed. -/
theorem computeShuffledPermutation_roundsTooMany {preset : Preset} {count : UInt64}
    {seed : Bytes32} (fits : count.toNat ≤ 2 ^ 40)
    (many : 256 < preset.SHUFFLE_ROUND_COUNT.toNat) :
    computeShuffledPermutation preset count seed =
      .error (.roundsTooMany preset.SHUFFLE_ROUND_COUNT) := by
  simp only [computeShuffledPermutation, fits, Nat.not_le.mpr many, ↓reduceIte]

/-- A permutation that has a value comes from a count of at most `2^40`.

The preset has at most 256 rounds. -/
theorem computeShuffledPermutation_ok {preset : Preset} {count : UInt64} {seed : Bytes32}
    {shuffled : Array UInt64}
    (computed : computeShuffledPermutation preset count seed = .ok shuffled) :
    count.toNat ≤ 2 ^ 40 ∧ preset.ShuffleRoundsFit ∧
      shuffled = Shuffle.shuffledPositions preset.SHUFFLE_ROUND_COUNT.toNat seed count.toNat := by
  unfold computeShuffledPermutation at computed
  split at computed
  · rename_i fits
    split at computed
    · rename_i rounds
      rw [Except.ok.injEq] at computed
      exact ⟨fits, rounds, computed.symm⟩
    · cases computed
  · cases computed

/-- The shuffled position of an index below the count is every round applied to it.

The preset has at most 256 rounds. -/
theorem computeShuffledIndex_eq {preset : Preset} {index count : UInt64} {seed : Bytes32}
    (rounds : preset.ShuffleRoundsFit) (lt : index < count) (fits : count.toNat ≤ 2 ^ 40) :
    computeShuffledIndex preset index count seed =
      .ok (UInt64.ofNat
        (Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed count.toNat index.toNat)) := by
  unfold Preset.ShuffleRoundsFit at rounds
  simp only [computeShuffledIndex, lt, fits, rounds, ↓reduceIte]

/-- An index below a count above `2^40` has no shuffled position. -/
theorem computeShuffledIndex_of_large {preset : Preset} {index count : UInt64} {seed : Bytes32}
    (lt : index < count) (large : 2 ^ 40 < count.toNat) :
    computeShuffledIndex preset index count seed = .error (.countTooLarge count) := by
  simp [computeShuffledIndex, lt, Nat.not_le.mpr large]

/-- No index has a shuffled position when the preset has more than 256 rounds.

It holds for every index below a count of at most `2^40`, whatever the seed. -/
theorem computeShuffledIndex_roundsTooMany {preset : Preset} {index count : UInt64}
    {seed : Bytes32} (lt : index < count) (fits : count.toNat ≤ 2 ^ 40)
    (many : 256 < preset.SHUFFLE_ROUND_COUNT.toNat) :
    computeShuffledIndex preset index count seed =
      .error (.roundsTooMany preset.SHUFFLE_ROUND_COUNT) := by
  simp only [computeShuffledIndex, lt, fits, Nat.not_le.mpr many, ↓reduceIte]

/-- An index at or above the count has no shuffled position. -/
theorem computeShuffledIndex_of_le {preset : Preset} {index count : UInt64} {seed : Bytes32}
    (le : count ≤ index) :
    computeShuffledIndex preset index count seed = .error (.indexOutOfRange index count) := by
  simp [computeShuffledIndex, UInt64.not_lt.mpr le]

end EthLib.Consensus
