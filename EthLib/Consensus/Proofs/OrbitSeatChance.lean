module

public import EthLib.Consensus.Proofs.OrbitSeats
public import EthLib.Consensus.Proofs.Accessors.Draw
public import EthLib.Cryptography.Proofs.RandomOracleTable
public import Mathlib.Algebra.BigOperators.Field
import EthLib.Base.Proofs.ByteOrder

/-!
# Proofs: the chance of an orbit seat

Here a random oracle answers in place of the SHA-256 calls of the shuffle.

Then each of `n` candidates has a seat with a chance near `ORBIT_SIZE / n`.

The seed is fixed, and the chance is over the answers of the oracle for one candidate.

So nothing here is about SHA-256 at a known seed, or about how often a seat comes over epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

namespace Shuffle

/-! ## The chance, round by round -/

/-- The chance that `rounds` rounds take an index below `seats`.

Each round draws a number below `draws` for the pivot, and one fair bit.

The index moves to its reflection about the pivot when the bit is set. -/
noncomputable def seatChance (count seats draws : ℕ) : ℕ → ℕ → ℝ
  | 0, index => if index < seats then 1 else 0
  | rounds + 1, index =>
    (seatChance count seats draws rounds index +
      (∑ draw ∈ Finset.range draws,
        seatChance count seats draws rounds ((draw % count + count - index) % count)) / draws) / 2

variable {count seats draws : ℕ}

private theorem seatChance_mem (positive : 0 < draws) (rounds index : ℕ) :
    0 ≤ seatChance count seats draws rounds index ∧
      seatChance count seats draws rounds index ≤ 1 := by
  induction rounds generalizing index with
  | zero =>
    unfold seatChance
    split <;> norm_num
  | succ rounds ih =>
    have total : (0 : ℝ) < draws := by exact_mod_cast positive
    have low := Finset.sum_nonneg fun draw (_ : draw ∈ Finset.range draws) =>
      (ih ((draw % count + count - index) % count)).1
    have high := Finset.sum_le_sum fun draw (_ : draw ∈ Finset.range draws) =>
      (ih ((draw % count + count - index) % count)).2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at high
    have average := (div_le_one total).mpr high
    have least := div_nonneg low total.le
    have own := ih index
    unfold seatChance
    constructor <;> linarith

/-- The chances of all the indices sum to the number of seats. -/
private theorem sum_seatChance (positive : 0 < draws) (room : seats ≤ count) (rounds : ℕ) :
    ∑ index ∈ Finset.range count, seatChance count seats draws rounds index = seats := by
  induction rounds with
  | zero =>
    simp only [seatChance, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    congr 1
    rw [show (Finset.range count).filter (· < seats) = Finset.range seats by
      ext index
      simp only [Finset.mem_filter, Finset.mem_range]
      omega, Finset.card_range]
  | succ rounds ih =>
    have total : (draws : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
    -- Each pivot only reorders the indices.
    have reflected : ∀ draw, ∑ index ∈ Finset.range count,
        seatChance count seats draws rounds ((draw % count + count - index) % count) = seats := by
      intro draw
      rw [← ih]
      refine Finset.sum_nbij' (fun index => (draw % count + count - index) % count)
        (fun index => (draw % count + count - index) % count) ?_ ?_ ?_ ?_ fun _ _ => rfl
      · intro index member
        exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt (Finset.mem_range.mp member)))
      · intro index member
        exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.zero_lt_of_lt (Finset.mem_range.mp member)))
      · intro index member
        have lt := Finset.mem_range.mp member
        exact reflect_reflect (Nat.mod_lt _ (Nat.zero_lt_of_lt lt)) lt
      · intro index member
        have lt := Finset.mem_range.mp member
        exact reflect_reflect (Nat.mod_lt _ (Nat.zero_lt_of_lt lt)) lt
    simp only [seatChance]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ih, ← Finset.sum_div, Finset.sum_comm,
      Finset.sum_congr rfl fun draw _ => reflected draw]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring

/-- Reducing `draws` numbers modulo `count` averages a function to within `count / draws`. -/
private theorem average_mod {f : ℕ → ℝ} (positive : 0 < draws) (some : 0 < count)
    (low : ∀ index, 0 ≤ f index) (high : ∀ index, f index ≤ 1) :
    |(∑ draw ∈ Finset.range draws, f (draw % count)) / draws -
      (∑ index ∈ Finset.range count, f index) / count| ≤ (count : ℝ) / draws := by
  set whole := ∑ index ∈ Finset.range count, f index with wholeEq
  -- The numbers run `quotient` times through every residue, then through the first `rest`.
  have cycles : ∀ quotient rest, rest ≤ count →
      ∑ draw ∈ Finset.range (quotient * count + rest), f (draw % count) =
        quotient * whole + ∑ index ∈ Finset.range rest, f index := by
    intro quotient rest short
    have tail : ∀ size ≤ count, ∀ start,
        ∑ draw ∈ Finset.range size, f ((start * count + draw) % count) =
          ∑ index ∈ Finset.range size, f index := fun size fits start =>
      Finset.sum_congr rfl fun draw member => by
        rw [Nat.mul_comm, Nat.mul_add_mod,
          Nat.mod_eq_of_lt ((Finset.mem_range.mp member).trans_le fits)]
    rw [Finset.sum_range_add, tail rest short]
    congr 1
    induction quotient with
    | zero => simp
    | succ quotient ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, tail count le_rfl]
      push_cast
      ring
  have split := cycles (draws / count) (draws % count) (Nat.mod_lt _ some).le
  rw [Nat.div_add_mod'] at split
  set first := ∑ index ∈ Finset.range (draws % count), f index with firstEq
  have firstLow : 0 ≤ first := Finset.sum_nonneg fun index _ => low index
  have firstHigh : first ≤ (draws % count : ℕ) := by
    simpa using Finset.sum_le_sum fun index (_ : index ∈ Finset.range (draws % count)) => high index
  have wholeLow : 0 ≤ whole := Finset.sum_nonneg fun index _ => low index
  have wholeHigh : whole ≤ count := by
    simpa using Finset.sum_le_sum fun index (_ : index ∈ Finset.range count) => high index
  have total : (0 : ℝ) < draws := by exact_mod_cast positive
  have size : (0 : ℝ) < count := by exact_mod_cast some
  have parts : (draws : ℝ) = (draws / count : ℕ) * count + (draws % count : ℕ) := by
    exact_mod_cast (Nat.div_add_mod' draws count).symm
  have restHigh : ((draws % count : ℕ) : ℝ) ≤ count := by
    exact_mod_cast (Nat.mod_lt draws some).le
  have restLow : (0 : ℝ) ≤ (draws % count : ℕ) := Nat.cast_nonneg _
  have difference : (∑ draw ∈ Finset.range draws, f (draw % count)) / draws - whole / count =
      (first * count - whole * (draws % count : ℕ)) / (draws * count) := by
    rw [split]
    field_simp
    rw [parts]
    ring
  rw [difference, abs_div, abs_of_pos (mul_pos total size), div_le_div_iff₀ (mul_pos total size)
    total]
  have bound : |first * count - whole * (draws % count : ℕ)| ≤ count * count := by
    rw [abs_le]
    constructor <;> nlinarith
  nlinarith

/-- **Each index is seated with a chance near the share of seats.**

The distance is at most `2^-rounds + count / draws`. -/
theorem abs_seatChance_sub_le (positive : 0 < draws) (room : seats ≤ count) (rounds : ℕ)
    {index : ℕ} (inside : index < count) :
    |seatChance count seats draws rounds index - (seats : ℝ) / count| ≤
      (1 / 2) ^ rounds + (count : ℝ) / draws := by
  have some : 0 < count := Nat.zero_lt_of_lt inside
  have bias : (0 : ℝ) ≤ (count : ℝ) / draws := by positivity
  induction rounds with
  | zero =>
    have own := seatChance_mem (count := count) (seats := seats) positive 0 index
    have share : (0 : ℝ) ≤ (seats : ℝ) / count ∧ (seats : ℝ) / count ≤ 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast room) (by positivity)⟩
    rw [pow_zero, abs_le]
    constructor <;> linarith [own.1, own.2, share.1, share.2]
  | succ rounds ih =>
    -- The reflection about a uniform pivot is a uniform index.
    have step := average_mod (count := count) positive some
      (f := fun pivot => seatChance count seats draws rounds ((pivot + count - index) % count))
      (fun _ => (seatChance_mem positive rounds _).1)
      (fun _ => (seatChance_mem positive rounds _).2)
    have reflected : ∑ pivot ∈ Finset.range count,
        seatChance count seats draws rounds ((pivot + count - index) % count) = seats := by
      rw [← sum_seatChance positive room rounds]
      refine Finset.sum_nbij' (fun pivot => (pivot + count - index) % count)
        (fun pivot => (pivot + index) % count) ?_ ?_ ?_ ?_ fun _ _ => rfl
      · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ some)
      · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ some)
      · intro pivot member
        have lt := Finset.mem_range.mp member
        show ((pivot + count - index) % count + index) % count = pivot
        rw [Nat.mod_add_mod, show pivot + count - index + index = pivot + count by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt lt]
      · intro pivot member
        have lt := Finset.mem_range.mp member
        show ((pivot + index) % count + count - index) % count = pivot
        rw [Nat.add_sub_assoc inside.le, Nat.mod_add_mod,
          show pivot + index + (count - index) = pivot + count by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt lt]
    rw [reflected] at step
    have halves : seatChance count seats draws (rounds + 1) index - (seats : ℝ) / count =
        ((seatChance count seats draws rounds index - (seats : ℝ) / count) +
          ((∑ draw ∈ Finset.range draws,
            seatChance count seats draws rounds ((draw % count + count - index) % count)) / draws -
              (seats : ℝ) / count)) / 2 := by
      rw [seatChance]
      ring
    rw [halves, abs_div, abs_two, pow_succ]
    have := abs_add_le (seatChance count seats draws rounds index - (seats : ℝ) / count)
      ((∑ draw ∈ Finset.range draws,
        seatChance count seats draws rounds ((draw % count + count - index) % count)) / draws -
          (seats : ℝ) / count)
    linarith

/-! ## The shuffle with a random oracle -/

open OracleComp OracleSpec ENNReal

/-- The rounds of the shuffle in reverse, with each hash call exposed to a shared oracle.

A round reads its pivot from one hash, then its bit from the hash of one bucket. -/
def queryUnshuffledIndex (seed : Bytes32) (count : ℕ) :
    ℕ → ℕ → OracleComp (ByteArray →ₒ Bytes32) ℕ
  | 0, index => pure index
  | round + 1, index => do
    let key ← liftM ((ByteArray →ₒ Bytes32).query (roundInput seed round))
    let pivot := ByteOrder.ofLE (key.take 8) % count
    let position := max index ((pivot + count - index) % count)
    let bits ← liftM ((ByteArray →ₒ Bytes32).query (bucketInput seed round (position / 256)))
    queryUnshuffledIndex seed count round (swapOrNot count pivot (bitAt bits) index)

/-- Answering the exposed hash calls with SHA-256 gives the reversed shuffle. -/
theorem evalWithAnswerFn_queryUnshuffledIndex (seed : Bytes32) (count rounds index : ℕ) :
    evalWithAnswerFn (QueryImpl.ofFn Cryptography.Hash.Sha256.hash32)
      (queryUnshuffledIndex seed count rounds index) = unshuffledIndex rounds seed count index := by
  induction rounds generalizing index with
  | zero => rfl
  | succ round ih =>
    -- The round reads one bit, at the larger of the two positions of its pair.
    have one : ∀ (number : ℕ) (bit other : ℕ → Bool),
        bit (max index ((number + count - index) % count)) =
          other (max index ((number + count - index) % count)) →
        swapOrNot count number bit index = swapOrNot count number other index := by
      intro number bit other same
      unfold swapOrNot
      dsimp only
      rw [same]
    have step : indexRound seed count round index =
        swapOrNot count (ByteOrder.ofLE ((Cryptography.Hash.Sha256.hash32
          (roundInput seed round)).take 8) % count)
            (bitAt (Cryptography.Hash.Sha256.hash32 (bucketInput seed round
              (max index ((ByteOrder.ofLE ((Cryptography.Hash.Sha256.hash32
                (roundInput seed round)).take 8) % count + count - index) % count) / 256))))
            index := by
      unfold indexRound pivot bucketBits
      exact one _ _ _ rfl
    rw [queryUnshuffledIndex]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply]
    rw [ih, ← step]
    unfold unshuffledIndex
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]

/-- The digest with one bit of a position flipped. -/
private def flipBit (position : ℕ) (bits : Bytes32) : Bytes32 :=
  bits.set (position % 256 / 8) (bits[position % 256 / 8]'(by omega) ^^^
    (1 <<< (position % 8).toUInt8)) (by omega)

private theorem flipBit_flipBit (position : ℕ) (bits : Bytes32) :
    flipBit position (flipBit position bits) = bits := by
  unfold flipBit
  simp only [Vector.getElem_set_self, Vector.set_set]
  rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero, Vector.set_getElem_self]

private theorem bitAt_flipBit (position : ℕ) (bits : Bytes32) :
    bitAt (flipBit position bits) position = !bitAt bits position := by
  -- One byte decides both bits, so 256 bytes and 8 places cover every case.
  have cases : ∀ place : Fin 8, ∀ byte : UInt8,
      (((byte ^^^ (1 <<< place.val.toUInt8)) >>> place.val.toUInt8 &&& 1 == 1) : Bool) =
        !(byte >>> place.val.toUInt8 &&& 1 == 1) := by
    intro place byte
    obtain ⟨⟨byte⟩⟩ := byte
    revert place byte
    decide +kernel
  unfold bitAt flipBit
  simp only [Vector.getElem_set_self]
  exact cases ⟨position % 8, by omega⟩ _

/-- One bit of a uniform digest chooses each of two values for half of the digests. -/
private theorem sum_bitAt (position : ℕ) (one two : ℝ≥0∞) :
    2 * ∑ bits : Bytes32, (if bitAt bits position then one else two) =
      Fintype.card Bytes32 * (one + two) := by
  let flip : Bytes32 ≃ Bytes32 :=
    ⟨flipBit position, flipBit position, flipBit_flipBit position, flipBit_flipBit position⟩
  have same := Equiv.sum_comp flip fun bits => if bitAt bits position then one else two
  rw [two_mul]
  nth_rewrite 1 [← same]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun bits _ => show
    (if bitAt (flip bits) position then one else two) +
      (if bitAt bits position then one else two) = one + two by
        change (if bitAt (flipBit position bits) position then one else two) + _ = _
        rw [bitAt_flipBit]
        cases bitAt bits position <;> simp [add_comm]]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A digest is a 64-bit number, read little-endian from its first eight bytes, and the rest. -/
private def splitDigest : Bytes32 ≃ Fin (256 ^ 8) × Vector UInt8 24 where
  toFun key := (⟨ByteOrder.ofLE (key.take 8), ByteOrder.ofLE_lt _⟩, key.drop 8)
  invFun parts := (ByteOrder.toLE 8 parts.1.val ++ parts.2 : Vector UInt8 (8 + 24))
  left_inv key := by
    apply Vector.toArray_inj.mp
    have read := congrArg Vector.toArray (ByteOrder.toLE_ofLE (key.take 8))
    simp only [Vector.toArray_append]
    erw [read]
    simp
  right_inv := by
    rintro ⟨number, rest⟩
    have front : ((ByteOrder.toLE 8 number.val ++ rest : Vector UInt8 (8 + 24)) : Bytes32).take 8 =
        (ByteOrder.toLE 8 number.val : Vector UInt8 8) := by
      apply Vector.toArray_inj.mp
      change ((ByteOrder.toLE 8 number.val).toArray ++ rest.toArray).extract 0 8 = _
      simp [Array.extract_append]
    have back : ((ByteOrder.toLE 8 number.val ++ rest : Vector UInt8 (8 + 24)) : Bytes32).drop 8 =
        rest := by
      apply Vector.toArray_inj.mp
      rw [Vector.toArray_drop]
      change ((ByteOrder.toLE 8 number.val).toArray ++ rest.toArray).extract 8 32 = _
      rw [Array.extract_append, Array.extract_empty_of_size_le_start (by simp),
        Vector.size_toArray]
      exact (Array.empty_append).trans (Array.extract_eq_self_of_le (by simp))
    refine Prod.ext (Fin.ext ?_) back
    show ByteOrder.ofLE (Vector.take _ 8) = number.val
    rw [front]
    exact (ByteOrder.ofLE_toLE 8 _).trans (Nat.mod_eq_of_lt number.isLt)

/-- A finite type that splits into a number and a rest sums each number equally often. -/
private theorem sum_split {α β : Type} [Fintype α] [Fintype β] {size : ℕ} (split : α ≃ Fin size × β)
    (f : ℕ → ℝ≥0∞) :
    (size : ℝ≥0∞) * ∑ x : α, f (split x).1.val =
      Fintype.card α * ∑ number ∈ Finset.range size, f number := by
  rw [Equiv.sum_comp split fun parts => f parts.1.val, Fintype.sum_prod_type,
    Fintype.card_congr split, Fintype.card_prod, Fintype.card_fin, Finset.sum_range]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Nat.cast_mul, mul_assoc]

/-- The first eight bytes of a uniform digest are a uniform 64-bit number. -/
private theorem sum_firstBytes (f : ℕ → ℝ≥0∞) :
    ((256 ^ 8 : ℕ) : ℝ≥0∞) * ∑ key : Bytes32, f (ByteOrder.ofLE (key.take 8)) =
      Fintype.card Bytes32 * ∑ number ∈ Finset.range (256 ^ 8), f number :=
  sum_split splitDigest f

/-- No round below `rounds` has an answer in the cache. -/
def RoundsFresh (seed : Bytes32) (rounds : ℕ) (cache : (ByteArray →ₒ Bytes32).QueryCache) : Prop :=
  ∀ round < rounds, cache (roundInput seed round) = none ∧
    ∀ bucket, cache (bucketInput seed round bucket) = none

/-- Two rounds below 256 with one byte are equal. -/
private theorem round_inj {first second : ℕ} (firstLt : first < 256) (secondLt : second < 256)
    (same : UInt8.ofNat first = UInt8.ofNat second) : first = second := by
  have := congrArg UInt8.toNat same
  simpa [Nat.mod_eq_of_lt firstLt, Nat.mod_eq_of_lt secondLt] using this

private theorem roundInput_ne {seed : Bytes32} {first second : ℕ} (firstLt : first < 256)
    (secondLt : second < 256) (apart : first ≠ second) :
    roundInput seed first ≠ roundInput seed second := by
  intro same
  have arrays := ByteArray.mk.inj same
  exact apart (round_inj firstLt secondLt (Array.back_eq_of_push_eq arrays))

private theorem bucketInput_ne {seed : Bytes32} {first second bucket other : ℕ}
    (firstLt : first < 256) (secondLt : second < 256) (apart : first ≠ second) :
    bucketInput seed first bucket ≠ bucketInput seed second other := by
  intro same
  have arrays := (Array.append_inj (ByteArray.mk.inj same) (by simp [roundInput])).1
  exact apart (round_inj firstLt secondLt (Array.back_eq_of_push_eq arrays))

private theorem roundInput_ne_bucketInput (seed other : Bytes32) (round round' bucket : ℕ) :
    roundInput seed round ≠ bucketInput other round' bucket := by
  intro same
  simpa using congrArg ByteArray.size same

/-- The answers of one round leave the earlier rounds without an answer. -/
private theorem RoundsFresh.step {seed : Bytes32} {round : ℕ}
    {cache : (ByteArray →ₒ Bytes32).QueryCache} (byte : round < 256)
    (fresh : RoundsFresh seed (round + 1) cache) (bucket : ℕ) (key bits : Bytes32) :
    RoundsFresh seed round ((cache.cacheQuery (roundInput seed round) key).cacheQuery
      (bucketInput seed round bucket) bits) := by
  intro earlier before
  obtain ⟨pivotFresh, bucketFresh⟩ := fresh earlier (by omega)
  refine ⟨?_, fun other => ?_⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ (roundInput_ne_bucketInput _ _ _ _ _),
      QueryCache.cacheQuery_of_ne _ _ (roundInput_ne (by omega) byte (by omega)), pivotFresh]
  · rw [QueryCache.cacheQuery_of_ne _ _ (bucketInput_ne (by omega) byte (by omega)),
      QueryCache.cacheQuery_of_ne _ _ (roundInput_ne_bucketInput _ _ _ _ _).symm, bucketFresh other]

/-- **On a random oracle, an index is seated with the chance `seatChance`.**

The cache may hold other answers, but none for these rounds of this seed. -/
theorem prEvent_queryUnshuffledIndex (seed : Bytes32) {count seats : ℕ} (rounds : ℕ)
    -- Each round number fits in its byte.
    (bytes : rounds ≤ 256) (index : ℕ) (cache : (ByteArray →ₒ Bytes32).QueryCache)
    (fresh : RoundsFresh seed rounds cache) :
    Pr{let place ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
      (queryUnshuffledIndex seed count rounds index)).run' cache}[place < seats] =
        ENNReal.ofReal (seatChance count seats (256 ^ 8) rounds index) := by
  induction rounds generalizing index cache with
  | zero =>
    rw [queryUnshuffledIndex, seatChance]
    by_cases seated : index < seats <;> simp [seated]
  | succ round ih =>
    have byte : round < 256 := by omega
    obtain ⟨pivotFresh, bucketFresh⟩ := fresh round (Nat.lt_succ_self _)
    -- The rest of the run, after the two answers `key` and `bits` of the round.
    let rest : Bytes32 → Bytes32 → ProbComp ℕ := fun key bits =>
      (simulateQ (ByteArray →ₒ Bytes32).randomOracle
        (queryUnshuffledIndex seed count round
          (swapOrNot count (ByteOrder.ofLE (key.take 8) % count) (bitAt bits) index))).run'
        ((cache.cacheQuery (roundInput seed round) key).cacheQuery
          (bucketInput seed round (max index ((ByteOrder.ofLE (key.take 8) % count + count -
            index) % count) / 256)) bits)
    -- Both answers are fresh uniform digests.
    have run : (simulateQ (ByteArray →ₒ Bytes32).randomOracle
        (queryUnshuffledIndex seed count (round + 1) index)).run' cache =
        ($ᵗ Bytes32) >>= fun key => ($ᵗ Bytes32) >>= rest key := by
      have second : ∀ key bucket, (cache.cacheQuery (roundInput seed round) key)
          (bucketInput seed round bucket) = none := fun key bucket => by
        rw [QueryCache.cacheQuery_of_ne _ _ (roundInput_ne_bucketInput _ _ _ _ _).symm,
          bucketFresh bucket]
      rw [queryUnshuffledIndex]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
        randomOracle.run_eq, pivotFresh, second, map_bind, bind_assoc, pure_bind, rest]
    set chance : ℕ → ℝ≥0∞ := fun place =>
      ENNReal.ofReal (seatChance count seats (256 ^ 8) round place) with chanceEq
    set after : ℕ → ℕ := fun number => (number % count + count - index) % count with afterEq
    -- The bit of the round picks one of two indices, each for half of the digests.
    have inner : ∀ key : Bytes32,
        2 * Pr{let place ← ($ᵗ Bytes32) >>= rest key}[place < seats] =
          chance (after (ByteOrder.ofLE (key.take 8))) + chance index := by
      intro key
      have summed := SampleableType.natCast_card_mul_prEvent_uniformSample_bind (α := Bytes32)
        (rest key) (· < seats)
      have each : ∀ bits, Pr{let place ← rest key bits}[place < seats] =
          if bitAt bits (max index (after (ByteOrder.ofLE (key.take 8))))
            then chance (after (ByteOrder.ofLE (key.take 8))) else chance index := by
        intro bits
        rw [ih byte.le _ _ (fresh.step byte _ key bits)]
        unfold swapOrNot
        dsimp only
        exact apply_ite chance _ _ _
      simp only [each] at summed
      have halves := sum_bitAt (max index (after (ByteOrder.ofLE (key.take 8))))
        (chance (after (ByteOrder.ofLE (key.take 8)))) (chance index)
      rw [← summed, ← mul_assoc, mul_comm 2, mul_assoc] at halves
      exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)).mp halves
    have outer := SampleableType.natCast_card_mul_prEvent_uniformSample_bind (α := Bytes32)
      (fun key => ($ᵗ Bytes32) >>= rest key) (· < seats)
    rw [run]
    set answer := Pr{let place ← ($ᵗ Bytes32) >>= fun key =>
      ($ᵗ Bytes32) >>= rest key}[place < seats] with answerEq
    -- Sum over the pivots: they read a uniform 64-bit number.
    have total : (2 * (256 ^ 8 : ℕ) : ℝ≥0∞) * answer =
        ∑ number ∈ Finset.range (256 ^ 8), (chance (after number) + chance index) := by
      have scaled := sum_firstBytes fun number => chance (after number) + chance index
      simp only [← inner, ← Finset.mul_sum] at scaled
      rw [← outer] at scaled
      refine (ENNReal.mul_right_inj (a := (Fintype.card Bytes32 : ℝ≥0∞))
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)).mp ?_
      rw [← scaled]
      ring
    have bounds := fun place =>
      seatChance_mem (count := count) (seats := seats) (draws := 256 ^ 8) (by positivity)
        round place
    have finite : answer ≠ ∞ := prEvent_ne_top _
    rw [← ENNReal.ofReal_toReal finite]
    congr 1
    have reals := congrArg ENNReal.toReal total
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun number _ => by simp [chanceEq])] at reals
    simp only [chanceEq, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (bounds _).1, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat] at reals
    rw [seatChance]
    have size : ((256 ^ 8 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    linarith

/-- **On a random oracle, every orbit candidate has nearly the same chance of a seat.**

The chance is within `2^-rounds + count / 2^64` of the share of seats. -/
theorem abs_prEvent_queryUnshuffledIndex_sub_le (seed : Bytes32) {count seats rounds index : ℕ}
    (bytes : rounds ≤ 256) (room : seats ≤ count) (inside : index < count)
    (cache : (ByteArray →ₒ Bytes32).QueryCache) (fresh : RoundsFresh seed rounds cache) :
    |(Pr{let place ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
      (queryUnshuffledIndex seed count rounds index)).run' cache}[place < seats]).toReal -
        (seats : ℝ) / count| ≤ (1 / 2) ^ rounds + (count : ℝ) / 2 ^ 64 := by
  have positive : 0 < 256 ^ 8 := by positivity
  rw [prEvent_queryUnshuffledIndex seed rounds bytes index cache fresh,
    ENNReal.toReal_ofReal (seatChance_mem positive rounds index).1]
  have near := abs_seatChance_sub_le positive room rounds inside
  norm_num at near ⊢
  exact near

end Shuffle

/-- The chance that the shuffle seats the candidate at a place, on a random oracle.

`mem_computeOrbitIndices_iff` says that the orbit seats a candidate by exactly this test. -/
noncomputable def orbitSeatProbability (preset : Preset) (config : Config) (seed : Bytes32)
    (count place : ℕ) (cache : (ByteArray →ₒ Bytes32).QueryCache) : ℝ :=
  (Pr{let seat ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
    (Shuffle.queryUnshuffledIndex seed count preset.SHUFFLE_ROUND_COUNT.toNat
      place)).run' cache}[seat < config.ORBIT_SIZE.toNat]).toReal

/-- A seat probability lies between 0 and 1. -/
theorem orbitSeatProbability_mem (preset : Preset) (config : Config) (seed : Bytes32)
    (count place : ℕ) (cache : (ByteArray →ₒ Bytes32).QueryCache) :
    0 ≤ orbitSeatProbability preset config seed count place cache ∧
      orbitSeatProbability preset config seed count place cache ≤ 1 := by
  unfold orbitSeatProbability
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact prEvent_le_one _)⟩

/-- **On a random oracle, a candidate has a seat with a chance near `ORBIT_SIZE / count`.**

There are at least `ORBIT_SIZE` candidates; with fewer, each has a seat.

The error is at most `2^-rounds + count / 2^64`. -/
theorem abs_orbitSeatProbability_sub_le {preset : Preset} {config : Config} {seed : Bytes32}
    {count place : ℕ} {cache : (ByteArray →ₒ Bytes32).QueryCache}
    -- Each round number of the shuffle fits in one byte.
    (bytes : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The candidate is one of `count`, and there are at least as many as seats.
    (enough : config.ORBIT_SIZE.toNat ≤ count) (inside : place < count)
    -- The oracle has not answered a call of this shuffle yet.
    (fresh : Shuffle.RoundsFresh seed preset.SHUFFLE_ROUND_COUNT.toNat cache) :
    -- The chance differs from the share of seats by at most this error.
    |orbitSeatProbability preset config seed count place cache -
        (config.ORBIT_SIZE.toNat : ℝ) / count| ≤
      -- First the chance that the bit of every round is 0, which leaves the candidate in place.
      --
      -- Then the bias of a 64-bit number reduced modulo `count`.
      (1 / 2) ^ preset.SHUFFLE_ROUND_COUNT.toNat + (count : ℝ) / 2 ^ 64 :=
  Shuffle.abs_prEvent_queryUnshuffledIndex_sub_le seed bytes enough inside cache fresh

/-- **On mainnet the error is below `2^-43`, for up to `2^20` candidates.** -/
theorem abs_orbitSeatProbability_sub_lt_mainnet {seed : Bytes32} {count place : ℕ}
    {cache : (ByteArray →ₒ Bytes32).QueryCache}
    (enough : Config.mainnet.ORBIT_SIZE.toNat ≤ count) (most : count ≤ 2 ^ 20)
    (inside : place < count)
    (fresh : Shuffle.RoundsFresh seed Preset.mainnet.SHUFFLE_ROUND_COUNT.toNat cache) :
    |orbitSeatProbability .mainnet .mainnet seed count place cache - 1024 / count| <
      (1 / 2 : ℝ) ^ 43 := by
  have rounds : Preset.mainnet.SHUFFLE_ROUND_COUNT.toNat = 90 := by decide
  have size : Config.mainnet.ORBIT_SIZE.toNat = 1024 := by decide
  have near := abs_orbitSeatProbability_sub_le (preset := .mainnet) (config := .mainnet)
    (by rw [rounds]; norm_num) enough inside fresh
  rw [rounds, size] at near
  have most' : (count : ℝ) ≤ 1048576 := by
    exact_mod_cast (show count ≤ 1048576 by simpa using most)
  refine lt_of_le_of_lt (by exact_mod_cast near) ?_
  norm_num
  linarith

end EthLib.Consensus
