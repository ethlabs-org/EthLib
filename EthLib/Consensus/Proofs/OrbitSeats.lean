module

public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Consensus.Proofs.ShufflePermutation
import EthLib.Base.Proofs.MapM
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.ByContra

/-!
# Proofs: which candidates get an orbit seat

`compute_orbit_indices` (izar/beacon-chain.md) shuffles the candidates outside the core.

It seats those at the first `ORBIT_SIZE` shuffled places.

So a candidate's seat depends on the seed, on its place in the list and on the length of the list.

It does not depend on its balance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- Each seat holds the candidate at the shuffled position of the seat's number. -/
private theorem seat_ok {state : BeaconState preset fork} {epoch : Epoch}
    {pool orbit : List ValidatorIndex}
    -- The orbit of the epoch is drawn from the candidates in `pool`.
    (computed : computeOrbitIndices config state epoch pool = .ok orbit) :
    -- The orbit reorders the list `drawn`, which has one entry for each seat.
    ∃ seed drawn, getSeed state epoch DOMAIN_ORBIT = .ok seed ∧ orbit.Perm drawn ∧
      drawn.length = min config.ORBIT_SIZE.toNat pool.length ∧
      -- Each seat holds the candidate at the shuffled position of the seat's number.
      ∀ seat, seat < min config.ORBIT_SIZE.toNat pool.length →
        drawn[seat]? = pool[Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed
          pool.length seat]? := by
  unfold computeOrbitIndices at computed
  obtain ⟨seed, seedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨count, countOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨drawn, drawnOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  have countNat : count.toNat = pool.length :=
    (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp countOk)).2
  obtain ⟨length, each⟩ := mapM_eq_ok_iff.mp drawnOk
  rw [List.length_range] at length
  refine ⟨seed, drawn, seedOk, Base.mergeSort_perm _ _, length, fun seat inside => ?_⟩
  have step := each seat (by rwa [List.length_range])
  rw [List.getElem_range] at step
  obtain ⟨position, positionOk, read⟩ := bind_ok_iff.mp step
  have positionOk := mapError_ok_iff.mp positionOk
  have countLt := count.toNat_lt
  have small : seat.toUInt64.toNat = seat := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt']
    have : UInt64.size = 2 ^ 64 := rfl
    omega
  have below : seat.toUInt64 < count := by
    rw [UInt64.lt_iff_toNat_lt, small]
    omega
  -- The shuffle succeeded, so its count and its number of rounds are in range.
  have fits : preset.SHUFFLE_ROUND_COUNT = 0 ∨ count.toNat ≤ 2 ^ 40 := by
    by_contra outside
    obtain ⟨shuffles, large⟩ := not_or.mp outside
    rw [computeShuffledIndex_of_large below shuffles (Nat.lt_of_not_le large)] at positionOk
    cases positionOk
  have rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256 := by
    by_contra large
    simp [computeShuffledIndex, below, fits, large] at positionOk
  rw [computeShuffledIndex_eq below fits rounds, Except.ok.injEq, small, countNat] at positionOk
  have placeLt := Shuffle.shuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
    (seed := seed) (show seat < pool.length by omega)
  have positionNat : position.toNat = Shuffle.shuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed
      pool.length seat := by
    rw [← positionOk, UInt64.toNat_ofNat_of_lt']
    have : UInt64.size = 2 ^ 64 := rfl
    omega
  rw [List.getElem?_eq_getElem (by omega), ← positionNat]
  revert read
  split
  · rename_i found
    intro read
    simp only [pure, Except.pure, Except.ok.injEq] at read
    rw [found, read]
  · intro read
    cases read

/-- **A candidate has an orbit seat exactly when the shuffle takes a seat number to its place.**

`unshuffledIndex` gives that number: it runs the rounds of the shuffle backwards.

The balance of the candidate does not enter. -/
theorem mem_computeOrbitIndices_iff {state : BeaconState preset fork} {epoch : Epoch}
    {pool orbit : List ValidatorIndex} {seed : Bytes32}
    -- The orbit of the epoch is drawn from the candidates in `pool`.
    (computed : computeOrbitIndices config state epoch pool = .ok orbit)
    -- The draw uses the seed `seed`.
    (seedOk : getSeed state epoch DOMAIN_ORBIT = .ok seed)
    -- The pool lists each candidate once, as `getAttestingCandidates` does.
    (distinct : pool.Nodup) {place : Nat} (inside : place < pool.length) :
    -- The candidate at the place has a seat.
    pool[place] ∈ orbit ↔
      -- The number that the shuffle takes to the place is the number of a seat.
      Shuffle.unshuffledIndex preset.SHUFFLE_ROUND_COUNT.toNat seed pool.length place <
        config.ORBIT_SIZE.toNat := by
  obtain ⟨seed', drawn, seedOk', perm, length, seats⟩ := seat_ok computed
  obtain rfl : seed' = seed := Except.ok.inj (seedOk'.symm.trans seedOk)
  rw [perm.mem_iff]
  constructor
  · intro member
    obtain ⟨seat, seatLt, holds⟩ := List.getElem_of_mem member
    rw [length] at seatLt
    have read := seats seat seatLt
    have placeLt := Shuffle.shuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
      (seed := seed') (show seat < pool.length by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem placeLt, Option.some.injEq,
      holds] at read
    rw [distinct.getElem_inj_iff.mp read,
      Shuffle.unshuffledIndex_shuffledIndex (show seat < pool.length by omega)]
    omega
  · intro early
    have back := Shuffle.unshuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
      (seed := seed') inside
    have read := seats _ (Nat.lt_min.mpr ⟨early, back⟩)
    rw [Shuffle.shuffledIndex_unshuffledIndex inside, List.getElem?_eq_getElem inside] at read
    exact List.mem_of_getElem? read

/-- **With at most `ORBIT_SIZE` candidates outside the core, each of them has a seat.** -/
theorem mem_computeOrbitIndices_of_length_le {state : BeaconState preset fork} {epoch : Epoch}
    {pool orbit : List ValidatorIndex}
    (computed : computeOrbitIndices config state epoch pool = .ok orbit) (distinct : pool.Nodup)
    (few : pool.length ≤ config.ORBIT_SIZE.toNat) : ∀ index ∈ pool, index ∈ orbit := by
  intro index member
  obtain ⟨place, inside, rfl⟩ := List.getElem_of_mem member
  obtain ⟨seed, -, seedOk, -⟩ := seat_ok computed
  exact (mem_computeOrbitIndices_iff computed seedOk distinct inside).mpr
    (Nat.lt_of_lt_of_le (Shuffle.unshuffledIndex_lt inside) few)

end EthLib.Consensus
