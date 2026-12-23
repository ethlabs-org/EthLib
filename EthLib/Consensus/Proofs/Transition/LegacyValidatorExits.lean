module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Transition.LegacyValidatorExits

/-!
# The exits of legacy validators at the Izar upgrade, for every input

Each case of `legacyValidatorExit` reads the validator before the upgrade and rewrites the one after it.

A slashed validator, or one withdrawable before the upgrade epoch, is unchanged.

An active one exits at the upgrade epoch; a queued one exits no later, and is withdrawable no earlier.

`initiateLegacyValidatorExits` fails when the upgrade epoch plus the delay reaches `2^64`.

Otherwise it changes only legacy validators.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- A slashed validator keeps every field. -/
theorem legacyValidatorExit_slashed {currentEpoch withdrawable : Epoch} {old v : Validator}
    (slashed : old.slashed = true) : legacyValidatorExit currentEpoch withdrawable old v = v := by
  simp [legacyValidatorExit, slashed]

/-- A validator withdrawable before the upgrade epoch keeps every field. -/
theorem legacyValidatorExit_withdrawn {currentEpoch withdrawable : Epoch} {old v : Validator}
    (withdrawn : old.withdrawableEpoch < currentEpoch) :
    legacyValidatorExit currentEpoch withdrawable old v = v := by
  simp [legacyValidatorExit, withdrawn]

/-- An unslashed validator without an exit exits at the upgrade epoch and takes the new withdrawable epoch. -/
theorem legacyValidatorExit_active {currentEpoch withdrawable : Epoch} {old v : Validator}
    (unslashed : old.slashed = false) (notWithdrawn : currentEpoch ≤ old.withdrawableEpoch)
    (active : old.exitEpoch = FAR_FUTURE_EPOCH) :
    legacyValidatorExit currentEpoch withdrawable old v =
      { v with exitEpoch := currentEpoch, withdrawableEpoch := withdrawable } := by
  have kept : ¬ old.withdrawableEpoch < currentEpoch :=
    fun lt => absurd notWithdrawn (UInt64.not_le.mpr lt)
  simp [legacyValidatorExit, unslashed, kept, active]

/-- An unslashed validator with a queued exit exits no later than the upgrade epoch.

Its withdrawable epoch is the later of its old one and the new one. -/
theorem legacyValidatorExit_queued {currentEpoch withdrawable : Epoch} {old v : Validator}
    (unslashed : old.slashed = false) (notWithdrawn : currentEpoch ≤ old.withdrawableEpoch)
    (queued : old.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    legacyValidatorExit currentEpoch withdrawable old v =
      { v with exitEpoch := min old.exitEpoch currentEpoch,
               withdrawableEpoch := max old.withdrawableEpoch withdrawable } := by
  have kept : ¬ old.withdrawableEpoch < currentEpoch :=
    fun lt => absurd notWithdrawn (UInt64.not_le.mpr lt)
  simp [legacyValidatorExit, unslashed, kept, queued]

/-- When the upgrade epoch plus the delay fits 64 bits, the run uses that sum as the withdrawable epoch. -/
theorem initiateLegacyValidatorExits_eq {isLegacy : Validator → Validator → Bool}
    {currentEpoch delay : Epoch} {pre post : Array Validator}
    (fits : currentEpoch.toNat + delay.toNat < 2 ^ 64) :
    initiateLegacyValidatorExits isLegacy currentEpoch delay pre post =
      legacyValidatorExitsWith isLegacy currentEpoch (currentEpoch + delay) pre post := by
  unfold initiateLegacyValidatorExits liftArith addChecked
  rw [ite_eq_left fits]
  rfl

/-- When the upgrade epoch plus the delay reaches `2^64`, the run fails, whatever the registry. -/
theorem initiateLegacyValidatorExits_overflow {isLegacy : Validator → Validator → Bool}
    {currentEpoch delay : Epoch} {pre post : Array Validator}
    (big : 2 ^ 64 ≤ currentEpoch.toNat + delay.toNat) :
    initiateLegacyValidatorExits isLegacy currentEpoch delay pre post =
      .error (.arith .overflow) := by
  unfold initiateLegacyValidatorExits liftArith addChecked
  rw [ite_eq_right (by omega)]
  rfl

/-- **The legacy exits change only legacy validators.**

A successful run keeps the length of the upgraded registry, and `pre` has a validator at each index.

A validator that is not legacy is unchanged, and a legacy one takes the result of `legacyValidatorExit`. -/
theorem legacyValidatorExitsWith_ok_iff {isLegacy : Validator → Validator → Bool}
    {currentEpoch withdrawable : Epoch} {pre post out : Array Validator} :
    legacyValidatorExitsWith isLegacy currentEpoch withdrawable pre post = .ok out ↔
      ∃ _ : out.size = post.size, ∀ (i : Nat) (hi : i < post.size),
        ∃ old, pre[i]? = some old ∧
          (isLegacy old post[i] = false → out[i]'(by omega) = post[i]) ∧
          (isLegacy old post[i] = true →
            out[i]'(by omega) = legacyValidatorExit currentEpoch withdrawable old post[i]) := by
  unfold legacyValidatorExitsWith
  -- The registry is mapped as the list of its validators paired with their indices.
  have map_ok : ∀ (r : Except AccessorError (List Validator)),
      r.map List.toArray = .ok out ↔ ∃ ys, r = .ok ys ∧ ys.toArray = out := by
    intro r
    cases r <;> simp [Except.map, eq_comm]
  rw [map_ok]
  constructor
  · rintro ⟨ys, ok, rfl⟩
    obtain ⟨len, each⟩ := mapM_eq_ok_iff.mp ok
    simp only [List.length_zipIdx, Array.length_toList] at len each
    refine ⟨by simpa using len, fun i hi => ?_⟩
    have step := each i hi
    simp only [List.getElem_zipIdx, Nat.zero_add, Array.getElem_toList,
      legacyValidatorExitAt] at step
    cases found : pre[i]? with
    | none => simp only [found, reduceCtorEq] at step
    | some old =>
      simp only [found] at step
      refine ⟨old, rfl, fun notLegacy => ?_, fun legacy => ?_⟩
      · simp only [notLegacy, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at step
        simp [step]
      · simp only [legacy, ↓reduceIte, Except.ok.injEq] at step
        simp [step]
  · rintro ⟨len, each⟩
    refine ⟨out.toList, mapM_eq_ok_iff.mpr ⟨by simpa using len, fun i hi => ?_⟩, by simp⟩
    simp only [List.length_zipIdx, Array.length_toList] at hi
    obtain ⟨old, found, notLegacy, legacy⟩ := each i hi
    simp only [List.getElem_zipIdx, Nat.zero_add, Array.getElem_toList, legacyValidatorExitAt,
      found]
    cases isL : isLegacy old post[i]
    · simp only [Bool.false_eq_true, ↓reduceIte, notLegacy isL]
    · simp only [↓reduceIte, legacy isL]

end EthLib.Consensus
