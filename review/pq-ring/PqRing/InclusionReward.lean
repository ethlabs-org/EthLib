import PqRing.Model
import EthLib.Base.Except
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64

/-!
# Ring: the proposer's inclusion reward (L6, #13 r683)

The proposer's reward for a newly set flag reads `get_attester_base_reward` (1dd41bfa6).

For an orbit attester it is the base reward times `C / K`, as its flag rewards are.

The bounds here are deterministic, for every draw of the orbit.
-/

-- `C` is `orbit_candidate_count` and `K` is `len(orbit)`.
--
-- Expected values of `C / K` are not stated, by rule (r551).

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-- The attester base reward is the base reward outside the orbit.

In the orbit it is the base reward times `C`, divided by `K`, rounded down. -/
theorem getAttesterBaseReward_eq {s : RingState preset} {index : ValidatorIndex} {epoch : Epoch}
    {reward : Gwei} (ok : getAttesterBaseReward s index epoch = .ok reward) :
    ∃ total base set, getTotalActiveStake s = .ok total ∧
      getBaseReward s.beacon total index = .ok base ∧ getAttestingSet s epoch = .ok set ∧
      (set.orbit.contains index = false → reward = base) ∧
      (set.orbit.contains index = true →
        reward.toNat = base.toNat * set.orbitCandidateCount.toNat /
          set.orbit.length.toUInt64.toNat) := by
  unfold getAttesterBaseReward at ok
  obtain ⟨total, totalOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨base, baseOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨set, setOk, ok⟩ := bind_ok_iff.mp ok
  refine ⟨total, base, set, totalOk, mapError_ok_iff.mp baseOk, setOk, fun outside => ?_,
    fun inside => ?_⟩
  · simp only [outside, Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
    exact ok.symm
  · simp only [inside, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨product, productOk, quotient⟩ := bind_ok_iff.mp (mapError_ok_iff.mp ok)
    obtain ⟨-, value⟩ := divChecked_ok_iff.mp quotient
    obtain ⟨-, productValue⟩ := mulChecked_ok_iff.mp productOk
    rw [value, productValue]

/-- One flag of an attester adds its weight times the attester base reward, or nothing.

It adds exactly when the attestation earns the flag and the attester does not hold it. -/
theorem addAttesterFlag_numerator {s : RingState preset} {targetEpoch : Epoch}
    {earned : List UInt64} {index : ValidatorIndex} {flags flags' : ParticipationFlags}
    {numerator numerator' : Gwei} {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    (ok : addAttesterFlag s targetEpoch earned index (flags, numerator) flag =
      .ok (flags', numerator')) :
    (flag.val.toUInt64 ∈ earned ∧ hasFlag flags flag.val.toUInt64 = false ∧
      ∃ reward, getAttesterBaseReward s index targetEpoch = .ok reward ∧
        numerator'.toNat =
          numerator.toNat + reward.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat) ∨
      numerator' = numerator := by
  unfold addAttesterFlag at ok
  dsimp only at ok
  split at ok
  · rename_i new
    obtain ⟨reward, rewardOk, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨weighted, weightedOk, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨sum, sumOk, ok⟩ := bind_ok_iff.mp ok
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨-, rfl⟩ := ok
    obtain ⟨-, weightedValue⟩ := mulChecked_ok_iff.mp (mapError_ok_iff.mp weightedOk)
    obtain ⟨-, sumValue⟩ := addChecked_ok_iff.mp (mapError_ok_iff.mp sumOk)
    exact .inl ⟨new.1, new.2, reward, rewardOk, by rw [sumValue, weightedValue]⟩
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    exact .inr ok.2.symm

/-- The flags of one attester add at most `R · 54` to the numerator.

`R` bounds its attester base reward, and 54 is the sum of the flag weights. -/
theorem attesterFlags_numerator_le {s : RingState preset} {targetEpoch : Epoch}
    {earned : List UInt64} {index : ValidatorIndex} {R : Nat}
    (bound : ∀ reward, getAttesterBaseReward s index targetEpoch = .ok reward → reward.toNat ≤ R)
    {before after : ParticipationFlags × Gwei}
    (ok : (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).foldlM
      (addAttesterFlag s targetEpoch earned index) before = .ok after) :
    after.2.toNat ≤ before.2.toNat + R * 54 := by
  have step := foldlM_ok_le_add_sum (fun b : ParticipationFlags × Gwei => b.2.toNat)
    (fun flag : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
      R * PARTICIPATION_FLAG_WEIGHTS[flag].toNat)
    (fun b flag b' computed => by
      obtain ⟨flags, numerator⟩ := b
      obtain ⟨flags', numerator'⟩ := b'
      rcases addAttesterFlag_numerator computed with ⟨-, -, reward, rewardOk, value⟩ | same
      · dsimp only
        rw [value]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (bound reward rewardOk)) _
      · dsimp only
        rw [same]
        exact Nat.le_add_right _ _) ok
  have weights : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map
      fun flag : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
        R * PARTICIPATION_FLAG_WEIGHTS[flag].toNat).sum = R * 54 := by
    simp [List.finRange, PARTICIPATION_FLAG_WEIGHTS, List.ofFn, Fin.foldr, Fin.foldr.loop,
      TIMELY_SOURCE_WEIGHT, TIMELY_TARGET_WEIGHT, TIMELY_HEAD_WEIGHT]
    omega
  rw [weights] at step
  exact step

/-- The proposer reward of one attestation is at most `Σ R_i · W / d`, with `d = 448`.

`R_i` bounds attester `i`'s base reward, and `W = 54` is the sum of the flag weights.

`d` is `(WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) · WEIGHT_DENOMINATOR / PROPOSER_WEIGHT`. -/
theorem attestationProposerReward_le {s : RingState preset} {targetEpoch : Epoch}
    {earned : List UInt64} {attesters : List ValidatorIndex}
    {participation participation' : Array ParticipationFlags} {reward : Gwei}
    (R : ValidatorIndex → Nat)
    (bound : ∀ index reward, getAttesterBaseReward s index targetEpoch = .ok reward →
      reward.toNat ≤ R index)
    (ok : attestationProposerReward s targetEpoch earned attesters participation =
      .ok (participation', reward)) :
    reward.toNat * 448 ≤ (attesters.map fun index => R index * 54).sum := by
  unfold attestationProposerReward at ok
  obtain ⟨⟨folded, numerator⟩, foldOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨-, rfl⟩ := ok
  have sum := foldlM_ok_le_add_sum (fun b : Array ParticipationFlags × Gwei => b.2.toNat)
    (fun index => R index * 54)
    (fun b index b' computed => by
      obtain ⟨current, numerator⟩ := b
      dsimp only at computed
      split at computed
      · obtain ⟨⟨flags', numerator'⟩, flagsOk, done⟩ := bind_ok_iff.mp computed
        simp only [pure, Except.pure, Except.ok.injEq] at done
        subst done
        exact attesterFlags_numerator_le (bound index) flagsOk
      · simp [throw, throwThe, MonadExceptOf.throw] at computed) foldOk
  have denominator :
      ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT).toNat =
        448 := by decide
  simp only [UInt64.toNat_zero, Nat.zero_add] at sum
  rw [UInt64.toNat_div, denominator]
  exact Nat.le_trans (Nat.div_mul_le_self _ _) sum

end EthLib.Consensus.Ring
