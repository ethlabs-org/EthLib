module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Issuance

/-!
# Proofs: the penalties of a rewards pass on a key outside the orbit are a rate on its balance

`passPenalties_le_pq` bounds the penalty debits of the rewards pass over a set of keys.

For one key outside the previous epoch's orbit the orbit uplift is zero.

The bound is then the flag rate and the inactivity rate on the effective balance of the key.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori.Internal

open Base Uint64

variable {preset : Preset} {config : Config} {fork : Fork} {state : BeaconState preset fork}

/-- The arithmetic of the rate: a debit under two quotients is under a rate on the weight. -/
private theorem rate_of_bound {d w F e s R M BQ : Nat} (positive : 0 < R) (root : R ≤ s)
    (bound : d ≤ w * F * e / (64 * s) + e * M / BQ) :
    64 * R * BQ * d ≤ e * (w * F * BQ + 64 * R * M) := by
  have sPos : 0 < s := Nat.lt_of_lt_of_le positive root
  have flags : 64 * s * (w * F * e / (64 * s)) ≤ w * F * e := Nat.mul_div_le _ _
  have inactivity : BQ * (e * M / BQ) ≤ e * M := Nat.mul_div_le _ _
  have first : 64 * R * (w * F * e / (64 * s)) ≤ w * F * e :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 root)) flags
  calc 64 * R * BQ * d ≤ 64 * R * BQ * (w * F * e / (64 * s) + e * M / BQ) :=
        Nat.mul_le_mul_left _ bound
    _ = BQ * (64 * R * (w * F * e / (64 * s))) + 64 * R * (BQ * (e * M / BQ)) := by ring
    _ ≤ BQ * (w * F * e) + 64 * R * (e * M) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ first) (Nat.mul_le_mul_left _ inactivity)
    _ = e * (w * F * BQ + 64 * R * M) := by ring

/-- **A key outside the orbit pays penalties at a rate on its effective balance.**

The rewards pass debits it at most its flag rate and its inactivity rate, up to rounding.

Let `R` be a positive lower bound on the root of the total, and `maxScore` bound its score.

Then 64 `R` `B Q` times the debit is at most `e` times `w F B Q + 64 R maxScore`.

Here `e` is the weight that the pass reads: its effective balance, if it is eligible. -/
theorem passPenalty_rate_le (pq : .pq ≤ fork)
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewarded : BalanceReplay preset fork}
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded)
    {total : Gwei} (active : getBaseRewardTotal config state = .ok total) {j : Nat}
    (inside : j < state.validators.data.size)
    (apart : j ∉ set.orbit.data.toList.map (·.toNat)) {maxScore : Nat}
    (capped : ∀ score : UInt64, (state.inactivityScores (Nat.le_trans (by decide) pq)).data[j]? =
      some score → score.toNat ≤ maxScore)
    {R : Nat} (positive : 0 < R) (root : R ≤ total.toNat.sqrt) :
    (64 * R * (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)) *
      (rewarded.2.map (penaltyDebit j)).sum ≤
    eligibleWeight state j *
      (((participationFlagWeight fork ⟨0, by decide⟩).toNat +
          (participationFlagWeight fork ⟨1, by decide⟩).toNat) *
        preset.BASE_REWARD_FACTOR.toNat *
        (config.INACTIVITY_SCORE_BIAS.toNat *
          (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) +
        64 * R * maxScore) := by
  have bound := passPenalties_le_pq pq indexable wellFormed read replayed active {j}
    (fun i member => by rw [Finset.mem_singleton.mp member]; exact inside)
    (maxScore := maxScore)
    (fun i member score found => by
      rw [Finset.mem_singleton.mp member] at found
      exact capped score found)
  simp only [Finset.sum_singleton, apart, ↓reduceIte, Nat.zero_div, Nat.mul_zero,
    Nat.add_zero] at bound
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [denominator] at bound
  exact rate_of_bound positive root bound


end EthLib.Consensus.DirectSafety.Apriori.Internal
