module

public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Transition.EpochUpdates
public import Mathlib.Tactic.Ring

/-!
# Proofs: the penalties of one epoch as a rate on the effective balance

The rewards pass charges a key its source, target and inactivity penalties.

Each is its effective balance times a rate, up to rounding.

The rate of the flags is the factor over the root of the total.

That of inactivity is the score over the bias times the quotient.

A key slashed in the window pays no proportional penalty in it, within half of the slashings vector.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- **The penalties of a key are its effective balance times a rate.**

Let `e` be the effective balance, `s` the root of the total and `R` a lower bound on it.

The flag penalties are at most the base reward times the weight `w` over 64.

The base reward is at most `(e / I) * (I * F / s)`.

The inactivity penalty is at most `e * score / (B * Q)`.

Then 64 `R` `B Q` times the penalties is at most `e` times `(w F B Q + 64 R score)`. -/
theorem penalties_rate_le {e I F s R w score B Q flags inactivity base : Nat}
    (bounded : R ≤ s) (positive : 0 < R) (quotient : 0 < B * Q)
    (baseLe : base ≤ e / I * (I * F / s))
    (flagsLe : flags ≤ base * w / 64)
    (inactivityLe : inactivity ≤ e * score / (B * Q)) :
    (64 * R * (B * Q)) * (flags + inactivity) ≤ e * (w * F * (B * Q) + 64 * R * score) := by
  have sPos : 0 < s := Nat.lt_of_lt_of_le positive bounded
  -- The base reward is at most `e * F / R`.
  have baseR : base * R ≤ e * F := by
    have step : (e / I) * (I * F / s) * R ≤ (e / I) * (I * F / s) * s :=
      Nat.mul_le_mul_left _ bounded
    have div : (I * F / s) * s ≤ I * F := Nat.div_mul_le_self _ _
    calc base * R ≤ (e / I) * (I * F / s) * R := Nat.mul_le_mul_right _ baseLe
      _ ≤ (e / I) * (I * F / s) * s := step
      _ = (e / I) * ((I * F / s) * s) := Nat.mul_assoc _ _ _
      _ ≤ (e / I) * (I * F) := Nat.mul_le_mul_left _ div
      _ = ((e / I) * I) * F := by rw [Nat.mul_assoc]
      _ ≤ e * F := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have flagsR : 64 * R * flags ≤ w * (e * F) := by
    have a : 64 * flags ≤ base * w := by
      have := Nat.div_mul_le_self (base * w) 64
      have := (Nat.le_div_iff_mul_le (by omega)).mp flagsLe
      omega
    calc 64 * R * flags = R * (64 * flags) := by ring
      _ ≤ R * (base * w) := Nat.mul_le_mul_left _ a
      _ = (base * R) * w := by ring
      _ ≤ (e * F) * w := Nat.mul_le_mul_right _ baseR
      _ = w * (e * F) := Nat.mul_comm _ _
  have inactivityScaled : (B * Q) * inactivity ≤ e * score := by
    have := (Nat.le_div_iff_mul_le quotient).mp inactivityLe
    rw [Nat.mul_comm] at this
    exact this
  calc (64 * R * (B * Q)) * (flags + inactivity)
      = (B * Q) * (64 * R * flags) + (64 * R) * ((B * Q) * inactivity) := by ring
    _ ≤ (B * Q) * (w * (e * F)) + (64 * R) * (e * score) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ flagsR) (Nat.mul_le_mul_left _ inactivityScaled)
    _ = e * (w * F * (B * Q) + 64 * R * score) := by ring


variable {preset : Preset} {config : Config} {fork : Fork} {state : BeaconState preset fork}

/-- **The penalties of one key in the rewards pass are its effective balance times a rate.**

Take the entries of the source, target, head and inactivity deltas, from Altair.

Let `R` be a positive lower bound on the root of the total of the base reward.

Then the entries are all zero, or their sum times `64 R B Q` is at most `e` times the rate.

Here `e` is the effective balance and `B Q` the score bias times the penalty quotient.

The rate is `w F B Q + 64 R score`, for the weight `w` of the source and target flags. -/
theorem penaltyEntries_rate_le (altair : .altair ≤ fork) (indexable : state.RegistryIndexable)
    -- The total that the base rewards read is `total`.
    {total : Gwei} (based : getBaseRewardTotal config state = .ok total)
    {source target head inactivity : RewardsAndPenalties}
    -- The deltas of the source flag are `source`.
    (sourceOk : getFlagIndexDeltas config state altair ⟨0, by decide⟩ = .ok source)
    -- The deltas of the target flag are `target`.
    (targetOk : getFlagIndexDeltas config state altair ⟨1, by decide⟩ = .ok target)
    -- The deltas of the head flag are `head`.
    (headOk : getFlagIndexDeltas config state altair ⟨2, by decide⟩ = .ok head)
    -- The inactivity penalty deltas are `inactivity`.
    (inactivityOk : getInactivityPenaltyDeltas config state = .ok inactivity)
    -- The position `j` is in the registry, and `R` is positive.
    {j : Nat} (inside : j < state.validators.data.size) {R : Nat} (positive : 0 < R)
    -- The number `R` is at most the integer square root of `total`.
    (root : R ≤ total.toNat.sqrt)
    -- The score bias `B` times the penalty quotient `Q` of the fork is positive.
    (quotient : 0 < config.INACTIVITY_SCORE_BIAS.toNat *
      (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) :
    -- Either the four penalties at `j` are all 0.
    (source.penalties.getD j 0).toNat + (target.penalties.getD j 0).toNat +
        (head.penalties.getD j 0).toNat + (inactivity.penalties.getD j 0).toNat = 0 ∨
      -- Or `64 * R * (B * Q)` times the sum of the four penalties has the bound below.
      (64 * R * (config.INACTIVITY_SCORE_BIAS.toNat *
          (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)) *
        ((source.penalties.getD j 0).toNat + (target.penalties.getD j 0).toNat +
          (head.penalties.getD j 0).toNat + (inactivity.penalties.getD j 0).toNat) ≤
      -- The bound is the effective balance at `j` times the rate.
      state.validators.data[j].effectiveBalance.toNat *
        -- The rate starts with the source and target weights, times the reward factor and `B * Q`.
        (((participationFlagWeight fork ⟨0, by decide⟩).toNat +
            (participationFlagWeight fork ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat *
          (config.INACTIVITY_SCORE_BIAS.toNat *
            (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat) +
        -- It adds `64 * R` times the inactivity score at `j`, or 0 without a score.
        64 * R * (((state.inactivityScores altair).data[j]?.map UInt64.toNat).getD 0)) := by
  rcases penaltyEntries_le altair indexable based sourceOk targetOk headOk inactivityOk inside with
    zero | ⟨base, _, baseOk, sum⟩
  · exact .inl zero
  · right
    have bound := toNat_getBaseReward_le altair baseOk (validator := state.validators.data[j])
      (by rw [toNat_toUInt64_of_indexable indexable inside]; simp)
    have rate := penalties_rate_le (R := R) (s := total.toNat.sqrt) root positive quotient
      (e := state.validators.data[j].effectiveBalance.toNat) (base := base.toNat)
      (w := (participationFlagWeight fork ⟨0, by decide⟩).toNat +
        (participationFlagWeight fork ⟨1, by decide⟩).toNat)
      (score := ((state.inactivityScores altair).data[j]?.map UInt64.toNat).getD 0)
      bound (Nat.le_refl _) (Nat.le_refl _)
    exact Nat.le_trans (Nat.mul_le_mul_left _ sum) rate


/-- One Electra slashing penalty leaves a position unless that position is slashed and due.

It is due when its withdrawable epoch is the current epoch plus half the slashings vector. -/
theorem applySlashingPenaltyElectra_balance_of_not_due {s t : BeaconState preset fork}
    {perIncrement : Gwei} {k : Nat}
    (ok : applySlashingPenaltyElectra s perIncrement k = .ok t) (i : Nat)
    (kept : ∀ v, s.validators.data[i]? = some v → v.slashed = true →
      v.withdrawableEpoch.toNat ≠
        (getCurrentEpoch s).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) :
    t.balances.data[i]? = s.balances.data[i]? := by
  unfold applySlashingPenaltyElectra at ok
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp ok
  have readK : s.validators.data[k]? = some v := by
    have read := liftAccessor_ok.mp found
    unfold getValidatorAt at read
    split at read
    · rename_i w located
      cases read
      exact located
    · simp only [bind_ok_iff] at read
      obtain ⟨_, _, read⟩ := read
      cases read
  split at rest
  · rename_i slashed
    obtain ⟨due, dueOk, rest⟩ := bind_ok_iff.mp rest
    split at rest
    · rename_i same
      obtain ⟨penalty, -, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨index, indexOk, rest⟩ := bind_ok_iff.mp rest
      have converted := Uint64.ofNatChecked_ok_iff.mp
        (mapError_ok_iff.mp (liftAccessor_ok.mp indexOk))
      obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp rest)
      have other : index.toNat ≠ i := by
        intro eq
        rw [converted.2] at eq
        subst eq
        have sum := Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp dueOk))
        exact kept v readK slashed (by rw [← same]; exact sum.2)
      simp [BeaconState.putBalance, other]
    · cases rest
      rfl
  · cases rest
    rfl


/-- One Electra slashing penalty keeps the registry and the epoch. -/
theorem applySlashingPenaltyElectra_registry {s t : BeaconState preset fork}
    {perIncrement : Gwei} {k : Nat} (ok : applySlashingPenaltyElectra s perIncrement k = .ok t) :
    t.validators = s.validators ∧ getCurrentEpoch t = getCurrentEpoch s := by
  unfold applySlashingPenaltyElectra at ok
  obtain ⟨v, -, rest⟩ := bind_ok_iff.mp ok
  split at rest
  · obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
    split at rest
    · obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
      obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp rest)
      exact ⟨rfl, rfl⟩
    · cases rest
      exact ⟨rfl, rfl⟩
  · cases rest
    exact ⟨rfl, rfl⟩

/-- A fold of Electra slashing penalties leaves a position that is not due.

The registry is the same through the fold, so the due test reads the start state. -/
theorem foldlM_applySlashingPenaltyElectra_balance_of_not_due {perIncrement : Gwei} (i : Nat) :
    ∀ {indices : List Nat} {s t : BeaconState preset fork},
      indices.foldlM (applySlashingPenaltyElectra · perIncrement ·) s = .ok t →
      (∀ v, s.validators.data[i]? = some v → v.slashed = true →
        v.withdrawableEpoch.toNat ≠
          (getCurrentEpoch s).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) →
      t.balances.data[i]? = s.balances.data[i]?
  | [], _, _, ok, _ => by
    cases ok
    rfl
  | k :: rest, s, t, ok, kept => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, tail⟩ := ok
    have same := applySlashingPenaltyElectra_registry first
    have epoch := same.2
    rw [foldlM_applySlashingPenaltyElectra_balance_of_not_due i tail (fun v read slashed => by
      rw [epoch]
      exact kept v (by rw [← same.1]; exact read) slashed)]
    exact applySlashingPenaltyElectra_balance_of_not_due first i kept

end EthLib.Consensus
