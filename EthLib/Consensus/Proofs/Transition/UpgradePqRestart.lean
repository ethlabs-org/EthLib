module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Churn
public import EthLib.Consensus.Proofs.Time

/-!
# Proofs: the restart of the departure queues at the PQ upgrade succeeds

The restart (spec b002504af, fork.md :341–347 and :384–385) reads the first exit epoch after the
upgrade epoch and the two churn limits of the PQ state.

It succeeds with room for that epoch, nonzero churn quotients and a total active balance.

On a PQ state the active validators are among those of the attester records, so the total exists
when the number of records times a bound on the effective balances is below `2^64`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models

variable {preset : Preset} {config : Config}

/-- The restart of the departure queues succeeds under three conditions.

They are room for the first exit epoch after the current one, nonzero churn quotients, and a total
active balance. -/
theorem restartDepartureQueues_exists_ok {mid : BeaconState preset .pq}
    (epochRoom : (getCurrentEpoch mid).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (exitQuotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    (consolidationQuotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (total : ∃ t, getTotalActiveBalance mid = .ok t) :
    ∃ post, restartDepartureQueues config mid = .ok post := by
  obtain ⟨t, totalOk⟩ := total
  have first : computeActivationExitEpoch preset (getCurrentEpoch mid) =
      .ok ((getCurrentEpoch mid).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat).toUInt64 :=
    computeActivationExitEpoch_ok_iff.mpr ⟨epochRoom, UInt64.toNat_ofNat_of_lt' epochRoom⟩
  have exitOk : getExitChurnLimit config mid = .ok _ :=
    getExitChurnLimit_ok_iff.mpr ⟨t, totalOk, exitQuotient, rfl⟩
  have consolidationOk : getConsolidationChurnLimit config mid =
      .ok (roundToIncrement preset (t / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)) := by
    unfold getConsolidationChurnLimit
    simp only [show Fork.glamsterdam ≤ Fork.pq from by decide, ↓reduceIte]
    simp [totalOk, liftArith, Uint64.divChecked, consolidationQuotient, Except.mapError, bind,
      Except.bind, pure, Except.pure]
  unfold restartDepartureQueues
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  -- The churn limits read neither queue, so they are those of `mid`.
  exact ⟨_, _, mapError_ok_iff.mpr (mapError_ok_iff.mpr first),
    _, mapError_ok_iff.mpr ((churnLimits_queues config mid _ _ _ _).1.trans exitOk),
    _, mapError_ok_iff.mpr ((churnLimits_queues config mid _ _ _ _).2.trans consolidationOk), rfl⟩

/-- On a PQ state, the total active balance exists when the records times a bound fit 64 bits.

The bound is one on the effective balance of every validator of the registry. No registry limit
is needed: from PQ the active indices come from the records, and each names a validator. -/
theorem getTotalActiveBalance_exists_of_records {s : BeaconState preset .pq}
    {cap : ℕ}
    (capped : ∀ v ∈ s.validators.data, v.effectiveBalance.toNat ≤ cap)
    (fits : (s.attesterRecords (by decide)).data.size * cap < 2 ^ 64) :
    ∃ t, getTotalActiveBalance s = .ok t := by
  -- From PQ the checked active indices are the active indices, with no registry limit.
  unfold getTotalActiveBalance
  simp only [getActiveValidatorIndicesChecked, show Fork.pq ≤ Fork.pq from by decide,
    ↓reduceIte, bind, Except.bind]
  -- Each active index names a validator.
  have inside : ∀ v ∈ getActiveValidatorIndices s (getCurrentEpoch s),
      v.toNat < s.validators.data.size := fun _ member =>
    lt_size_of_mem_getActiveValidatorIndices member
  generalize active : getActiveValidatorIndices s (getCurrentEpoch s) = indices at inside
  -- Each active index is the index of a record, so there are at most as many as records.
  have length : indices.length ≤ (s.attesterRecords (by decide)).data.size := by
    rw [← active]
    unfold getActiveValidatorIndices
    simp only [show Fork.pq ≤ Fork.pq from by decide, ↓reduceDIte, List.length_mergeSort]
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    simp [getAttesterIndices]
  have each : ∀ v ∈ indices.toFinset, balanceAt s v.toNat ≤ cap := by
    intro v _
    unfold balanceAt
    cases found : s.validators.data[v.toNat]? with
    | none => exact Nat.zero_le _
    | some w => exact capped w (Array.mem_of_getElem? found)
  have bounded : stake (fun v => balanceAt s v.toNat) indices.toFinset < 2 ^ 64 := calc
    stake (fun v => balanceAt s v.toNat) indices.toFinset
      ≤ indices.toFinset.card * cap := by
        have := Finset.sum_le_card_nsmul indices.toFinset (fun v => balanceAt s v.toNat) cap each
        simpa [stake] using this
    _ ≤ (s.attesterRecords (by decide)).data.size * cap :=
        Nat.mul_le_mul_right _ (Nat.le_trans (List.toFinset_card_le _) length)
    _ < 2 ^ 64 := fits
  have fitsTotal := max_lt preset.EFFECTIVE_BALANCE_INCREMENT.toNat_lt bounded
  exact ⟨_, getTotalBalance_ok_iff_stake.mpr ⟨inside, bounded, UInt64.toNat_ofNat_of_lt' fitsTotal⟩⟩

end EthLib.Consensus
