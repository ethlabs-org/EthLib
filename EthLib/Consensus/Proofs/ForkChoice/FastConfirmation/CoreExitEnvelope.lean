module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreReserves
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.BlockCredits
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# The split core's scheduled departures

PQ `compute_core_indices_and_update_churn` weighs a departure at the update.

A consolidation can raise that weight after the exit was booked.

Charge each exiting member of the split core its PQ cap instead.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

private theorem cap_eq_of_credentials {a b : Validator}
    (same : a.withdrawalCredentials = b.withdrawalCredentials) :
    capBoundAt preset fork a = capBoundAt preset fork b := by
  cases a
  cases b
  cases same
  rfl

/-- At PQ a validator with a scheduled exit keeps its effective-balance cap.

Electra `is_valid_switch_to_compounding_request` excludes an assigned exit.

The only other write of the stored maximum is at the upgrade, before this run.
-/
theorem Run.scheduledCap_kept {g : ForkedBeaconState preset} {s : BeaconState preset fork}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, s⟩)
    (caps : CapOrder preset) (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {i : ValidatorIndex} {v : Validator} (found : s.validators.data[i.toNat]? = some v)
    (assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨fork, s⟩ y) :
    ∃ w, y.state.validators.data[i.toNat]? = some w ∧
      capBoundAt preset y.fork w = capBoundAt preset fork v := by
  induction run with
  | nil => exact ⟨v, found, rfl⟩
  | @snoc x y path step ih =>
    obtain ⟨f, state⟩ := x
    have same : f = fork := Run.fork_eq_of_pq path pq
    subst f
    obtain ⟨m, read, bound⟩ := ih
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have history := pre.append path
      have sets := history.attestingSetsWellFormed lookahead
        (.of_lt (by rw [genesis.phase0]; decide) _)
      obtain ⟨_, conv, _, _, _, _, _, _, _, _, _, ledger, -⟩ :=
        BlockCredits.block_balances (fun _ => lookahead) sets
          (history.invariant genesis.invariant).balancesMatch blockRun.processedOk
      -- A conversion would change a noncompounding source into a compounding validator.
      have outside : i ∉ conv := by
        intro member
        obtain ⟨w, written, compound⟩ := ledger.switched i member
        obtain ⟨m', read', life⟩ := (path.registryLifecycle_of_pq pq).validators _ _ found
        obtain rfl := Option.some.inj (read.symm.trans read')
        have frozen := (Internal.CapStep.block caps blockRun.processedOk).1.frozen
          _ _ _ read written (fun far => assigned ((life.exitEpoch assigned).symm.trans far))
        exact Bool.noConfusion ((ledger.fresh i member m read).symm.trans (frozen.2 compound))
      obtain ⟨w, written, comp, cap⟩ := ledger.kept i m outside read
      refine ⟨w, written, ?_⟩
      change capBoundAt preset fork w = _
      simpa only [capBoundAt, comp, cap] using bound
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgrades⟩ := bind_ok_iff.mp ok
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨fork, advanced⟩) pq upgrades
      obtain ⟨slot, rfl⟩ := advanceSlot_steps advancedOk
      obtain ⟨_, cachedEq⟩ := processSlot_ok slot.cachedOk
      have cached : slot.cached.validators.data[i.toNat]? = some m := by rw [cachedEq]; exact read
      obtain ⟨_, epoch⟩ | ⟨_, unchanged⟩ := epochIfLast_cases slot.epochedOk
      · have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
        simp only [processEpoch, altair, ↓reduceDIte] at epoch
        obtain ⟨w, written, creds⟩ := processEpochAltair_credentials epoch cached
        exact ⟨w, written, (cap_eq_of_credentials creds).trans bound⟩
      · exact ⟨m, by change slot.epoched.validators.data[i.toNat]? = _; rwa [unchanged], bound⟩

/-- The members of the split core with an exit in the next `d` epochs. -/
def nearExitCore (source : BeaconState preset fork) (core : AttestingSet preset) (d : ℕ) :
    Finset ValidatorIndex :=
  core.core.data.toList.toFinset.filter fun i => (source.validators.data[i.toNat]?).any fun v =>
    v.exitEpoch != FAR_FUTURE_EPOCH && decide (getCurrentEpoch source < v.exitEpoch) &&
      decide (v.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + d)

/-- Charge the split core once per departing index, even when each balance is read separately.

The fork cap covers growth from chained consolidations between the split and departure.
-/
theorem Run.splitCore_exitWeights_le {g : ForkedBeaconState preset}
    {source : BeaconState preset fork} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, source⟩) (caps : CapOrder preset) (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {core : AttestingSet preset}
    (held : getAttestingSet source pq (getCurrentEpoch source) = .ok core)
    {d : ℕ} (depth : d ≤ 4) (seed : 4 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (finite : (getCurrentEpoch source).toNat + d < FAR_FUTURE_EPOCH.toNat)
    (states : ValidatorIndex → BeaconState preset fork) (epochs : ValidatorIndex → Epoch)
    (departures : Finset ValidatorIndex) (members : departures ⊆ core.core.data.toList.toFinset)
    (reached : ∀ i ∈ departures, Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, states i⟩))
    (within : ∀ i ∈ departures, getCurrentEpoch source ≤ epochs i ∧
      (epochs i).toNat ≤ (getCurrentEpoch source).toNat + d)
    (exited : ∀ i ∈ departures, exitedBy (states i) (epochs i) i = true) :
    stake (fun i => balanceAt (states i) i.toNat) departures ≤
      stake (fun i => ((source.validators.data[i.toNat]?).map
        (fun v => (capBoundAt preset fork v).toNat)).getD 0) (nearExitCore source core d) := by
  have sets := pre.attestingSetsWellFormed lookahead
    (.of_lt (by rw [genesis.phase0]; decide) _)
  have inside : departures ⊆ nearExitCore source core d := by
    intro i hi
    have mem : i ∈ core.members := by
      simp only [AttestingSet.members, List.mem_mergeSort, List.mem_append]
      exact Or.inl (List.mem_toFinset.mp (members hi))
    have small := sets.inRange pq _ _ held i mem
    have read := Array.getElem?_eq_getElem small
    obtain ⟨run⟩ := reached i hi
    obtain ⟨lo, upper⟩ := within i hi
    have fixed : epochs i ≤ activityFixedEpoch source := by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
      have top := (epochs i).toNat_lt
      omega
    have notFar : epochs i ≠ FAR_FUTURE_EPOCH := fun eq => by rw [eq] at upper; omega
    obtain ⟨assigned, after, before⟩ := Run.exit_of_exitedBy pq run read
      (sets.active pq _ _ held i mem _ read) lo fixed notFar (exited i hi)
    exact Finset.mem_filter.mpr ⟨members hi, by
      simpa only [read, Option.any_some, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] using
        And.intro (And.intro assigned (UInt64.lt_iff_toNat_lt.mpr after)) (before.trans upper)⟩
  -- Each run may read a different departure weight, but each index contributes only once.
  apply Nat.le_trans _ (Finset.sum_le_sum_of_subset inside)
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨run⟩ := reached i hi
  have near := (Finset.mem_filter.mp (inside hi)).2
  cases read : source.validators.data[i.toNat]? with
  | none => simp [read] at near
  | some v =>
    simp only [read, Option.any_some, Bool.and_eq_true, bne_iff_ne] at near
    obtain ⟨w, written, stable⟩ := Run.scheduledCap_kept genesis pre caps pq lookahead read
      near.1.1 run
    have top := (pre.append run).effectiveBalance_le_capBoundAt genesis caps w
      (Array.mem_of_getElem? written)
    rw [stable] at top
    simpa only [balanceAt, read, written, Option.map_some, Option.getD_some] using
      UInt64.le_iff_toNat_le.mp top

end EthLib.Consensus.Models.Network
