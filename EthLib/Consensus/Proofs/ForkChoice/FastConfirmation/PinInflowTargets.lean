module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowRun
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepTransport

/-!
# The targets that a run's ends credit fit the charged entries of fin's queue

pq-orbit-swarm task 518, item B1 of task 350's scope list.

An end at `z` credits a target through an entry of `z`'s queue whose gain is positive.

`pinEndTargets z` is the set of those targets, which the per-end slack sum reads.

From PQ, on a run from the finalized state `fin` that ends by the call's epoch, take such an entry.

Its source is unslashed and withdrawable at the next epoch, and no queued source is due sooner.

So it is a charged entry of `fin`'s queue, withdrawable at that end's next epoch.

Distinct ends have distinct epochs, so the run's ends count each charged entry at most once.

So the targets over the ends number at most `pinInflowEntryCount` (`Run.crossSum_pinEndTargets_le`).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The targets that an end at `z` credits: those of the queue's entries with a positive gain.

The gain is `consolidationGain` against the next epoch, as `gatedOutsideRise_end_le_carry` reads it.

Before Electra there is no queue, and the set is empty. -/
def pinEndTargets {fork : Fork} (z : BeaconState preset fork) : Finset ℕ :=
  if electra : .pectra ≤ fork then
    (((z.pendingConsolidations electra).data.toList.filter fun c =>
      0 < consolidationGain z (getCurrentEpoch z + 1) c).map (·.targetIndex.toNat)).toFinset
  else ∅

/-- **An entry of an end's queue with a positive gain credits a target in `pinEndTargets`.** -/
theorem consolidationGain_target_mem {fork : Fork} {z : BeaconState preset fork}
    (electra : .pectra ≤ fork) {c : PendingConsolidation}
    (member : c ∈ (z.pendingConsolidations electra).data.toList)
    (pos : 0 < consolidationGain z (getCurrentEpoch z + 1) c) :
    c.targetIndex.toNat ∈ pinEndTargets z := by
  simp only [pinEndTargets, electra, ↓reduceDIte, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  exact ⟨c, ⟨member, pos⟩, rfl⟩

/-- The withdrawable epoch of an entry's source at a state, or `0` outside the registry. -/
private def sourceWithdrawable {fork : Fork} (s : BeaconState preset fork)
    (c : PendingConsolidation) : ℕ :=
  ((s.validators.data[c.sourceIndex.toNat]?).map (·.withdrawableEpoch.toNat)).getD 0

/-- Splitting the entries withdrawable by `e + 1` at `e`. -/
private theorem length_filter_le_succ (L : List PendingConsolidation)
    (f : PendingConsolidation → ℕ) (e : ℕ) :
    (L.filter fun c => decide (f c ≤ e + 1)).length =
      (L.filter fun c => decide (f c ≤ e)).length +
        (L.filter fun c => decide (f c = e + 1)).length := by
  induction L with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.filter_cons]
    split_ifs <;> simp_all <;> omega

/-- **From PQ, an end's moving entries are charged entries of fin's queue due at its next epoch.**

The run goes from `fin` to the end's input `m`, by the call's epoch less one.

An entry with a positive gain has its source unslashed and withdrawable at `m`'s next epoch.

So it was queued at `fin`, unslashed there, with the same withdrawable epoch. -/
private theorem moving_le_charged {g fin m : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g fin) (pre : Run config checks fin m) (pq : .pq ≤ fin.fork)
    (call : BeaconState preset fin.fork) (delays : config.UpgradeDelayFits)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (short : (getCurrentEpoch call).toNat <
      (getCurrentEpoch fin.state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (before : (getCurrentEpoch m.state).toNat + 1 ≤ (getCurrentEpoch call).toNat) :
    (pinEndTargets m.state).card ≤
      ((pinInflowEntries call fin.state
          (fin.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList).filter
        fun c => decide (sourceWithdrawable fin.state c =
          (getCurrentEpoch m.state).toNat + 1)).length := by
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have electraM : .pectra ≤ m.fork := Nat.le_trans (by decide) pqM
  have electraF : .pectra ≤ fin.fork := Nat.le_trans (by decide) pq
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  have orderedM := (history.append pre).pendingConsolidationsOrdered genesis delayPos
    (fun _ => delays.delay)
  have invF := history.invariant genesis.invariant
  have sourcesF := (history.pendingConsolidation_invariant genesis electraF delay
    fun _ => delays).2
  have kept := Run.registryKept invF pre (.inr pq)
  have dueM := Run.consolidationsDue_subset_of_pq genesis history pre pq delay delays
    (getCurrentEpoch call).toNat short
  let P := (m.state.pendingConsolidations electraM).data.toList.filter fun c =>
    0 < consolidationGain m.state (getCurrentEpoch m.state + 1) c
  have nodupQ : (m.state.pendingConsolidations electraM).data.toList.Nodup :=
    List.Nodup.of_map _ (orderedM.1 electraM).1
  have nodupP : P.Nodup := nodupQ.filter _
  have targets : (pinEndTargets m.state).card ≤ P.length := by
    simp only [pinEndTargets, electraM, ↓reduceDIte]
    exact (List.toFinset_card_le _).trans (by rw [List.length_map])
  refine targets.trans (nodupP.subperm fun c member => ?_).length_le
  obtain ⟨inQueue, pos⟩ := List.mem_filter.mp member
  have pos' := of_decide_eq_true pos
  -- The source is unslashed and withdrawable at the next epoch, and not sooner.
  obtain ⟨v, found⟩ : ∃ v, m.state.validators.data[c.sourceIndex.toNat]? = some v := by
    cases read : m.state.validators.data[c.sourceIndex.toNat]? with
    | none => simp [consolidationGain, read] at pos'
    | some v => exact ⟨v, rfl⟩
  have status : v.slashed = false ∧ v.withdrawableEpoch ≤ getCurrentEpoch m.state + 1 := by
    simp only [consolidationGain, found] at pos'
    by_contra not
    simp [not] at pos'
  have later := ((orderedM.2 electraM).2.1 c inQueue v found).2.2
  have wdNat : v.withdrawableEpoch.toNat = (getCurrentEpoch m.state).toNat + 1 := by
    have le := UInt64.le_iff_toNat_le.mp status.2
    have top := v.withdrawableEpoch.toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)] at le
    omega
  -- It was queued at `fin`.
  have inFin := dueM c inQueue v found (by omega)
  obtain ⟨u, foundF, -, -, far⟩ := sourcesF c inFin
  obtain ⟨wdLe, moved⟩ := kept.withdrawable _ u v foundF found far
  have sameWd : v.withdrawableEpoch = u.withdrawableEpoch := by
    rcases moved with flag | same
    · rw [status.1] at flag; cases flag
    · exact same
  have unslashedF : u.slashed = false := by
    cases flag : u.slashed
    · rfl
    · obtain ⟨w, read, marked⟩ := kept.slashed _ u foundF flag
      rw [found, Option.some.injEq] at read
      subst read
      rw [status.1] at marked
      cases marked
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inFin, ?_⟩, ?_⟩
  · simp only [pinInflowDue, pinInflowCutoff, foundF, Option.any_some, unslashedF,
      Bool.not_false, Bool.true_and, decide_eq_true_eq, UInt64.le_iff_toNat_le]
    rw [← sameWd]
    omega
  · simp only [sourceWithdrawable, foundF, Option.map_some, Option.getD_some,
      decide_eq_true_eq]
    rw [← sameWd, wdNat]

/-- **From PQ, the targets that a run's ends credit number at most fin's charged entries.**

The run starts at the finalized state `fin` and ends by the call's epoch.

The withdrawal delay covers the window, as for `Run.pinInflow_le_share`.

At each end, `pinEndTargets` holds the targets of the entries with a positive gain.

Each such entry is a charged entry of `fin`'s queue, due at that end's next epoch.

Distinct ends have distinct epochs, so no charged entry counts twice. -/
theorem Run.crossSum_pinEndTargets_le {g fin y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g fin) (run : Run config checks fin y) (pq : .pq ≤ fin.fork)
    (call : BeaconState preset fin.fork) (delays : config.UpgradeDelayFits)
    (depth : pinDepth call fin.state - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (within : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch call).toNat) :
    run.crossSum (fun m _ => (pinEndTargets m.state).card) ≤
      pinInflowEntryCount call fin.state := by
  have electraF : .pectra ≤ fin.fork := Nat.le_trans (by decide) pq
  have finY := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  have short : (getCurrentEpoch call).toNat <
      (getCurrentEpoch fin.state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    unfold pinDepth at depth
    omega
  have delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  let D := pinInflowEntries call fin.state
    (fin.state.pendingConsolidations electraF).data.toList
  let due := fun e : ℕ => (D.filter fun c => decide (sourceWithdrawable fin.state c ≤ e)).length
  suffices key : ∀ {x : ForkedBeaconState preset} (pre : Run config checks fin x),
      (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch call).toNat →
      pre.crossSum (fun m _ => (pinEndTargets m.state).card) ≤
        due (getCurrentEpoch x.state).toNat by
    refine (key run within).trans ?_
    simp only [pinInflowEntryCount, electraF, ↓reduceDIte]
    exact List.length_filter_le _ _
  intro x pre
  induction pre with
  | nil => intro _; simp [Run.crossSum]
  | @snoc middle last pre step ih =>
    intro lastWithin
    have epochML := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (.single step.chainStep))
    have ih := ih (by omega)
    simp only [Run.crossSum]
    by_cases crossing : getCurrentEpoch middle.state < getCurrentEpoch last.state
    · have succ := step.chainStep.epoch_le_succ
      have cross := UInt64.lt_iff_toNat_lt.mp crossing
      have next :
          (getCurrentEpoch last.state).toNat = (getCurrentEpoch middle.state).toNat + 1 := by
        omega
      have here := moving_le_charged genesis history pre pq call delays delay short (by omega)
      have split := length_filter_le_succ D (sourceWithdrawable fin.state)
        (getCurrentEpoch middle.state).toNat
      simp only [due, D] at ih split ⊢
      simp only [crossing, ↓reduceIte, next]
      omega
    · have same : (getCurrentEpoch last.state).toNat = (getCurrentEpoch middle.state).toNat := by
        have := UInt64.not_lt.mp crossing
        have := UInt64.le_iff_toNat_le.mp this
        omega
      simp only [crossing, ↓reduceIte, Nat.add_zero, same]
      exact ih

/-- **On a branch run from the split, the ends' targets number at most fin's charged entries.**

The branch run follows a run from `fin` to the split. -/
theorem Run.crossSum_pinEndTargets_le_of_split {g fin split y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g fin) (toSplit : Run config checks fin split)
    (branch : Run config checks split y) (pq : .pq ≤ fin.fork)
    (call : BeaconState preset fin.fork) (delays : config.UpgradeDelayFits)
    (depth : pinDepth call fin.state - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (within : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch call).toNat) :
    branch.crossSum (fun m _ => (pinEndTargets m.state).card) ≤
      pinInflowEntryCount call fin.state := by
  refine Nat.le_trans ?_ (Run.crossSum_pinEndTargets_le genesis history (toSplit.append branch) pq
    call delays depth within)
  clear within
  induction branch with
  | nil => exact Nat.zero_le _
  | @snoc middle last pre step ih =>
    simp only [Run.append, Run.crossSum]
    exact Nat.add_le_add_right ih _

end EthLib.Consensus
