module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowRun
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.SlashedPersistence

/-!
# The pin's window from the finalized state: one fork, joiners fixed at `fin`, and the transport

From PQ the pin's branches run from the finalized state `fin` to their last states.

The end reserves of the branches read their own states, and the call's allowance reads the call's.

This file proves the facts about that window that the transport from the ends to the call needs.

- Every state of the window has `fin`'s fork.
- The keys that join the active set at an end of the window are those that `fin` schedules.
- A key that `fin` schedules inside the window is a riser of the pin at every end before it joins.

`PinEndsTransport` is the premise that each end's kept rise and falls are at most the call's.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Every state between two states of one fork has that fork.

An upgrade raises the fork, and no step lowers it (`fork_le_of_chainSteps`). -/
theorem pinWindow_fork_eq {fin last : BeaconState preset fork} {middle : ForkedBeaconState preset}
    (toMiddle : Relation.ReflTransGen (ChainStep config checks) ⟨fork, fin⟩ middle)
    (toLast : Relation.ReflTransGen (ChainStep config checks) middle ⟨fork, last⟩) :
    middle.fork = fork :=
  Fork.ctorIdx_injective (Nat.le_antisymm (fork_le_of_chainSteps toLast)
    (fork_le_of_chainSteps toMiddle))

/-- From PQ, the keys active at an epoch up to `fin`'s fixed epoch are those active at `fin`.

The run's start fixes activity up to its current epoch plus `MAX_SEED_LOOKAHEAD`.

So each end of the window reads the activity of the epochs it compares from `fin`. -/
theorem pinWindow_active_eq {fin z : BeaconState preset fork} (pq : .pq ≤ fork)
    (toZ : Relation.ReflTransGen (ChainStep config checks) ⟨fork, fin⟩ ⟨fork, z⟩) {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch fin) (i : ℕ) :
    isActiveAt z epoch i = isActiveAt fin epoch i :=
  activeKept_of_chainSteps_of_pq toZ (Nat.le_trans (by decide) pq) epoch fixed i

/-- A key joins the active set at an end of the window exactly when `fin` schedules it so.

The end's epoch `e` and the next one must be within `fin`'s fixed epoch. -/
theorem pinWindow_joining_eq {fin z : BeaconState preset fork} (pq : .pq ≤ fork)
    (toZ : Relation.ReflTransGen (ChainStep config checks) ⟨fork, fin⟩ ⟨fork, z⟩)
    (fixed : getCurrentEpoch z + 1 ≤ activityFixedEpoch fin)
    (noWrap : getCurrentEpoch z < getCurrentEpoch z + 1)
    (i : ℕ) :
    (isActiveAt z (getCurrentEpoch z) i = false ∧ isActiveAt z (getCurrentEpoch z + 1) i = true) ↔
      (isActiveAt fin (getCurrentEpoch z) i = false ∧
        isActiveAt fin (getCurrentEpoch z + 1) i = true) := by
  rw [pinWindow_active_eq pq toZ (UInt64.le_trans (UInt64.le_of_lt noWrap) fixed) i,
    pinWindow_active_eq pq toZ fixed i]

/-- A key active at some epoch from the next one up to the window's end is a riser of the pin.

It reads only the state's own registry entry. -/
theorem pinUpcomingAt_of_activeAt {state : BeaconState preset fork} {windowEnd epoch : Epoch}
    {i : ℕ} (active : isActiveAt state epoch i = true) (after : getCurrentEpoch state + 1 ≤ epoch)
    (reach : epoch ≤ windowEnd) : pinUpcomingAt state windowEnd i = true := by
  obtain ⟨v, found, live⟩ := isActiveAt_eq_true_iff.mp active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
  unfold pinUpcomingAt
  refine Bool.or_eq_true_iff.mpr (.inr ?_)
  rw [found]
  simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨UInt64.le_trans after reach, UInt64.le_trans live.1 reach⟩,
    UInt64.lt_of_le_of_lt after live.2⟩, UInt64.lt_of_le_of_lt live.1 live.2⟩

/-- From PQ, a key that `fin` schedules active inside the window is a riser at every end before it.

Take an end `z` of a branch from `fin`, and an epoch after `z`'s and within the window.

If `fin` holds the key active at that epoch, `z`'s registry does too, and the key is a riser at `z`.

So a pending joiner's rise before it joins is in each end's kept rise (`pinEndRise_le_keptRise`). -/
theorem pinUpcomingAt_of_scheduled {fin z : BeaconState preset fork} (pq : .pq ≤ fork)
    (toZ : Relation.ReflTransGen (ChainStep config checks) ⟨fork, fin⟩ ⟨fork, z⟩)
    {windowEnd epoch : Epoch} (fixed : windowEnd ≤ activityFixedEpoch fin) {i : ℕ}
    (scheduled : isActiveAt fin epoch i = true) (after : getCurrentEpoch z + 1 ≤ epoch)
    (reach : epoch ≤ windowEnd) : pinUpcomingAt z windowEnd i = true :=
  pinUpcomingAt_of_activeAt
    ((pinWindow_active_eq pq toZ (UInt64.le_trans reach fixed) i).trans scheduled) after reach

/-- The cohort's uplift is at most its caps.

Each cohort key is priced at the larger of its cap and its split balance.

So its price less its split balance is at most its cap.

The registry fits 64-bit indices, so each position reads back as itself. -/
theorem pinUplift_le_pinCohort {split pulled fin : BeaconState preset fork}
    (indexable : pulled.RegistryIndexable) :
    pinUplift split pulled fin ≤ pinCohort pulled fin := by
  unfold pinUplift pinCohort
  refine Finset.sum_le_sum fun i member => ?_
  obtain ⟨inside, cohort⟩ := Finset.mem_filter.mp member
  have below : i < 2 ^ 64 := Nat.lt_of_lt_of_le (Finset.mem_range.mp inside) indexable
  have back : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' below
  simp only [pinPrice, back, cohort, ↓reduceIte]
  omega

/-- A run's sum of one end part is at most its count of epochs times a bound on each end.

Each epoch end of the run is a slot step that the run contains.

When each such end's part is at most `c`, the run's sum is at most `c` per epoch it crosses. -/
theorem runEndPart_le_mul (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : ReserveParts → ℕ) (c : ℕ) {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (bound : ∀ (z : BeaconState preset fork) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨fork, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
        part (pinEndGainLoss config z anc windowEnd) ≤ c) :
    PinBranchDrift.runEndPart config anc windowEnd part run ≤
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) * c := by
  induction run with
  | nil => simp [PinBranchDrift.runEndPart]
  | @snoc middle last pre step ih =>
    have before := ih fun z w computed member crossing =>
      bound z w computed (.earlier member step) crossing
    have toMiddle := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have toLast := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (.single step.chainStep))
    simp only [PinBranchDrift.runEndPart]
    have one : PinBranchDrift.stepEndPart config anc windowEnd part step ≤
        if getCurrentEpoch middle.state < getCurrentEpoch last.state then c else 0 := by
      cases step with
      | block => simp [PinBranchDrift.stepEndPart]
      | slot ok =>
        simp only [PinBranchDrift.stepEndPart]
        split
        · rename_i same
          obtain ⟨f, st⟩ := middle
          dsimp only at same
          subst same
          split
          · rename_i crossing
            exact bound st last ok (.last pre (Step.slot ok)) crossing
          · exact Nat.zero_le _
        · exact Nat.zero_le _
    split at one
    · rename_i crossing
      have more := UInt64.lt_iff_toNat_lt.mp crossing
      have grow : ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat) * c + c ≤
          ((getCurrentEpoch last.state).toNat - (getCurrentEpoch x.state).toNat) * c := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · have stay : ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat) * c ≤
          ((getCurrentEpoch last.state).toNat - (getCurrentEpoch x.state).toNat) * c :=
        Nat.mul_le_mul_right _ (by omega)
      omega

/-- A run's kept rises and falls, summed over its epoch ends, are at most the call's per epoch.

This is how the branch ends meet the call's weighted ends under `PinEndsTransport`.

Branch A crosses at most `d - 2` epochs and branch B `d - 1`, at depth `d`. -/
theorem runEndParts_le_call (anc : BeaconState preset fork) (windowEnd : Epoch)
    (call : ReserveParts) {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (bound : ∀ (z : BeaconState preset fork) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨fork, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
        (pinEndGainLoss config z anc windowEnd).keptRise ≤ call.keptRise ∧
          (pinEndGainLoss config z anc windowEnd).falls ≤ call.falls) :
    PinBranchDrift.runEndPart config anc windowEnd (·.keptRise) run ≤
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) * call.keptRise ∧
      PinBranchDrift.runEndPart config anc windowEnd (·.falls) run ≤
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) * call.falls :=
  ⟨runEndPart_le_mul anc windowEnd _ _ run fun z w computed member crossing =>
      (bound z w computed member crossing).1,
    runEndPart_le_mul anc windowEnd _ _ run fun z w computed member crossing =>
      (bound z w computed member crossing).2⟩

/-- A run's inflow reads add over its two parts.

So the reads of a branch run from the split add to those of the run from `fin` to the split. -/
theorem _root_.EthLib.Consensus.Run.pinInflow_append {x y z : ForkedBeaconState preset}
    (pre : Run config checks x y) (post : Run config checks y z) (T : ℕ) :
    (pre.append post).pinInflow T = pre.pinInflow T + post.pinInflow T := by
  induction post with
  | nil => rfl
  | snoc _ step ih =>
    change (_ : Run config checks _ _).pinInflow T + step.pinInflow T = _
    rw [ih, Run.pinInflow, Nat.add_assoc]

/-! ## The inflow reads before an epoch -/

/-- The inflow read into a key `T` at a state, as a slot step from it reads it (`Step.pinInflow`).

From PQ, at the last slot of an epoch, it sums each queued entry into `T` at its gain. -/
noncomputable def pinInflowReadAt (u : ForkedBeaconState preset) (T : ℕ) : ℕ :=
  if pq : .pq ≤ u.fork then
    if (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 then
      (((u.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList).map
        fun e => if e.targetIndex.toNat = T then
          consolidationGain u.state (getCurrentEpoch u.state + 1) e else 0).sum
    else 0
  else 0

/-- A slot step's inflow read is the read at its input state. -/
theorem _root_.EthLib.Consensus.Step.pinInflow_slot {u w : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks u = .ok w) (T : ℕ) :
    (Step.slot (config := config) (checks := checks) ok).pinInflow T = pinInflowReadAt u T :=
  rfl

/-- A step's inflow read into `T` when its input's epoch is before `E`, and `0` otherwise. -/
noncomputable def _root_.EthLib.Consensus.Step.pinInflowBefore (E : Epoch)
    {u w : ForkedBeaconState preset}
    (step : Step config checks u w) (T : ℕ) : ℕ :=
  if getCurrentEpoch u.state < E then step.pinInflow T else 0

/-- The inflow reads of a run's steps into `T` whose input's epoch is before `E`. -/
noncomputable def _root_.EthLib.Consensus.Run.pinInflowBefore (E : Epoch)
    {x y : ForkedBeaconState preset} :
    Run config checks x y → ℕ → ℕ
  | .nil, _ => 0
  | .snoc pre step, T => pre.pinInflowBefore E T + step.pinInflowBefore E T

/-- A run's reads before an epoch add over its two parts. -/
theorem _root_.EthLib.Consensus.Run.pinInflowBefore_append (E : Epoch)
    {x y z : ForkedBeaconState preset}
    (pre : Run config checks x y) (post : Run config checks y z) (T : ℕ) :
    (pre.append post).pinInflowBefore E T = pre.pinInflowBefore E T + post.pinInflowBefore E T := by
  induction post with
  | nil => rfl
  | snoc _ step ih =>
    change (_ : Run config checks _ _).pinInflowBefore E T + step.pinInflowBefore E T = _
    rw [ih, Run.pinInflowBefore, Nat.add_assoc]

/-- A run's reads before an epoch are at most all its reads. -/
theorem _root_.EthLib.Consensus.Run.pinInflowBefore_le (E : Epoch) {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (T : ℕ) : run.pinInflowBefore E T ≤ run.pinInflow T := by
  induction run with
  | nil => exact le_rfl
  | snoc _ step ih =>
    simp only [Run.pinInflowBefore, Run.pinInflow, Step.pinInflowBefore]
    split <;> omega

/-- **The reads before the call's epoch fit the share, on any run from `fin`.**

This is `Run.pinInflow_le_share` without the bound on the run's last epoch.

A step read before the call's epoch ends by that epoch: a step moves the epoch by at most one. -/
theorem _root_.EthLib.Consensus.Run.pinInflowBefore_le_share {g fin y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g fin) (run : Run config checks fin y) (pq : .pq ≤ fin.fork)
    (call : BeaconState preset fin.fork)
    (delays : config.UpgradeDelayFits)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (depth : pinDepth call fin.state - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {T : ℕ} (outside : ¬ pinInflowCharged call fin.state T) :
    run.pinInflowBefore (getCurrentEpoch call) T ≤ pinInflowShare call fin.state T := by
  induction run with
  | nil => exact Nat.zero_le _
  | @snoc middle last pre step ih =>
    by_cases before : getCurrentEpoch middle.state < getCurrentEpoch call
    · -- The step ends by the call's epoch, so the whole run's reads fit the share.
      have succ := ChainStep.epoch_le_succ step.chainStep
      have lt := UInt64.lt_iff_toNat_lt.mp before
      exact ((pre.snoc step).pinInflowBefore_le _ T).trans
        (Run.pinInflow_le_share genesis history (pre.snoc step) pq call delays apart
          lookahead depth (by omega) outside)
    · simp only [Run.pinInflowBefore, Step.pinInflowBefore, before, ↓reduceIte, Nat.add_zero]
      exact ih

/-- The reads before the call's epoch of a branch run from the split fit the share.

The run from `fin` to the split adds its own reads, which are at least `0`. -/
theorem _root_.EthLib.Consensus.Run.pinInflowBefore_le_share_of_split
    {g fin split y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g fin) (toSplit : Run config checks fin split)
    (run : Run config checks split y) (pq : .pq ≤ fin.fork)
    (call : BeaconState preset fin.fork)
    (delays : config.UpgradeDelayFits)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (depth : pinDepth call fin.state - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {T : ℕ} (outside : ¬ pinInflowCharged call fin.state T) :
    run.pinInflowBefore (getCurrentEpoch call) T ≤ pinInflowShare call fin.state T := by
  have whole := Run.pinInflowBefore_le_share genesis history (toSplit.append run) pq call delays
    apart lookahead depth outside
  rw [Run.pinInflowBefore_append] at whole
  omega

/-! ## The end's kept rise without the due stake -/

/-- The deposit credit of the pin's end reserve at a state, from Electra.

It is the queue's balance to consume plus the deposit churn, as `reserveGainLoss` reads them. -/
def pinDepositCredit (config : Config) (state : BeaconState preset fork) : ℕ :=
  if electra : .pectra ≤ fork then
    (state.depositBalanceToConsume electra).toNat +
      ((depositChurnLimit config state).toOption.getD 0).toNat
  else 0

/-- The due stake of the pin's end reserve at a state, from Electra.

It sums the effective balance of each queued source slashed or withdrawable by next epoch. -/
def pinDueStake (state : BeaconState preset fork) : ℕ :=
  ((if electra : .pectra ≤ fork then
      (state.pendingConsolidations electra).data.toList.filter fun c =>
        ((state.validators.data[c.sourceIndex.toNat]?).map fun v =>
          v.slashed || decide (v.withdrawableEpoch ≤ getCurrentEpoch state + 1)).getD false
    else []).map fun c => balanceAt state c.sourceIndex.toNat).sum

/-- The end's kept rise with the due stake taken out of its transfers.

The due sources stay among the band recipients, so the band term is kept. -/
def dueFreeRise (config : Config) (state ancestor : BeaconState preset fork)
    (windowEnd : Epoch) : ℕ :=
  min (pinEndGainLoss config state ancestor windowEnd).keptRise
    ((pinEndGainLoss config state ancestor windowEnd).rewardRise + pinDepositCredit config state)

/-- The kept rise without the due stake is at most the kept rise. -/
theorem dueFreeRise_le_keptRise (config : Config) (state ancestor : BeaconState preset fork)
    (windowEnd : Epoch) :
    dueFreeRise config state ancestor windowEnd ≤
      (pinEndGainLoss config state ancestor windowEnd).keptRise :=
  min_le_left _ _

/-- **The due stake is all that `dueFreeRise` drops.**

The reward rise, which keeps every band recipient, is at most `dueFreeRise`.

The kept rise is at most `dueFreeRise` plus the due stake. -/
theorem dueFreeRise_bounds (config : Config) (state ancestor : BeaconState preset fork)
    (windowEnd : Epoch) :
    (pinEndGainLoss config state ancestor windowEnd).rewardRise ≤
        dueFreeRise config state ancestor windowEnd ∧
      (pinEndGainLoss config state ancestor windowEnd).keptRise ≤
        dueFreeRise config state ancestor windowEnd + pinDueStake state := by
  unfold dueFreeRise pinEndGainLoss reserveGainLoss pinDepositCredit pinDueStake
  dsimp only
  omega

/-- A slot step that crosses an epoch starts at the epoch's last slot. -/
theorem slot_last_of_crossing {u w : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks u = .ok w)
    (cross : getCurrentEpoch u.state < getCurrentEpoch w.state) :
    (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 := by
  have moved := (advanceSlotAcross_cases ok).1
  have crossNat := UInt64.lt_iff_toNat_lt.mp cross
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, moved, Nat.succ_div] at crossNat
  have divides : preset.SLOTS_PER_EPOCH.toNat ∣ u.state.slot.toNat + 1 := by
    by_contra absent
    simp only [absent, ↓reduceIte, Nat.add_zero, Nat.lt_irrefl] at crossNat
  have small := w.state.slot.toNat_lt
  apply UInt64.toNat_inj.mp
  have fits : u.state.slot.toNat + 1 < 2 ^ 64 := by omega
  rw [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_zero,
    Nat.mod_eq_of_lt fits]
  exact Nat.mod_eq_zero_of_dvd divides

/-- **From PQ, at an epoch end, the risers' rises less their inflow reads fit `dueFreeRise`.**

`z` is the epoch's last state, and the slot that ends the epoch leads to `y`.

Each riser's rise is read less what `z` reads into it from the consolidations. -/
theorem pinEndRise_sub_inflow_le_dueFreeRise {g y : ForkedBeaconState preset}
    {start z anc : BeaconState preset fork} {windowEnd : Epoch} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, start⟩)
    (toZ : Run config checks ⟨fork, start⟩ ⟨fork, z⟩)
    (ok : advanceSlotAcross config checks ⟨fork, z⟩ = .ok y)
    (within : z.RegistryWithinLimit) (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (hysteresis : Hysteresis start)
    (zEpoch : getCurrentEpoch z = getCurrentEpoch start)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch start).toNat + 1)
    (counted : toZ.blockCount ≤
      z.slot.toNat - (getCurrentEpoch z).toNat * preset.SLOTS_PER_EPOCH.toNat + 1)
    (fixed : windowEnd ≤ activityFixedEpoch start) (keys : Finset ℕ) :
    ∑ i ∈ Finset.range z.validators.data.size with
        pinUpcomingAt z windowEnd i = true ∧ i ∈ keys,
        (effectiveAt y i - balanceAt z i - pinInflowReadAt ⟨fork, z⟩ i) ≤
      dueFreeRise config z anc windowEnd := by
  have kept := PinBranchDrift.pinEndRise_le_keptRise (anc := anc) pq genesis history toZ ok
    within bands withdrawDelay caps window delays order hysteresis zEpoch next counted fixed keys
  have free := PinBranchDrift.pinEndRise_sub_inflow_le (anc := anc) pq genesis history toZ ok
    within bands withdrawDelay caps window delays order hysteresis zEpoch next counted fixed keys
  have trigger := slot_last_of_crossing ok (UInt64.lt_iff_toNat_lt.mpr (by
    have := congrArg UInt64.toNat zEpoch
    dsimp only at this ⊢
    omega))
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have readEq : ∀ i, pinInflowReadAt ⟨fork, z⟩ i = (if electra : .pectra ≤ fork then
      ((z.pendingConsolidations electra).data.toList.map fun c =>
        if c.targetIndex.toNat = i then consolidationGain z (getCurrentEpoch z + 1) c
        else 0).sum
    else 0) := fun i => by
    simp only [pinInflowReadAt, pq, electra, trigger, ↓reduceDIte, ↓reduceIte]
  unfold dueFreeRise
  refine le_min ((Finset.sum_le_sum fun i _ => Nat.sub_le _ _).trans kept) ?_
  simp only [readEq]
  unfold pinDepositCredit
  exact free

/-- The old kept-rise conjunct of the transport gives the new one: the premise gets weaker. -/
theorem dueFreeRise_le_of_keptRise_le {config : Config} {state ancestor : BeaconState preset fork}
    {windowEnd : Epoch} {bound : ℕ}
    (le : (pinEndGainLoss config state ancestor windowEnd).keptRise ≤ bound) :
    dueFreeRise config state ancestor windowEnd ≤ bound :=
  (dueFreeRise_le_keptRise config state ancestor windowEnd).trans le

/-! ## The transport from the ends to the call -/

section Execution

variable {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- An assumption on the run from PQ: each branch end's kept rise and falls fit the call's.

Each is at most the call's part plus one slack that both branches share, `pinSlashSlack`.

Take the calls and the branches of `BridgeFits`, with any runs of both branches.

At a slot step of either run that ends an epoch, read the pin-only reserve at the step's input.

Its falls fit the call's (`pinCallParts`), and so does its kept rise from the call's epoch on.

Before the call's epoch its kept rise without the due stake, `dueFreeRise`, fits the call's.

One branch can break this premise, and it then says nothing about the run.

A branch end reads more kept rise than the call when one more validator is past its upward band.

A single proposer reward on that branch can do it, and no adversary or fork is needed.

The counted state can be an epoch after the call, so an ordinary chain can break it too.

The slack counts the core members that either branch slashed after the split.

It is zero without one, and the bounds are then those of the call.

A member that was already slashed at the split adds no slack.

The premise also covers branches with slashed core members, so it assumes more on those runs.

Route (J) of pq-orbit-swarm task 349 proves `PinBalanceDriftWithin` from it at depth 4 or less. -/
def PinEndsTransport (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork), ∀ u ∈ J, ∀ n (node : ForkChoiceNode)
    (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (e.world n).time ≤ last →
    ((e.world n).state u).getHead config = .ok node →
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled →
    ((e.world n).state u).getCurrentTarget config node.root = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    ∀ w ∈ J, ∀ k (root : Root) (base counted split : BeaconState preset fork),
    (e.world k).time ≤ last →
    ((e.world k).state w).blockStates[root]? = some base →
    (counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted) →
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    ∀ (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
      (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
    anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split →
    getCurrentEpoch pulled ≤ getCurrentEpoch counted →
    (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    pinDepth pulled fin ≤ 4 →
    ∀ (z : BeaconState preset fork) (y : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨fork, z⟩ = .ok y),
    (toPulled.Contains (Step.slot computed) ∨ toCounted.Contains (Step.slot computed)) →
    getCurrentEpoch z < getCurrentEpoch y.state →
    -- Before the call's epoch the inflow charge pays the due stake, so the kept rise drops it.
    (getCurrentEpoch z < getCurrentEpoch pulled →
        dueFreeRise config z fin (getCurrentEpoch pulled + 1) ≤
          (pinCallParts config pulled fin).keptRise + pinSlashSlack pq split pulled counted) ∧
      (getCurrentEpoch pulled ≤ getCurrentEpoch z →
        (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).keptRise ≤
          (pinCallParts config pulled fin).keptRise + pinSlashSlack pq split pulled counted) ∧
      (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls ≤
        (pinCallParts config pulled fin).falls + pinSlashSlack pq split pulled counted

/-! ## A run without a slashed core member needs no charge -/

/-- `PinEndsTransport` asked only of branches without a slashed core member, and without slack.

It is what the pin assumed before it charged slashed core members. -/
def PinEndsTransportUnslashed (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork), ∀ u ∈ J, ∀ n (node : ForkChoiceNode)
    (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (e.world n).time ≤ last →
    ((e.world n).state u).getHead config = .ok node →
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled →
    ((e.world n).state u).getCurrentTarget config node.root = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    ∀ w ∈ J, ∀ k (root : Root) (base counted split : BeaconState preset fork),
    (e.world k).time ≤ last →
    ((e.world k).state w).blockStates[root]? = some base →
    (counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted) →
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    ∀ (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
      (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
    anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split →
    getCurrentEpoch pulled ≤ getCurrentEpoch counted →
    (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    pinDepth pulled fin ≤ 4 →
    (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false) →
    (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ (z : BeaconState preset fork) (y : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨fork, z⟩ = .ok y),
    (toPulled.Contains (Step.slot computed) ∨ toCounted.Contains (Step.slot computed)) →
    getCurrentEpoch z < getCurrentEpoch y.state →
    -- Before the call's epoch the inflow charge pays the due stake, so the kept rise drops it.
    (getCurrentEpoch z < getCurrentEpoch pulled →
        dueFreeRise config z fin (getCurrentEpoch pulled + 1) ≤
          (pinCallParts config pulled fin).keptRise) ∧
      (getCurrentEpoch pulled ≤ getCurrentEpoch z →
        (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).keptRise ≤
          (pinCallParts config pulled fin).keptRise) ∧
      (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls ≤
        (pinCallParts config pulled fin).falls

/-- Without `PinCoreSlashed`, no core member near a state that an honest store reads is slashed. -/
theorem unslashed_of_not_coreSlashed {g : ForkedBeaconState preset} {last : ℕ}
    (none : ¬ PinCoreSlashed (e := e) g last) (pq : .pq ≤ fork)
    {split state : BeaconState preset fork}
    (toSplit : Nonempty (Run config checks g ⟨fork, split⟩))
    (toState : Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, state⟩))
    (recent : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch split).toNat + 3)
    (read : ∃ w ∈ J, ∃ k, (e.world k).time ≤ last ∧
      ((∃ head, ((e.world k).state w).getPulledUpHeadState config head = .ok state) ∨
        ∃ (root : Root) (base : BeaconState preset fork),
          ((e.world k).state w).blockStates[root]? = some base ∧
          (state = base ∨ ∃ slot, processSlots config checks base slot = .ok state))) :
    ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets state pq,
      (slashedFlagAt state v.toNat).getD false = false := by
  intro v member
  by_contra flagged
  exact none ⟨pq, split, state, v, toSplit, toState, recent, read, member, by simpa using flagged⟩

/-- Without a slashed core member at the end of either branch, the slack is zero. -/
theorem pinSlashSlack_eq_zero {pq : .pq ≤ fork} {split pulled counted : BeaconState preset fork}
    (cleanA : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false)
    (cleanB : ∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false) :
    pinSlashSlack pq split pulled counted = 0 := by
  have empty : ∀ {state : BeaconState preset fork},
      (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets state pq,
        (slashedFlagAt state v.toNat).getD false = false) → pinNewlySlashed pq split state = ∅ := by
    intro state clean
    refine Finset.eq_empty_of_forall_notMem fun v member => ?_
    obtain ⟨held, -, flag⟩ := Finset.mem_filter.mp member
    rw [clean v held] at flag
    exact Bool.false_ne_true flag
  simp [pinSlashSlack, empty cleanA, empty cleanB]

/-- **Without a slashed core member, the pin at margin `0` charges nothing for slashings.**

The old assumption gives the new one, and `PinSlashOver` never holds for an honest caller.

The reserve term `pinCorrelation` is zero for a pulled-up head that an honest store reads by `last`.

The finalized state has to be on the run to that head, at depth 4 or less.

`Execution.callObligations_of_uncharged` gives the step for the obligations of a call. -/
theorem slashCharge_of_unslashed {g : ForkedBeaconState preset} {last : ℕ}
    (none : ¬ PinCoreSlashed (e := e) g last)
    (old : PinEndsTransportUnslashed (e := e) g last) :
    PinEndsTransport (e := e) g last ∧
      (∀ u ∈ J, ∀ events index, ¬ PinSlashOver (e := e) g last 0 u events index) ∧
      ∀ (_ : .pq ≤ fork), ∀ u ∈ J, ∀ n (head : Root) (pulled fin : BeaconState preset fork),
        (e.world n).time ≤ last →
        ((e.world n).state u).getPulledUpHeadState config head = .ok pulled →
        Nonempty (Run config checks g ⟨fork, fin⟩) →
        Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, pulled⟩) →
        pinDepth pulled fin ≤ 4 → pinCorrelation pulled fin = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro pq u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
      finAnchor w receiver k root base counted split timeK held reach ⟨toFin⟩ ⟨fromFin⟩ toPulled
      toCounted finalized later near shallow
    have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
    dsimp only at finSplit
    have deep := shallow
    unfold pinDepth at deep
    have cleanA := unslashed_of_not_coreSlashed none pq ⟨toFin.append fromFin⟩ ⟨toPulled⟩
      (by omega) ⟨u, caller, n, time, .inl ⟨node.root, pulledOk⟩⟩
    have cleanB := unslashed_of_not_coreSlashed none pq ⟨toFin.append fromFin⟩ ⟨toCounted⟩
      (by omega) ⟨w, receiver, k, timeK, .inr ⟨root, base, held, reach⟩⟩
    rw [pinSlashSlack_eq_zero cleanA cleanB]
    exact old pq u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
      finAnchor w receiver k root base counted split timeK held reach ⟨toFin⟩ ⟨fromFin⟩ toPulled
      toCounted finalized later near shallow cleanA cleanB
  · rintro u caller events index ⟨j, -, n, -, pq, node, pulled, anc, fin, counted, base, target,
      time, -, pulledOk, -, -, -, -, shallow, ⟨w, receiver, k, root, timeK, held, shape⟩, -, near,
      ⟨toFin⟩, ⟨split, parts⟩, everywhere⟩
    have over := everywhere split parts
    obtain ⟨-, ⟨fromFin⟩, toPulled, toCounted⟩ := parts
    have reach : counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted :=
      shape.imp id fun ⟨slot, _, _, _, _, _, ok⟩ => ⟨slot, ok⟩
    have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
    dsimp only at finSplit
    unfold pinDepth at shallow
    rw [pinSlashSlack_eq_zero
      (unslashed_of_not_coreSlashed none pq ⟨toFin.append fromFin⟩ toPulled (by omega)
        ⟨u, caller, n, time, .inl ⟨node.root, pulledOk⟩⟩)
      (unslashed_of_not_coreSlashed none pq ⟨toFin.append fromFin⟩ toCounted (by omega)
        ⟨w, receiver, k, timeK, .inr ⟨root, base, held, reach⟩⟩)] at over
    omega
  · intro pq u caller n head pulled fin time pulledOk toFin ⟨run⟩ shallow
    unfold pinDepth at shallow
    have clean := unslashed_of_not_coreSlashed none pq toFin ⟨run⟩ (by omega)
      ⟨u, caller, n, time, .inl ⟨head, pulledOk⟩⟩
    unfold pinCorrelation
    rw [dite_eq_left pq]
    refine Finset.sum_eq_zero fun v member => ?_
    -- A slashed member at the finalized state is still slashed at the call.
    exfalso
    obtain ⟨held, due⟩ := Finset.mem_filter.mp member
    unfold pinCorrelationDue at due
    cases found : fin.validators.data[v.toNat]? with
    | none => simp [found] at due
    | some a =>
      simp only [found, Option.any_some, Bool.and_eq_true] at due
      obtain ⟨b, foundP, flagP⟩ := run.slashedPersistence v.toNat a found due.1
      have foundP : pulled.validators.data[v.toNat]? = some b := foundP
      have flat := clean v (Finset.mem_union_left _ held)
      simp [slashedFlagAt, foundP, flagP] at flat

end Execution

end EthLib.Consensus.Models.Network
