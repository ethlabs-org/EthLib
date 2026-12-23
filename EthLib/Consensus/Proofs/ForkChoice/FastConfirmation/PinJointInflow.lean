module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointRun
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinEndTransport
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound

/-!
# The PQ pin's consolidation inflow, split off at the branch ends (pq-orbit-swarm task 349)

`PinJointRun.jointDrift_le_ends` takes an inflow read `a` and a rest part per end.

Here `a` is `pinInflowRead`: before the call's epoch, the consolidations read into a key.

The rest is `dueFreeRise` before the call's epoch and the kept rise after it.

`jointDrift_le_inflowEnds` closes the inflow term by the shares, the allowance's inflow charge.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinJointRun

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The inflow read into a key at a branch end, split off from its rise.

Before the call's epoch, and for a key outside the charged sources, it is `pinInflowReadAt`.

Otherwise it is `0`. -/
noncomputable def pinInflowRead (pulled fin : BeaconState preset .pq) (v : ValidatorIndex)
    (z _w : ForkedBeaconState preset) : ℕ :=
  if getCurrentEpoch z.state < getCurrentEpoch pulled ∧ ¬ pinInflowCharged pulled fin v.toNat then
    pinInflowReadAt z v.toNat
  else 0

/-- The rest of an end's rise: `dueFreeRise` before the call's epoch, the kept rise after it. -/
def pinRestRise (config : Config) (pulled z : BeaconState preset .pq) (parts : ReserveParts) : ℕ :=
  if getCurrentEpoch z < getCurrentEpoch pulled then
    min parts.keptRise (parts.rewardRise + pinDepositCredit config z)
  else parts.keptRise

/-- The inflow read is `0` from the call's epoch on. -/
theorem pinInflowRead_guard (pulled fin : BeaconState preset .pq) (v : ValidatorIndex)
    (z w : ForkedBeaconState preset)
    (late : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch z.state).toNat) :
    pinInflowRead pulled fin v z w = 0 := by
  have notBefore : ¬ getCurrentEpoch z.state < getCurrentEpoch pulled := fun lt => by
    have := UInt64.lt_iff_toNat_lt.mp lt
    omega
  simp [pinInflowRead, notBefore]

/-- A run's inflow reads at its ends are at most its reads before the call's epoch. -/
theorem endAmount_pinInflowRead_le (pulled fin : BeaconState preset .pq) (v : ValidatorIndex)
    {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    run.endAmount (fun z w => (pinInflowRead pulled fin v z w : ℤ)) ≤
      (run.pinInflowBefore (getCurrentEpoch pulled) v.toNat : ℤ) := by
  induction run with
  | nil => simp [Run.endAmount, Run.pinInflowBefore]
  | @snoc middle last pre step ih =>
    have one : step.endAmount (fun z w => (pinInflowRead pulled fin v z w : ℤ)) ≤
        (step.pinInflowBefore (getCurrentEpoch pulled) v.toNat : ℤ) := by
      cases step with
      | block => simp [Step.endAmount]
      | slot ok =>
        simp only [Step.endAmount, Step.pinInflowBefore, Step.pinInflow_slot, pinInflowRead]
        split_ifs <;> simp_all
    simp only [Run.endAmount, Run.pinInflowBefore, Nat.cast_add]
    exact add_le_add ih one

/-- A run's inflow reads at its ends are `0` for a charged key. -/
theorem endAmount_pinInflowRead_charged {pulled fin : BeaconState preset .pq} {v : ValidatorIndex}
    (charged : pinInflowCharged pulled fin v.toNat) {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    run.endAmount (fun z w => (pinInflowRead pulled fin v z w : ℤ)) = 0 := by
  have zero : (fun z w => (pinInflowRead pulled fin v z w : ℤ)) = fun z w => 0 * (0 : ℤ) := by
    funext z w
    simp [pinInflowRead, charged]
  rw [zero, run.endAmount_const_mul 0 (fun _ _ => 0), zero_mul]

/-- From PQ, a charged source has exited before `fin`'s epoch at every state of a run from `fin`.

The depth condition gives the withdrawal delay, so a source withdrawable by the call exits early. -/
theorem pinInflowCharged_exited {g fin x : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g fin) (pre : Run config checks fin x) (pq : .pq ≤ fin.fork)
    (call : BeaconState preset fin.fork) (delays : config.UpgradeDelayFits)
    (depth : pinDepth call fin.state - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (finCall : (getCurrentEpoch fin.state).toNat ≤ (getCurrentEpoch call).toNat)
    {i : ℕ} (chargedI : pinInflowCharged call fin.state i) :
    ∃ w, x.state.validators.data[i]? = some w ∧
      w.exitEpoch.toNat + 1 ≤ (getCurrentEpoch fin.state).toNat := by
  have electraF : .pectra ≤ fin.fork := Nat.le_trans (by decide) pq
  have short : (getCurrentEpoch call).toNat + 1 ≤
      (getCurrentEpoch fin.state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    unfold pinDepth at depth; omega
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  have invF : Invariant fin.state := history.invariant genesis.invariant
  have orderedF := history.pendingConsolidationsOrdered genesis delayPos (fun _ => delays.delay)
  -- The charged entry's source is unslashed, exits, and withdraws by the call's epoch.
  unfold pinInflowCharged pinInflowQueue at chargedI
  simp only [electraF, ↓reduceDIte, List.any_eq_true, beq_iff_eq] at chargedI
  obtain ⟨e, member, rfl⟩ := chargedI
  unfold pinInflowEntries at member
  obtain ⟨inQueue, due⟩ := List.mem_filter.mp member
  obtain ⟨v, read, -, ordered, assigned⟩ := (orderedF.1 electraF).2 e inQueue
  unfold pinInflowDue pinInflowCutoff at due
  simp only [read, Option.any_some, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at due
  have dueNat := UInt64.le_iff_toNat_le.mp due.2
  have orderedNat := ordered
  -- Along the run the source keeps its exit.
  have kept := Run.registryKept invF pre (.inr (Nat.le_trans (by decide) pq))
  obtain ⟨w, wFound, life⟩ := kept.life.validators _ v read
  have exit := life.exitEpoch assigned
  refine ⟨w, wFound, ?_⟩
  rw [exit]
  omega

/-- From PQ, a charged source is no riser at any state of a run from `fin`. -/
theorem pinUpcomingAt_of_charged {g fin : ForkedBeaconState preset} {z : BeaconState preset .pq}
    {windowEnd : Epoch} (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g fin) (pre : Run config checks fin ⟨.pq, z⟩)
    (pq : .pq ≤ fin.fork) (call : BeaconState preset fin.fork) (delays : config.UpgradeDelayFits)
    (depth : pinDepth call fin.state - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (finCall : (getCurrentEpoch fin.state).toNat ≤ (getCurrentEpoch call).toNat)
    (noWrap : (getCurrentEpoch z).toNat + 1 < 2 ^ 64)
    {i : ℕ} (chargedI : pinInflowCharged call fin.state i) :
    pinUpcomingAt z windowEnd i = false := by
  obtain ⟨w, found, early⟩ :=
    pinInflowCharged_exited genesis history pre pq call delays depth finCall chargedI
  have finZ := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  dsimp only at finZ
  cases riser : pinUpcomingAt z windowEnd i
  · rfl
  · obtain ⟨ep, low, -, active⟩ := PinBranchDrift.pinUpcomingAt_active noWrap riser
    obtain ⟨v, read, live⟩ := isActiveAt_eq_true_iff.mp active
    simp only [found, Option.some.injEq] at read
    subst read
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
    have lowNat := UInt64.le_iff_toNat_le.mp low
    have exitNat := UInt64.lt_iff_toNat_lt.mp live.2
    omega

/-- On a branch run from the split, a key's inflow reads at the ends are at most its share. -/
theorem endAmount_pinInflowRead_le_share {g : ForkedBeaconState preset}
    {fin split pulled : BeaconState preset .pq} {y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, fin⟩) (toSplit : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (run : Run config checks ⟨.pq, split⟩ y)
    (delays : config.UpgradeDelayFits)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (depth : pinDepth pulled fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (v : ValidatorIndex) :
    run.endAmount (fun z w => (pinInflowRead pulled fin v z w : ℤ)) ≤
      (pinInflowShare pulled fin v.toNat : ℤ) := by
  by_cases chargedV : pinInflowCharged pulled fin v.toNat
  · rw [endAmount_pinInflowRead_charged chargedV]
    exact Int.natCast_nonneg _
  · refine (endAmount_pinInflowRead_le pulled fin v run).trans (Int.ofNat_le.mpr ?_)
    exact Run.pinInflowBefore_le_share_of_split (fin := ⟨.pq, fin⟩) genesis history toSplit run
      (Nat.le_refl _) pulled delays apart lookahead depth chargedV

/-- The charge at coefficient `6` is six times the charge at `1`. -/
theorem pinConsolidationInflow_six (state finalizedState : BeaconState preset .pq) :
    pinConsolidationInflow 6 state finalizedState =
      6 * pinConsolidationInflow 1 state finalizedState := by
  unfold pinConsolidationInflow
  split <;> omega

/-- **Six times the larger inflow read of each joint key is at most the allowance's inflow charge.**

Each read is at most the key's share, and the shares of distinct keys sum to at most the charge.

At depth 2 no end of a branch is before the call's epoch, so every read is `0`. -/
theorem inflowTerm_le {g : ForkedBeaconState preset}
    {fin split pulled counted : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, fin⟩) (toSplit : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩)
    (delays : config.UpgradeDelayFits)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (depth : pinDepth pulled fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat)
    (U : Finset ValidatorIndex) :
    6 * ∑ v ∈ U, max (runA.endAmount fun z w => (pinInflowRead pulled fin v z w : ℤ))
        (runB.endAmount fun z w => (pinInflowRead pulled fin v z w : ℤ)) ≤
      (pinConsolidationInflow (pinInflowCoeff (pinDepth pulled fin)) pulled fin : ℤ) := by
  by_cases two : pinDepth pulled fin ≤ 2
  · -- Every end of a run from the split is at or after the call's epoch.
    have zero : ∀ {y : ForkedBeaconState preset} (run : Run config checks ⟨.pq, split⟩ y)
        (v : ValidatorIndex), run.endAmount (fun z w => (pinInflowRead pulled fin v z w : ℤ)) = 0 :=
      fun run v => by
        rw [endAmount_congr_of_ge _ (fun _ _ => 0 * (0 : ℤ)) run fun z w le => by
          have leNat := UInt64.le_iff_toNat_le.mp le
          unfold pinDepth at two
          dsimp only at leNat
          rw [pinInflowRead_guard pulled fin v z w (by omega)]
          simp]
        rw [run.endAmount_const_mul 0 (fun _ _ => 0), zero_mul]
    simp only [zero, max_self, Finset.sum_const_zero, mul_zero]
    exact Int.natCast_nonneg _
  have coeff : pinInflowCoeff (pinDepth pulled fin) = 6 := by
    unfold pinInflowCoeff
    simp [two]
  rw [coeff]
  have each : ∀ v ∈ U, max (runA.endAmount fun z w => (pinInflowRead pulled fin v z w : ℤ))
      (runB.endAmount fun z w => (pinInflowRead pulled fin v z w : ℤ)) ≤
        (pinInflowShare pulled fin v.toNat : ℤ) := fun v _ =>
    max_le (endAmount_pinInflowRead_le_share genesis history toSplit runA delays apart
        lookahead depth v)
      (endAmount_pinInflowRead_le_share genesis history toSplit runB delays apart
        lookahead depth v)
  have shares :
      ∑ v ∈ U, pinInflowShare pulled fin v.toNat ≤ pinConsolidationInflow 1 pulled fin := by
    rw [← Finset.sum_image (g := UInt64.toNat) fun a _ b _ same => UInt64.toNat_inj.mp same]
    exact pinInflowShare_sum_le pulled fin _
  have sumLe := Finset.sum_le_sum each
  rw [pinConsolidationInflow_six, Nat.cast_mul]
  push_cast at sumLe ⊢
  have : ((∑ v ∈ U, pinInflowShare pulled fin v.toNat : ℕ) : ℤ) ≤
      (pinConsolidationInflow 1 pulled fin : ℤ) := Int.ofNat_le.mpr shares
  push_cast at this
  linarith

/-- **From PQ, at an epoch end of a branch run, the risers' rises less their reads fit the rest.**

Before the call's epoch no riser is charged, so each read is `pinInflowReadAt`.

The rest there is `dueFreeRise`.

From the call's epoch on each read is `0`, and the rest is the kept rise. -/
theorem inflow_rise {g : ForkedBeaconState preset}
    {b split pulled fin last : BeaconState preset .pq}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (toB : Run config checks g ⟨.pq, b⟩) (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    (hysteresis : Hysteresis b)
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    (fixedB : getCurrentEpoch pulled + 1 ≤ activityFixedEpoch b)
    (history : Run config checks g ⟨.pq, fin⟩) (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (depth : pinDepth pulled fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (finPulled : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch pulled).toNat)
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩) {z : BeaconState preset .pq}
    {w : ForkedBeaconState preset} (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (member : run.Contains (Step.slot computed))
    (cross : getCurrentEpoch z < getCurrentEpoch w.state)
    (within : z.RegistryWithinLimit) (V : Finset ValidatorIndex)
    (risers : ∀ v ∈ V, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) :
    ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat - pinInflowRead pulled fin v ⟨.pq, z⟩ w) ≤
      pinRestRise config pulled z (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)) := by
  by_cases guarded : getCurrentEpoch z < getCurrentEpoch pulled
  swap
  · -- From the call's epoch on, the end reads its kept rise.
    have zero : ∀ v, pinInflowRead pulled fin v ⟨.pq, z⟩ w = 0 := fun v => by
      simp [pinInflowRead, guarded]
    simp only [zero, Nat.sub_zero, pinRestRise, guarded, ↓reduceIte]
    exact (PinBranchDrift.end_bounds (anc := fin) genesis bands withdrawDelay caps activation window
      delays order toB toSplit hysteresis startSlot splitEpoch fixedB run
      computed member cross within).1 V risers
  -- Before the call's epoch, the end's start reads each riser's inflow.
  obtain ⟨pre, -, -⟩ := Run.contains_split run (Step.slot computed) member
  obtain ⟨st, ⟨toSt⟩, ⟨fromSt⟩, banded, slotSt, epochM, fixedSt⟩ :=
    PinBranchDrift.epochStart_of_branch genesis bands caps activation toB toSplit hysteresis
      startSlot splitEpoch fixedB pre
  have afterPq : w.fork = .pq := PinBranchDrift.eq_pq_of_le
    (fork_le_of_chainSteps (pre.snoc (Step.slot computed)).chainSteps)
  obtain ⟨wf, ws⟩ := w
  dsimp only at afterPq
  subst afterPq
  have stepSucc := (Step.slot computed).chainStep.epoch_le_succ
  have crossNat := UInt64.lt_iff_toNat_lt.mp cross
  have zSt : (getCurrentEpoch z).toNat = (getCurrentEpoch st).toNat := congrArg _ epochM
  have nextNat : (getCurrentEpoch ws).toNat = (getCurrentEpoch st).toNat + 1 := by
    dsimp only at stepSucc crossNat
    omega
  have noWrap : (getCurrentEpoch z).toNat + 1 < 2 ^ 64 := by
    have := (getCurrentEpoch ws).toNat_lt; dsimp only at crossNat; omega
  have counted : fromSt.blockCount ≤
      z.slot.toNat - (getCurrentEpoch z).toNat * preset.SLOTS_PER_EPOCH.toNat + 1 := by
    have blocks := fromSt.blocks_le_slots (a := st.slot.toNat) (b := z.slot.toNat) le_rfl le_rfl
    rw [slotSt, ← epochM] at blocks
    exact blocks
  have perEnd := pinEndRise_sub_inflow_le_dueFreeRise (anc := fin)
    (windowEnd := getCurrentEpoch pulled + 1) (Nat.le_refl _) genesis toSt fromSt computed within
    bands withdrawDelay caps window delays order banded epochM nextNat counted fixedSt
    (V.image UInt64.toNat)
  -- No riser is charged, so each read is the inflow read at `z`.
  have notCharged : ∀ v ∈ V, ¬ pinInflowCharged pulled fin v.toNat := fun v key chargedV => by
    have quiet := pinUpcomingAt_of_charged (fin := ⟨.pq, fin⟩)
      (windowEnd := getCurrentEpoch pulled + 1)
      genesis history (fromFin.append pre) (Nat.le_refl _) pulled delays depth finPulled noWrap
      chargedV
    rw [risers v key] at quiet
    cases quiet
  have readEq : ∀ v ∈ V, pinInflowRead pulled fin v ⟨.pq, z⟩ ⟨.pq, ws⟩ =
      pinInflowReadAt ⟨.pq, z⟩ v.toNat := fun v key => by
    simp [pinInflowRead, guarded, notCharged v key]
  rw [Finset.sum_congr rfl fun v key => by rw [readEq v key]]
  simp only [pinRestRise, guarded, ↓reduceIte]
  refine (voters_sum_le
    (fun i => effectiveAt ⟨.pq, ws⟩ i - balanceAt z i - pinInflowReadAt ⟨.pq, z⟩ i)
    (positions := (Finset.range z.validators.data.size).filter
      fun i => pinUpcomingAt z (getCurrentEpoch pulled + 1) i = true ∧ i ∈ V.image UInt64.toNat)
    fun v key => ?_).trans perEnd
  have up := risers v key
  obtain ⟨_, -, -, activeZ⟩ := PinBranchDrift.pinUpcomingAt_active noWrap up
  obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp activeZ
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1,
    up, Finset.mem_image_of_mem _ key⟩

/-- **One call's drift and ledger bridge, with the consolidation inflow split off at the ends.**

It is `jointDrift_le_ends` with `pinInflowRead` and `pinRestRise`, both read at each end.

The inflow term is at most the allowance's inflow charge, by the shares from `fin`.

It reads the runs from `fin` and the depth condition of the share bound. -/
theorem jointDrift_le_inflowEnds {g : ForkedBeaconState preset}
    {b split pulled counted fin : BeaconState preset .pq}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (seed : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A new slashing's penalty comes after the pin's window.
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    (toB : Run config checks g ⟨.pq, b⟩) (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    (hysteresis : Hysteresis b)
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    (fixedB : getCurrentEpoch pulled + 1 ≤ activityFixedEpoch b)
    (fixedS : getCurrentEpoch pulled + 1 ≤ activityFixedEpoch split)
    (finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat)
    (later : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (shallow : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2)
    (positive : 0 < (getCurrentEpoch fin).toNat)
    (shallowFin : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch fin).toNat + 2)
    (within : ∀ z : ForkedBeaconState preset, Nonempty (Run config checks ⟨.pq, fin⟩ z) →
      (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch pulled).toNat →
        z.state.RegistryWithinLimit)
    (pq : .pq ≤ Fork.pq) (voters : Finset ValidatorIndex)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    {updatesA updatesB : List (BeaconState preset .pq)}
    (branchA : PinBranchUpdates config checks pq split pulled updatesA)
    (branchB : PinBranchUpdates config checks pq split counted updatesB)
    (history : Run config checks g ⟨.pq, fin⟩) (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (depth : pinDepth pulled fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∃ (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
      (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩),
      ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
          3 * stake (fun v => balanceAt pulled v.toNat) voters +
          2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          coreTurnoverAt (pinPrice split pulled fin) pulled pq : ℕ) : ℤ) +
        pinLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB ≤
      ((2 * stake (fun v => balanceAt counted v.toNat)
            (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
          3 * stake (pinPrice split pulled fin) voters + pinTurnover pulled pq : ℕ) : ℤ) +
        ((PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
            (pinRestRise config pulled) jointRiseA runA +
          PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
            (jointFallA ((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat)) runA +
          PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
            (pinRestRise config pulled)
            (jointRiseB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
          PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
            (jointFallB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
          pinCohortCoeff (pinDepth pulled fin) * pinUplift split pulled fin : ℕ) : ℤ) +
        (pinConsolidationInflow (pinInflowCoeff (pinDepth pulled fin)) pulled fin : ℤ) +
        9 * (pinCorrelation pulled fin : ℤ) := by
  obtain ⟨toPulled, -⟩ := branch_witness pq branchA
  have splitPulled := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toPulled.chainSteps)
  dsimp only at splitPulled
  have finPulled : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch pulled).toNat := by omega
  -- Each end of a branch up to the epoch after the call's splits its rise into read and rest.
  have rise : ∀ {last : BeaconState preset .pq}, (getCurrentEpoch last).toNat ≤
      (getCurrentEpoch pulled).toNat + 1 → ∀ (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
      (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ V : Finset ValidatorIndex,
        (∀ v ∈ V, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat -
            pinInflowRead pulled fin v ⟨.pq, z⟩ w) ≤
          pinRestRise config pulled z
            (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)) := by
    intro last high run z w computed member crossing V risers
    obtain ⟨pre, post, -⟩ := Run.contains_split run (Step.slot computed) member
    have wLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
    have zLt := UInt64.lt_iff_toNat_lt.mp crossing
    dsimp only at wLe
    have registry := within ⟨.pq, z⟩ ⟨fromFin.append pre⟩ (by dsimp only; omega)
    exact inflow_rise genesis bands withdrawDelay caps activation window delays order toB
      toSplit hysteresis startSlot splitEpoch fixedB history fromFin depth finPulled
      run computed member crossing registry V risers
  -- The fallers' falls at an end of a branch are at most the end's falls.
  --
  -- What a due slashing penalty takes is left out of them, as `slashLost`.
  have fall : ∀ {last : BeaconState preset .pq},
      (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
      ∀ (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
      (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
      ∀ C : Finset ValidatorIndex,
        (∀ v ∈ C, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true) →
        (∀ v ∈ C, v ∈ PinSlashCharge.slashSupport pq split pulled counted) →
        ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat -
            PinSlashCharge.slashLost (PinSlashCharge.slashSupport pq split pulled counted) v
              ⟨.pq, z⟩ w) ≤
          (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls := by
    intro last high run z w computed member crossing C risers held
    obtain ⟨pre, post, -⟩ := Run.contains_split run (Step.slot computed) member
    have wLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
    have zLt := UInt64.lt_iff_toNat_lt.mp crossing
    dsimp only at wLe
    have registry := within ⟨.pq, z⟩ ⟨fromFin.append pre⟩ (by dsimp only; omega)
    have bound := (PinBranchDrift.end_bounds genesis bands withdrawDelay caps activation window
      delays order toB toSplit hysteresis startSlot splitEpoch fixedB run computed member crossing
      registry (anc := fin)).2 C risers
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun v inside => ?_)) bound
    simp only [PinSlashCharge.slashLost, held v inside, ↓reduceIte]
  obtain ⟨runA, runB, joint⟩ := jointDrift_le_ends genesis window twoSlots (toB.append toSplit)
    fixedS finSplit later near shallow pq voters voting branchA branchB
    (pinRestRise config pulled) (pinInflowRead pulled fin)
    (PinSlashCharge.slashLost (PinSlashCharge.slashSupport pq split pulled counted))
    (fun v z w late => pinInflowRead_guard pulled fin v z w late) (rise (by omega)) (rise near)
    (fun run z w computed member crossing C risers held =>
      fall (by omega) run z w computed member crossing C risers fun v inside =>
        Finset.mem_union_left _ (held v inside))
    (fun run z w computed member crossing C risers held =>
      fall near run z w computed member crossing C risers fun v inside => by
        have member := held v inside
        simp only [PinSlashCharge.slashSupport, Finset.mem_union] at member ⊢
        rcases member with atSplit | counted
        · exact .inl (.inl atSplit)
        · exact .inr counted)
  refine ⟨runA, runB, joint.trans ?_⟩
  have inflow := inflowTerm_le genesis history fromFin runA runB delays apart lookahead depth
    finSplit (jointKeys config pq pulled counted fin voters updatesA updatesB)
  have penalties := PinSlashCharge.slashLost_le_correlation pq genesis caps order window twoSlots
    withdrawDelay seed vector history fromFin runA runB positive shallowFin near
    (jointKeys config pq pulled counted fin voters updatesA updatesB)
  linarith

/-! ## The weighted ends within the call's allowance -/

/-- **The joint weights of both branches' ends fit the allowance's per-depth weights.**

At depth `d` branch A crosses `nA ≤ d − 2` ends and branch B `nA` or `nA + 1`.

The rise weights fit `2 · (d − 2) + 3 · (d − 1)` gains and `3 · (d − 2)` kept rises.

The fall weights fit `4 · (d − 2) + 2 · (d − 1)` losses and `pinExtraFalls d` falls. -/
theorem jointWeights_le (d nA nB : ℕ) (low : 2 ≤ d) (high : d ≤ 4) (endsA : nA + 2 ≤ d)
    (later : nA ≤ nB) (near : nB ≤ nA + 1) :
    (∑ k ∈ Finset.range nA, jointRiseA k) + (∑ k ∈ Finset.range nB, jointRiseB nB k) ≤
        2 * (d - 2) + 3 * (d - 1) + 3 * (d - 2) ∧
      (∑ k ∈ Finset.range nA, jointFallA nA k) + (∑ k ∈ Finset.range nB, jointFallB nB k) ≤
        4 * (d - 2) + 2 * (d - 1) + pinExtraFalls d := by
  obtain rfl | rfl | rfl : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  all_goals
    obtain rfl | rfl | rfl : nA = 0 ∨ nA = 1 ∨ nA = 2 := by omega
    all_goals
      obtain rfl | rfl | rfl | rfl : nB = 0 ∨ nB = 1 ∨ nB = 2 ∨ nB = 3 := by omega
      all_goals
        first
          | omega
          | simp [Finset.sum_range_succ, jointRiseA, jointFallA, jointRiseB, jointFallB,
              pinExtraFalls]

/-- **The branches' joint weighted ends are at most `pinWeightedEnds` of the call's parts.**

Each end's rest is at most the call's kept rise, and each end's falls at most the call's falls.

The weights fit by `jointWeights_le`, since the kept rise and falls fit the gain and loss. -/
theorem jointEnds_le_weightedEnds {fin split pulled counted : BeaconState preset .pq}
    (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩) (call : ReserveParts)
    (finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat)
    (splitPulled : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat)
    (later : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (shallow : pinDepth pulled fin ≤ 4)
    (keptLe : call.keptRise ≤ call.gain) (fallsLe : call.falls ≤ call.loss)
    (boundA : ∀ (z : BeaconState preset .pq) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u),
      runA.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        pinRestRise config pulled z (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)) ≤
            call.keptRise ∧
          (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls ≤ call.falls)
    (boundB : ∀ (z : BeaconState preset .pq) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u),
      runB.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        pinRestRise config pulled z (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)) ≤
            call.keptRise ∧
          (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls ≤ call.falls) :
    PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (pinRestRise config pulled) jointRiseA runA +
      PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
        (jointFallA ((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat)) runA +
      PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (pinRestRise config pulled)
        (jointRiseB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
      PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
        (jointFallB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB ≤
    pinWeightedEnds call (pinDepth pulled fin) := by
  set nA := (getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat with hA
  set nB := (getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat with hB
  have rA := PinBranchDrift.runEndPartWeightedAt_le_sum_mul fin (getCurrentEpoch pulled + 1)
    (pinRestRise config pulled) jointRiseA call.keptRise runA fun z u computed member crossing =>
      (boundA z u computed member crossing).1
  have fA := PinBranchDrift.runEndPartWeightedAt_le_sum_mul fin (getCurrentEpoch pulled + 1)
    (fun _ => (·.falls)) (jointFallA nA) call.falls runA fun z u computed member crossing =>
      (boundA z u computed member crossing).2
  have rB := PinBranchDrift.runEndPartWeightedAt_le_sum_mul fin (getCurrentEpoch pulled + 1)
    (pinRestRise config pulled) (jointRiseB nB) call.keptRise runB
    fun z u computed member crossing => (boundB z u computed member crossing).1
  have fB := PinBranchDrift.runEndPartWeightedAt_le_sum_mul fin (getCurrentEpoch pulled + 1)
    (fun _ => (·.falls)) (jointFallB nB) call.falls runB fun z u computed member crossing =>
      (boundB z u computed member crossing).2
  rw [PinBranchDrift.runEndPartWeightedAt_const] at fA fB
  dsimp only at rA fA rB fB
  rw [← hA] at rA fA
  rw [← hB] at rB fB
  obtain ⟨rises, falls⟩ := jointWeights_le (pinDepth pulled fin) nA nB
    (by unfold pinDepth; omega) shallow (by unfold pinDepth; omega) (by omega) (by omega)
  -- Price the weights at the call's parts.
  set d := pinDepth pulled fin
  set WR := (∑ k ∈ Finset.range nA, jointRiseA k) + (∑ k ∈ Finset.range nB, jointRiseB nB k)
  set WF := (∑ k ∈ Finset.range nA, jointFallA nA k) + (∑ k ∈ Finset.range nB, jointFallB nB k)
  have riseCost : WR * call.keptRise ≤
      (2 * (d - 2) + 3 * (d - 1)) * call.gain + 3 * (d - 2) * call.keptRise :=
    (Nat.mul_le_mul_right _ rises).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ keptLe) _)
  have fallCost : WF * call.falls ≤
      (4 * (d - 2) + 2 * (d - 1)) * call.loss + pinExtraFalls d * call.falls :=
    (Nat.mul_le_mul_right _ falls).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ fallsLe) _)
  have splitR : WR * call.keptRise = (∑ k ∈ Finset.range nA, jointRiseA k) * call.keptRise +
      (∑ k ∈ Finset.range nB, jointRiseB nB k) * call.keptRise := Nat.add_mul _ _ _
  have splitF : WF * call.falls = (∑ k ∈ Finset.range nA, jointFallA nA k) * call.falls +
      (∑ k ∈ Finset.range nB, jointFallB nB k) * call.falls := Nat.add_mul _ _ _
  unfold pinWeightedEnds
  have eq : (d - 2) * (2 * call.gain + 4 * call.loss) + (d - 1) * (3 * call.gain + 2 * call.loss) +
      pinExtraFalls d * call.falls + 3 * (d - 2) * call.keptRise =
      (2 * (d - 2) + 3 * (d - 1)) * call.gain + 3 * (d - 2) * call.keptRise +
        ((4 * (d - 2) + 2 * (d - 1)) * call.loss + pinExtraFalls d * call.falls) := by ring
  rw [eq]
  omega

/-! ## The balance side of the PQ pin from the transport -/

section Execution

variable {fork : Fork} {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- **From PQ within depth 4, the transport gives `PinBalanceDriftWithin`.**

The joint bound with the inflow split off weighs each branch end at its rest and falls.

The transport bounds those by the call's parts, so the ends fit `pinWeightedEnds`.

The cohort's uplift fits its caps, and the inflow term the allowance's inflow charge.

The withdrawal delay is at least three, which gives the inflow's depth condition at depth 4.

Slashed core members are covered: `pinCorrelation` and `pinSlashSlack` pay for their penalties. -/
theorem pinBalanceDriftWithin_of_transport {anchor : Store preset fork}
    {g : ForkedBeaconState preset} {horizon : Epoch} {last : ℕ} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (initial : ∀ x ∈ J, e.start x = anchor)
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
    (room : AnchorRegistryRoom preset anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (long : 1 < preset.SLOTS_PER_EPOCH) (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 3 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (ringWindow : RingWindow preset) (delays : config.UpgradeDelayFits)
    -- From Izar the largest cap of Electra is at most that of Izar.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- A new slashing's penalty comes after the pin's window, as on mainnet and minimal.
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    (transport : PinEndsTransport (e := e) g last) :
    PinBalanceDriftWithin (e := e) g last := by
  obtain rfl : fork = .pq := PinBranchDrift.eq_pq_of_le pq
  intro pq' u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
    finAnchor w receiver k root base counted split timeK held reach ⟨toFin⟩ ⟨fromFin⟩ _ _
    finalized laterE near shallow voters voting updatesA updatesB
    branchA branchB
  have twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp long
    simp only [UInt64.toNat_one] at this
    omega
  -- The caller's store reaches the anchor, and its epoch bounds the call's.
  have forward := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (initial a member) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  have pulledInside : getCurrentEpoch pulled ≤ horizon := by
    have parsed := pulledOk
    simp only [Store.getPulledUpHeadState, bind_ok_iff] at parsed
    obtain ⟨_, _, storeEpoch, epochOk, _⟩ := parsed
    rw [forward.forwardReachable.pulledUpHeadState_epoch (by omega) epochOk pulledOk]
    exact bounded u caller n storeEpoch time epochOk
  -- The anchor runs to the finalized state, so to the split.
  have toFinA : Nonempty (Run config checks ⟨.pq, anchorState⟩ ⟨.pq, fin⟩) := by
    by_cases later : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch
    · exact forward.reachable.nonempty_run_of_blockState forward.blockStatesFromParents
        (fun next member => by simp [Config.nextFork] at member) (finHeld later)
    · rw [finAnchor (UInt64.not_lt.mp later)]
      exact ⟨.nil⟩
  obtain ⟨anchorToFin⟩ := toFinA
  have anchorSplit : getCurrentEpoch anchorState ≤ getCurrentEpoch split :=
    currentEpoch_le_of_chainSteps (anchorToFin.append fromFin).chainSteps
  -- The split's epoch starts at a boundary state, right after its transition.
  obtain ⟨b, slotB, epochB, banded, ⟨toB⟩, ⟨toSplit⟩⟩ :=
    PinBranchDrift.boundary_of_run genesis bands caps activation (toFin.append fromFin)
      (Nat.le_refl _) (UInt64.lt_of_lt_of_le upgraded anchorSplit)
  have startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat := by
    have zero : b.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      rw [← UInt64.toNat_mod, slotB, UInt64.toNat_zero]
    rw [getCurrentEpoch_toNat, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero zero)]
  -- The epochs of the call, as numbers.
  have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  obtain ⟨toPulled, -⟩ := branch_witness pq' branchA
  have splitPulled : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toPulled.chainSteps)
  have pulledCounted : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat :=
    UInt64.le_iff_toNat_le.mp laterE
  have smallP := PinBranchDrift.epoch_twice_lt twoSlots pulled
  have epochBNat : (getCurrentEpoch b).toNat = (getCurrentEpoch split).toNat :=
    congrArg UInt64.toNat epochB
  have depth : (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat ≤ 4 := shallow
  have three : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := exitWindow
  have WNat : (getCurrentEpoch pulled + 1).toNat = (getCurrentEpoch pulled).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    omega
  have fixedB : (getCurrentEpoch pulled + 1) ≤ activityFixedEpoch b := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, WNat]
    omega
  have fixedS : (getCurrentEpoch pulled + 1) ≤ activityFixedEpoch split := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, WNat]
    omega
  -- Each state from the finalized one up to the call's epoch has its registry within the limit.
  have within : ∀ z : ForkedBeaconState preset, Nonempty (Run config checks ⟨.pq, fin⟩ z) →
      (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch pulled).toNat →
        z.state.RegistryWithinLimit :=
    fun ⟨f, z⟩ ⟨run⟩ le => by
      -- The run from the finalized state stays at PQ, the anchor's fork.
      obtain rfl : f = .pq :=
        PinBranchDrift.eq_pq_of_le (fork_le_of_chainSteps run.chainSteps)
      exact Run.registryWithinLimit_of_room (anchorState := anchorState) (anchorToFin.append run)
        (UInt64.le_trans (UInt64.le_iff_toNat_le.mpr le) pulledInside) fun _ => room
  have positive : 0 < (getCurrentEpoch fin).toNat := by
    have past := UInt64.lt_iff_toNat_lt.mp upgraded
    have reached := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps anchorToFin.chainSteps)
    dsimp only at reached
    omega
  have shallowD : pinDepth pulled fin ≤ 4 := shallow
  obtain ⟨runA, runB, joint⟩ := jointDrift_le_inflowEnds genesis bands (by omega) caps activation
    ringWindow delays order twoSlots exitWindow vector toB toSplit banded startSlot
    epochB.symm fixedB fixedS finSplit pulledCounted near (by omega) positive (by omega) within pq'
    voters (fun v member => (voting v member).2.1) branchA branchB
    toFin fromFin (by omega) ringWindow.seedRoom (by unfold pinDepth at shallowD ⊢; omega)
  -- The transport bounds each end of both runs by the call's parts.
  have bound : ∀ (z : BeaconState preset .pq) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u),
      (runA.Contains (Step.slot computed) ∨ runB.Contains (Step.slot computed)) →
      getCurrentEpoch z < getCurrentEpoch u.state →
        pinRestRise config pulled z (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)) ≤
            (pinCallParts config pulled fin).keptRise + pinSlashSlack pq' split pulled counted ∧
          (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls ≤
            (pinCallParts config pulled fin).falls +
              pinSlashSlack pq' split pulled counted := by
    intro z out computed member crossing
    obtain ⟨guardedLe, lateLe, fallsLe⟩ := transport pq' u caller n node pulled anc fin target
      time headOk pulledOk targetOk ancOk finHeld finAnchor w receiver k root base counted split
      timeK held reach ⟨toFin⟩ ⟨fromFin⟩ runA runB finalized laterE near shallow z
      out computed member crossing
    refine ⟨?_, fallsLe⟩
    unfold pinRestRise
    split
    · exact guardedLe (by assumption)
    · exact lateLe (UInt64.not_lt.mp (by assumption))
  have callParts := PinBranchDrift.keptRise_le_gain config (atEpochEnd pulled) fin
    (getCurrentEpoch pulled + 1)
  -- The new slashings raise each part of the call by at most the slack.
  set slack := pinSlashSlack pq' split pulled counted
  have ends := jointEnds_le_weightedEnds runA runB
    { pinCallParts config pulled fin with
      gain := (pinCallParts config pulled fin).gain + slack
      loss := (pinCallParts config pulled fin).loss + slack
      falls := (pinCallParts config pulled fin).falls + slack
      keptRise := (pinCallParts config pulled fin).keptRise + slack } finSplit
    splitPulled pulledCounted near shallowD (Nat.add_le_add_right callParts.1 _)
    (Nat.add_le_add_right callParts.2 _)
    (fun z u computed member crossing => bound z u computed (.inl member) crossing)
    (fun z u computed member crossing => bound z u computed (.inr member) crossing)
  have slacked := ends.trans
    (pinWeightedEnds_slack_le (pinCallParts config pulled fin) slack shallowD)
  have uplift := pinUplift_le_pinCohort (split := split) (pulled := pulled) (fin := fin)
    (within ⟨.pq, pulled⟩ ⟨fromFin.append toPulled⟩ le_rfl).indexable
  have cohort := Nat.mul_le_mul_left (pinCohortCoeff (pinDepth pulled fin)) uplift
  have maxLe := Nat.le_max_right (quorumReserve config pulled anc)
    (pinWeightedEnds (pinCallParts config pulled fin) (pinDepth pulled fin))
  have allowance : PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (pinRestRise config pulled) jointRiseA runA +
      PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
        (jointFallA ((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat)) runA +
      PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (pinRestRise config pulled)
        (jointRiseB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
      PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
        (jointFallB ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
      pinCohortCoeff (pinDepth pulled fin) * pinUplift split pulled fin +
      pinConsolidationInflow (pinInflowCoeff (pinDepth pulled fin)) pulled fin +
      9 * pinCorrelation pulled fin ≤
        pinCallAllowance config pulled anc fin + 38 * slack := by
    unfold pinCallAllowance
    omega
  have allowanceZ := Int.ofNat_le.mpr allowance
  push_cast at joint allowanceZ ⊢
  linarith

end Execution

end EthLib.Consensus.Models.Network.PinJointRun
