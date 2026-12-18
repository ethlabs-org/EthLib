module

public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Consensus.Proofs.Transition.Upgrade
public import EthLib.Consensus.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts

/-!
# Proofs: the state transition across a fork boundary

An upgrade moves the state to the next consensus fork of the schedule.

Before the first slot of the next fork epoch, the slots and blocks run as in one fork.

The fork of the state never moves back.

A valid block ran on the state of its own fork, at its slot, and that fork is a consensus fork.

Each upgrade keeps the invariant that each valid block keeps, and the finalized checkpoint.

So the invariant holds across fork boundaries, and the finalized epoch never decreases there.

When the upgrades due at a slot succeed, no upgrade is due after them.

So at the first slot of an epoch, the state that the upgrades reach has no fork that starts then.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- An upgrade moves the state to the next consensus fork of the schedule. -/
theorem upgradeNext_fork {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    (config.nextFork pre.fork).map Prod.fst = some post.val.fork := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed <;>
    first
      | (obtain ⟨_, -, rfl⟩ := computed; rfl)
      | (subst computed; rfl)

/-- An upgrade moves the state to a consensus fork. -/
theorem upgradeNext_consensus {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    post.val.fork.consensus = post.val.fork := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := computed; rfl)
    | (subst computed; rfl)

/-- With no upgrade due, the state stays as it is. -/
theorem processUpgrades_of_not_due {forked : ForkedBeaconState preset}
    (notDue : upgradeDue config forked = false) :
    processUpgrades config checks forked = .ok forked := by
  rw [processUpgrades]
  simp [notDue, pure, Except.pure]

/-- Away from the first slot of an epoch, no upgrade is due. -/
theorem upgradeDue_of_not_first {forked : ForkedBeaconState preset}
    (inside : forked.state.slot % preset.SLOTS_PER_EPOCH ≠ 0) :
    upgradeDue config forked = false := by
  simp [upgradeDue, inside]

/-- The upgrades never move the state to an earlier fork. -/
theorem processUpgrades_fork_le {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    forked.fork ≤ after.fork := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked _ more =>
    -- One upgrade moves to a later fork, and the rest never move back.
    obtain ⟨step, -, rest⟩ := bind_ok_iff.mp computed
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le step.property (more step rest))
  | case2 forked _ =>
    cases computed
    exact Nat.le_refl _

/-- Upgrades that end no later than the fork they start from leave the state as it is. -/
theorem processUpgrades_eq_of_fork_le {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after)
    (stays : after.fork ≤ forked.fork) : after = forked := by
  rw [processUpgrades] at computed
  split at computed
  · obtain ⟨next, -, rest⟩ := bind_ok_iff.mp computed
    exact absurd (Nat.lt_of_lt_of_le next.property
      (Nat.le_trans (processUpgrades_fork_le rest) stays)) (Nat.lt_irrefl _)
  · cases computed
    rfl

/-- Before the first slot of the next fork epoch, no upgrade is due. -/
theorem upgradeDue_of_before {forked : ForkedBeaconState preset}
    (before : ∀ next ∈ config.nextFork forked.fork,
      forked.state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    upgradeDue config forked = false := by
  unfold upgradeDue
  cases scheduled : config.nextFork forked.fork with
  | none => simp
  | some next =>
    have early := before next scheduled
    simp only [Option.any_some, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine .inr fun same => ?_
    -- The epoch of the slot is its quotient by the epoch length, which stays below the fork epoch.
    have : (computeEpochAtSlot preset forked.state.slot).toNat < next.2.toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    rw [same] at this
    exact Nat.lt_irrefl _ this

/-- Before the first slot of the next fork epoch, one slot runs as in the fork of the state. -/
theorem advanceSlotAcross_of_before {fork : Fork} {state : BeaconState preset fork}
    (before : ∀ next ∈ config.nextFork fork,
      state.slot.toNat + 1 < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    advanceSlotAcross config checks ⟨fork, state⟩ =
      (advanceSlot config checks state).map (ForkedBeaconState.mk fork) := by
  unfold advanceSlotAcross
  cases advanced : advanceSlot config checks state with
  | error => rfl
  | ok after =>
    have notDue : upgradeDue config (⟨fork, after⟩ : ForkedBeaconState preset) = false :=
      upgradeDue_of_before fun next scheduled => by
        rw [show after.slot.toNat = state.slot.toNat + 1 from advanceSlot_slot advanced]
        exact before next scheduled
    simp [bind, Except.bind, Except.map, processUpgrades_of_not_due notDue]

/-- Before the first slot of the next fork epoch, the slots run as in the fork of the state. -/
theorem processSlotsAcross_of_before {fork : Fork} {state : BeaconState preset fork}
    {slot : Slot}
    (before : ∀ next ∈ config.nextFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    processSlotsAcross config checks ⟨fork, state⟩ slot =
      (processSlots config checks state slot).map (ForkedBeaconState.mk fork) := by
  have loop : ∀ (count : Nat) (state : BeaconState preset fork),
      state.slot.toNat + count ≤ slot.toNat →
      advanceSlotsAcross config checks count ⟨fork, state⟩ =
        (advanceSlots config checks count state).map (ForkedBeaconState.mk fork) := by
    intro count
    induction count with
    | zero => intro state _; rfl
    | succ count more =>
      intro state within
      simp only [advanceSlotsAcross, advanceSlots]
      rw [advanceSlotAcross_of_before fun next scheduled => by
        have := before next scheduled
        omega]
      cases advanced : advanceSlot config checks state with
      | error => rfl
      | ok after =>
        have := advanceSlot_slot advanced
        simp [bind, Except.bind, Except.map, more after (by omega)]
  unfold processSlotsAcross processSlots
  by_cases later : state.slot < slot
  · have := UInt64.lt_iff_toNat_lt.mp later
    simp [ensure, later, bind, Except.bind,
      loop (slot.toNat - state.slot.toNat) state (by omega)]
  · simp [ensure, later, bind, Except.bind, Except.map]

/-- A valid block ran on the state of its own fork, advanced to its slot. -/
theorem stateTransitionAcross_ok {fork : Fork} {engine : ExecutionEngine preset fork}
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork}
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    ∃ advanced, processSlotsAcross config checks forked signed.message.slot =
        .ok ⟨fork, advanced⟩ ∧
      applySignedBlock config checks engine advanced signed validateResult = .ok after := by
  simp only [stateTransitionAcross, bind_ok_iff] at computed
  obtain ⟨⟨fork', advanced⟩, slotsOk, applied⟩ := computed
  by_cases same : fork' = fork ∧ fork.consensus = fork
  · obtain ⟨rfl, consensus⟩ := same
    simp only [consensus, and_self, ↓reduceDIte] at applied
    exact ⟨advanced, slotsOk, applied⟩
  · simp [same, throw, throwThe, MonadExceptOf.throw] at applied

/-- A valid block is of a consensus fork, so never of BPO1 to BPO5 nor of the execution layer alone.

The check of its fork rejects every other fork, whatever the state. -/
theorem stateTransitionAcross_consensus {fork : Fork} {engine : ExecutionEngine preset fork}
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork}
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    fork.consensus = fork := by
  simp only [stateTransitionAcross, bind_ok_iff] at computed
  obtain ⟨⟨fork', advanced⟩, -, applied⟩ := computed
  by_cases same : fork' = fork ∧ fork.consensus = fork
  · exact same.2
  · simp [same, throw, throwThe, MonadExceptOf.throw] at applied

/-- Before the first slot of the next fork epoch, the transition is that of a consensus fork. -/
theorem stateTransitionAcross_of_before {fork : Fork} {engine : ExecutionEngine preset fork}
    {state : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (consensus : fork.consensus = fork)
    (before : ∀ next ∈ config.nextFork fork,
      signed.message.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    stateTransitionAcross config checks engine ⟨fork, state⟩ signed validateResult =
      stateTransition config checks engine state signed validateResult := by
  unfold stateTransitionAcross stateTransition
  rw [processSlotsAcross_of_before before]
  cases processSlots config checks state signed.message.slot <;>
    simp [bind, Except.bind, Except.map, consensus]

/-! ## The invariant across fork boundaries -/

/-- The PQ assignment of one validator keeps its exit no later than its withdrawability. -/
private theorem upgradePqValidator_exitsOrdered {epoch delay : Epoch}
    {registered : Bool} {v w : Validator}
    (ok : upgradePqValidator epoch delay registered v = .ok w)
    (holds : v.exitEpoch ≤ v.withdrawableEpoch) : w.exitEpoch ≤ w.withdrawableEpoch := by
  cases registered
  case true =>
    -- A registered validator keeps its exit and withdrawable epochs.
    simp only [upgradePqValidator, ite_true, pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ holds
  -- Any other validator exits by the fork epoch and becomes withdrawable no earlier.
  simp only [upgradePqValidator, Bool.false_eq_true, ite_false, pure, Except.pure] at ok
  have := UInt64.le_iff_toNat_le.mp holds
  cases slashed : v.slashed
  · by_cases fit : epoch.toNat + delay.toNat < 2 ^ 64 <;>
      simp [slashed, liftAccessor, liftArith, Uint64.addChecked, fit, Except.mapError, bind,
        Except.bind] at ok
    subst ok
    have sum := Uint64.toNat_add_of_lt fit
    simp only [UInt64.min_def]
    split <;> split <;>
      simp_all only [UInt64.le_iff_toNat_le, Nat.not_le] <;> omega
  · simp [slashed, bind, Except.bind] at ok
    subst ok
    simp only [UInt64.min_def]
    split <;> simp_all only [UInt64.le_iff_toNat_le, Nat.not_le] <;> omega

/-- A successful upgrade to Izar keeps the fields of the state that an upgrade frame reads.

The fork version moves to Izar at the current epoch.

The partial withdrawals are read apart, as when the merge moved them. -/
private theorem upgradeToIzar_kept {pre : BeaconState preset .hegota}
    {after : BeaconState preset .izar} (computed : upgradeToIzar config pre = .ok after) :
    after.slot = pre.slot ∧ after.finalizedCheckpoint = pre.finalizedCheckpoint ∧
      after.previousJustifiedCheckpoint = pre.previousJustifiedCheckpoint ∧
      after.currentJustifiedCheckpoint = pre.currentJustifiedCheckpoint ∧
      after.justificationBits = pre.justificationBits ∧ after.blockRoots = pre.blockRoots ∧
      after.genesisValidatorsRoot = pre.genesisValidatorsRoot ∧
      after.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.IZAR_FORK_VERSION, getCurrentEpoch pre⟩ ∧
      (after.previousEpochParticipation (by decide)).data =
        (pre.previousEpochParticipation (by decide)).data ∧
      (after.currentEpochParticipation (by decide)).data =
        (pre.currentEpochParticipation (by decide)).data ∧
      after.nextWithdrawalValidatorIndex (by decide) =
        pre.nextWithdrawalValidatorIndex (by decide) ∧
      after.nextWithdrawalBuilderIndex (by decide) = pre.nextWithdrawalBuilderIndex (by decide) ∧
      (after.builders (by decide)).data.size = (pre.builders (by decide)).data.size ∧
      ∃ merged, removeUnfinalizedPqRegistrations pre = merged ∧
        (after.pendingPartialWithdrawals (by decide)).data =
          (merged.pendingPartialWithdrawals (by decide)).data := by
  obtain ⟨merged, mid, merge, upgraded, midPost⟩ := upgradeToIzar_merged computed
  subst midPost
  have shape := removeUnfinalizedPqRegistrations_shape merge
  obtain ⟨_, _, _, _, _, _, rfl⟩ := shape
  replace upgraded := upgradeToIzarMerged_redraw upgraded
  obtain ⟨_, _, upgraded, -, rfl⟩ := upgraded
  unfold upgradeToIzarMergedLookahead at upgraded
  obtain ⟨validators, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨payments, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨withdrawals, -, upgraded⟩ := bind_ok_iff.mp upgraded
  dsimp only at upgraded
  split at upgraded
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at upgraded
  simp only [pure, Except.pure, bind, Except.bind] at upgraded
  split at upgraded
  · cases upgraded
  simp only [Except.ok.injEq] at upgraded
  subst upgraded
  -- From Izar an unregistered builder becomes withdrawable at the upgrade epoch at the latest.
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [computeBuilders],
    _, merge, rfl⟩

/-- The upgrade to Izar keeps the registry's size, and upgrades the validator the filter left there.

The filter keeps the public key, the slashed flag and the first credential byte (`MergeKeep`).

It keeps the exit and withdrawable epochs, or sets both to the current epoch.

The upgrade then assigns the epochs, and keeps the effective balance and the slashed flag.

It rewrites the key fields. -/
private theorem upgradeToIzar_at {pre : BeaconState preset .hegota}
    {after : BeaconState preset .izar} (computed : upgradeToIzar config pre = .ok after) :
    after.validators.data.size = pre.validators.data.size ∧
      ∀ (i : Nat) (inPre : i < pre.validators.data.size) (inAfter : i < after.validators.data.size),
        ∃ w, MergeKeep (preset := preset) (getCurrentEpoch pre) pre.validators.data[i] w ∧
          (∃ epoch delay registered u, upgradePqValidator epoch delay registered w = .ok u ∧
            after.validators.data[i].exitEpoch = u.exitEpoch ∧
            after.validators.data[i].withdrawableEpoch = u.withdrawableEpoch) ∧
          after.validators.data[i].effectiveBalance = w.effectiveBalance ∧
          after.validators.data[i].slashed = w.slashed := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToIzar_merged computed
  have assigned := upgradeToIzar_validators computed merge
  obtain ⟨size, each⟩ := computeValidators_spec assigned
  have kept := computeValidators_kept assigned
  have positions := removeUnfinalizedPqRegistrations_positions merge
  refine ⟨size.trans positions.1, fun i inPre inAfter => ?_⟩
  have inMerged : i < merged.validators.data.size := positions.1 ▸ inPre
  obtain ⟨w, found, keep⟩ := positions.2.2 i _ (Array.getElem?_eq_getElem inPre)
  obtain rfl := Option.some.inj ((Array.getElem?_eq_getElem inMerged).symm.trans found)
  obtain ⟨-, effective, slashed⟩ := kept i inMerged inAfter
  obtain ⟨u, role, eq⟩ := each i inMerged inAfter
  exact ⟨_, keep, ⟨_, _, _, u, role, by rw [eq]; simp, by rw [eq]; simp⟩, effective, slashed⟩

/-- The upgrade from Heze to Izar is an upgrade frame.

The filter changes no exit; `MergeKeep` still allows the source case.

It moves the source's balance and queued entries to a target inside the registry.

The upgrade then changes only the epochs of each validator. -/
private theorem upgradeFrame_upgradeToIzar {pre : BeaconState preset .hegota}
    {after : BeaconState preset .izar} (computed : upgradeToIzar config pre = .ok after) :
    UpgradeFrame config pre after := by
  obtain ⟨size, each⟩ := upgradeToIzar_at computed
  obtain ⟨slot, finalized, previousJustified, currentJustified, bits, blockRoots, root, versions,
    previousFlags, currentFlags, sweep, builderSweep, builders, merged, merge, partials⟩ :=
    upgradeToIzar_kept computed
  have positions := removeUnfinalizedPqRegistrations_positions merge
  exact {
    forward := by decide
    slot := slot
    finalized := finalized
    previousJustified := previousJustified
    currentJustified := currentJustified
    justificationBits := bits
    blockRoots := blockRoots
    genesisValidatorsRoot := root
    previousVersion := by rw [versions]
    currentVersion := by rw [versions]; rfl
    registryGrows := Nat.le_of_eq size.symm
    -- The upgrade to Izar rewrites every key field, so it keeps no prefix of the keys.
    pubkeysPrefix := fun early => absurd early (by decide)
    pubkeysDistinct := fun early => absurd early (by decide)
    balancesMatch := by
      unfold BalancesMatch
      rw [upgradeToIzar_balances computed merge, size, positions.2.1]
      exact id
    exitsOrdered := fun holds validator member => by
      obtain ⟨position, inNew, rfl⟩ := Array.mem_iff_getElem.mp member
      obtain ⟨w, keep, ⟨_, _, _, u, upgraded, exit, withdrawable⟩, -⟩ :=
        each position (size ▸ inNew) inNew
      rw [exit, withdrawable]
      refine upgradePqValidator_exitsOrdered upgraded ?_
      -- A source exits at the current epoch and is withdrawable then.
      rcases keep.2.2.2.2.2.1 with ⟨exit, withdrawable⟩ | ⟨exit, withdrawable⟩
      · rw [exit, withdrawable]
        exact holds _ (Array.getElem_mem _)
      · rw [exit, withdrawable]
        exact UInt64.le_refl _
    -- A target's effective balance is its balance in whole increments, up to the Izar cap.
    aligned := fun maxAligned holds validator member => by
      obtain ⟨position, inNew, rfl⟩ := Array.mem_iff_getElem.mp member
      obtain ⟨w, keep, -, effective, -⟩ := each position (size ▸ inNew) inNew
      rw [effective]
      rcases keep.2.2.2.2.2.2 with same | zero | ⟨b, target⟩
      · rw [same]
        exact holds _ (Array.getElem_mem _)
      · simp [zero]
      · rw [target]
        exact mergedEffective_aligned maxAligned.2.2
    -- Both lists of flags carry over as the same sequences.
    flags := fun _ current position flagged => by
      obtain ⟨flags, found, set⟩ := flagged
      refine ⟨flags, ?_, set⟩
      cases current <;>
        simp only [recentParticipation, Bool.false_eq_true, ↓reduceIte, previousFlags,
          currentFlags] at found ⊢ <;> exact found
    slashed := fun position => by
      unfold slashedFlagAt
      by_cases inOld : position < pre.validators.data.size
      · have inNew : position < after.validators.data.size := size ▸ inOld
        rw [Array.getElem?_eq_getElem inNew, Array.getElem?_eq_getElem inOld]
        obtain ⟨w, keep, -, -, slashed⟩ := each position inOld inNew
        simp [slashed, keep.2.1]
      · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    sweepStartInside := fun holds _ => by
      rw [sweep, size]
      exact holds (by decide)
    builderSweepStartInside := fun holds _ => by
      rw [builderSweep, builders]
      exact holds (by decide)
    -- A moved withdrawal names a target inside the registry.
    partialWithdrawalsInside := fun holds _ entry member => by
      rw [partials] at member
      rw [size]
      rcases (removeUnfinalizedPqRegistrations_queues merge).1 entry member with kept | inside
      · exact holds (by decide) entry kept
      · exact inside
    registryIndexable := fun holds => by
      unfold BeaconState.RegistryIndexable at holds ⊢
      rw [size]
      exact holds }

/-- The upgrade from Izar to PQ is an upgrade frame.

It carries the registry, the balances, the flags, the queues and the checkpoints. -/
private theorem upgradeFrame_upgradeToPq {pre : BeaconState preset .izar}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) :
    UpgradeFrame config pre after := by
  obtain ⟨validators, balances, previousFlags, currentFlags, -, -, partials, -, slot, finalized,
    previousJustified, currentJustified, bits, blockRoots, root, versions, sweep, builderSweep,
    builders, -⟩ := upgradeToPq_carry computed
  exact UpgradeFrame.of_carried (by decide) slot finalized previousJustified currentJustified bits
    blockRoots root (by rw [versions]) (by rw [versions]; rfl) validators (by rw [balances])
    (fun _ current => by cases current <;> simp [recentParticipation, previousFlags, currentFlags])
    (fun _ => by rw [sweep, dite_eq_left (by decide)])
    (fun _ => .inr ⟨by decide, by rw [builderSweep], by rw [builders]; exact Nat.le_refl _⟩)
    fun _ => by rw [partials, dite_eq_left (by decide)]

/-- Each upgrade is an upgrade frame. -/
theorem upgradeFrame_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    UpgradeFrame config pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToAltair upgraded
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    refine upgradeFrame_carryFields state ?_ ?_ <;> (dsimp only; decide)
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToElectra upgraded
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToFulu upgraded
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToGloas upgraded
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToHeze upgraded
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToIzar upgraded
  case izar =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeFrame_upgradeToPq upgraded
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- Each upgrade keeps the size of the registry. -/
theorem upgradeNext_validators_size_eq {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t) :
    t.val.state.validators.data.size = s.state.validators.data.size := by
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact congrArg Array.size (upgradeToAltair_spec upgraded).1
  · subst ok; rfl
  · subst ok; rfl
  · subst ok; rfl
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact (upgradeToElectra_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact congrArg Array.size (upgradeToFulu_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact congrArg Array.size (upgradeToGloas_spec upgraded).1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  · obtain ⟨_, upgraded, rfl⟩ := ok
    -- The Izar upgrade assigns one validator to each position of the old registry.
    exact upgradeToIzar_validators_size upgraded
  · obtain ⟨_, upgraded, rfl⟩ := ok
    -- The PQ upgrade carries the registry.
    exact congrArg Array.size (upgradeToPq_carry upgraded).1

/-- An upgrade keeps the invariant and the finalized checkpoint. -/
theorem upgradeNext_invariant {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : Invariant pre.state) (computed : upgradeNext config checks pre = .ok post) :
    Invariant post.val.state ∧
      post.val.state.finalizedCheckpoint = pre.state.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeNext computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrades due at a slot keep a property of states that each due upgrade keeps. -/
theorem processUpgrades_induction_due {property : ForkedBeaconState preset → Prop}
    (step : ∀ {pre : ForkedBeaconState preset}
      {post : {post : ForkedBeaconState preset // pre.fork < post.fork}},
      upgradeDue config pre = true → property pre → upgradeNext config checks pre = .ok post →
        property post.val)
    {forked after : ForkedBeaconState preset} (holds : property forked)
    (computed : processUpgrades config checks forked = .ok after) : property after := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked due more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    exact more next (step due holds nextOk) rest
  | case2 forked _ =>
    cases computed
    exact holds

/-- The upgrades due at a slot keep a property of states that each upgrade keeps. -/
theorem processUpgrades_induction {property : ForkedBeaconState preset → Prop}
    (step : ∀ {pre : ForkedBeaconState preset}
      {post : {post : ForkedBeaconState preset // pre.fork < post.fork}},
      property pre → upgradeNext config checks pre = .ok post → property post.val)
    {forked after : ForkedBeaconState preset} (holds : property forked)
    (computed : processUpgrades config checks forked = .ok after) : property after :=
  processUpgrades_induction_due (fun _ => step) holds computed

/-- No upgrade starts at PQ, the last fork. -/
theorem fork_lt_pq_of_upgradeNext {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (_ok : upgradeNext config checks s = .ok t) : s.fork < .pq := by
  have bound := t.property
  generalize t.val.fork = later at bound
  obtain ⟨fork, _⟩ := s
  dsimp only at bound ⊢
  cases fork <;> cases later <;> first | decide | exact absurd bound (by decide)

/-- A span from fork `first` to fork `last` does not cross into PQ.

It ends before PQ, or it starts at PQ.

For forks in order, both ends are then on the same side of PQ. -/
abbrev PqUncrossed (first last : Fork) : Prop := last < .pq ∨ .pq ≤ first

/-- A span that ends before PQ does not cross into PQ. -/
theorem PqUncrossed.of_lt_pq {first last : Fork} (early : last < .pq) : PqUncrossed first last :=
  .inl early

/-- A span that starts at PQ does not cross into PQ. -/
theorem PqUncrossed.of_pq_le {first last : Fork} (late : .pq ≤ first) : PqUncrossed first last :=
  .inr late

/-- A span inside one fork does not cross into PQ. -/
theorem PqUncrossed.refl (fork : Fork) : PqUncrossed fork fork :=
  Nat.lt_or_ge _ _

/-- The end of a span that does not cross into PQ does not cross into PQ. -/
theorem PqUncrossed.suffix {first middle last : Fork} (within : PqUncrossed first last)
    (one : first ≤ middle) : PqUncrossed middle last := by
  rcases within with early | late
  · exact .inl early
  · exact .inr (Nat.le_trans late one)

/-- The start of a span that does not cross into PQ does not cross into PQ. -/
theorem PqUncrossed.prefix {first middle last : Fork} (within : PqUncrossed first last)
    (two : middle ≤ last) : PqUncrossed first middle := by
  rcases within with early | late
  · exact .inl (Nat.lt_of_le_of_lt two early)
  · exact .inr late

/-- Two forks in order split a span that does not cross into PQ into two such spans. -/
theorem within_pq_split {first middle last : Fork} (one : first ≤ middle) (two : middle ≤ last)
    (within : PqUncrossed first last) : PqUncrossed first middle ∧ PqUncrossed middle last :=
  ⟨within.prefix two, within.suffix one⟩

/-- A property that each upgrade to a fork before PQ keeps holds after the upgrades of a slot.

The upgrades must not cross into PQ: they end before PQ, or start at PQ and so do nothing. -/
theorem processUpgrades_induction_within {property : ForkedBeaconState preset → Prop}
    (step : ∀ {pre : ForkedBeaconState preset}
      {post : {post : ForkedBeaconState preset // pre.fork < post.fork}},
      property pre → upgradeNext config checks pre = .ok post → post.val.fork < .pq →
        property post.val)
    {forked after : ForkedBeaconState preset} (holds : property forked)
    (computed : processUpgrades config checks forked = .ok after)
    (within : PqUncrossed forked.fork after.fork) : property after := by
  -- Each upgrade starts before PQ, so none runs from a state at PQ.
  obtain ⟨-, carried⟩ := processUpgrades_induction
    (property := fun upgraded => forked.fork ≤ upgraded.fork ∧
      (PqUncrossed forked.fork upgraded.fork → property upgraded))
    (fun {pre post} ⟨forward, held⟩ (stepOk : upgradeNext config checks pre = .ok post) => by
      have start := fork_lt_pq_of_upgradeNext stepOk
      refine ⟨Nat.le_trans forward (Nat.le_of_lt post.property), fun early => ?_⟩
      rcases early with early | late
      · exact step (held (.inl (Nat.lt_trans post.property early))) stepOk early
      · exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans late forward) start) (Nat.lt_irrefl _))
    ⟨Nat.le_refl _, fun _ => holds⟩ computed
  exact carried within

/-- An upgrade from Izar on carries the registry: the upgrade to PQ rewrites no key. -/
theorem upgradeNext_validators_of_izar_le {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (izar : .izar ≤ pre.fork) :
    post.val.state.validators.data = pre.state.validators.data := by
  obtain ⟨fork, state⟩ := pre
  dsimp only at izar
  cases fork <;> try exact absurd izar (by decide)
  · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToPq_carry upgraded).1
  · simp only [upgradeNext, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at computed

/-- An upgrade that starts before Izar and does not end before it ends at Izar. -/
theorem upgradeNext_eq_izar_of_crossing {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : pre.fork < .izar)
    (late : .izar ≤ post.val.fork) : post.val.fork = .izar := by
  obtain ⟨fork, state⟩ := pre
  dsimp only at early
  cases fork <;> simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed <;>
    first
      | (exfalso; revert early; decide)
      | (obtain ⟨_, -, rfl⟩ := computed
         first | rfl | (dsimp only at late; exfalso; revert late; decide))
      | (subst computed; dsimp only at late; exfalso; revert late; decide)
      | cases computed

/-- A span from fork `first` to fork `last` does not cross into Izar.

It ends before Izar, or it starts at Izar. -/
abbrev IzarUncrossed (first last : Fork) : Prop := last < .izar ∨ .izar ≤ first

/-- A span inside one fork does not cross into Izar. -/
theorem IzarUncrossed.refl (fork : Fork) : IzarUncrossed fork fork :=
  Nat.lt_or_ge _ _

/-- A span that ends before Izar does not cross into Izar. -/
theorem IzarUncrossed.of_lt_izar {first last : Fork} (early : last < .izar) :
    IzarUncrossed first last :=
  .inl early

/-- A span that starts at Izar does not cross into Izar. -/
theorem IzarUncrossed.of_izar_le {first last : Fork} (late : .izar ≤ first) :
    IzarUncrossed first last :=
  .inr late

/-- The end of a span that does not cross into Izar does not cross into Izar. -/
theorem IzarUncrossed.suffix {first middle last : Fork} (within : IzarUncrossed first last)
    (one : first ≤ middle) : IzarUncrossed middle last := by
  rcases within with early | late
  · exact .inl early
  · exact .inr (Nat.le_trans late one)

/-- The start of a span that does not cross into Izar does not cross into Izar. -/
theorem IzarUncrossed.prefix {first middle last : Fork} (within : IzarUncrossed first last)
    (two : middle ≤ last) : IzarUncrossed first middle := by
  rcases within with early | late
  · exact .inl (Nat.lt_of_le_of_lt two early)
  · exact .inr late

/-- Two forks in order split a span that does not cross into Izar into two such spans. -/
theorem within_izar_split {first middle last : Fork} (one : first ≤ middle) (two : middle ≤ last)
    (within : IzarUncrossed first last) :
    IzarUncrossed first middle ∧ IzarUncrossed middle last := by
  rcases within with early | late
  · exact ⟨.inl (Nat.lt_of_le_of_lt two early), .inl early⟩
  · exact ⟨.inr late, .inr (Nat.le_trans late one)⟩

/-- A property that each upgrade not crossing into Izar keeps holds after the upgrades of a slot.

The upgrades must not cross into Izar: they end before Izar, or start at Izar. -/
theorem processUpgrades_induction_within_izar {property : ForkedBeaconState preset → Prop}
    (step : ∀ {pre : ForkedBeaconState preset}
      {post : {post : ForkedBeaconState preset // pre.fork < post.fork}},
      property pre → upgradeNext config checks pre = .ok post →
        IzarUncrossed pre.fork post.val.fork → property post.val)
    {forked after : ForkedBeaconState preset} (holds : property forked)
    (computed : processUpgrades config checks forked = .ok after)
    (within : IzarUncrossed forked.fork after.fork) : property after := by
  obtain ⟨-, carried⟩ := processUpgrades_induction
    (property := fun upgraded => forked.fork ≤ upgraded.fork ∧
      (IzarUncrossed forked.fork upgraded.fork → property upgraded))
    (fun {pre post} ⟨forward, held⟩ (stepOk : upgradeNext config checks pre = .ok post) => by
      refine ⟨Nat.le_trans forward (Nat.le_of_lt post.property), fun early => ?_⟩
      rcases early with early | late
      · have pre_early : pre.fork < .izar := Nat.lt_trans post.property early
        exact step (held (.inl pre_early)) stepOk (.inl early)
      · exact step (held (.inr late)) stepOk (.inr (Nat.le_trans late forward)))
    ⟨Nat.le_refl _, fun _ => holds⟩ computed
  exact carried within

/-- The upgrades due at a slot keep the slot. -/
theorem processUpgrades_slot {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    after.state.slot = forked.state.slot :=
  processUpgrades_induction (property := fun state => state.state.slot = forked.state.slot)
    (fun same stepOk => (upgradeFrame_upgradeNext stepOk).slot.trans same) rfl computed

/-- The upgrades due at a slot keep the invariant and the finalized checkpoint. -/
theorem processUpgrades_invariant {forked after : ForkedBeaconState preset}
    (holds : Invariant forked.state)
    (computed : processUpgrades config checks forked = .ok after) :
    Invariant after.state ∧ after.state.finalizedCheckpoint = forked.state.finalizedCheckpoint := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked _ more =>
    obtain ⟨step, stepOk, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨stepHolds, stepFinalized⟩ := upgradeNext_invariant holds stepOk
    obtain ⟨afterHolds, afterFinalized⟩ := more step stepHolds rest
    exact ⟨afterHolds, afterFinalized.trans stepFinalized⟩
  | case2 forked _ =>
    cases computed
    exact ⟨holds, rfl⟩

/-- One slot, with the upgrades due at the slot it reaches, keeps the invariant.

The finalized epoch does not decrease. -/
theorem advanceSlotAcross_invariant {forked after : ForkedBeaconState preset}
    (holds : Invariant forked.state)
    (computed : advanceSlotAcross config checks forked = .ok after) :
    Invariant after.state ∧
      forked.state.finalizedCheckpoint.epoch ≤ after.state.finalizedCheckpoint.epoch := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  obtain ⟨advancedHolds, first⟩ := advanceSlot_invariant holds advancedOk
  obtain ⟨afterHolds, same⟩ := processUpgrades_invariant advancedHolds upgraded
  exact ⟨afterHolds, same ▸ first⟩

theorem advanceSlotsAcross_invariant :
    ∀ {count : Nat} {forked after : ForkedBeaconState preset}, Invariant forked.state →
      advanceSlotsAcross config checks count forked = .ok after →
      Invariant after.state ∧
        forked.state.finalizedCheckpoint.epoch ≤ after.state.finalizedCheckpoint.epoch
  | 0, forked, after, holds, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨holds, UInt64.le_refl _⟩
  | count + 1, forked, after, holds, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    obtain ⟨nextHolds, first⟩ := advanceSlotAcross_invariant holds nextOk
    obtain ⟨afterHolds, second⟩ := advanceSlotsAcross_invariant nextHolds rest
    exact ⟨afterHolds, UInt64.le_trans first second⟩

/-- Advancing to a later slot, with the upgrades on the way, keeps the invariant.

The finalized epoch does not decrease. -/
theorem processSlotsAcross_invariant {forked after : ForkedBeaconState preset} {slot : Slot}
    (holds : Invariant forked.state)
    (computed : processSlotsAcross config checks forked slot = .ok after) :
    Invariant after.state ∧
      forked.state.finalizedCheckpoint.epoch ≤ after.state.finalizedCheckpoint.epoch := by
  simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, advanced⟩ := computed
  exact advanceSlotsAcross_invariant holds advanced

/-- Each valid block keeps the invariant, from a state that may be of an earlier fork.

The upgrades on the way to the slot of the block keep it too.

The finalized epoch never decreases. -/
theorem stateTransitionAcross_invariant {fork : Fork} {engine : ExecutionEngine preset fork}
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork} (holds : Invariant forked.state)
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    Invariant after ∧ forked.state.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch := by
  obtain ⟨advanced, slotsOk, applied⟩ := stateTransitionAcross_ok computed
  obtain ⟨advancedHolds, first⟩ := processSlotsAcross_invariant holds slotsOk
  obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
  have blockOk := run.processedOk
  have frame := frame_processBlock blockOk
  refine ⟨frame.invariant advancedHolds, ?_⟩
  rw [frame.finalized]
  exact first

/-! ## Every upgrade due at a slot -/

/-- When the upgrades succeed, no upgrade is due at the state they reach. -/
theorem processUpgrades_upgradeDue {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    upgradeDue config after = false := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked _ more =>
    obtain ⟨next, _, rest⟩ := bind_ok_iff.mp computed
    exact more next rest
  | case2 forked notDue =>
    cases computed
    simpa using notDue

/--
Consider upgrades that succeed at the first slot of an epoch.

The next fork of the state they reach does not start at that epoch.

So the upgrades do not stop early when several forks share the epoch.
-/
theorem processUpgrades_nextFork_ne {forked after : ForkedBeaconState preset} {next : Fork}
    {epoch : Epoch} (computed : processUpgrades config checks forked = .ok after)
    (scheduled : config.nextFork after.fork = some (next, epoch))
    (first : forked.state.slot % preset.SLOTS_PER_EPOCH = 0) :
    computeEpochAtSlot preset forked.state.slot ≠ epoch := by
  have done := processUpgrades_upgradeDue computed
  simpa [upgradeDue, scheduled, processUpgrades_slot computed, first] using done

/-- Successful upgrades leave the state unchanged if the fork does not advance.

The same holds from Fulu when the result is before Gloas. -/
theorem processUpgrades_eq_of_window {z z' : ForkedBeaconState preset}
    (ok : processUpgrades config checks z = .ok z')
    (stable : z'.fork ≤ z.fork ∨ (.fusaka ≤ z.fork ∧ z'.fork < .glamsterdam)) : z' = z := by
  rcases stable with fixed | ⟨fulu, early⟩
  · exact processUpgrades_eq_of_fork_le ok fixed
  · have stays : z'.fork ≤ z.fork := by
      rw [processUpgrades] at ok
      split at ok
      · obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
        have later := processUpgrades_fork_le rest
        have reached : Fork.glamsterdam ≤ next.val.fork := by
          obtain ⟨fork, state⟩ := z
          cases fork <;> dsimp only at fulu <;>
            first
              | exact absurd fulu (by decide)
              | (simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
                  throwThe, MonadExceptOf.throw, reduceCtorEq] at nextOk
                 first
                   | done
                   | (obtain ⟨_, -, rfl⟩ := nextOk; exact Nat.le_refl _)
                   | (obtain ⟨_, -, rfl⟩ := nextOk
                      exact Nat.le_of_lt (by decide : Fork.glamsterdam < Fork.hegota))
                   | (obtain ⟨_, -, rfl⟩ := nextOk
                      exact Nat.le_of_lt (by decide : Fork.glamsterdam < Fork.izar))
                   | (obtain ⟨_, -, rfl⟩ := nextOk
                      exact Nat.le_of_lt (by decide : Fork.glamsterdam < Fork.pq)))
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans reached later) early) (Nat.lt_irrefl _)
      · cases ok
        exact Nat.le_refl _
    exact processUpgrades_eq_of_fork_le ok stays
end EthLib.Consensus
