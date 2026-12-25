module

public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Consensus.Proofs.Transition.LegacyDeposits
public import EthLib.Consensus.Proofs.Transition.Upgrade
public import EthLib.Consensus.Transition.ForkBoundary
import EthLib.Base.Proofs.FilterM
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.IzarThresholds
import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: the state transition across a fork boundary

An upgrade moves the state to the next consensus fork of the fork schedule.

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

/-- An upgrade moves the state to the next consensus fork of the fork schedule. -/
theorem upgradeNext_fork {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    (config.nextConsensusFork pre.fork).map Prod.fst = some post.val.fork := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed <;>
    (obtain ⟨_, -, rfl⟩ := computed; rfl)

/-- An upgrade moves the state to a consensus fork. -/
theorem upgradeNext_consensus {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    post.val.fork.consensus = post.val.fork := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  all_goals
    obtain ⟨_, _, rfl⟩ := computed
    rfl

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
    (before : ∀ next ∈ config.nextConsensusFork forked.fork,
      forked.state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    upgradeDue config forked = false := by
  unfold upgradeDue
  cases scheduled : config.nextConsensusFork forked.fork with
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
    (before : ∀ next ∈ config.nextConsensusFork fork,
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
    (before : ∀ next ∈ config.nextConsensusFork fork,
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

/-- Some count of slots with their upgrades keeps a relation that each such slot keeps. -/
theorem relation_of_advanceSlotsAcross
    (R : ForkedBeaconState preset → ForkedBeaconState preset → Prop) (refl : ∀ s, R s s)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    (slot : ∀ {s t : ForkedBeaconState preset}, advanceSlotAcross config checks s = .ok t →
      R s t) :
    ∀ {count : Nat} {forked after : ForkedBeaconState preset},
      advanceSlotsAcross config checks count forked = .ok after → R forked after
  | 0, forked, after, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ refl forked
  | count + 1, forked, after, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    exact trans (slot nextOk) (relation_of_advanceSlotsAcross R refl trans slot rest)

/-- Some count of slots with their upgrades keeps a property that each such slot keeps. -/
theorem invariant_of_advanceSlotsAcross (P : ForkedBeaconState preset → Prop)
    (slot : ∀ {s t : ForkedBeaconState preset}, P s → advanceSlotAcross config checks s = .ok t →
      P t)
    {count : Nat} {forked after : ForkedBeaconState preset} (holds : P forked)
    (computed : advanceSlotsAcross config checks count forked = .ok after) : P after :=
  relation_of_advanceSlotsAcross (fun s t => P s → P t) (fun _ => id) (fun one two => two ∘ one)
    (fun ok held => slot held ok) computed holds

/-- Moving across forks gives a state exactly when the slot is later and the slot steps give it. -/
theorem processSlotsAcross_ok_iff {forked after : ForkedBeaconState preset} {slot : Slot} :
    processSlotsAcross config checks forked slot = .ok after ↔
      forked.state.slot < slot ∧
        advanceSlotsAcross config checks (slot.toNat - forked.state.slot.toNat) forked =
          .ok after := by
  simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff]
  exact ⟨fun ⟨_, later, advanced⟩ => ⟨later, advanced⟩,
    fun ⟨later, advanced⟩ => ⟨(), later, advanced⟩⟩

/-- A valid block ran on the state of its own fork, advanced to its slot. -/
theorem stateTransitionAcross_ok {fork : Fork} {engine : ExecutionEngine preset fork}
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} {after : BeaconState preset fork}
    -- The transition across fork boundaries applies the block to `forked` and gives `after`.
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    -- The slots up to the slot of the block, with their upgrades, reach a state at its fork.
    ∃ advanced, processSlotsAcross config checks forked signed.message.slot =
        .ok ⟨fork, advanced⟩ ∧
      -- The block applies to that state and gives `after`.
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
    (before : ∀ next ∈ config.nextConsensusFork fork,
      signed.message.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    stateTransitionAcross config checks engine ⟨fork, state⟩ signed validateResult =
      stateTransition config checks engine state signed validateResult := by
  unfold stateTransitionAcross stateTransition
  rw [processSlotsAcross_of_before before]
  cases processSlots config checks state signed.message.slot <;>
    simp [bind, Except.bind, Except.map, consensus]

/-! ## The invariant across fork boundaries -/

open IzarUpgrade

/-- The transfers of the consolidations change only the balances, and keep their count. -/
theorem processConsolidations_fields {pre : BeaconState preset .hegota} {epoch : Epoch}
    {party : BeaconState preset .pq → ValidatorIndex → Except AccessorError ConsolidationParty}
    {cap : BeaconState preset .pq → ValidatorIndex → Except AccessorError Gwei}
    {s t : BeaconState preset .pq} (ok : processConsolidations pre epoch party cap s = .ok t) :
    t = { s with balances := t.balances } ∧ t.balances.data.size = s.balances.data.size := by
  unfold processConsolidations at ok
  obtain ⟨_, -, fold⟩ := bind_ok_iff.mp ok
  unfold processConsolidationsWith at fold
  refine foldlM_ok_invariant (fun a : BeaconState preset .pq =>
    a = { s with balances := a.balances } ∧ a.balances.data.size = s.balances.data.size)
    ?_ ⟨rfl, rfl⟩ fold
  rintro a ⟨source, target⟩ b ⟨same, size⟩ step
  have swap : ∀ bs, { a with balances := bs } = { s with balances := bs } := by
    intro bs
    rw [same]
  simp only [bind_ok_iff] at step
  obtain ⟨_, -, _, -, applied⟩ := step
  split at applied
  · simp only [applyConsolidation, bind_ok_iff] at applied
    obtain ⟨_, -, _, -, _, -, _, -, _, lowered, raised⟩ := applied
    obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
    obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨swap _, by simp [BeaconState.putBalance, size]⟩
  · cases applied
    exact ⟨same, size⟩

/-- The transfers of the consolidations keep the sum of the balances.

Each moves at most the balance of its source, and the target gains what the source loses. -/
theorem processConsolidations_balanceSum {pre : BeaconState preset .hegota} {epoch : Epoch}
    {party : BeaconState preset .pq → ValidatorIndex → Except AccessorError ConsolidationParty}
    {cap : BeaconState preset .pq → ValidatorIndex → Except AccessorError Gwei}
    {s t : BeaconState preset .pq} (ok : processConsolidations pre epoch party cap s = .ok t) :
    balanceSum t = balanceSum s := by
  unfold processConsolidations at ok
  obtain ⟨_, -, fold⟩ := bind_ok_iff.mp ok
  unfold processConsolidationsWith at fold
  refine foldlM_ok_invariant (fun a : BeaconState preset .pq => balanceSum a = balanceSum s)
    ?_ rfl fold
  rintro a ⟨source, target⟩ b held step
  simp only [bind_ok_iff] at step
  obtain ⟨_, -, _, -, applied⟩ := step
  split at applied
  · simp only [applyConsolidation, bind_ok_iff] at applied
    obtain ⟨limit, -, held', -, balance, read, pending, -, lowered, lowerOk, raised⟩ := applied
    have le : (min (Uint64.saturatingSub limit held')
        (Uint64.saturatingSub balance pending)) ≤ balance := by
      refine UInt64.le_trans (Std.min_le_right) ?_
      rw [UInt64.le_iff_toNat_le, Uint64.toNat_saturatingSub]
      omega
    have down := balanceSum_decreaseBalance read le lowerOk
    have up := balanceSum_increaseBalance raised
    omega
  · cases applied
    exact held

private theorem filtered_partials {xs ys : Array PendingPartialWithdrawal}
    {test : PendingPartialWithdrawal → Except TransitionError Bool}
    (ok : xs.filterM test = .ok ys) : ∀ w ∈ ys, w ∈ xs := by
  rw [← Array.toArray_toList (xs := xs), List.filterM_toArray] at ok
  obtain ⟨_, filtered, rfl⟩ := map_ok_iff.mp ok
  intro w member
  exact Array.mem_toList_iff.mp (mem_of_filterM_ok filtered (by simpa using member))

private theorem builders_size {pre : BeaconState preset .hegota} {bs ps ws}
    (ok : buildersAndPayments pre = .ok (bs, ps, ws)) :
    bs.data.size = (pre.builders (by decide)).data.size := by
  unfold buildersAndPayments at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨_, _⟩, -, result⟩ := bind_ok_iff.mp ok
  cases result
  simp only [Array.size_map]

private theorem min_le_max_of_le {a b c d : Epoch} (le : b ≤ d) : min a b ≤ max c d := by
  simp only [UInt64.le_iff_toNat_le, UInt64.min_def, UInt64.max_def] at le ⊢
  split <;> split <;> omega

private theorem exit_fields {pre : BeaconState preset .hegota} {vs : Array IzarValidator}
    {epoch delay : Epoch} {out : Array Validator}
    (converted : upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
      LegacyKeccak.computeLegacyVrfRoot
      (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre = .ok vs)
    (exits : initiateLegacyValidatorExits legacy epoch delay pre.validators.data (vs.map record) =
      .ok out) :
    out.size = pre.validators.data.size ∧
      ∀ (i : Nat) (hi : i < out.size) (ho : i < pre.validators.data.size) (hv : i < vs.size),
        out[i].slashed = pre.validators.data[i].slashed ∧
        out[i].effectiveBalance = pre.validators.data[i].effectiveBalance ∧
        out[i].maxEffectiveBalance = vs[i].maxEffectiveBalance ∧
        (ExitsOrdered pre → out[i].exitEpoch ≤ out[i].withdrawableEpoch) := by
  unfold initiateLegacyValidatorExits at exits
  obtain ⟨date, add, written⟩ := bind_ok_iff.mp exits
  have sum := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp add)).2
  have later : epoch ≤ date := UInt64.le_iff_toNat_le.mpr (by omega)
  obtain ⟨size, each⟩ := legacyValidatorExitsWith_ok_iff.mp written
  refine ⟨by rw [size, Array.size_map, upgradeValidatorsToIzar_size converted], ?_⟩
  intro i hi ho hv
  obtain ⟨old, found, keep, changeIt⟩ := each i (by omega)
  rw [Array.getElem?_eq_getElem ho, Option.some.injEq] at found
  subst old
  obtain ⟨-, -, bal, flag, -, -, exit, withdraw⟩ := upgradeValidatorsToIzar_fields converted
    (Array.getElem?_eq_getElem ho) (Array.getElem?_eq_getElem hv)
  have ordered : ExitsOrdered pre → vs[i].exitEpoch ≤ vs[i].withdrawableEpoch := by
    rw [exit, withdraw]
    exact fun h => h _ (Array.getElem_mem ho)
  have index : i < (vs.map record).size := by omega
  cases h : legacy pre.validators.data[i] (vs.map record)[i] with
  | false =>
    rw [keep h, Array.getElem_map]
    exact ⟨flag, bal, rfl, ordered⟩
  | true =>
    rw [changeIt h, Array.getElem_map]
    unfold legacyValidatorExit
    split
    · exact ⟨flag, bal, rfl, ordered⟩
    split
    · exact ⟨flag, bal, rfl, ordered⟩
    split
    · exact ⟨flag, bal, rfl, fun _ => later⟩
    · exact ⟨flag, bal, rfl, fun _ => min_le_max_of_le later⟩

private theorem updated_flags {s t : BeaconState preset .pq}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : Nat) :
    slashedFlagAt t i = slashedFlagAt s i := by
  unfold slashedFlagAt
  have size := (sameSizes_processEffectiveBalanceUpdates ok).1
  by_cases hi : i < s.validators.data.size
  · obtain ⟨_, _, _, _, -, found, -⟩ := (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok
      ok).2 i _ (Array.getElem?_eq_getElem hi)
    rw [found, Array.getElem?_eq_getElem hi]
    rfl
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- The fields of the final state that an upgrade frame reads, apart from the registry. -/
private structure Carried (config : Config) (pre : BeaconState preset .hegota)
    (after : BeaconState preset .pq) : Prop where
  slot : after.slot = pre.slot
  finalized : after.finalizedCheckpoint = pre.finalizedCheckpoint
  previousJustified : after.previousJustifiedCheckpoint = pre.previousJustifiedCheckpoint
  currentJustified : after.currentJustifiedCheckpoint = pre.currentJustifiedCheckpoint
  justificationBits : after.justificationBits = pre.justificationBits
  blockRoots : after.blockRoots = pre.blockRoots
  genesisValidatorsRoot : after.genesisValidatorsRoot = pre.genesisValidatorsRoot
  forkVersions : after.forkVersions =
    ⟨pre.forkVersions.currentVersion, config.IZAR_FORK_VERSION, getCurrentEpoch pre⟩
  flags : ∀ current, (recentParticipation after (by decide) current).data =
    (recentParticipation pre (by decide) current).data
  sweepStart : after.nextWithdrawalValidatorIndex (by decide) =
    pre.nextWithdrawalValidatorIndex (by decide)
  builderSweepStart : after.nextWithdrawalBuilderIndex (by decide) =
    pre.nextWithdrawalBuilderIndex (by decide)
  builders : (after.builders (by decide)).data.size = (pre.builders (by decide)).data.size
  pendingDeposits : (after.pendingDeposits (by decide)).data = #[]

/-- The first state holds the new registry and the old balances, with an empty ring. -/
private theorem initial_carried {pre : BeaconState preset .hegota} {validators : Array Validator}
    {builders : Builders .pq} {start : BeaconState preset .pq}
    (size : builders.data.size = (pre.builders (by decide)).data.size)
    (built : initial config pre validators builders = .ok start) :
    Carried config pre start ∧ start.validators.data = validators ∧
      start.balances.data = pre.balances.data ∧
      start.attestingSets (by decide) = Vector.replicate _ default := by
  unfold initial at built
  dsimp only at built
  split at built
  · cases built
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun current => by cases current <;> rfl,
      rfl, rfl, size, rfl⟩, rfl, rfl, rfl⟩
  · cases built

/-- The state after the exits is an upgrade frame of the old state.

It has one validator for each old one.

Each keeps its slashed flag, its effective balance and the order of its exit and withdrawal. -/
private theorem exited_frame {pre : BeaconState preset .hegota} {s : BeaconState preset .pq}
    -- The state `s` keeps the slot, the checkpoints and the roots of `pre`.
    (carried : Carried config pre s)
    -- It has one validator for each old one.
    (size : s.validators.data.size = pre.validators.data.size)
    -- It has one balance for each old one.
    (count : s.balances.data.size = pre.balances.data.size)
    -- Each of its queued partial withdrawals was queued in `pre`.
    (partials : ∀ w ∈ (s.pendingPartialWithdrawals (by decide)).data,
      w ∈ (pre.pendingPartialWithdrawals (by decide)).data)
    -- Each validator keeps its slashed flag and its effective balance.
    (same : ∀ (i : Nat) (hi : i < s.validators.data.size) (ho : i < pre.validators.data.size),
      s.validators.data[i].slashed = pre.validators.data[i].slashed ∧
      s.validators.data[i].effectiveBalance = pre.validators.data[i].effectiveBalance ∧
      -- With ordered exits in `pre`, it exits no later than it can withdraw.
      (ExitsOrdered pre →
        s.validators.data[i].exitEpoch ≤ s.validators.data[i].withdrawableEpoch))
    -- With aligned caps, the stored maxima of `s` are aligned, and then `s` frames `pre`.
    (stored : MaxEffectiveBalancesAligned preset → IzarAlignment preset .pq →
      RegistryAligned pre → StoredCapsAligned s) : UpgradeFrame config pre s where
  forward := by decide
  slot := carried.slot
  finalized := carried.finalized
  previousJustified := carried.previousJustified
  currentJustified := carried.currentJustified
  justificationBits := carried.justificationBits
  blockRoots := carried.blockRoots
  genesisValidatorsRoot := carried.genesisValidatorsRoot
  previousVersion := by rw [carried.forkVersions]
  currentVersion := by rw [carried.forkVersions]; rfl
  registryGrows := Nat.le_of_eq size.symm
  -- The upgrade rewrites every key field, so it keeps no prefix of the keys.
  pubkeysPrefix early := absurd early (by decide)
  pubkeysDistinct early := absurd early (by decide)
  balancesMatch holds := count.trans (holds.trans size.symm)
  exitsOrdered holds v member := by
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
    exact (same i hi (size ▸ hi)).2.2 holds
  aligned caps params holds :=
    ⟨fun v member => by
      obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
      rw [(same i hi (size ▸ hi)).2.1]
      exact holds.1 _ (Array.getElem_mem _), fun _ => stored caps params holds⟩
  flags _ current position flagged := by
    obtain ⟨flags, found, set⟩ := flagged
    exact ⟨flags, by rw [← carried.flags current]; exact found, set⟩
  slashed i := .inl (by
    unfold slashedFlagAt
    by_cases hi : i < s.validators.data.size
    · have ho : i < pre.validators.data.size := size ▸ hi
      rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem ho]
      exact congrArg some (same i hi ho).1
    · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)])
  sweepStartInside holds _ := by
    rw [carried.sweepStart, size]
    exact holds (by decide)
  builderSweepStartInside holds _ := by
    rw [carried.builderSweepStart, carried.builders]
    exact holds (by decide)
  partialWithdrawalsInside holds _ w member := by
    rw [size]
    exact holds (by decide) w (partials w member)
  registryIndexable holds := by
    unfold BeaconState.RegistryIndexable at holds ⊢
    rw [size]
    exact holds

private def AttestingSetsCall (config : Config) (after : BeaconState preset .pq) : Prop :=
  ∃ p q : BeaconState preset .pq, upgradeAttestingSets config p = .ok q ∧
    p.attestingSets (by decide) = Vector.replicate _ default ∧
    after = { q with proposerLookahead := after.proposerLookahead, ptcWindow := after.ptcWindow }

/-- What the direct upgrade does, up to its draws.

It exits validators in place, applies the leftover deposits, and updates the effective balances. -/
private theorem direct_upgrade_fields {pre : BeaconState preset .hegota}
    -- The direct upgrade from Heze takes `pre` to `after`.
    {after : BeaconState preset .pq} (computed : upgradeToIzar1880 config pre = .ok after) :
    -- The exits give a state `exited` at the slot of `pre`.
    ∃ exited applied updated : BeaconState preset .pq, exited.slot = pre.slot ∧
      -- It has one validator for each old one.
      exited.validators.data.size = pre.validators.data.size ∧
      -- Each old validator keeps its effective balance.
      (∀ i, i < pre.validators.data.size →
        (exited.validators.data[i]?.map (·.effectiveBalance)) =
          (pre.validators.data[i]?.map (·.effectiveBalance))) ∧
      -- It has one balance for each old one, and the balances sum as before.
      exited.balances.data.size = pre.balances.data.size ∧
      balanceSum exited = balanceSum pre ∧
      -- The leftover deposits then give `applied`.
      processLegacyDeposits config pre exited = .ok applied ∧
      -- The update of the effective balances then gives `updated`.
      processEffectiveBalanceUpdates applied = .ok updated ∧
      -- The state `after` has the validators of `updated` and the balances of `applied`.
      after.validators = updated.validators ∧ after.balances = applied.balances ∧
      -- It frames `pre`, draws its attesting sets, and has the fork versions of Izar.
      UpgradeFrame config pre after ∧ AttestingSetsCall config after ∧ after.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.IZAR_FORK_VERSION, getCurrentEpoch pre⟩ ∧
      -- Each old validator keeps its participation flags, and a new one starts with none.
      (∀ current, Appended pre.validators.data.size after.validators.data.size
        (recentParticipation pre (by decide) current).data
        (recentParticipation after (by decide) current).data) ∧
      -- The queue of pending deposits of `after` is empty.
      (after.pendingDeposits (by decide)).data = #[] := by
  unfold upgradeToIzar1880 at computed
  obtain ⟨epoch, -, ok⟩ := bind_ok_iff.mp computed
  obtain ⟨vs, converted, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨builders, payments, withdrawals⟩, paid, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨start, built, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨moved, transfers, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨partials, filtered, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨out, exits, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨applied, leftovers, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨updated, balances, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, drawn, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, result⟩ := bind_ok_iff.mp ok
  cases result
  obtain ⟨first, registry, amounts, empty⟩ := initial_carried (builders_size paid) built
  -- The transfers change only the balances, and keep their count.
  have sum := processConsolidations_balanceSum (liftAccessor_ok.mp transfers)
  obtain ⟨transferred, count⟩ := processConsolidations_fields (liftAccessor_ok.mp transfers)
  have carried : Carried config pre moved := by
    rw [transferred]
    exact ⟨first.slot, first.finalized, first.previousJustified, first.currentJustified,
      first.justificationBits, first.blockRoots, first.genesisValidatorsRoot, first.forkVersions,
      first.flags, first.sweepStart, first.builderSweepStart, first.builders,
      first.pendingDeposits⟩
  have converts : moved.validators.data = vs.map record := by
    rw [transferred]
    exact registry
  have ring : moved.attestingSets (by decide) = Vector.replicate _ default := by
    rw [transferred]
    exact empty
  replace exits := liftAccessor_ok.mp exits
  rw [converts] at exits
  obtain ⟨size, each⟩ := exit_fields converted exits
  have converted_size := upgradeValidatorsToIzar_size converted
  have sizes := count.trans (congrArg Array.size amounts)
  let exited : BeaconState preset .pq := { moved with
    validators := .ofData out
      (Serialization.Ssz.withinBound_forkLimit_none fun h => absurd h (by decide))
    pendingPartialWithdrawals := fun _ => ⟨partials,
      Serialization.Ssz.withinBound_forkLimit_none fun h => absurd h (by decide)⟩ }
  have frame := exited_frame (config := config) (pre := pre) (s := exited)
    ⟨carried.slot, carried.finalized, carried.previousJustified, carried.currentJustified,
      carried.justificationBits, carried.blockRoots, carried.genesisValidatorsRoot,
      carried.forkVersions, carried.flags, carried.sweepStart, carried.builderSweepStart,
      carried.builders, carried.pendingDeposits⟩
    size sizes (filtered_partials filtered)
    (fun i inside before =>
      have kept := each i inside before (by omega)
      ⟨kept.1, kept.2.1, kept.2.2.2⟩)
    (fun caps params holds v member => by
      obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem (show v ∈ out from member)
      rw [(each i inside (by omega) (by omega)).2.2.1]
      exact upgradeValidatorsToIzar_thresholdsAligned (params (by decide)).1 caps holds.1
        converted _ (Array.getElem_mem _))
  -- The leftover deposits write only the lists with one entry for each validator.
  have appended := processLegacyDeposits_frame leftovers
  have fresh : updated.attestingSets = moved.attestingSets := by
    rw [processEffectiveBalanceUpdates_frame balances, appended.rest]
  -- The last steps write the ring, the payments and the two lookaheads.
  have drawnFrame := upgradeAttestingSets_frame (liftAccessor_ok.mp drawn)
  have versions : updated.forkVersions = moved.forkVersions := by
    rw [processEffectiveBalanceUpdates_frame balances, appended.rest]
  have updatedSize := (sameSizes_processEffectiveBalanceUpdates balances).1
  have flags (current : Bool) : Appended pre.validators.data.size updated.validators.data.size
      (recentParticipation pre (by decide) current).data
      (recentParticipation updated (by decide) current).data := by
    rw [← carried.flags current, updatedSize, ← size, processEffectiveBalanceUpdates_frame balances]
    cases current
    · exact appended.previous
    · exact appended.current
  refine ⟨exited, applied, updated, carried.slot, size, fun i inside => ?_, sizes, ?_, leftovers,
    balances, ?_, ?_, ?_, ⟨_, sets, liftAccessor_ok.mp drawn, (congrFun fresh _).trans ring, rfl⟩,
    ?_, fun current => ?_, ?_⟩
  · have hi : i < out.size := by omega
    have keep := (each i hi inside (by omega)).2.1
    simp only [exited]
    simp only [Serialization.Ssz.RootedForkList.data_ofData, Array.getElem?_eq_getElem hi,
      Array.getElem?_eq_getElem inside, Option.map_some, keep]
  · unfold balanceSum at sum ⊢
    rw [amounts] at sum
    exact sum
  · rw [drawnFrame]
  · rw [drawnFrame]
    dsimp only
    rw [processEffectiveBalanceUpdates_frame balances]
  · rw [drawnFrame]
    exact ((frame.trans_blockFrame (frame_processLegacyDeposits leftovers).toBlockFrame
      appended.slashed).trans_blockFrame
        (frame_processEffectiveBalanceUpdates balances).toBlockFrame
          fun i => .inl (updated_flags balances i)).trans_blockFrame
            (BlockFrame.of_validators ⟨rfl, rfl⟩) fun _ => .inl rfl
  · rw [drawnFrame]
    exact versions.trans carried.forkVersions
  · rw [drawnFrame]
    cases current
    · exact flags false
    · exact flags true
  · rw [drawnFrame]
    dsimp only
    rw [processEffectiveBalanceUpdates_frame balances, appended.rest]
    exact carried.pendingDeposits

/-- The upgrade starts with an empty ring. Only the two lookaheads change after it fills it. -/
theorem upgradeToIzar1880_attestingSets {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToIzar1880 config pre = .ok after) :
    ∃ p q : BeaconState preset .pq, upgradeAttestingSets config p = .ok q ∧
      p.attestingSets (by decide) = Vector.replicate _ default ∧
      after = { q with proposerLookahead := after.proposerLookahead,
                       ptcWindow := after.ptcWindow } := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, sets, -⟩ := direct_upgrade_fields computed
  exact sets

/-- The fork version moves to Izar at the epoch of the upgrade, and the old one becomes previous. -/
theorem upgradeToIzar1880_forkVersions {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToIzar1880 config pre = .ok after) :
    after.forkVersions =
      ⟨pre.forkVersions.currentVersion, config.IZAR_FORK_VERSION, getCurrentEpoch pre⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, versions, -⟩ := direct_upgrade_fields computed
  exact versions

/-- The upgrade keeps the participation flags of each old validator.

A validator of a leftover deposit starts with no flag. -/
theorem upgradeToIzar1880_participation {pre : BeaconState preset .hegota}
    -- The direct upgrade from Heze takes `pre` to `after`.
    {after : BeaconState preset .pq} (computed : upgradeToIzar1880 config pre = .ok after) :
    -- The flags of the previous epoch stay for each old validator, and a new one starts with none.
    Appended pre.validators.data.size after.validators.data.size
        (pre.previousEpochParticipation (by decide)).data
        (after.previousEpochParticipation (by decide)).data ∧
      -- So do the flags of the current epoch.
      Appended pre.validators.data.size after.validators.data.size
        (pre.currentEpochParticipation (by decide)).data
        (after.currentEpochParticipation (by decide)).data := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, flags, -⟩ := direct_upgrade_fields computed
  exact ⟨flags false, flags true⟩

/-- The queue of pending deposits is empty after the upgrade. -/
theorem upgradeToIzar1880_pendingDeposits {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToIzar1880 config pre = .ok after) :
    (after.pendingDeposits (by decide)).data = #[] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, queue⟩ :=
    direct_upgrade_fields computed
  exact queue

/-- The upgrade adds at most one validator for each deposit of the Heze queue. -/
theorem upgradeToIzar1880_validators_size {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToIzar1880 config pre = .ok after) :
    pre.validators.data.size ≤ after.validators.data.size ∧
      after.validators.data.size ≤
        pre.validators.data.size + (pre.pendingDeposits (by decide)).data.size := by
  obtain ⟨_, _, _, -, size, -, -, -, leftovers, updates, registry, -, -⟩ :=
    direct_upgrade_fields computed
  have := (sameSizes_processEffectiveBalanceUpdates updates).1
  have := (processLegacyDeposits_frame leftovers).size_le
  have := processLegacyDeposits_size_le leftovers
  rw [registry]
  omega

/-- Each validator that the upgrade adds is that of a leftover deposit.

It has exited at the upgrade epoch, and the upgrade may set its effective balance again. -/
theorem upgradeToIzar1880_new {pre : BeaconState preset .hegota}
    -- The direct upgrade from Heze takes `pre` to `after`.
    {after : BeaconState preset .pq} (computed : upgradeToIzar1880 config pre = .ok after)
    -- The index `i` is past the registry of `pre`.
    {i : Nat} (new : pre.validators.data.size ≤ i) {v : Validator}
    -- The validator at `i` after the upgrade is `v`.
    (found : after.validators.data[i]? = some v) :
    -- It is the validator of a pending deposit `d` of `pre`, withdrawable a delay after the epoch.
    ∃ withdrawable effective, ∃ d ∈ (pre.pendingDeposits (by decide)).data,
      Uint64.addChecked (getCurrentEpoch pre) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
        .ok withdrawable ∧
      -- Its effective balance may have been set again.
      v = { leftoverValidator preset (getCurrentEpoch pre) withdrawable d with
        effectiveBalance := effective } := by
  obtain ⟨exited, applied, updated, slot, size, -, -, -, leftovers, updates, registry, -⟩ :=
    direct_upgrade_fields computed
  have appended := processLegacyDeposits_frame leftovers
  have epoch : getCurrentEpoch exited = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, slot]
  rw [registry] at found
  have inside : i < applied.validators.data.size := by
    rw [← (sameSizes_processEffectiveBalanceUpdates updates).1]
    exact (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨_, effective, _, _, -, written, -⟩ :=
    (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok updates).2 i _
      (Array.getElem?_eq_getElem inside)
  rw [written] at found
  obtain ⟨fresh, eq, shape⟩ := appended.registry
  have member : applied.validators.data[i] ∈ fresh := by
    have read := Array.getElem?_eq_getElem inside
    generalize applied.validators.data[i] = v at read ⊢
    rw [eq, Array.getElem?_append_right (by omega)] at read
    exact Array.mem_of_getElem? read
  obtain ⟨withdrawable, d, queued, delay, same⟩ := shape _ member
  rw [epoch] at delay same
  refine ⟨withdrawable, effective, d, queued, delay, ?_⟩
  rw [← same]
  exact (Option.some.inj found).symm

/-- The update of an effective balance gives at most the old value or the balance. -/
private theorem updated_le_max {inc down up cap old bal : Nat} :
    ConsolidationRounding.updated inc down up cap old bal ≤ max old bal := by
  by_cases moved : bal + down < old ∨ old + up < bal
  · exact Nat.le_trans (ConsolidationRounding.updated_le_balance_of_moved moved)
      (Nat.le_max_right _ _)
  · unfold ConsolidationRounding.updated
    simp only [moved, ↓reduceIte]
    exact Nat.le_max_left _ _

/-- The direct upgrade leaves an effective balance at most its old value or its new balance.

The consolidations move balances and the last update recomputes every effective balance.

So a target can rise to its new balance, and a source can fall. -/
theorem upgradeToIzar1880_effective_le {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToIzar1880 config pre = .ok after)
    (i : Nat) :
    (after.validators.data[i]?.map (·.effectiveBalance.toNat)).getD 0 ≤
      max ((pre.validators.data[i]?.map (·.effectiveBalance.toNat)).getD 0)
        ((after.balances.data[i]?.map (·.toNat)).getD 0) := by
  obtain ⟨exited, applied, updated, -, size, same, -, -, leftovers, updates, registry, kept, -⟩ :=
    direct_upgrade_fields computed
  have appended := processLegacyDeposits_frame leftovers
  obtain ⟨-, each⟩ := IzarEffectiveBalance.processEffectiveBalanceUpdates_ok updates
  rw [registry, kept]
  cases read : applied.validators.data[i]? with
  | none =>
    have := (sameSizes_processEffectiveBalanceUpdates updates).1
    rw [Array.getElem?_eq_none (by have := Array.getElem?_eq_none_iff.mp read; omega)]
    exact Nat.zero_le _
  | some v =>
    obtain ⟨bal, r, down, up, bFound, found, -, -, rEq⟩ := each i v read
    have limit := updated_le_max (inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      (down := down.toNat) (up := up.toNat)
      (cap := (maxEffectiveBalanceAtFork preset .pq v).toNat)
      (old := v.effectiveBalance.toNat) (bal := bal.toNat)
    rw [← rEq] at limit
    simp only [found, bFound, Option.map_some, Option.getD_some]
    refine Nat.le_trans limit (Nat.max_le.mpr ⟨?_, Nat.le_max_right _ _⟩)
    by_cases inside : i < pre.validators.data.size
    · have old := same i inside
      rw [← appended.getElem? (by omega), read, Array.getElem?_eq_getElem inside] at old
      rw [Array.getElem?_eq_getElem inside]
      simp only [Option.map_some, Option.some.injEq] at old
      simp only [Option.map_some, Option.getD_some, old]
      exact Nat.le_max_left _ _
    · obtain ⟨b, holds, le⟩ := appended.funded i (by omega) v read
      rw [bFound] at holds
      cases holds
      exact Nat.le_trans (UInt64.le_iff_toNat_le.mp le) (Nat.le_max_right _ _)

/-- The direct upgrade ends with an effective balance update of a state with the new balances.

The state before the update has the registry of the upgrade, with its exits and new validators.

It has the effective balances of the Heze state, since the consolidations move balances only.

The update keeps the balances, and the later steps keep the registry and the balances. -/
theorem upgradeToIzar1880_update {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    ∃ c after : BeaconState preset .pq, processEffectiveBalanceUpdates c = .ok after ∧
      post.validators = after.validators ∧ post.balances = c.balances ∧
      ∀ i, i < pre.validators.data.size →
        (c.validators.data[i]?.map (·.effectiveBalance.toNat)).getD 0 =
          (pre.validators.data[i]?.map (·.effectiveBalance.toNat)).getD 0 := by
  obtain ⟨exited, applied, updated, -, size, same, -, -, leftovers, updates, registry, kept, -⟩ :=
    direct_upgrade_fields ok
  refine ⟨applied, updated, updates, registry, kept, fun i inside => ?_⟩
  have old := same i inside
  rw [← (processLegacyDeposits_frame leftovers).getElem? (by omega)] at old
  simpa only [Option.map_map, Function.comp_def] using
    congrArg (fun x : Option Gwei => (x.map UInt64.toNat).getD 0) old

/-- **The direct upgrade conserves ether, apart from the leftover deposits that it drops.**

The consolidations move a balance from source to target.

Each leftover deposit goes to the balance of a validator, or is lost.

The updates of the effective balances, the exits and the draws leave the balances as they are. -/
theorem upgradeToIzar1880_balanceSum {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (matched : BalancesMatch pre)
    (ok : upgradeToIzar1880 config pre = .ok post) :
    balanceSum post + pendingAmount
        ((pre.pendingDeposits (by decide)).data.toList.filter (LeftoverLost pre ·)) =
      balanceSum pre + pendingAmount (pre.pendingDeposits (by decide)).data.toList := by
  obtain ⟨exited, applied, updated, -, size, -, count, sum, leftovers, -, -, kept, -⟩ :=
    direct_upgrade_fields ok
  obtain ⟨_, facts⟩ := processLegacyDeposits_applied (count.trans (matched.trans size.symm))
    leftovers
  have ether := facts.ether
  rw [sum] at ether
  rw [← ether, balanceSum, balanceSum, kept]

/-- The validators that the direct upgrade adds are those of leftover deposits, in their order.

Each has the key derived from its deposit, which no validator of the Heze registry held.

No two of these derived keys are the same. -/
theorem upgradeToIzar1880_created {pre : BeaconState preset .hegota}
    -- Each validator of `pre` has one balance.
    {post : BeaconState preset .pq} (matched : BalancesMatch pre)
    -- The direct upgrade from Heze takes `pre` to `post`.
    (ok : upgradeToIzar1880 config pre = .ok post) :
    -- The created validators come from a sublist of the pending deposits of `pre`.
    ∃ created : List PendingDeposit,
      created.Sublist (pre.pendingDeposits (by decide)).data.toList ∧
      -- No validator of `pre` holds the key of a created deposit.
      (∀ d ∈ created, (knownKeys pre)[d.pubkey]? = none) ∧
      -- No two created deposits derive the same key.
      (created.map leftoverKey).Nodup ∧
      -- The validators past the old registry hold the derived keys of these deposits, in order.
      ∀ k v, post.validators.data[pre.validators.data.size + k]? = some v →
        ∃ d, created[k]? = some d ∧ v.pubkey = requestPubkey (leftoverKey d) := by
  obtain ⟨exited, applied, updated, -, size, -, count, -, leftovers, updates, registry, -⟩ :=
    direct_upgrade_fields ok
  obtain ⟨_, facts⟩ := processLegacyDeposits_applied (count.trans (matched.trans size.symm))
    leftovers
  obtain ⟨created, withdrawable, appended, -, sub, unknown, distinct⟩ := facts.registry
  refine ⟨created, sub, fun d member => (unknown d member).1, distinct, fun k v found => ?_⟩
  obtain ⟨-, each⟩ := IzarEffectiveBalance.processEffectiveBalanceUpdates_ok updates
  rw [registry] at found
  cases read : applied.validators.data[pre.validators.data.size + k]? with
  | none =>
    have := (sameSizes_processEffectiveBalanceUpdates updates).1
    rw [Array.getElem?_eq_none
      (by have := Array.getElem?_eq_none_iff.mp read; omega)] at found
    cases found
  | some old =>
    obtain ⟨_, _, _, _, -, same, -⟩ := each _ old read
    rw [same] at found
    cases found
    rw [appended, Array.getElem?_append_right (by omega), size, Nat.add_sub_cancel_left] at read
    simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at read
    obtain ⟨d, inside, rfl⟩ := read
    exact ⟨d, inside, rfl⟩

/-- The complete Izar state has tag `pq`. No intermediate state is exposed. -/
theorem upgradeFrame_upgradeToIzar1880 {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToIzar1880 config pre = .ok after) :
    UpgradeFrame config pre after := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, frame, -⟩ := direct_upgrade_fields computed
  exact frame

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
    refine upgradeFrame_carryFields state _ ?_
    dsimp only
    decide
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
    exact upgradeFrame_upgradeToIzar1880 upgraded
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- Each upgrade before Izar keeps the size of the registry. -/
theorem upgradeNext_validators_size_eq {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t) (early : t.val.fork < .pq) :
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
  · obtain ⟨_, -, rfl⟩ := ok
    exact absurd early (Nat.lt_irrefl _)

/-- Each upgrade adds at most one validator for each pending deposit.

Only the upgrade to Izar adds any. -/
theorem upgradeNext_validators_size_le {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t) :
    t.val.state.validators.data.size ≤ s.state.validators.data.size +
      if electra : .pectra ≤ s.fork then (s.state.pendingDeposits electra).data.size else 0 := by
  by_cases early : t.val.fork < .pq
  · rw [upgradeNext_validators_size_eq ok early]
    exact Nat.le_add_right _ _
  · have izar : .izar ≤ t.val.fork :=
      Nat.le_trans (by decide : Fork.izar ≤ .pq) (Nat.le_of_not_lt early)
    obtain ⟨fork, state⟩ := s
    cases fork <;>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
    all_goals first
      | (obtain ⟨_, upgraded, rfl⟩ := ok
         exact (upgradeToIzar1880_validators_size upgraded).2)
      | (obtain ⟨_, -, rfl⟩ := ok; exact absurd izar (by dsimp only; decide))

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

/-- No upgrade starts at Izar or later. -/
theorem upgradeNext_fork_lt_izar {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) : pre.fork < .izar := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;> first
    | (dsimp only; decide)
    | (simp only [upgradeNext, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at computed)

/-- No successful upgrade starts at or after Izar. -/
theorem upgradeNext_validators_of_izar_le {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (izar : .izar ≤ pre.fork) :
    post.val.state.validators.data = pre.state.validators.data := by
  obtain ⟨fork, state⟩ := pre
  dsimp only at izar
  cases fork <;> try exact absurd izar (by decide)
  all_goals simp only [upgradeNext, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at computed

/-- The only step across the Izar boundary goes directly from Heze to PQ. -/
theorem upgradeNext_eq_pq_of_crossing {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : pre.fork < .izar)
    (late : .izar ≤ post.val.fork) : pre.fork = .hegota ∧ post.val.fork = .pq := by
  -- The schedule alone decides the two forks, whatever the states.
  have scheduled (source target : Fork) (early : source < .izar) (late : .izar ≤ target)
      (next : (config.nextConsensusFork source).map Prod.fst = some target) :
      source = .hegota ∧ target = .pq := by
    cases source <;> try exact absurd early (by decide)
    all_goals
      simp only [Config.nextConsensusFork, Option.map, Option.some.injEq, reduceCtorEq] at next
    all_goals
      subst target
      first | exact ⟨rfl, rfl⟩ | exact absurd late (by decide)
  exact scheduled _ _ early late (upgradeNext_fork computed)

/-- An upgrade that ends at Izar or later ends at PQ, the tag of the complete Izar state. -/
theorem upgradeNext_pq_of_izar_le {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (late : .izar ≤ post.val.fork) :
    .pq ≤ post.val.fork := by
  have scheduled (source target : Fork) (late : .izar ≤ target)
      (next : (config.nextConsensusFork source).map Prod.fst = some target) : .pq ≤ target := by
    cases source
    all_goals
      simp only [Config.nextConsensusFork, Option.map, Option.some.injEq, reduceCtorEq] at next
    all_goals
      subst target
      first | exact Nat.le_refl _ | exact absurd late (by decide)
  exact scheduled _ _ late (upgradeNext_fork computed)

/-- No upgrade ends at the tag `.izar`. -/
theorem upgradeNext_fork_ne_izar {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) : post.val.fork ≠ .izar := by
  intro izar
  have pq := upgradeNext_pq_of_izar_le computed (by rw [izar]; exact Nat.le_refl _)
  rw [izar] at pq
  exact absurd pq (by decide)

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

/-- An upgrade keeps a property of the states from Gloas that each upgrade from Gloas keeps. -/
theorem upgradeNext_fromGloas
    -- A property of the states from Gloas.
    {property : (fork : Base.Fork) → BeaconState preset fork → .glamsterdam ≤ fork → Prop}
    -- The upgrade to Gloas establishes it.
    (toGloas : ∀ {pre : BeaconState preset .fusaka} {post : BeaconState preset .glamsterdam},
      upgradeToGloas config checks pre = .ok post → property _ post (by decide))
    -- The upgrade to Heze keeps it.
    (toHeze : ∀ {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .hegota},
      property _ pre (by decide) → upgradeToHeze config pre = .ok post →
        property _ post (by decide))
    -- The upgrade to Izar keeps it.
    (toIzar : ∀ {pre : BeaconState preset .hegota} {post : BeaconState preset .pq},
      property _ pre (by decide) → upgradeToIzar1880 config pre = .ok post →
        property _ post (by decide))
    -- The state `pre` is of any fork.
    {pre : ForkedBeaconState preset}
    -- The state `post` is of a later fork than `pre`.
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The property holds at `pre` if its fork is Gloas or later.
    (holds : ∀ gloas : .glamsterdam ≤ pre.fork, property _ pre.state gloas)
    -- The next upgrade takes `pre` to `post`.
    (computed : Consensus.upgradeNext config checks pre = .ok post) :
    -- The property holds at `post` if its fork is Gloas or later.
    ∀ gloas : .glamsterdam ≤ post.val.fork, property _ post.val.state gloas := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  -- Only the upgrades to Gloas, Heze and Izar reach a fork that has builders.
  all_goals first
    | (subst computed; intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
    | (obtain ⟨_, upgraded, rfl⟩ := computed
       first
        | (intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
        | exact fun _ => toGloas upgraded
        | exact fun _ => toHeze (holds (Nat.le_refl _)) upgraded
        | exact fun _ => toIzar (holds (show Fork.glamsterdam ≤ Fork.hegota by decide)) upgraded)

/-- The upgrades due at a slot keep a property of the states from Gloas. -/
theorem processUpgrades_fromGloas
    -- A property of the states from Gloas.
    {property : (fork : Base.Fork) → BeaconState preset fork → .glamsterdam ≤ fork → Prop}
    -- The upgrade to Gloas establishes it.
    (toGloas : ∀ {pre : BeaconState preset .fusaka} {post : BeaconState preset .glamsterdam},
      upgradeToGloas config checks pre = .ok post → property _ post (by decide))
    -- The upgrade to Heze keeps it.
    (toHeze : ∀ {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .hegota},
      property _ pre (by decide) → upgradeToHeze config pre = .ok post →
        property _ post (by decide))
    -- The upgrade to Izar keeps it.
    (toIzar : ∀ {pre : BeaconState preset .hegota} {post : BeaconState preset .pq},
      property _ pre (by decide) → upgradeToIzar1880 config pre = .ok post →
        property _ post (by decide))
    {forked after : ForkedBeaconState preset}
    -- The property holds at `forked` if its fork is Gloas or later.
    (holds : ∀ gloas : .glamsterdam ≤ forked.fork, property _ forked.state gloas)
    -- The upgrades due at the slot of `forked` take it to `after`.
    (computed : Consensus.processUpgrades config checks forked = .ok after) :
    -- The property holds at `after` if its fork is Gloas or later.
    ∀ gloas : .glamsterdam ≤ after.fork, property _ after.state gloas :=
  processUpgrades_induction
    (property := fun upgraded => ∀ gloas : .glamsterdam ≤ upgraded.fork,
      property _ upgraded.state gloas)
    (fun held stepOk => upgradeNext_fromGloas toGloas toHeze toIzar held stepOk) holds
    computed

/-- The upgrades due at a slot keep the slot. -/
theorem processUpgrades_slot {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    after.state.slot = forked.state.slot :=
  processUpgrades_induction (property := fun state => state.state.slot = forked.state.slot)
    (fun same stepOk => (upgradeFrame_upgradeNext stepOk).slot.trans same) rfl computed

/-- The upgrades due at a slot before Izar keep the number of validators. -/
theorem processUpgrades_validators_size {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after)
    (within : PqUncrossed forked.fork after.fork) :
    after.state.validators.data.size = forked.state.validators.data.size :=
  processUpgrades_induction_within
    (property := fun upgraded =>
      upgraded.state.validators.data.size = forked.state.validators.data.size)
    (fun same stepOk early => (upgradeNext_validators_size_eq stepOk early).trans same) rfl
    computed within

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
        forked.state.finalizedCheckpoint.epoch ≤ after.state.finalizedCheckpoint.epoch :=
  fun holds computed =>
    relation_of_advanceSlotsAcross (fun s t => Invariant s.state → Invariant t.state ∧
        s.state.finalizedCheckpoint.epoch ≤ t.state.finalizedCheckpoint.epoch)
      (fun _ holds => ⟨holds, UInt64.le_refl _⟩)
      (fun one two holds =>
        let ⟨middleHolds, first⟩ := one holds
        let ⟨lastHolds, second⟩ := two middleHolds
        ⟨lastHolds, UInt64.le_trans first second⟩)
      (fun ok holds => advanceSlotAcross_invariant holds ok) computed holds

/-- Advancing to a later slot, with the upgrades on the way, keeps the invariant.

The finalized epoch does not decrease. -/
theorem processSlotsAcross_invariant {forked after : ForkedBeaconState preset} {slot : Slot}
    (holds : Invariant forked.state)
    (computed : processSlotsAcross config checks forked slot = .ok after) :
    Invariant after.state ∧
      forked.state.finalizedCheckpoint.epoch ≤ after.state.finalizedCheckpoint.epoch :=
  advanceSlotsAcross_invariant holds (processSlotsAcross_ok_iff.mp computed).2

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

/-! ## The age of the finalized epoch -/

/-- A pull-up can finalize the previous epoch, but no checkpoint more recent than that. -/
theorem finalized_pull_bound {state after : BeaconState preset fork} {base : Nat}
    (bound : state.finalizedCheckpoint.epoch.toNat ≤ base ∨
      state.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch state).toNat)
    (pulled : processJustificationAndFinalization state = .ok after) :
    after.finalizedCheckpoint.epoch.toNat ≤ base ∨
      after.finalizedCheckpoint.epoch.toNat + 1 ≤ (getCurrentEpoch state).toNat := by
  rcases processJustificationAndFinalization_ok pulled with rfl | ⟨t, p, c, weighed⟩
  · omega
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, final⟩ :=
      weighJustificationAndFinalization_bits weighed
    rcases final with same | ⟨same, _, gap⟩ | ⟨same, _, gap⟩
    · rw [same]
      omega
    · rw [same]
      rcases gap with gap | ⟨_, gap⟩ <;> omega
    · rw [same]
      rcases gap with gap | ⟨_, gap⟩ <;> omega

/-- A slot keeps the finalized epoch two epochs back, or at most `base`. -/
theorem finalized_advance_bound {state after : BeaconState preset fork} {base : Nat}
    (bound : state.finalizedCheckpoint.epoch.toNat ≤ base ∨
      state.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch state).toNat)
    (advanced : advanceSlot config checks state = .ok after) :
    after.finalizedCheckpoint.epoch.toNat ≤ base ∨
      after.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch after).toNat := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps advanced
  have frame := frame_processSlot run.cachedOk
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · -- Crossing the boundary adds the second epoch of age to the pull-up bound.
    obtain ⟨justified, pulled, rest⟩ := processEpoch_frame epochedOk
    have cachedBound : run.cached.finalizedCheckpoint.epoch.toNat ≤ base ∨
        run.cached.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch run.cached).toNat := by
      simpa only [frame.finalized, getCurrentEpoch, frame.slot] using bound
    have bound' := finalized_pull_bound cachedBound pulled
    have step := nextSlot_epoch_of_boundary run.next_toNat boundary
    rw [rest.toFrame.finalized]
    simp only [getCurrentEpoch_toNat, frame.slot] at bound' ⊢
    omega
  · rw [AdvanceSlotRun.result, same]
    have step := nextSlot_epoch_of_inside run.next_toNat inside
    simp only [getCurrentEpoch_toNat] at bound ⊢
    rw [frame.finalized, step]
    exact bound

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
theorem processUpgrades_nextConsensusFork_ne {forked after : ForkedBeaconState preset} {next : Fork}
    {epoch : Epoch} (computed : processUpgrades config checks forked = .ok after)
    (scheduled : config.nextConsensusFork after.fork = some (next, epoch))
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
                      exact Nat.le_of_lt (by decide : Fork.glamsterdam < Fork.pq)))
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans reached later) early) (Nat.lt_irrefl _)
      · cases ok
        exact Nat.le_refl _
    exact processUpgrades_eq_of_fork_le ok stays
end EthLib.Consensus
