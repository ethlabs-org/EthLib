module

public import EthLib.Consensus.Proofs.Transition.OnForkSchedule
public import EthLib.Consensus.Proofs.Transition.Totality.CandidateDraws
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import EthLib.Consensus.Proofs.Transition.Totality.UpgradeNext

/-!
# Proofs: a run of slots across the upgrade to Izar, through the epochs after it

A run of slots of a chain succeeds across the upgrade to Izar and the epoch ends after it.

Its states keep the facts of the chain (`ChainHolds`), the invariants that each later proof reads.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **A run of slots of a chain succeeds across the upgrade to Izar and the epoch ends after it.**

The upgrade succeeds under `IzarUpgradeIndices` and `IzarUpgradeInputs`.

Its sets give each slot of its epoch and the next a member when the orbit fills the slots.

Each later epoch end draws for an epoch that the upgrade does not cover (spec 196f71028).

Exits and slashings can empty those epochs, so the run carries their candidate floor.

The draws with lists that are not empty end, an assumption about the hash. -/
theorem ChainHolds.processSlotsAcross_exists_ok_of_candidates
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {forked : ForkedBeaconState preset} {slot : Slot}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (later : forked.state.slot < slot)
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (signers : SignersAtEnds config checks forked (slot.toNat - forked.state.slot.toNat))
    -- At a due upgrade from Heze the indices fit and the preset meets three bounds.
    (indices : IzarUpgradeIndices config checks forked (slot.toNat - forked.state.slot.toNat))
    -- There enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks forked (slot.toNat - forked.state.slot.toNat))
    -- At each epoch end, `SLOTS_PER_EPOCH` candidates in the epoch it draws for: liveness.
    (floor : CandidatesFillAtEnds config checks forked (slot.toNat - forked.state.slot.toNat))
    -- The draws end once their lists are not empty: an assumption about the hash.
    (draws : DrawsEndOfCandidates config checks forked (slot.toNat - forked.state.slot.toNat))
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    (pqEpochs : PqEpochsOpen config checks start step budget epochs forked
      (slot.toNat - forked.state.slot.toNat))
    -- Only the states from Izar read the alignment of Izar's largest effective balance.
    (izarAligned : ∀ steps < slot.toNat - forked.state.slot.toNat, ∀ state,
      advanceSlotsAcross config checks steps forked = .ok state → IzarAlignment preset state.fork) :
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      ChainHolds config start step budget startEpoch blocks after.state := by
  -- The longest seed lookahead exceeds the shortest, and an epoch has slots.
  have lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.MAX_SEED_LOOKAHEAD.toNat := by
    have := conditions.run.ring.seedRoom
    omega
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  exact holds.processSlotsAcross_exists_ok conditions fits delays later within signers
    (DrawsEnd.of_candidates lookahead positive orbit floor draws) sized limit
    indices izarInputs pqEpochs izarAligned

/-! ## The candidates after the upgrade, in a run of slots -/

/-- At `offset` epochs after a Heze state, enough validators of the state can still propose.

They are distinct, registered, unslashed and active in that epoch.

`EnoughRegistered` asks the same of the first epochs, up to `MIN_SEED_LOOKAHEAD`. -/
def RegisteredActiveAfter (pre : BeaconState preset .hegota) (offset : Nat) : Prop :=
  let slot := pre.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH
  ∃ indices : List Nat, indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
    ∀ i ∈ indices, ∃ v r, pre.validators.data[i]? = some v ∧ v.slashed = false ∧
      isActiveValidator v (getCurrentEpoch pre + offset.toUInt64) = true ∧
      lastAppliedRegistration slot (pre.validatorPqRegistrations (by decide)).data.toList
        none i = some r ∧ pqKey r.pqData ≠ LegacyKeccak.computeLegacyXmssPubkey v.pubkey.bytes

/-- At each due upgrade to Izar, enough registered validators stay active for three more epochs.

Enough is one validator per slot of an epoch, so 32 on mainnet.

Take `F`, the first epoch of Izar, with `MIN_SEED_LOOKAHEAD = 1` as on mainnet and minimal.

The ends of `F`, `F + 1` and `F + 2` draw proposers for `F + 2`, `F + 3` and `F + 4`.

So the validators must still be active two to four epochs after the upgrade.

This is an assumption: the state transition does not guarantee it.

On a real chain far more validators are expected to meet it.

For example, let every registered validator have an exit booked for `F + 2` before the upgrade.

The upgrade exits the others at `F`, so it succeeds but the end of `F` finds no candidate.

An exit booked for `F + 1` makes the upgrade itself fail, which `EnoughRegistered` rules out.

A run with no due upgrade from Heze meets this premise trivially. -/
def RegisteredActiveAtUpgrade (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true →
        ∀ pre : BeaconState preset .hegota, upgrading = ⟨.hegota, pre⟩ →
          ∀ offset, preset.MIN_SEED_LOOKAHEAD.toNat < offset →
            offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat + 3 → RegisteredActiveAfter pre offset

/-- `SLOTS_PER_EPOCH` positions hold unslashed validators active in `epoch`. -/
private def LiveAt {fork : Fork} (epoch : Epoch) (state : BeaconState preset fork) : Prop :=
  ∃ indices : List Nat, indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
    ∀ i ∈ indices, ∃ w : Validator, state.validators.data[i]? = some w ∧
      isActiveValidator w epoch = true ∧ w.slashed = false

/-- After the upgrade to Izar a registered validator holds the key of its last applied record. -/
private theorem upgradeToIzar_registeredKey {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} {r : ValidatorPQRegistration}
    (found : pre.validators.data[i]? = some v)
    (last : lastAppliedRegistration (pre.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH)
      (pre.validatorPqRegistrations (by decide)).data.toList none i = some r)
    (read : post.validators.data[i]? = some w) : w.xmssPubkey = pqKey r.pqData := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨epoch, -, vs, vsOk, ⟨builders, payments, withdrawals⟩, -, first, firstOk, moved,
    movedOk, pending, -, partials, -, exited, exitedOk, updated, updatedOk, sets, setsOk,
    lookahead, -, window, -, rfl⟩ := ok
  -- The registry starts as the converted records, and the consolidations move only balances.
  have firstEq : first.validators.data = vs.map IzarUpgrade.record := by
    unfold IzarUpgrade.initial at firstOk
    dsimp only at firstOk
    split at firstOk
    · cases firstOk
      rfl
    · cases firstOk
  have movedEq : moved.validators = first.validators := by
    simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at movedOk
    obtain ⟨_, -, folded⟩ := movedOk
    refine foldlM_ok_invariant (fun s => s.validators = first.validators) ?_ rfl folded
    rintro s ⟨source, target⟩ t held step
    simp only [bind_ok_iff] at step
    obtain ⟨_, -, _, -, step⟩ := step
    split at step
    · exact (applyConsolidation_validators step).trans held
    · cases step
      exact held
  simp only [initiateLegacyValidatorExits, bind_ok_iff] at exitedOk
  obtain ⟨_, -, exitedOk⟩ := exitedOk
  obtain ⟨exitedSize, exits⟩ := legacyValidatorExitsWith_ok_iff.mp exitedOk
  change sets.validators.data[i]? = some w at read
  rw [upgradeAttestingSets_frame setsOk] at read
  -- The converted record takes the key of the last applied registration.
  obtain ⟨s, slot, -⟩ := upgradeValidatorsToIzar_getElem? vsOk
  have start : s = pre.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH := by
    unfold computeStartSlotAtEpoch mulChecked at slot
    split at slot <;> cases slot
    rfl
  subst start
  obtain ⟨x, lookup, key, -⟩ := upgradeValidatorsToIzar_registered vsOk slot found last
  have mapped : moved.validators.data[i]? = some (IzarUpgrade.record x) := by
    simp [movedEq, firstEq, lookup]
  obtain ⟨inside, atIndex⟩ := Array.getElem?_eq_some_iff.mp mapped
  -- Neither the legacy exits nor the effective balance updates write a key.
  obtain ⟨old, -, keep, leave⟩ := exits i inside
  have exitInside : i < exited.size := by omega
  obtain ⟨_, balance, _, _, -, written, -⟩ :=
    (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok updatedOk).2 i
      (exited[i]'exitInside) (Array.getElem?_eq_getElem exitInside)
  obtain rfl := Option.some.inj (read.symm.trans written)
  change (exited[i]'exitInside).xmssPubkey = _
  cases test : IzarUpgrade.legacy old moved.validators.data[i] with
  | false =>
    rw [keep test, atIndex]
    exact key
  | true =>
    rw [leave test, atIndex]
    unfold legacyValidatorExit
    repeat' split
    all_goals exact key

/-- The upgrade to Izar keeps the dates and the slashed flag of each registered validator. -/
private theorem upgradeToIzar_liveAt {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {offset : Nat}
    (enough : RegisteredActiveAfter pre offset) :
    LiveAt (getCurrentEpoch pre + offset.toUInt64) post := by
  obtain ⟨indices, nodup, many, each⟩ := enough
  refine ⟨indices, nodup, many, fun i member => ?_⟩
  obtain ⟨v, r, found, clean, live, last, different⟩ := each i member
  have kept := upgradeToIzar1880_validators ok
  have inside : i < post.validators.data.size := by
    rw [kept.2.1]
    exact (Array.getElem?_eq_some_iff.mp found).1
  have read := Array.getElem?_eq_getElem inside
  have key := upgradeToIzar_registeredKey ok found last read
  have notLegacy : IzarUpgrade.legacy v post.validators.data[i] = false := by
    simp [IzarUpgrade.legacy, key, different]
  obtain ⟨slashed, -, activation, exit, -⟩ := kept.2.2 i v _ found read
  simp only [notLegacy, Bool.false_eq_true, ↓reduceIte] at exit
  refine ⟨_, read, ?_, slashed.trans clean⟩
  simpa only [isActiveValidator, activation, exit] using live

/-- The upgrades that a slot passes through, then one more due upgrade, are upgrades it passes. -/
private theorem UpgradesPass.snoc' {first reached : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // reached.fork < post.fork}}
    (pass : UpgradesPass config checks first reached) (due : upgradeDue config reached = true)
    (computed : upgradeNext config checks reached = .ok next) :
    UpgradesPass config checks first next.val := by
  induction pass with
  | refl forked => exact .step due computed (.refl _)
  | step stepDue stepOk rest ih => exact .step stepDue stepOk (ih due computed)

/-- A slot that upgrades to Izar leaves enough validators active at an offset from its epoch. -/
private theorem advanceSlotAcross_liveAt {first after : ForkedBeaconState preset} {offset : Nat}
    (ok : advanceSlotAcross config checks first = .ok after) (early : first.fork ≠ .pq)
    (pq : after.fork = .pq)
    (enough : ∀ advanced, advanceSlot config checks first.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨first.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true →
        ∀ pre : BeaconState preset .hegota, upgrading = ⟨.hegota, pre⟩ →
          RegisteredActiveAfter pre offset) :
    LiveAt (config.IZAR_FORK_EPOCH + offset.toUInt64) after.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have held := processUpgrades_induction_due (forked := ⟨first.fork, advanced⟩)
    (property := fun z =>
      UpgradesPass config checks ⟨first.fork, advanced⟩ z ∧
      (z.fork = .pq → LiveAt (config.IZAR_FORK_EPOCH + offset.toUInt64) z.state))
    (fun {pre post} due ⟨pass, _⟩ stepOk => by
      refine ⟨pass.snoc' due stepOk, fun reached => ?_⟩
      obtain ⟨heze, upgraded, rfl, same, upgradeOk⟩ :=
        upgradeNext_toPq stepOk (by rw [reached]; decide)
      rw [same, ← upgradeDue_izar_epoch due]
      exact upgradeToIzar_liveAt upgradeOk (enough advanced slotOk _ pass due heze rfl))
    ⟨.refl _, fun same => absurd same early⟩ upgrades
  exact held.2 pq

/-- A run of slots splits at any count of slots within it. -/
private theorem advanceSlotsAcross_split :
    ∀ (first : Nat) {second : Nat} {forked after : ForkedBeaconState preset},
      advanceSlotsAcross config checks (first + second) forked = .ok after →
      ∃ middle, advanceSlotsAcross config checks first forked = .ok middle ∧
        advanceSlotsAcross config checks second middle = .ok after
  | 0, _, forked, _, ok => ⟨forked, rfl, by simpa using ok⟩
  | first + 1, second, forked, after, ok => by
    rw [Nat.succ_add] at ok
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨middle, middleOk, restOk⟩ := advanceSlotsAcross_split first rest
    exact ⟨middle, by simp only [advanceSlotsAcross, nextOk, bind, Except.bind]; exact middleOk,
      restOk⟩

/-- A run of slots keeps the slashed flag at each registry position. -/
private theorem slashedFlagAt_advanceSlotsAcross :
    ∀ {count : Nat} {forked after : ForkedBeaconState preset},
      advanceSlotsAcross config checks count forked = .ok after → ∀ i,
        (slashedFlagAt after.state i).getD false = (slashedFlagAt forked.state i).getD false
  | 0, forked, after, ok, i => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    rfl
  | _ + 1, _, _, ok, i => by
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    exact (slashedFlagAt_advanceSlotsAcross rest i).trans (slashedFlagAt_advanceSlotAcross nextOk i)

/-- From PQ, the candidates to propose are at least the distinct live positions of an epoch. -/
private theorem length_le_size_pqProposerCandidates {fork : Fork} {state : BeaconState preset fork}
    (pq : .pq ≤ fork) {epoch : Epoch} {candidates : Array ValidatorIndex}
    (computed : pqProposerCandidates state pq epoch = .ok candidates) {indices : List Nat}
    (nodup : indices.Nodup)
    (each : ∀ i ∈ indices, ∃ v, state.validators.data[i]? = some v ∧
      isActiveValidator v epoch = true ∧ v.slashed = false) :
    indices.length ≤ candidates.size := by
  have members := computed
  simp only [pqProposerCandidates, bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at members
  obtain ⟨values, converted, rfl⟩ := members
  obtain ⟨small, rfl⟩ := mapM_ofNatChecked_eq_ok_iff.mp converted
  simp only [List.size_toArray, List.length_map]
  refine nodup.length_le_of_subset fun i member => ?_
  obtain ⟨v, found, active, unslashed⟩ := each i member
  refine List.mem_filterMap.mpr ⟨(v, i), ?_, ?_⟩
  · exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using found)
  · simp [active, unslashed]

/-- On mainnet the longest seed lookahead, 4, is at least the shortest, 1, plus three. -/
theorem seedLookaheadExits_mainnet :
    Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 3 ≤ Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat := by
  decide

/-- On minimal the longest seed lookahead, 4, is at least the shortest, 1, plus three. -/
theorem seedLookaheadExits_minimal :
    Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 3 ≤ Preset.minimal.MAX_SEED_LOOKAHEAD.toNat := by
  decide

/-- **Without blocks, the candidates fill the slots of the three epochs after the upgrade's own.**

A run of slots from a Heze state before `F`, the first epoch of Izar, to the first slot of `F + 3`.

At the ends of `F`, `F + 1` and `F + 2` it draws for `F + 2`, `F + 3` and `F + 4` (spec 196f71028).

At the upgrade, `RegisteredActiveAtUpgrade` gives enough registered validators for each of them.

The upgrade itself needs them only in `F` and `F + 1` (`EnoughRegistered`).

A slot books an exit after its epoch plus `MAX_SEED_LOOKAHEAD`, after `F + 4` with `exits`.

A slot slashes no validator, so they stay candidates. -/
theorem CandidatesFillAtEnds.of_upgradeToPq {pre : BeaconState preset .hegota}
    (ordered : config.ForkEpochsOrdered)
    (on : OnForkSchedule config (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- An exit that a slot of `F` books lands after `F + 4`.
    (exits : preset.MIN_SEED_LOOKAHEAD.toNat + 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (room : config.IZAR_FORK_EPOCH.toNat + 3 + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 - 1)
    (before : pre.slot.toNat < config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Exits booked before `F` can take effect in `F + 2` to `F + 4`, so this is an assumption.
    (registered : RegisteredActiveAtUpgrade config checks ⟨.hegota, pre⟩
      ((config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat)) :
    CandidatesFillAtEnds config checks ⟨.hegota, pre⟩
      ((config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat) := by
  intro steps below reached reachedOk _ pq candidates computed
  have reachedSlot := advanceSlotsAcross_slot steps reachedOk
  simp only at reachedSlot
  -- The reached state is at Izar, so it is in `F` or later.
  have reachedOn := advanceSlotsAcross_onForkSchedule ordered on reachedOk
  have maximal : ∀ f : Fork, .pq ≤ f → f = .pq := by
    intro f
    cases f <;> decide
  have reachedPq : reached.fork = .pq := maximal _ pq
  -- The first slot of `F`.
  obtain ⟨start, startEq⟩ :
      ∃ start, start = config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat := ⟨_, rfl⟩
  have late : start ≤ reached.state.slot.toNat := by
    rw [startEq]
    have := (Config.forkAtEpoch_eq_pq_iff _).mp (reachedOn.symm.trans reachedPq)
    rw [UInt64.le_iff_toNat_le] at this
    simp only [computeEpochAtSlot, UInt64.toNat_div] at this
    exact (Nat.le_div_iff_mul_le positive).mp this
  -- Split the run at the last Heze slot, `F * P - 1`, and the first slot of `F`.
  have split : steps =
      (start - pre.slot.toNat - 1) + (1 + (steps - (start - pre.slot.toNat))) := by
    omega
  rw [split] at reachedOk
  obtain ⟨last, lastOk, restOk⟩ := advanceSlotsAcross_split _ reachedOk
  obtain ⟨first, stepOk, restOk⟩ := advanceSlotsAcross_split 1 restOk
  have stepOk' : advanceSlotAcross config checks last = .ok first := by
    simpa [advanceSlotsAcross] using stepOk
  have lastSlot := advanceSlotsAcross_slot _ lastOk
  have firstSlot := advanceSlotsAcross_slot _ stepOk
  simp only at lastSlot firstSlot
  -- The last Heze slot is before `F`, and the first slot of `F` is at Izar.
  have lastOn := advanceSlotsAcross_onForkSchedule ordered on lastOk
  have firstOn := advanceSlotsAcross_onForkSchedule ordered lastOn stepOk
  have lastEarly : last.fork ≠ .pq := by
    rw [lastOn, Ne, Config.forkAtEpoch_eq_pq_iff, UInt64.le_iff_toNat_le]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    rw [Nat.le_div_iff_mul_le positive]
    omega
  have firstPq : first.fork = .pq := by
    rw [firstOn, Config.forkAtEpoch_eq_pq_iff, UInt64.le_iff_toNat_le]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    rw [Nat.le_div_iff_mul_le positive]
    omega
  -- Activity up to `F + MAX_SEED_LOOKAHEAD` and the slashed flags stay to the reached state.
  have active := activeKept_of_chainSteps_of_pq (advanceSlotsAcross_chainSteps restOk)
    (by rw [firstPq]; decide)
  have flags := slashedFlagAt_advanceSlotsAcross restOk
  have fixed := activityFixedEpoch_toNat first.state
  have firstAt : first.state.slot.toNat =
      config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    omega
  rw [getCurrentEpoch_toNat, firstAt, Nat.mul_div_cancel _ positive] at fixed
  -- The epoch it draws for is in `F + 2` to `F + 4`.
  have epochNat := getCurrentEpoch_toNat reached.state
  have below' : reached.state.slot.toNat <
      (config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat := by
    omega
  have epochLe : reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      config.IZAR_FORK_EPOCH.toNat + 2 := by
    have := (Nat.div_lt_iff_lt_mul positive).mpr below'
    omega
  have epochGe : config.IZAR_FORK_EPOCH.toNat ≤
      reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
    (Nat.le_div_iff_mul_le positive).mpr (startEq ▸ late)
  have drawNat : (getCurrentEpoch reached.state + preset.MIN_SEED_LOOKAHEAD + 1).toNat =
      reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat +
        preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, epochNat]
    simp only [UInt64.toNat_one]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  -- That epoch is `F` plus an offset that the premise covers.
  obtain ⟨offset, offsetEq⟩ : ∃ offset, offset = reached.state.slot.toNat /
      preset.SLOTS_PER_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 -
        config.IZAR_FORK_EPOCH.toNat := ⟨_, rfl⟩
  have epochEq : getCurrentEpoch reached.state + preset.MIN_SEED_LOOKAHEAD + 1 =
      config.IZAR_FORK_EPOCH + offset.toUInt64 := by
    apply UInt64.toNat_inj.mp
    have small : offset.toUInt64.toNat = offset := Nat.mod_eq_of_lt (by omega)
    rw [drawNat, UInt64.toNat_add, small, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨indices, nodup, many, each⟩ := advanceSlotAcross_liveAt stepOk' lastEarly firstPq
    fun advanced slotOk upgrading pass due pre same =>
      registered _ (by omega) last lastOk advanced slotOk upgrading pass due pre same offset
        (by omega) (by omega)
  rw [← epochEq] at each
  refine Nat.le_trans many
    (length_le_size_pqProposerCandidates pq computed nodup fun i member => ?_)
  obtain ⟨w, found, live, unslashed⟩ := each i member
  have wasActive : isActiveAt first.state
      (getCurrentEpoch reached.state + preset.MIN_SEED_LOOKAHEAD + 1) i = true :=
    isActiveAt_eq_true_iff.mpr ⟨w, found, live⟩
  have kept := active _ (UInt64.le_iff_toNat_le.mpr (by rw [drawNat, fixed]; omega)) i
  rw [wasActive] at kept
  obtain ⟨v, vFound, vActive⟩ := isActiveAt_eq_true_iff.mp kept
  refine ⟨v, vFound, vActive, ?_⟩
  have flag := flags i
  simp only [slashedFlagAt, vFound, found, Option.map_some, Option.getD_some, unslashed] at flag
  exact flag

/-- **A run from a Heze state through the end of `F + 2`, for the first epoch `F` of Izar.**

Each state that it reaches in `F` to `F + 2`, or at the first slot of `F + 3`, is at Izar.

Each keeps the facts of the chain, so the upgrade and the epoch ends of `F` to `F + 2` succeed.

The inputs are those of `ChainHolds.processSlotsAcross_exists_ok_of_candidates`, to `F + 3`.

The run has no blocks, so `registered` gives the candidate floor.

`CandidatesFillAtEnds.of_upgradeToPq` proves it. -/
theorem ChainHolds.processSlotsAcross_upgradeToPq
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {pre : BeaconState preset .hegota}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat)
    (ordered : config.ForkEpochsOrdered)
    (on : OnForkSchedule config (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (holds : ChainHolds config start step budget startEpoch blocks pre)
    -- An exit that a slot of `F` books lands after `F + 4`, as on both presets.
    (exits : preset.MIN_SEED_LOOKAHEAD.toNat + 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The Heze state is before the first slot of `F`, and the chain's epochs reach `F + 3`.
    (before : pre.slot.toNat < config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (within : config.IZAR_FORK_EPOCH.toNat + 3 ≤ startEpoch + epochs)
    -- The inputs, over the slots up to the first slot of `F + 3`.
    (signers : SignersAtEnds config checks ⟨.hegota, pre⟩
      ((config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (indices : IzarUpgradeIndices config checks ⟨.hegota, pre⟩
      ((config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (izarInputs : IzarUpgradeInputs config checks ⟨.hegota, pre⟩
      ((config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    -- Enough registered validators stay active in `F + 2` to `F + 4`.
    (registered : RegisteredActiveAtUpgrade config checks ⟨.hegota, pre⟩
      ((config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (draws : DrawsEndOfCandidates config checks ⟨.hegota, pre⟩
      ((config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (sized : StatesSized config checks ⟨.hegota, pre⟩
      ((config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (pqEpochs : PqEpochsOpen config checks start step budget epochs ⟨.hegota, pre⟩
      ((config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (izarAligned : IzarAlignment preset .pq) :
    ∀ slot : Slot,
      config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat →
      slot.toNat ≤ (config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat →
      ∃ after, processSlotsAcross config checks ⟨.hegota, pre⟩ slot = .ok after ∧
        after.fork = .pq ∧ ChainHolds config start step budget startEpoch blocks after.state := by
  intro slot first last
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  have later : pre.slot < slot := UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- Each input over the longer run holds over the shorter one.
  have shorter : slot.toNat - pre.slot.toNat ≤
      (config.IZAR_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat := by
    omega
  have slotWithin : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := by
    have := (Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) last)
    rw [Nat.mul_div_cancel _ positive] at this
    omega
  -- The run has no blocks, so the candidates of `F + 2` to `F + 4` fill the slots.
  have floor := CandidatesFillAtEnds.of_upgradeToPq (checks := checks) ordered on positive exits
    (by
      have := conditions.run.epochRoom
      have := conditions.run.apart
      omega)
    before registered
  obtain ⟨after, ok, afterHolds⟩ := holds.processSlotsAcross_exists_ok_of_candidates
    (forked := ⟨.hegota, pre⟩) conditions fits delays orbit later slotWithin
    (fun steps lt => signers steps (lt.trans_le shorter))
    (fun steps lt => indices steps (lt.trans_le shorter))
    (fun steps lt => izarInputs steps (lt.trans_le shorter))
    (fun steps lt => floor steps (lt.trans_le shorter))
    (fun steps lt => draws steps (lt.trans_le shorter))
    (fun steps lt => sized steps (lt.trans_le shorter))
    (fun early => absurd (show Fork.hegota < Fork.altair from early) (by decide))
    (fun steps lt => pqEpochs steps (lt.trans_le shorter))
    (fun _ _ _ _ _ => izarAligned (by decide))
  refine ⟨after, ok, ?_, afterHolds⟩
  -- The run stays on the schedule, and its last slot is in `F` or later.
  have scheduled := processSlotsAcross_onForkSchedule ordered on ok
  have reached : after.state.slot = slot := by
    simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at ok
    obtain ⟨_, _, advanced⟩ := ok
    apply UInt64.toNat_inj.mp
    rw [advanceSlotsAcross_slot _ advanced]
    simp only
    omega
  rw [scheduled, Config.forkAtEpoch_eq_pq_iff, reached, UInt64.le_iff_toNat_le]
  simp only [computeEpochAtSlot, UInt64.toNat_div]
  exact (Nat.le_div_iff_mul_le positive).mpr first

end EthLib.Consensus
