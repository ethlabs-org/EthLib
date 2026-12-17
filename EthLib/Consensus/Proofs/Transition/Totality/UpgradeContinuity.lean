module

public import EthLib.Consensus.Proofs.Transition.Schedule
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import EthLib.Consensus.Proofs.Transition.Totality.UpgradeNext

/-!
# Proofs: a run of slots across the upgrade to PQ, through the epochs after it

A run of slots of a chain succeeds across the upgrade to PQ and the PQ epoch ends after it.

Its states keep the facts of the chain (`ChainHolds`), the invariants that each later proof reads.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **A run of slots of a chain succeeds across the upgrade to PQ and the epoch ends after it.**

The upgrade succeeds under `PqUpgradesDrawEnd`, which holds `PqUpgradeReady` on the filtered state.

Its sets give each slot of its epoch and the next a member when the orbit fills the slots.

Each later epoch end draws for an epoch that the upgrade does not cover (spec 196f71028).

Slashings after the upgrade can empty those epochs, so the run carries their candidate floor.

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
    (pq : PqUpgradePreset preset config)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (debt : ForkedBuilderDebtCovered forked)
    (later : forked.state.slot < slot)
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (signers : SignersAtEnds config checks forked (slot.toNat - forked.state.slot.toNat))
    -- Each due upgrade to PQ meets its draws, with `PqUpgradeReady` on the filtered state.
    (upgrades : PqUpgradesDrawEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    -- At each epoch end, `SLOTS_PER_EPOCH` candidates in the epoch it draws for: liveness.
    (floor : CandidatesFillAtEnds config checks forked (slot.toNat - forked.state.slot.toNat))
    -- The draws end once their lists are not empty: an assumption about the hash.
    (draws : DrawsEndOfCandidates config checks forked (slot.toNat - forked.state.slot.toNat))
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    (pqEpochs : PqEpochsOpen config checks start step budget epochs forked
      (slot.toNat - forked.state.slot.toNat)) :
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
    (DrawsEnd.of_candidates lookahead positive pq.orbit floor draws) sized limit
    (PqUpgradesOk.of_draws pq debt upgrades) pqEpochs

/-! ## The candidates after the upgrade, in a run of slots -/

/-- `SLOTS_PER_EPOCH` positions hold unslashed validators active from `epoch`, with no exit. -/
private def LiveFrom {fork : Fork} (epoch : Epoch) (state : BeaconState preset fork) : Prop :=
  ∃ indices : List Nat, indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
    ∀ i ∈ indices, ∃ w : Validator, state.validators.data[i]? = some w ∧
      w.activationEpoch ≤ epoch ∧ w.exitEpoch = FAR_FUTURE_EPOCH ∧ w.slashed = false

/-- The upgrade to PQ leaves the validators of `PqUpgradeLiveAt` in its epoch active, with no exit.

Each is registered, so it had no exit at Heze, and the upgrade changes only its keys. -/
private theorem upgradeToPq_liveFrom {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqFromHeze config pre = .ok post)
    (registered : RegisteredValidatorsEligible.Eligible pre (by decide))
    (draws : PqUpgradeDrawsEnd config pre) : LiveFrom (getCurrentEpoch pre) post := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  have computed := upgradeToPq_validators ok merge
  obtain ⟨indices, nodup, many, each⟩ := (draws merged merge).1 0 (Nat.zero_le _)
  -- The merge and the filter keep the slot.
  obtain ⟨vs, bs, regs, _, cons, ws, shape⟩ := removeUnfinalizedPqRegistrations_shape merge
  have epochEq : getCurrentEpoch merged = getCurrentEpoch pre := by
    rw [shape]
    rfl
  have kept := registered.removeUnfinalizedPqRegistrations
  refine ⟨indices, nodup, many, fun i member => ?_⟩
  obtain ⟨v, found, isRegistered, unslashed, active⟩ := each i member
  have zero : getCurrentEpoch merged + (0 : Nat).toUInt64 = getCurrentEpoch pre := by
    rw [epochEq]
    exact UInt64.add_zero _
  simp only [computeRegisteredValidator, zero, isActiveValidator, Bool.and_eq_true,
    decide_eq_true_eq] at active
  -- The registration of `i` was a registration before the filter, so `i` had no exit there.
  obtain ⟨r, listed, named⟩ := mem_pqRegisteredIndices isRegistered
  obtain ⟨u, uFound, far, -⟩ :=
    kept r (by rw [← merge] at listed; exact listed)
  rw [named] at uFound
  obtain ⟨w, wFound, exits⟩ := removeUnfinalizedPqRegistrations_exits merge i u uFound
  rw [Option.some.inj (wFound.symm.trans found)] at exits
  -- An exit at the upgrade epoch would end the activity in it.
  have exitFar : v.exitEpoch = FAR_FUTURE_EPOCH := by
    rcases exits with ⟨same, -⟩ | ⟨-, fell, -⟩
    · exact same.trans far
    · have lt := active.2
      rw [fell] at lt
      exact absurd lt (UInt64.lt_irrefl _)
  refine ⟨_, computeValidators_registered computed found isRegistered, ?_, ?_, ?_⟩
  · simpa [computeRegisteredValidator] using active.1
  · simpa [computeRegisteredValidator] using exitFar
  · simpa [computeRegisteredValidator] using unslashed

/-- The upgrades that a slot passes through, then one more due upgrade, are upgrades it passes. -/
private theorem UpgradesPass.snoc' {first reached : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // reached.fork < post.fork}}
    (pass : UpgradesPass config checks first reached) (due : upgradeDue config reached = true)
    (computed : upgradeNext config checks reached = .ok next) :
    UpgradesPass config checks first next.val := by
  induction pass with
  | refl forked => exact .step due computed (.refl _)
  | step stepDue stepOk rest ih => exact .step stepDue stepOk (ih due computed)

/-- A slot that upgrades to PQ leaves the validators of `PqUpgradeLiveAt` active, with no exit. -/
private theorem advanceSlotAcross_liveFrom {first after : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks first = .ok after) (early : first.fork ≠ .pq)
    (pq : after.fork = .pq)
    (registered : ∀ (heze : .hegota ≤ first.fork) (before : first.fork < .izar),
      RegisteredValidatorsEligible first.state ⟨heze, before⟩)
    (draws : ∀ advanced, advanceSlot config checks first.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨first.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true →
        ∀ pre : BeaconState preset .izar, upgrading = ⟨.izar, pre⟩ →
          PqUpgradeDrawsEnd config (izarAsHeze pre)) :
    LiveFrom config.PQ_FORK_EPOCH after.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have held := processUpgrades_induction_due (forked := ⟨first.fork, advanced⟩)
    (property := fun z =>
      UpgradesPass config checks ⟨first.fork, advanced⟩ z ∧
      (∀ (heze : .hegota ≤ z.fork) (before : z.fork < .izar),
        RegisteredValidatorsEligible z.state ⟨heze, before⟩) ∧
      (z.fork = .pq → LiveFrom config.PQ_FORK_EPOCH z.state))
    (fun {pre post} due ⟨pass, eligible, _⟩ stepOk => by
      refine ⟨pass.snoc' due stepOk,
        fun heze before => upgradeNext_registeredEligible stepOk eligible heze before,
        fun reached => ?_⟩
      obtain ⟨heze, upgraded, rfl, same, upgradeOk⟩ :=
        upgradeNext_toPq stepOk (by rw [reached]; decide)
      rw [same]
      -- The upgrade reads the Izar state as a Heze state, at the same epoch.
      have epoch : getCurrentEpoch (izarAsHeze heze) = config.PQ_FORK_EPOCH :=
        upgradeDue_pq_epoch due
      rw [← epoch]
      exact upgradeToPq_liveFrom upgradeOk
        (eligible (show Fork.hegota ≤ .izar by decide) (show Fork.izar < .pq by decide)).eligible
        (draws advanced slotOk _ pass due heze rfl))
    ⟨.refl _, fun heze before => advanceSlot_registeredEligible slotOk
      (registered heze before), fun same => absurd same early⟩ upgrades
  exact held.2.2 pq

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

A run of slots from a Heze state before `F`, the first epoch of PQ, to the first slot of `F + 3`.

At the ends of `F`, `F + 1` and `F + 2` it draws for `F + 2`, `F + 3` and `F + 4` (spec 196f71028).

The validators of `PqUpgradeLiveAt` in `F` are registered, so they have no exit at the upgrade.

A slot books an exit after its epoch plus `MAX_SEED_LOOKAHEAD`, after `F + 4` with `exits`.

A slot slashes no validator, so they stay candidates. -/
theorem CandidatesFillAtEnds.of_upgradeToPq {pre : BeaconState preset .hegota}
    (ordered : config.ForkEpochsOrdered)
    (on : OnSchedule config (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- An exit that a slot of `F` books lands after `F + 4`.
    (exits : preset.MIN_SEED_LOOKAHEAD.toNat + 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (room : config.PQ_FORK_EPOCH.toNat + 3 + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 - 1)
    (before : pre.slot.toNat < config.PQ_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (registered : RegisteredValidatorsEligible pre (by decide))
    (upgrades : PqUpgradesDrawEnd config checks ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat)) :
    CandidatesFillAtEnds config checks ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat) := by
  intro steps below reached reachedOk _ pq candidates computed
  have reachedSlot := advanceSlotsAcross_slot steps reachedOk
  simp only at reachedSlot
  -- The reached state is at PQ, so it is in `F` or later.
  have reachedOn := advanceSlotsAcross_onSchedule ordered on reachedOk
  have maximal : ∀ f : Fork, .pq ≤ f → f = .pq := by
    intro f
    cases f <;> decide
  have reachedPq : reached.fork = .pq := maximal _ pq
  -- The first slot of `F`.
  obtain ⟨start, startEq⟩ :
      ∃ start, start = config.PQ_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat := ⟨_, rfl⟩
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
  -- The last Heze slot is before `F`, and the first slot of `F` is at PQ.
  have lastOn := advanceSlotsAcross_onSchedule ordered on lastOk
  have firstOn := advanceSlotsAcross_onSchedule ordered lastOn stepOk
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
  -- The registrations are eligible at the last Heze slot.
  have eligible := fun (heze : .hegota ≤ last.fork) (early : last.fork < .izar) =>
    (show ∀ {a b : ForkedBeaconState preset},
        Relation.ReflTransGen (ChainStep config checks) a b →
        (∀ (heze : .hegota ≤ a.fork) (before : a.fork < .izar),
          RegisteredValidatorsEligible a.state ⟨heze, before⟩) →
        ∀ (heze : .hegota ≤ b.fork) (before : b.fork < .izar),
          RegisteredValidatorsEligible b.state ⟨heze, before⟩ from by
      intro a b chain start
      induction chain with
      | refl => exact start
      | tail _ step more => exact step.registeredEligible more)
      (advanceSlotsAcross_chainSteps lastOk) (fun _ _ => registered) heze early
  obtain ⟨indices, nodup, many, each⟩ := advanceSlotAcross_liveFrom stepOk' lastEarly firstPq
    eligible (upgrades _ (by omega) last lastOk)
  -- Activity up to `F + MAX_SEED_LOOKAHEAD` and the slashed flags stay to the reached state.
  have active := activeKept_of_chainSteps_of_pq (advanceSlotsAcross_chainSteps restOk)
    (by rw [firstPq]; decide)
  have flags := slashedFlagAt_advanceSlotsAcross restOk
  have fixed := activityFixedEpoch_toNat first.state
  have firstAt : first.state.slot.toNat =
      config.PQ_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    omega
  rw [getCurrentEpoch_toNat, firstAt, Nat.mul_div_cancel _ positive] at fixed
  -- The epoch it draws for is in `F + 2` to `F + 4`.
  have epochNat := getCurrentEpoch_toNat reached.state
  have below' : reached.state.slot.toNat <
      (config.PQ_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat := by
    omega
  have epochLe : reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      config.PQ_FORK_EPOCH.toNat + 2 := by
    have := (Nat.div_lt_iff_lt_mul positive).mpr below'
    omega
  have epochGe : config.PQ_FORK_EPOCH.toNat ≤
      reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
    (Nat.le_div_iff_mul_le positive).mpr (startEq ▸ late)
  have drawNat : (getCurrentEpoch reached.state + preset.MIN_SEED_LOOKAHEAD + 1).toNat =
      reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat +
        preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, epochNat]
    simp only [UInt64.toNat_one]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine Nat.le_trans many
    (length_le_size_pqProposerCandidates pq computed nodup fun i member => ?_)
  obtain ⟨w, found, activation, exit, unslashed⟩ := each i member
  have wasActive : isActiveAt first.state
      (getCurrentEpoch reached.state + preset.MIN_SEED_LOOKAHEAD + 1) i = true := by
    simp only [isActiveAt, found, Option.map_some, Option.getD_some, isActiveValidator, exit,
      Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
      drawNat]
    have := UInt64.le_iff_toNat_le.mp activation
    refine ⟨by omega, ?_⟩
    change _ < 2 ^ 64 - 1
    omega
  have kept := active _ (UInt64.le_iff_toNat_le.mpr (by rw [drawNat, fixed]; omega)) i
  rw [wasActive] at kept
  obtain ⟨v, vFound, vActive⟩ := isActiveAt_eq_true_iff.mp kept
  refine ⟨v, vFound, vActive, ?_⟩
  have flag := flags i
  simp only [slashedFlagAt, vFound, found, Option.map_some, Option.getD_some, unslashed] at flag
  exact flag

/-- **A run from a Heze state through the end of `F + 2`, for the first epoch `F` of PQ.**

Each state that it reaches in `F` to `F + 2`, or at the first slot of `F + 3`, is at PQ.

Each keeps the facts of the chain, so the upgrade and the epoch ends of `F` to `F + 2` succeed.

The inputs are those of `ChainHolds.processSlotsAcross_exists_ok_of_candidates`, to `F + 3`.

The run has no blocks, so the candidate floor follows (`CandidatesFillAtEnds.of_upgradeToPq`). -/
theorem ChainHolds.processSlotsAcross_upgradeToPq
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {pre : BeaconState preset .hegota}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    (pq : PqUpgradePreset preset config) (ordered : config.ForkEpochsOrdered)
    (on : OnSchedule config (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (holds : ChainHolds config start step budget startEpoch blocks pre)
    (debt : ForkedBuilderDebtCovered (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    -- An exit that a slot of `F` books lands after `F + 4`, as on both presets.
    (exits : preset.MIN_SEED_LOOKAHEAD.toNat + 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The Heze state is before the first slot of `F`, and the chain's epochs reach `F + 3`.
    (before : pre.slot.toNat < config.PQ_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (within : config.PQ_FORK_EPOCH.toNat + 3 ≤ startEpoch + epochs)
    -- The inputs, over the slots up to the first slot of `F + 3`.
    (signers : SignersAtEnds config checks ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (upgrades : PqUpgradesDrawEnd config checks ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (draws : DrawsEndOfCandidates config checks ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (sized : StatesSized config checks ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (pqEpochs : PqEpochsOpen config checks start step budget epochs ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat)) :
    ∀ slot : Slot,
      config.PQ_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat →
      slot.toNat ≤ (config.PQ_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat →
      ∃ after, processSlotsAcross config checks ⟨.hegota, pre⟩ slot = .ok after ∧
        after.fork = .pq ∧ ChainHolds config start step budget startEpoch blocks after.state := by
  intro slot first last
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  have later : pre.slot < slot := UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- Each input over the longer run holds over the shorter one.
  have shorter : slot.toNat - pre.slot.toNat ≤
      (config.PQ_FORK_EPOCH.toNat + 3) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat := by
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
    before (holds.registrations (by decide) (by decide)) upgrades
  obtain ⟨after, ok, afterHolds⟩ := holds.processSlotsAcross_exists_ok_of_candidates
    (forked := ⟨.hegota, pre⟩) conditions fits delays pq debt later slotWithin
    (fun steps lt => signers steps (lt.trans_le shorter))
    (fun steps lt => upgrades steps (lt.trans_le shorter))
    (fun steps lt => floor steps (lt.trans_le shorter))
    (fun steps lt => draws steps (lt.trans_le shorter))
    (fun steps lt => sized steps (lt.trans_le shorter))
    (fun early => absurd (show Fork.hegota < Fork.altair from early) (by decide))
    (fun steps lt => pqEpochs steps (lt.trans_le shorter))
  refine ⟨after, ok, ?_, afterHolds⟩
  -- The run stays on the schedule, and its last slot is in `F` or later.
  have scheduled := processSlotsAcross_onSchedule ordered on ok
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
