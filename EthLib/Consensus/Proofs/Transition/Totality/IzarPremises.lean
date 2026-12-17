module

public import EthLib.Consensus.Proofs.Transition.Totality.ChainHolds

/-!
# Proofs: the premises of the upgrade to PQ, read at its Izar input

The upgrade to PQ reads its Izar input as a Heze state (`izarAsHeze`).

Its run premises now state their old conditions on that reading.

Each holds at the Izar input exactly when the old premise holds at the Heze state of the slot.

The run-level equivalences take `IZAR_FORK_EPOCH = PQ_FORK_EPOCH`, and use it only there.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The upgrade to Izar and the Heze reading of its result -/

/-- The upgrade to Izar succeeds, and its result only carries the fields of the Heze state.

It draws nothing, so the run premises ask nothing of it. -/
theorem upgradeNext_hegota (pre : BeaconState preset .hegota) :
    upgradeNext config checks ⟨.hegota, pre⟩ =
      .ok ⟨⟨.izar, upgradeIzarFields config pre⟩, (by decide : Fork.hegota < .izar)⟩ :=
  rfl

/-- The Heze reading of the carry to Izar is the Heze state with other fork versions.

The Heze version becomes the previous one, and the Izar version the current one.

The current epoch becomes the fork epoch, and every other field stays. -/
theorem izarAsHeze_upgradeIzarFields (pre : BeaconState preset .hegota) :
    izarAsHeze (upgradeIzarFields config pre) =
      { pre with forkVersions :=
          ⟨pre.forkVersions.currentVersion, config.IZAR_FORK_VERSION, getCurrentEpoch pre⟩ } := by
  rcases pre with ⟨⟩
  simp only [izarAsHeze, upgradeIzarFields, recastList, recastBid]
  congr
  -- The registry is rebuilt from its elements, and a fork-gated field holds no value.
  all_goals first
    | exact Serialization.Ssz.RootedForkList.ext rfl
    | (funext h; exact absurd h (by decide))

/-! ## The fork versions that the upgrade to PQ reads -/

/-- A PQ state with another previous fork version. -/
def BeaconState.withPreviousVersion (post : BeaconState preset .pq) (version : Version) :
    BeaconState preset .pq :=
  { post with forkVersions := { post.forkVersions with previousVersion := version } }

/-- Writing the attesting set of an epoch reads no fork version. -/
private theorem writeUpgradeAttestingSetWith_withPreviousVersion (s : BeaconState preset .pq)
    (version : Version) (core : List ValidatorIndex) (epoch : Epoch) :
    writeUpgradeAttestingSetWith config core (s.withPreviousVersion version) epoch =
      (writeUpgradeAttestingSetWith config core s epoch).map (·.withPreviousVersion version) := by
  unfold writeUpgradeAttestingSetWith
  rw [show computeUpgradeAttestingSetWith config (s.withPreviousVersion version) core epoch =
    computeUpgradeAttestingSetWith config s core epoch from rfl]
  cases computeUpgradeAttestingSetWith config s core epoch with
  | error => rfl
  | ok set =>
    simp only [bind, Except.bind]
    rw [show writeCircular ((s.withPreviousVersion version).attestingSets (Nat.le_refl _)) epoch
        set =
      writeCircular (n := preset.ATTESTING_SET_EPOCHS) (s.attestingSets (Nat.le_refl _)) epoch set
      from rfl]
    cases writeCircular (n := preset.ATTESTING_SET_EPOCHS) (s.attestingSets (Nat.le_refl _)) epoch
      set <;> rfl

/-- Writing the attesting sets of some epochs reads no fork version. -/
private theorem foldlM_writeUpgradeAttestingSetWith_withPreviousVersion
    (core : List ValidatorIndex) (version : Version) :
    ∀ (epochs : List Epoch) (s : BeaconState preset .pq),
      epochs.foldlM (writeUpgradeAttestingSetWith config core) (s.withPreviousVersion version) =
        (epochs.foldlM (writeUpgradeAttestingSetWith config core) s).map
          (·.withPreviousVersion version)
  | [], _ => rfl
  | epoch :: epochs, s => by
    simp only [List.foldlM_cons, writeUpgradeAttestingSetWith_withPreviousVersion]
    cases writeUpgradeAttestingSetWith config core s epoch with
    | error => rfl
    | ok t => exact foldlM_writeUpgradeAttestingSetWith_withPreviousVersion core version epochs t

/-- Writing the empty set of the epoch before the upgrade reads no fork version. -/
private theorem writeUpgradePreviousSet_withPreviousVersion (s : BeaconState preset .pq)
    (version : Version) :
    writeUpgradePreviousSet (s.withPreviousVersion version) =
      (writeUpgradePreviousSet s).map (·.withPreviousVersion version) := by
  unfold writeUpgradePreviousSet
  rw [show getCurrentEpoch (s.withPreviousVersion version) = getCurrentEpoch s from rfl]
  dsimp only
  split
  · simp only [bind, Except.bind]
    rw [show writeCircular ((s.withPreviousVersion version).attestingSets (Nat.le_refl _))
        (getCurrentEpoch s - 1) (.empty (getCurrentEpoch s - 1)) =
      writeCircular (n := preset.ATTESTING_SET_EPOCHS) (s.attestingSets (Nat.le_refl _))
        (getCurrentEpoch s - 1) (.empty (getCurrentEpoch s - 1)) from rfl]
    cases writeCircular (n := preset.ATTESTING_SET_EPOCHS) (s.attestingSets (Nat.le_refl _))
        (getCurrentEpoch s - 1) (.empty (getCurrentEpoch s - 1)) <;> rfl
  · rfl

/-- The attesting sets of the upgrade to PQ read no fork version. -/
theorem upgradeAttestingSets_withPreviousVersion (s : BeaconState preset .pq) (version : Version) :
    upgradeAttestingSets config (s.withPreviousVersion version) =
      (upgradeAttestingSets config s).map (·.withPreviousVersion version) := by
  unfold upgradeAttestingSets
  rw [show getCurrentEpoch (s.withPreviousVersion version) = getCurrentEpoch s from rfl,
    writeUpgradePreviousSet_withPreviousVersion]
  simp only [bind, Except.bind]
  cases writeUpgradePreviousSet s with
  | error => rfl
  | ok t =>
    simp only [Except.map]
    rw [show computeUpgradeCore config (t.withPreviousVersion version) =
      computeUpgradeCore config t from rfl]
    cases computeUpgradeCore config t with
    | error => rfl
    | ok core =>
      cases liftArith (Uint64.addChecked (getCurrentEpoch s) 1) with
      | error => rfl
      | ok next => exact foldlM_writeUpgradeAttestingSetWith_withPreviousVersion core version _ t

/-! ## The upgrade to PQ reads the fork versions of its input only for its previous version

`upgradedRecord` and `upgradedTail` restate the steps of `upgradeToPqMergedLookahead`.

`upgradeToPqMergedLookahead_eq` checks by `rfl` that the restatement is the definition. -/

/-- The record that `upgradeToPqMergedLookahead` builds, before its sets and lookahead. -/
private def upgradedRecord (config : Config) (pre : BeaconState preset .hegota)
    (validators : Array Validator)
    (payments : BuilderPendingPayments preset) (builderWithdrawals : BuilderPendingWithdrawals)
    (committees : Vector (PayloadTimelinessCommittee preset .pq)
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)) :
    BeaconState preset .pq :=
  let data := upgradePqDataMap pre
  let builders := computeBuilders pre
  let bid := pre.latestExecutionPayloadBid (by decide)
  {
  genesisTime := pre.genesisTime
  genesisValidatorsRoot := pre.genesisValidatorsRoot
  slot := pre.slot
  forkVersions := ⟨pre.forkVersions.currentVersion, config.PQ_FORK_VERSION, getCurrentEpoch pre⟩
  latestBlockHeader := pre.latestBlockHeader
  blockRoots := pre.blockRoots
  stateRoots := pre.stateRoots
  historicalRoots := pre.historicalRoots
  eth1Data := fun before => absurd before (by decide)
  eth1DataVotes := fun before => absurd before (by decide)
  eth1DepositIndex := fun before => absurd before (by decide)
  validators := .ofData validators fun before => absurd before (by decide)
  balances := carryList (by decide) pre.balances
  randaoMixes := pre.randaoMixes
  slashings := pre.slashings
  previousEpochAttestations := fun before => absurd before (by decide)
  currentEpochAttestations := fun before => absurd before (by decide)
  previousEpochParticipation := fun _ =>
    carryList (by decide) (pre.previousEpochParticipation (by decide))
  currentEpochParticipation := fun _ =>
    carryList (by decide) (pre.currentEpochParticipation (by decide))
  justificationBits := pre.justificationBits
  previousJustifiedCheckpoint := pre.previousJustifiedCheckpoint
  currentJustifiedCheckpoint := pre.currentJustifiedCheckpoint
  finalizedCheckpoint := pre.finalizedCheckpoint
  inactivityScores := fun _ => carryList (by decide) (pre.inactivityScores (by decide))
  currentSyncCommittee := fun during => absurd during.2 (by decide)
  nextSyncCommittee := fun during => absurd during.2 (by decide)
  latestExecutionPayloadHeader := fun during => absurd during.2 (by decide)
  latestBlockHash := fun _ => pre.latestBlockHash (by decide)
  nextWithdrawalIndex := fun _ => pre.nextWithdrawalIndex (by decide)
  nextWithdrawalValidatorIndex := fun _ => pre.nextWithdrawalValidatorIndex (by decide)
  historicalSummaries := fun _ => pre.historicalSummaries (by decide)
  depositRequestsStartIndex := fun during => absurd during.2 (by decide)
  depositBalanceToConsume := fun _ => pre.depositBalanceToConsume (by decide)
  exitBalanceToConsume := fun _ => pre.exitBalanceToConsume (by decide)
  earliestExitEpoch := fun _ => pre.earliestExitEpoch (by decide)
  consolidationBalanceToConsume := fun _ => pre.consolidationBalanceToConsume (by decide)
  earliestConsolidationEpoch := fun _ => pre.earliestConsolidationEpoch (by decide)
  pendingDeposits := fun _ =>
    ⟨computePendingDepositsWith data pre, fun before => absurd before (by decide)⟩
  pendingPartialWithdrawals := fun _ =>
    carryList (by decide) (pre.pendingPartialWithdrawals (by decide))
  pendingConsolidations := fun _ => carryList (by decide) (pre.pendingConsolidations (by decide))
  -- The lookahead is drawn below, on the upgraded registry.
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => builders
  nextWithdrawalBuilderIndex := fun _ => pre.nextWithdrawalBuilderIndex (by decide)
  executionPayloadAvailability := fun _ => pre.executionPayloadAvailability (by decide)
  builderPendingPayments := fun _ => payments
  builderPendingWithdrawals := fun _ => builderWithdrawals
  latestExecutionPayloadBid := fun _ =>
    { bid with blobKzgCommitments := bid.blobKzgCommitments.cast .pq }
  payloadExpectedWithdrawals := fun _ => (pre.payloadExpectedWithdrawals (by decide)).cast .pq
  ptcWindow := fun _ => .ofVector committees
  -- The registrations stay until the PQ layout drops them.
  validatorPqRegistrations := fun _ => pre.validatorPqRegistrations (by decide)
  builderPqRegistrations := fun _ => pre.builderPqRegistrations (by decide)
  validatorPreregistrations := fun _ => ⟨#[]⟩
  builderPreregistrations := fun _ => ⟨#[]⟩
  -- The attesting sets are written below, on the upgraded state.
  attestingSets := fun _ => Vector.replicate _ default
  coreEntryBalance := fun _ => 0 }

/-- The attesting sets and the lookahead that `upgradeToPqMergedLookahead` writes. -/
private def upgradedTail (config : Config) (post : BeaconState preset .pq) :
    Except TransitionError (BeaconState preset .pq) := do
  let post ← liftAccessor (upgradeAttestingSets config post)
  let lookahead ← liftAccessor (initializeProposerLookahead post)
  return { post with proposerLookahead := fun _ => lookahead }

private theorem upgradeToPqMergedLookahead_eq (pre : BeaconState preset .hegota) :
    upgradeToPqMergedLookahead config pre = (do
      let validators ← computeValidatorsWith (upgradePqDataMap pre)
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre
      let payments ← computeBuilderPendingPayments pre
      let builderWithdrawals ← computeBuilderPendingWithdrawals pre
      let window := pre.ptcWindow (by decide)
      let n := preset.PTC_SIZE_PQ.toNat
      let committees ← if fits : n ≤ preset.PTC_SIZE.toNat then
        pure (window.elements.map fun committee => (committee.take n).cast (Nat.min_eq_left fits))
      else liftSsz (.error (.count n preset.PTC_SIZE.toNat))
      upgradedTail config (upgradedRecord config pre validators payments builderWithdrawals
        committees)) :=
  rfl

/-- The tail of the upgrade reads no fork version. -/
private theorem upgradedTail_withPreviousVersion (s : BeaconState preset .pq) (version : Version) :
    upgradedTail config (s.withPreviousVersion version) =
      (upgradedTail config s).map (·.withPreviousVersion version) := by
  unfold upgradedTail
  simp only [bind, Except.bind, liftAccessor, Except.mapError,
    upgradeAttestingSets_withPreviousVersion]
  cases upgradeAttestingSets config s with
  | error => rfl
  | ok t =>
    simp only [Except.map]
    rw [show initializeProposerLookahead (t.withPreviousVersion version) =
      initializeProposerLookahead t from rfl]
    cases initializeProposerLookahead t <;> rfl

/-- The record of the upgrade takes the current version of its input as its previous one. -/
private theorem upgradedRecord_withVersions (pre : BeaconState preset .hegota)
    (versions : ForkVersions) (validators : Array Validator)
    (payments : BuilderPendingPayments preset) (builderWithdrawals : BuilderPendingWithdrawals)
    (committees : Vector (PayloadTimelinessCommittee preset .pq)
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)) :
    upgradedRecord config { pre with forkVersions := versions } validators payments
        builderWithdrawals committees =
      (upgradedRecord config pre validators payments builderWithdrawals
        committees).withPreviousVersion versions.currentVersion :=
  rfl

/-- The upgrade of a Heze state, up to its lookahead, reads only the current version of the input.

It writes that version as the previous version of the PQ state. -/
theorem upgradeToPqMergedLookahead_withVersions (pre : BeaconState preset .hegota)
    (versions : ForkVersions) :
    upgradeToPqMergedLookahead config { pre with forkVersions := versions } =
      (upgradeToPqMergedLookahead config pre).map
        (·.withPreviousVersion versions.currentVersion) := by
  rw [upgradeToPqMergedLookahead_eq, upgradeToPqMergedLookahead_eq]
  simp only [show upgradePqDataMap { pre with forkVersions := versions } = upgradePqDataMap pre
      from rfl,
    show ∀ delay, computeValidatorsWith (upgradePqDataMap pre) delay
        { pre with forkVersions := versions } =
          computeValidatorsWith (upgradePqDataMap pre) delay pre
      from fun _ => rfl,
    show computeBuilderPendingPayments { pre with forkVersions := versions } =
      computeBuilderPendingPayments pre from rfl,
    show computeBuilderPendingWithdrawals { pre with forkVersions := versions } =
      computeBuilderPendingWithdrawals pre from rfl,
    bind, Except.bind]
  cases computeValidatorsWith (upgradePqDataMap pre)
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre with
  | error => rfl
  | ok validators =>
  cases computeBuilderPendingPayments pre with
  | error => rfl
  | ok payments =>
  cases computeBuilderPendingWithdrawals pre with
  | error => rfl
  | ok builderWithdrawals =>
  dsimp only
  split
  · simp only [pure, Except.pure, upgradedRecord_withVersions]
    exact upgradedTail_withPreviousVersion _ _
  · rfl

/-- The upgrade of a filtered Heze state reads only the current version of the input. -/
theorem upgradeToPqMerged_withVersions (pre : BeaconState preset .hegota)
    (versions : ForkVersions) :
    upgradeToPqMerged config { pre with forkVersions := versions } =
      (upgradeToPqMerged config pre).map (·.withPreviousVersion versions.currentVersion) := by
  unfold upgradeToPqMerged
  rw [upgradeToPqMergedLookahead_withVersions]
  simp only [bind, Except.bind]
  cases upgradeToPqMergedLookahead config pre with
  | error => rfl
  | ok post =>
    simp only [Except.map, liftAccessor, Except.mapError]
    rw [show redrawUpgradePtcWindow (post.withPreviousVersion versions.currentVersion) =
      redrawUpgradePtcWindow post from rfl]
    cases redrawUpgradePtcWindow post <;> rfl

/-- The upgrade of a Heze state to PQ reads only the current version of the input.

It writes that version as the previous version of the PQ state. -/
theorem upgradeToPqFromHeze_withVersions (pre : BeaconState preset .hegota)
    (versions : ForkVersions) :
    upgradeToPqFromHeze config { pre with forkVersions := versions } =
      (upgradeToPqFromHeze config pre).map (·.withPreviousVersion versions.currentVersion) := by
  unfold upgradeToPqFromHeze
  rw [show removeUnfinalizedPqRegistrations { pre with forkVersions := versions } =
      { removeUnfinalizedPqRegistrations pre with forkVersions := versions } from rfl,
    upgradeToPqMerged_withVersions]
  simp only [bind, Except.bind]
  split <;> rfl

/-! ## Each premise reads the same at the Heze reading of the Izar state

That reading is the Heze state with other fork versions, which no premise reads. -/

/-- The payload committees that a PQ state can draw read no previous version. -/
theorem PtcDrawable.withPreviousVersion_iff (post : BeaconState preset .pq) (version : Version)
    (epoch : Epoch) :
    PtcDrawable (post.withPreviousVersion version) epoch ↔ PtcDrawable post epoch :=
  ⟨fun held => ⟨held.ends, held.nodup, held.inRange, held.held, held.few, held.committeeRoom⟩,
    fun held => ⟨held.ends, held.nodup, held.inRange, held.held, held.few, held.committeeRoom⟩⟩

/-- A condition on each result of the upgrade, blind to the previous version, ignores the versions.
-/
private theorem forall_upgradeToPqMergedLookahead_withVersions (pre : BeaconState preset .hegota)
    (versions : ForkVersions) {property : BeaconState preset .pq → Prop}
    (blind : ∀ post version, property (post.withPreviousVersion version) ↔ property post) :
    (∀ post, upgradeToPqMergedLookahead config { pre with forkVersions := versions } = .ok post →
        property post) ↔
      ∀ post, upgradeToPqMergedLookahead config pre = .ok post → property post := by
  rw [upgradeToPqMergedLookahead_withVersions]
  cases upgradeToPqMergedLookahead config pre with
  | error => simp [Except.map]
  | ok post =>
    simp only [Except.map, Except.ok.injEq, forall_eq']
    exact blind post _

/-- The upgrade to PQ succeeds on the Heze reading of the carry when it does on the Heze state. -/
theorem upgradeToPqFromHeze_izar_iff (pre : BeaconState preset .hegota) :
    (∃ post, upgradeToPqFromHeze config (izarAsHeze (upgradeIzarFields config pre)) = .ok post) ↔
      ∃ post, upgradeToPqFromHeze config pre = .ok post := by
  rw [izarAsHeze_upgradeIzarFields, upgradeToPqFromHeze_withVersions]
  cases upgradeToPqFromHeze config pre with
  | error => simp [Except.map]
  | ok post => simp [Except.map]

/-- `UpgradeReady` at the Izar state is `UpgradeReadyPq` at the Heze state it carries. -/
theorem UpgradeReady.izar_iff (pre : BeaconState preset .hegota) :
    UpgradeReady ⟨.izar, upgradeIzarFields config pre⟩ ↔ UpgradeReadyPq pre := by
  show UpgradeReadyPq (izarAsHeze (upgradeIzarFields config pre)) ↔ _
  rw [izarAsHeze_upgradeIzarFields]
  exact Iff.rfl

/-- `UpgradeDraws` at the Izar state is `UpgradeDrawsPq` at the Heze state it carries. -/
theorem UpgradeDraws.izar_iff (pre : BeaconState preset .hegota) :
    UpgradeDraws ⟨.izar, upgradeIzarFields config pre⟩ ↔ UpgradeDrawsPq pre := by
  show UpgradeDrawsPq (izarAsHeze (upgradeIzarFields config pre)) ↔ _
  rw [izarAsHeze_upgradeIzarFields]
  exact Iff.rfl

/-- `UpgradeDrawsEnd` at the Izar state is `UpgradeDrawsEndPq` at the Heze state it carries. -/
theorem UpgradeDrawsEnd.izar_iff (pre : BeaconState preset .hegota) :
    UpgradeDrawsEnd ⟨.izar, upgradeIzarFields config pre⟩ ↔ UpgradeDrawsEndPq pre := by
  show UpgradeDrawsEndPq (izarAsHeze (upgradeIzarFields config pre)) ↔ _
  rw [izarAsHeze_upgradeIzarFields]
  exact Iff.rfl

/-- `PqUpgradeTotal` at the Heze reading of the carry is `PqUpgradeTotal` at the Heze state. -/
theorem PqUpgradeTotal.izar_iff (pre : BeaconState preset .hegota) :
    PqUpgradeTotal config (izarAsHeze (upgradeIzarFields config pre)) ↔
      PqUpgradeTotal config pre := by
  rw [izarAsHeze_upgradeIzarFields]
  generalize (⟨pre.forkVersions.currentVersion, config.IZAR_FORK_VERSION, getCurrentEpoch pre⟩ :
    ForkVersions) = versions
  unfold PqUpgradeTotal
  rw [show removeUnfinalizedPqRegistrations { pre with forkVersions := versions } =
    { removeUnfinalizedPqRegistrations pre with forkVersions := versions } from rfl]
  simp only [forall_eq']
  have lookahead := forall_upgradeToPqMergedLookahead_withVersions (config := config)
    (removeUnfinalizedPqRegistrations pre) versions
    (property := fun post => ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      PtcDrawable post (getCurrentEpoch pre + offset.toUInt64))
    fun post version => forall₂_congr fun _ _ => PtcDrawable.withPreviousVersion_iff _ _ _
  constructor
  · rintro ⟨cap, slots, room, fits, sets, ⟨payments, quorum, drawable, ptc⟩, finalized⟩
    exact ⟨cap, slots, room, fits, sets, ⟨payments, quorum, drawable, lookahead.mp ptc⟩, finalized⟩
  · rintro ⟨cap, slots, room, fits, sets, ⟨payments, quorum, drawable, ptc⟩, finalized⟩
    exact ⟨cap, slots, room, fits, sets, ⟨payments, quorum, drawable, lookahead.mpr ptc⟩, finalized⟩

/-- `PqUpgradeDrawsEnd` at the Heze reading of the carry is the same at the Heze state. -/
theorem PqUpgradeDrawsEnd.izar_iff (pre : BeaconState preset .hegota) :
    PqUpgradeDrawsEnd config (izarAsHeze (upgradeIzarFields config pre)) ↔
      PqUpgradeDrawsEnd config pre := by
  rw [izarAsHeze_upgradeIzarFields]
  generalize (⟨pre.forkVersions.currentVersion, config.IZAR_FORK_VERSION, getCurrentEpoch pre⟩ :
    ForkVersions) = versions
  unfold PqUpgradeDrawsEnd
  rw [show removeUnfinalizedPqRegistrations { pre with forkVersions := versions } =
    { removeUnfinalizedPqRegistrations pre with forkVersions := versions } from rfl]
  simp only [forall_eq']
  have lookahead (offset : Nat) := forall_upgradeToPqMergedLookahead_withVersions (config := config)
    (removeUnfinalizedPqRegistrations pre) versions
    (property := fun post =>
      (∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset .pq) →
      post.validators.data.size ≤ 2 ^ 40 →
      PtcDrawsEndOfMembers post
        (getCurrentEpoch (removeUnfinalizedPqRegistrations pre) + offset.toUInt64))
    fun _ _ => Iff.rfl
  constructor
  · rintro ⟨ready, drawable, ptc⟩
    exact ⟨ready, drawable, fun offset within => (lookahead offset).mp (ptc offset within)⟩
  · rintro ⟨ready, drawable, ptc⟩
    exact ⟨ready, drawable, fun offset within => (lookahead offset).mpr (ptc offset within)⟩

/-- `PqUpgradeContext` at the Heze reading of the carry is the same at the Heze state. -/
theorem PqUpgradeContext.izar_iff (pre : BeaconState preset .hegota) :
    PqUpgradeContext config (izarAsHeze (upgradeIzarFields config pre)) ↔
      PqUpgradeContext config pre := by
  rw [izarAsHeze_upgradeIzarFields]
  constructor
  · rintro ⟨start, budget, epochs, lastEpoch, elapsed, conditions, bounded, counted, ended, shaped,
      finalized⟩
    exact ⟨start, budget, epochs, lastEpoch, elapsed, conditions, bounded.ofVersions, counted,
      ended,
      ⟨shaped.balancesMatch, shaped.participationMatches, shaped.inactivityScoresMatch,
        shaped.capped, shaped.inside⟩, finalized⟩
  · rintro ⟨start, budget, epochs, lastEpoch, elapsed, conditions, bounded, counted, ended, shaped,
      finalized⟩
    exact ⟨start, budget, epochs, lastEpoch, elapsed, conditions, bounded.withVersions _, counted,
      ended, ⟨shaped.balancesMatch, shaped.participationMatches, shaped.inactivityScoresMatch,
        shaped.capped, shaped.inside⟩, finalized⟩

/-! ## With the Izar and PQ fork epochs equal, no state of a run is at Izar

The schedule hypothesis `IZAR_FORK_EPOCH = PQ_FORK_EPOCH` enters here. -/

/-- With the Izar and PQ fork epochs equal, the upgrade to PQ is due at the carry to Izar.

The slot is the same, and so is its epoch. -/
theorem upgradeDue_izar_of_hegota (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {pre : BeaconState preset .hegota} (due : upgradeDue config ⟨.hegota, pre⟩ = true) :
    upgradeDue config ⟨.izar, upgradeIzarFields config pre⟩ = true := by
  simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_true, beq_iff_eq] at due ⊢
  exact ⟨due.1, due.2.trans schedule⟩

/-- The upgrades of a slot never lower the fork. -/
theorem UpgradesPass.fork_le {first last : ForkedBeaconState preset}
    (pass : UpgradesPass config checks first last) : first.fork ≤ last.fork := by
  induction pass with
  | refl => exact Nat.le_refl _
  | @step _ _ next _ _ _ later => exact Nat.le_trans (Nat.le_of_lt next.property) later

/-- The upgrades of a slot pass through the result of a due upgrade from the last state they reach.
-/
theorem UpgradesPass.snoc_due {first last : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // last.fork < post.fork}}
    (pass : UpgradesPass config checks first last) (due : upgradeDue config last = true)
    (computed : upgradeNext config checks last = .ok next) :
    UpgradesPass config checks first next.val := by
  induction pass with
  | refl => exact .step due computed (.refl _)
  | step due' computed' _ more => exact .step due' computed' (more due computed)

/-- From outside Izar, the upgrades of a slot reach Izar only as the carry of a due Heze state.

They pass through that Heze state. -/
theorem UpgradesPass.izar_of {first last : ForkedBeaconState preset}
    (pass : UpgradesPass config checks first last) {state : BeaconState preset .izar}
    (reached : last = ⟨.izar, state⟩) (start : first.fork ≠ .izar) :
    ∃ heze : BeaconState preset .hegota, UpgradesPass config checks first ⟨.hegota, heze⟩ ∧
      upgradeDue config ⟨.hegota, heze⟩ = true ∧ state = upgradeIzarFields config heze := by
  induction pass with
  | refl => subst reached; exact absurd rfl start
  | @step forked _ next due computed rest more =>
    by_cases izar : next.val.fork = .izar
    · obtain ⟨heze, rfl, nextEq⟩ := upgradeNext_toIzar computed izar
      -- No upgrade leaves an Izar state for an Izar state, so the pass ends at `next`.
      cases rest with
      | refl =>
        rw [nextEq] at reached
        cases reached
        exact ⟨heze, .refl _, due, rfl⟩
      | @step _ _ after _ _ tail =>
        have later := Nat.lt_of_lt_of_le after.property tail.fork_le
        rw [reached, izar] at later
        exact absurd later (Nat.lt_irrefl _)
    · obtain ⟨heze, tail, hezeDue, same⟩ := more reached izar
      exact ⟨heze, .step due computed tail, hezeDue, same⟩

/-- The upgrades of a slot pass through the state they end at, where no upgrade is due. -/
theorem processUpgrades_upgradesPass {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    UpgradesPass config checks forked after ∧ upgradeDue config after = false := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked due more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨pass, notDue⟩ := more next rest
    exact ⟨.step due nextOk pass, notDue⟩
  | case2 forked notDue =>
    cases computed
    exact ⟨.refl _, by simpa using notDue⟩

/-- With the Izar and PQ fork epochs equal, the upgrades of a slot from outside Izar end outside it.

A slot that reaches Izar reaches it at the PQ fork epoch, so the upgrade to PQ is due there too. -/
theorem processUpgrades_fork_ne_izar (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {forked after : ForkedBeaconState preset} (start : forked.fork ≠ .izar)
    (computed : processUpgrades config checks forked = .ok after) : after.fork ≠ .izar := by
  intro izar
  obtain ⟨pass, notDue⟩ := processUpgrades_upgradesPass computed
  obtain ⟨fork, state⟩ := after
  dsimp only at izar
  subst izar
  obtain ⟨heze, -, due, rfl⟩ := pass.izar_of rfl start
  rw [upgradeDue_izar_of_hegota schedule due] at notDue
  cases notDue

/-- With the Izar and PQ fork epochs equal, slots from outside Izar end outside it. -/
theorem advanceSlotsAcross_fork_ne_izar (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH) :
    ∀ (count : Nat) {forked after : ForkedBeaconState preset}, forked.fork ≠ .izar →
      advanceSlotsAcross config checks count forked = .ok after → after.fork ≠ .izar
  | 0, _, _, start, computed => by
    cases computed
    exact start
  | count + 1, _, _, start, computed => by
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp nextOk
    exact advanceSlotsAcross_fork_ne_izar schedule count
      (processUpgrades_fork_ne_izar (forked := ⟨_, advanced⟩) schedule start upgraded) rest

/-- **With the Izar and PQ fork epochs equal, no state of a run from genesis is at Izar.**

The slot that reaches Izar reaches PQ too. -/
theorem Run.fork_ne_izar (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x) : x.fork ≠ .izar := by
  induction run with
  | nil =>
    rw [genesis.phase0]
    decide
  | snoc _ step before =>
    cases step with
    | slot computed =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      exact processUpgrades_fork_ne_izar (forked := ⟨_, advanced⟩) schedule before upgraded
    | block => exact before

/-! ## Each run premise at the Izar input is the premise as it was at the Heze input

Each right-hand side below is the old premise: keyed on the Heze state, with its old body. -/

/-- A condition at each Izar state of the upgrades of a slot, on its Heze reading.

With the Izar and PQ fork epochs equal, it is the condition at each due Heze state they pass.

It is read on the Heze reading of the carry of that Heze state. -/
private theorem pass_izar_iff (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {first : ForkedBeaconState preset} (start : first.fork ≠ .izar)
    {property : BeaconState preset .hegota → Prop} :
    (∀ upgrading, UpgradesPass config checks first upgrading → upgradeDue config upgrading = true →
        ∀ pre : BeaconState preset .izar, upgrading = ⟨.izar, pre⟩ → property (izarAsHeze pre)) ↔
      ∀ upgrading, UpgradesPass config checks first upgrading → upgradeDue config upgrading = true →
        ∀ pre : BeaconState preset .hegota, upgrading = ⟨.hegota, pre⟩ →
          property (izarAsHeze (upgradeIzarFields config pre)) := by
  constructor
  · rintro held _ pass due pre rfl
    exact held _ (pass.snoc_due due (upgradeNext_hegota pre))
      (upgradeDue_izar_of_hegota schedule due) _ rfl
  · rintro held _ pass _ pre rfl
    obtain ⟨heze, toHeze, hezeDue, rfl⟩ := pass.izar_of rfl start
    exact held _ toHeze hezeDue heze rfl

/-- **`PqUpgradesDrawEnd` at the Izar input is `PqUpgradesDrawEnd` as it was, at the Heze input.**

The Izar and PQ fork epochs are equal, and the run starts outside Izar. -/
theorem PqUpgradesDrawEnd.iff_heze (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {forked : ForkedBeaconState preset} {count : Nat} (start : forked.fork ≠ .izar) :
    PqUpgradesDrawEnd config checks forked count ↔
      ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
          ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
            upgradeDue config upgrading = true →
            ∀ pre : BeaconState preset .hegota, upgrading = ⟨.hegota, pre⟩ →
              PqUpgradeDrawsEnd config pre := by
  unfold PqUpgradesDrawEnd
  refine forall₂_congr fun steps _ => forall₂_congr fun reached reachedOk =>
    forall₂_congr fun advanced _ => ?_
  rw [pass_izar_iff (first := ⟨reached.fork, advanced⟩) schedule
    (show reached.fork ≠ .izar from
      advanceSlotsAcross_fork_ne_izar schedule steps start reachedOk)]
  simp only [PqUpgradeDrawsEnd.izar_iff]

/-- **`PqUpgradesTotal` at the Izar input is `PqUpgradesTotal` as it was, at the Heze input.**

The Izar and PQ fork epochs are equal, and the run starts outside Izar. -/
theorem PqUpgradesTotal.iff_heze (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {forked : ForkedBeaconState preset} {count : Nat} (start : forked.fork ≠ .izar) :
    PqUpgradesTotal config checks forked count ↔
      ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
          ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
            upgradeDue config upgrading = true →
            ∀ pre : BeaconState preset .hegota, upgrading = ⟨.hegota, pre⟩ →
              ∃ post, upgradeToPqFromHeze config pre = .ok post := by
  unfold PqUpgradesTotal
  refine forall₂_congr fun steps _ => forall₂_congr fun reached reachedOk =>
    forall₂_congr fun advanced _ => ?_
  rw [pass_izar_iff (first := ⟨reached.fork, advanced⟩)
    (property := fun pre => ∃ post, upgradeToPqFromHeze config pre = .ok post) schedule
    (show reached.fork ≠ .izar from
      advanceSlotsAcross_fork_ne_izar schedule steps start reachedOk)]
  simp only [upgradeToPqFromHeze_izar_iff]

/-- **`PqUpgradeOkAt` at the Izar input is `PqUpgradeOkAt` as it was, at the Heze input.**

The Izar and PQ fork epochs are equal, and the state is outside Izar. -/
theorem PqUpgradeOkAt.iff_heze (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {forked : ForkedBeaconState preset} (start : forked.fork ≠ .izar) :
    PqUpgradeOkAt config checks forked ↔
      ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
        ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
          upgradeDue config upgrading = true →
          ∀ pre : BeaconState preset .hegota, upgrading = ⟨.hegota, pre⟩ →
            PqUpgradeContext config pre → ∃ post, upgradeToPqFromHeze config pre = .ok post := by
  unfold PqUpgradeOkAt
  refine forall₂_congr fun advanced _ => ?_
  rw [pass_izar_iff (first := ⟨forked.fork, advanced⟩)
    (property := fun pre => PqUpgradeContext config pre →
      ∃ post, upgradeToPqFromHeze config pre = .ok post) schedule start]
  simp only [PqUpgradeContext.izar_iff, upgradeToPqFromHeze_izar_iff]

/-- **`PqUpgradesOk` at the Izar input is `PqUpgradesOk` as it was, at the Heze input.**

The Izar and PQ fork epochs are equal, and the run starts outside Izar. -/
theorem PqUpgradesOk.iff_heze (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {forked : ForkedBeaconState preset} {count : Nat} (start : forked.fork ≠ .izar) :
    PqUpgradesOk config checks forked count ↔
      ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
          ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
            upgradeDue config upgrading = true →
            ∀ pre : BeaconState preset .hegota, upgrading = ⟨.hegota, pre⟩ →
              PqUpgradeContext config pre → ∃ post, upgradeToPqFromHeze config pre = .ok post := by
  unfold PqUpgradesOk
  exact forall₂_congr fun steps _ => forall₂_congr fun _ reachedOk =>
    PqUpgradeOkAt.iff_heze schedule (advanceSlotsAcross_fork_ne_izar schedule steps start reachedOk)

/-- **`DrawsEnd` excludes the Izar input as it excluded the Heze input.**

Its old side condition excluded the Heze input, and old `UpgradeDrawsEnd` was `True` at Izar.

Its side condition now excludes the Izar input, and `UpgradeDrawsEnd` is `True` at Heze.

So both ask `UpgradeDrawsEnd` at every due state outside Heze and Izar, at every schedule. -/
theorem DrawsEnd.iff_heze {forked : ForkedBeaconState preset} {count : Nat} :
    DrawsEnd config checks forked count ↔
      ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        ((reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
          ∀ cached, processSlot reached.state = .ok cached → EpochDrawsEnd config checks cached) ∧
        ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
          ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
            upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
              upgrading.fork ≠ .izar → UpgradeDrawsEnd upgrading := by
  unfold DrawsEnd
  refine forall₂_congr fun _ _ => forall₂_congr fun _ _ => and_congr_right fun _ =>
    forall₂_congr fun _ _ => forall₂_congr fun upgrading _ => forall_congr' fun _ => ?_
  constructor
  · exact fun held _ => held
  · intro held notIzar
    obtain ⟨fork, state⟩ := upgrading
    by_cases heze : fork = .hegota
    · subst heze
      trivial
    · exact held heze notIzar

/-- **`DrawsAtCap` at the Izar input is `DrawsAtCap` as it was, at the Heze input.**

Old `UpgradeDraws` asked `UpgradeDrawsPq` at the Heze input and nothing at Izar.

The Izar and PQ fork epochs are equal, and the run starts outside Izar. -/
theorem DrawsAtCap.iff_heze (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {forked : ForkedBeaconState preset} {count : Nat} (start : forked.fork ≠ .izar) :
    DrawsAtCap config checks forked count ↔
      ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        ((reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
          ∀ cached, processSlot reached.state = .ok cached → EpochDraws config checks cached) ∧
        ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
          ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
            upgradeDue config upgrading = true →
              (upgrading.fork ≠ .hegota → upgrading.fork ≠ .izar → UpgradeDraws upgrading) ∧
              ∀ pre : BeaconState preset .hegota, upgrading = ⟨.hegota, pre⟩ →
                UpgradeDrawsPq pre := by
  unfold DrawsAtCap
  refine forall₂_congr fun steps _ => forall₂_congr fun reached reachedOk =>
    and_congr_right fun _ => forall₂_congr fun advanced _ => ?_
  have outside := advanceSlotsAcross_fork_ne_izar schedule steps start reachedOk
  constructor
  · intro held upgrading pass due
    refine ⟨fun _ _ => held upgrading pass due, ?_⟩
    rintro pre rfl
    exact (UpgradeDraws.izar_iff pre).mp
      (held _ (pass.snoc_due due (upgradeNext_hegota pre)) (upgradeDue_izar_of_hegota schedule due))
  · intro held upgrading pass due
    obtain ⟨fork, state⟩ := upgrading
    by_cases heze : fork = .hegota
    · subst heze
      trivial
    by_cases izar : fork = .izar
    · subst izar
      obtain ⟨pre, toHeze, hezeDue, rfl⟩ := pass.izar_of (first := ⟨reached.fork, advanced⟩) rfl
        outside
      exact (UpgradeDraws.izar_iff pre).mpr ((held _ toHeze hezeDue).2 pre rfl)
    · exact (held _ pass due).1 heze izar
