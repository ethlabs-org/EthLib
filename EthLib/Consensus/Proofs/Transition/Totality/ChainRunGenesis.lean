module

public import EthLib.Consensus.Proofs.Transition.Totality.ChainRunEmpty
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ChainRoots
-- The proofs use the private order of the consolidation queue along a run.
import all EthLib.Consensus.Proofs.Transition.PendingConsolidations
-- The proofs use the private relation of the deposits behind each key.
import all EthLib.Consensus.Proofs.Transition.RegisteredDeposits
-- The proofs use the private theorem on the empty slots of a scenario.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRunEmpty

/-!
# Proofs: a chain from genesis processes its slots through the Izar upgrade

The history from genesis proves every structural fact of the start state.

So the start state needs only its numeric bounds.

The history also proves that each BLS key of the registry is valid.

So the draws need only that each random search ends.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}

/-! ## The facts of a chain, from genesis -/

/-- A run keeps the two justified checkpoints equal through the first two epochs. -/
theorem Run.justifiedEarly {checks : SignatureChecks} {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) : JustifiedEarly x.state := by
  induction run with
  | nil =>
    obtain ⟨_, _, _, _, initialized⟩ := genesis
    exact .of_initializeBeaconStateFromEth1 initialized
  | snoc _ step held =>
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      exact JustifiedEarly.of_processUpgrades (forked := ⟨_, advanced⟩)
        (held.of_advanceSlot advancedOk) upgraded
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact held.of_frame (frame_processBlock blockRun.processedOk)

/-- Before Altair, a state holds no pending attestation. -/
private def NoPending (state : BeaconState preset fork) : Prop :=
  ∀ early : fork < .altair, (state.previousEpochAttestations early).data = #[] ∧
    (state.currentEpochAttestations early).data = #[]

/-- A step from a state without pending attestations leaves none. -/
private def KeepsNoPending (state after : BeaconState preset fork) : Prop :=
  NoPending state → NoPending after

private theorem keepsNoPending_setBalance {state after : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance index balance = .ok after) : KeepsNoPending state after := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact id

private theorem keepsNoPending_setValidatorAt {state after : BeaconState preset fork}
    {position : Nat} {validator : Validator}
    (set : state.setValidatorAt position validator = .ok after) : KeepsNoPending state after := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact id

/-- The steps of an epoch and of genesis add no pending attestation. -/
private theorem noPendingLaws : EpochFrameLaws (@KeepsNoPending preset fork) where
  refl _ := id
  trans one two := two ∘ one
  setValidatorAt := fun set _ _ _ _ _ => keepsNoPending_setValidatorAt set
  increaseBalance := fun computed => let ⟨_, set⟩ := increaseBalance_ok computed
    keepsNoPending_setBalance set
  decreaseBalance := fun computed => let ⟨_, set⟩ := decreaseBalance_ok computed
    keepsNoPending_setBalance set
  initiateValidatorExit := fun computed => by
    obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
    · exact id
    obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    rw [setValidator_eq_setValidatorAt] at set
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact id
  addValidatorToRegistry := fun computed _ => by
    unfold addValidatorToRegistry at computed
    split at computed
    · rename_i altair
      exact fun _ early => absurd altair (Nat.not_le_of_lt early)
    split at computed
    · cases computed
      exact id
    · cases computed
  eth1DataVotes _ _ := id
  inactivityScores _ _ := id
  slashings _ _ := id
  randaoMixes _ _ := id
  historicalRoots _ _ := id
  historicalSummaries _ _ := id
  participationRecords _ := fun none early => ⟨(none early).2, rfl⟩
  pendingDeposits _ _ _ := id
  pendingConsolidations _ _ := id
  syncCommittees _ _ _ := id
  proposerLookahead _ _ := id
  ptcWindow _ _ := id
  bookConsolidation _ _ _ _ _ _ _ _ _ := id
  coreEntryBalance _ _ := id
  attestingSets _ _ := id

/-- A genesis state built from deposits holds no pending attestation. -/
private theorem Genesis.noPending {checks : SignatureChecks} {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) : NoPending g.state := by
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  obtain ⟨_, _, _, activated, _, depositedOk, activatedOk, eq⟩ :=
    initializeBeaconStateFromEth1_ok initialized
  have deposits := foldlM_ok_rel KeepsNoPending noPendingLaws.refl noPendingLaws.trans
    (fun _ _ _ ok => by
      simp only [genesisDeposit, bind_ok_iff] at ok
      obtain ⟨_, _, deposited⟩ := ok
      obtain ⟨-, -, _, -, applied⟩ := processDeposit_ok deposited
      exact fun held => noPendingLaws.applyDeposit applied held) depositedOk
  have activations := foldlM_ok_rel KeepsNoPending noPendingLaws.refl noPendingLaws.trans
    (fun _ _ _ ok => by
      simp only [activateAtGenesis, bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, _, _, set⟩ := ok
      exact keepsNoPending_setValidatorAt set) activatedOk
  rw [eq]
  exact activations (deposits fun _ => ⟨rfl, rfl⟩)

/-- A run sets participation flags only at validators active in the epoch of the flag. -/
theorem Run.flagsActive {checks : SignatureChecks} {g x : ForkedBeaconState preset}
    (delay : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (genesis : Genesis config checks g) (run : Run config checks g x) : FlagsActive x.state := by
  have before := genesis.before
  refine flagsActive_of_chainSteps delay lookahead run.chainSteps
    (fun altair => absurd altair (Nat.not_le_of_lt before))
    (fun early => ⟨fun _ member => ?_, fun _ member => ?_⟩)
    (.of_lt (Nat.lt_trans before (by decide)) _)
  · simp [(genesis.noPending early).1] at member
  · simp [(genesis.noPending early).2] at member

/-- **From genesis, the numeric bounds of a state make it the start of a chain.**

The chain starts at the epoch of the state, before any block.

The history proves the other facts of `ChainHolds`.

The state is from Altair on, so it has no pending attestation. -/
theorem ChainHolds.of_genesis {checks : SignatureChecks} {g x : ForkedBeaconState preset}
    {start : RunStart} {step : BlockStep} {budget : Nat}
    (genesis : Genesis config checks g) (run : Run config checks g x) (altair : .altair ≤ x.fork)
    (caps : CapOrder preset) (window : RingWindow preset)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (bounded : RunBounded config start budget 0 x.state)
    (budgeted : effectiveBalanceSum x.state ≤ budget) :
    ChainHolds config start step budget (getCurrentEpoch x.state).toNat 0 x.state := by
  have early : g.fork < .pq := Nat.lt_trans genesis.before (by decide)
  refine RunHolds.toChainHolds_step (startEpoch := (getCurrentEpoch x.state).toNat)
    { started := Nat.le_refl _
      invariant := run.invariant genesis.invariant
      shaped := run.shaped genesis caps fun _ => order
      wellFormed := .of_altair altair _
      resolved := .of_altair altair _
      early := run.justifiedEarly genesis
      voted := .of_altair altair _
      bounded := by rwa [Nat.sub_self]
      quietCurrent := fun late => absurd late (Nat.lt_irrefl _)
      quiet := fun late => by omega
      exiting := run_slashed_exit_assigned run genesis caps withdrawable
      queued := run.pendingConsolidationsOrdered_apart genesis withdrawable
      flagged := run.flagsActive inclusion window.seedRoom genesis
      registrations := run.registrationsReachable genesis
      sets := run.attestingSetsWellFormed window.seedRoom (.of_lt early _)
      orbitSizes := run.orbitSizes early
      ring := run.ringHolds window.1 window.2 (.of_lt early _ _)
      scheduled := run.fork_ne_izar genesis } budgeted

/-! ## The keys that the draws read -/

/-- A BLS signature that verifies has a valid key. -/
private theorem keyValidatePoint_of_verify {key : Cryptography.Bls.BLSPubkey} {message : ByteArray}
    {signature : Cryptography.Bls.BLSSignature}
    (verified : Cryptography.Bls.Signatures.verify key message signature = true) :
    ∃ point, Cryptography.Bls.G1.keyValidatePoint key.bytes = .ok point := by
  unfold Cryptography.Bls.Signatures.verify Cryptography.Bls.Signatures.coreVerify at verified
  simp only [exactBytes?_bytesOfVector] at verified
  split at verified
  · cases verified
  · rw [Bool.and_eq_true] at verified
    obtain ⟨-, checked⟩ := verified
    split at checked
    · cases checked
    · rename_i point ok
      exact ⟨point, ok⟩

/-- Before Izar, a registry whose keys come from accepted deposits has only valid BLS keys. -/
private theorem DepositsWitnessed.keysValid {inputs : DepositData → Prop}
    {state : BeaconState preset fork} (early : fork < .izar)
    (held : DepositsWitnessed config .bls inputs state) :
    ∀ validator ∈ state.validators.data,
      ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point := by
  intro validator member
  obtain ⟨data, -, same, accepted⟩ := held.keys validator.pubkey
    (List.mem_map_of_mem (Array.mem_toList_iff.mpr member))
  rw [← same]
  have valid := accepted.resolve_right fun ⟨late, _⟩ => Nat.not_le_of_lt early late
  simp only [isValidDepositSignature, isValidDepositMessageSignature, bind_ok_iff, pure,
    Except.pure, Except.ok.injEq] at valid
  obtain ⟨_, -, _, -, verified⟩ := valid
  exact keyValidatePoint_of_verify verified

/-- Before Izar, each step of a chain keeps the relation to the accepted deposits. -/
private theorem Kept.of_chainSteps {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) x y) (early : y.fork < .izar) :
    Kept config checks (fun _ => True) x.state y.state := by
  induction steps with
  | refl => exact .refl _
  | tail _ step ih =>
    refine (ih (Nat.lt_of_le_of_lt step.fork_le early)).trans ?_
    cases step with
    | slot ok => exact .step (.slot ok) (fun _ _ => trivial) early
    | block _ _ _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact .processBlock blockRun.processedOk fun _ _ => trivial

/-- The BLS keys that the sync committee draw of an epoch end reads are valid.

It is the `keys` field of `EpochDrawsEnd`. -/
def SyncKeysValid (config : Config) (checks : SignatureChecks) (state : BeaconState preset fork) :
    Prop :=
  .altair ≤ fork ∧ fork < .izar →
    (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
    ∀ ready, EpochTrace.run (EpochStage.action config checks) readyStages state = .ok ready →
      ∀ validator ∈ ready.validators.data,
        ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point

/-- `DrawsEndOfCandidates`, where each epoch end may take the BLS keys that it reads as valid.

So it asks only that each search ends once it has a validator to pick.

Before Izar it also holds the need for active validators.

A proposer or sync committee draw needs one.

From Gloas each slot's payload committee needs a member, so an epoch needs `SLOTS_PER_EPOCH`.

`DrawsEndOfKeys.drawsEndOfCandidates` proves the keys from genesis under BLS checks. -/
def DrawsEndOfKeys (config : Config) (checks : SignatureChecks) (forked : ForkedBeaconState preset)
    (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    ((reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot reached.state = .ok cached →
        SyncKeysValid config checks cached → EpochDrawsEndOfCandidates config checks cached) ∧
    ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
          upgrading.fork ≠ .izar → UpgradeDrawsEnd upgrading

/-- **On a chain from genesis with BLS checks, the draws read only valid keys.**

A key enters the registry only with a deposit whose signature verifies, so the key is valid. -/
theorem DrawsEndOfKeys.drawsEndOfCandidates {g forked : ForkedBeaconState preset} {count : Nat}
    (genesis : Genesis config .bls g)
    (steps : Relation.ReflTransGen (ChainStep config .bls) g forked)
    (draws : DrawsEndOfKeys config .bls forked count) :
    DrawsEndOfCandidates config .bls forked count := by
  refine fun n below reached reachedOk => ⟨fun boundary cached cachedOk =>
    (draws n below reached reachedOk).1 boundary cached cachedOk ?_,
    (draws n below reached reachedOk).2⟩
  intro forks _ ready readyOk
  obtain ⟨_, _, _, _, initialized⟩ := genesis
  have start := (depositsWitnessed_genesis initialized).mono fun _ _ => trivial
  have before := (Kept.of_chainSteps (steps.trans (advanceSlotsAcross_chainSteps reachedOk))
    forks.2).2.1 forks.2 start
  have cachedKept : Kept config .bls (fun _ => True) reached.state cached := by
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact .of_validators
  exact ((cachedKept.trans (.epochTrace (EpochTrace.run_ok_iff.mp readyOk))).2.1 forks.2
    before).keysValid forks.2

/-! ## The chain from genesis -/

/-- **After a chain from genesis, the empty slots through the Izar upgrade succeed.**

It is `processSlotsAcross_exists_ok_of_chain_pqMainnetWideScheduled_of_start` with a history.

The history proves the structure of the start state, so `bounded` asks only for numbers:

- the balances and pending deposits are at most 48 million ETH together;
- the validators and pending deposits are at most 2.7 million together;
- the queues, the churns, the scores and the histories stay within `RunStart.mainnetWide`.

The start state is from Altair on, so the chain needs no epoch limit.

The checks are the BLS ones, so the history also makes valid each key that a draw reads.

`signers`, `floors`, `enough`, `draws` and `izarInputs` stay, for the reasons in that theorem.

`run` and `chain` take the blocks up to the last one as accepted.

The theorem covers the crossing into Izar only when no block follows it. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnetWideScheduled_of_genesis
    {count : Nat} {spent : ChainSpend}
    {g forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (scheduled : config.RescheduledFrom Config.mainnet)
    -- The chain runs from genesis to the state where the window of 4441 epochs starts.
    (genesis : Genesis config .bls g) (run : Run config .bls g forked)
    (altair : .altair ≤ forked.fork)
    (early : (getCurrentEpoch forked.state).toNat ≤ 2 ^ 40)
    -- The numbers of the start state are within those of `RunStart.mainnetWide`.
    (bounded : RunBounded config (RunStart.mainnetWide (getCurrentEpoch forked.state).toNat)
      (171 * 10 ^ 15) 0 forked.state)
    (chain : ScenarioChainAboveFloor config BlockLimits.mainnetWide (16 * 10 ^ 9) .bls forked
      count spent reached)
    (spentLe : spent ≤ BlockStep.pqMainnetWide.allowance)
    (later : reached.state.slot < slot)
    -- The advance ends at most 4441 epochs past the epoch of the start state.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + 4441)
    -- Before Izar, at the end of the epoch of the last block and of the next one.
    --
    -- It asks nothing with at least 3 million ETH active.
    (signers : SignersEarlyBelowFloor config .bls reached (slot.toNat - reached.state.slot.toNat))
    -- The same two epoch ends, only if the last block is already at Izar.
    (floors : .pq ≤ reached.fork → ScenarioEndsFromAt config (16 * 10 ^ 9) .bls reached
      (min (slot.toNat - reached.state.slot.toNat) (64 - reached.state.slot.toNat % 32)))
    -- From Izar, 32 unslashed validators are active two epochs after each epoch end.
    (enough : EnoughActiveAtEnds config .bls reached (slot.toNat - reached.state.slot.toNat))
    -- Each search that has a validator to pick ends, which depends on hashes.
    (draws : DrawsEndOfKeys config .bls reached (slot.toNat - reached.state.slot.toNat))
    (izarInputs : IzarUpgradeInputs config .bls reached (slot.toNat - reached.state.slot.toNat)) :
    ∃ after, processSlotsAcross config .bls reached slot = .ok after ∧
      ChainHolds config
        ((RunStart.mainnetWide (getCurrentEpoch forked.state).toNat).spend spent)
        (BlockStep.pqMainnetWide.spend spent) (171 * 10 ^ 15)
        (getCurrentEpoch forked.state).toNat count after.state := by
  have member : MainnetMember config := scheduled
  -- Phase 0 has no queue, no payment and no registration.
  have phase0 := genesis.phase0
  have none : ∀ {later : Fork}, .altair ≤ later → ¬ later ≤ g.fork := fun altair le =>
    absurd (Nat.le_trans altair le) (by rw [phase0]; decide)
  have inside : UpgradeIndicesInside g.state :=
    ⟨fun late => absurd late (none (by decide)), fun late => absurd late (none (by decide)),
      fun late => absurd late.1 (none (by decide)), fun late => absurd late (none (by decide)),
      fun late => absurd late (none (by decide))⟩
  have history := run.chainSteps.trans chain.chainSteps
  -- The effective balances are at most 4/3 of 48 million ETH.
  have budgeted : effectiveBalanceSum forked.state ≤ 171 * 10 ^ 15 := by
    rcases bounded.effective with le | le
    · have effective : (RunStart.mainnetWide (getCurrentEpoch forked.state).toNat).effective =
        48 * 10 ^ 15 := rfl
      omega
    · have quotient : Preset.mainnet.HYSTERESIS_QUOTIENT.toNat = 4 := by decide
      have down : Preset.mainnet.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat = 1 := by decide
      have supply : (RunStart.mainnetWide (getCurrentEpoch forked.state).toNat).supply =
        48 * 10 ^ 15 := rfl
      rw [quotient, down, supply] at le
      omega
  have holds := ChainHolds.of_genesis (step := BlockStep.pqMainnetWide) genesis run altair
    .mainnet .mainnet (by decide) (by decide) member.withdrawable bounded budgeted
  have result := processSlotsAcross_exists_ok_of_scenarioEmpty member
    (scenarioNumbers_pqMainnetWide early reached.fork) (member.quietRun _) holds chain
    spentLe later within
    (fun before => absurd (Nat.le_trans altair (fork_le_of_chainSteps chain.chainSteps))
      (Nat.not_le_of_lt before))
    (.of_start (UpgradeIndicesInside.of_chainSteps history fun _ => inside) member.izarBounds)
    (builderRegistrationsBounded_of_chainSteps (bound := 0) run.chainSteps
      fun heze => absurd heze.1 (none (by decide)))
    (Nat.zero_le _) signers floors
    (member.drawsEnd enough (draws.drawsEndOfCandidates genesis history)) izarInputs
  rwa [Nat.zero_add] at result

end EthLib.Consensus
