import EthLib.Consensus.Proofs.Transition.Totality.RewardsBeforeAltair
import EthLib.Consensus.Proofs.Transition.Totality.ProposerLookahead
import EthLib.Consensus.Proofs.Transition.Totality.SyncCommittee
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Transition.ForkBoundary

/-!
# A constructed-state control for the flags at the upgrade to PQ

One closed Heze state `pre` on the minimal preset is at slot 80, so at epoch 10.

`PQ_FORK_EPOCH` is 10.

It is a constructed state, not a run reached from genesis.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.

Validator 0 is active, has execution credentials, no PQ registration and no exit.

It set all three flags in epoch 10.

Validator 1 is active and registered, so it signs at PQ.

It holds the largest effective balance, so the proposer draws at PQ end.

The upgrade to PQ gives validator 0 the activation epoch `FAR_FUTURE_EPOCH` and carries its flag.

So the flags of `pre` sit only at active validators, and those of the upgraded state do not.

`FlagsAt` is the body of `FlagsActive` in `Proofs/Transition/Totality/FlagsActive`.

It is written out because that module does not build on this base yet.

Once it does, `FlagsActive state ↔ FlagsAt state` holds by `Iff.rfl`.
-/

namespace EthLib.Consensus.PqFlagsUpgradeControl

open Base Uint64

/-- Flags set only at active validators: the body of `FlagsActive`. -/
def FlagsAt {fork : Fork} (state : BeaconState Preset.minimal fork) : Prop :=
  ∀ altair : .altair ≤ fork, ∀ (j : Nat) (flags : ParticipationFlags) (validator : Validator),
    state.validators.data[j]? = some validator → flags ≠ 0 →
      ((state.previousEpochParticipation altair).data[j]? = some flags →
        isActiveValidator validator (getPreviousEpoch state)) ∧
      ((state.currentEpochParticipation altair).data[j]? = some flags →
        isActiveValidator validator (getCurrentEpoch state))

/-- The minimal configuration, with PQ from epoch 10. -/
def controlConfig : Config := { Config.minimal with PQ_FORK_EPOCH := 10 }

/-- An active validator with execution credentials and no exit. -/
def record (tag : UInt8) (effective : Gwei) : Validator :=
  ⟨⟨Vector.replicate 48 tag⟩, Vector.ofFn fun i => if i.val = 0 then 1 else 0, effective, false,
    0, 0, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- Validator 0: 32 ETH, unregistered. -/
def unregistered : Validator := record 1 32000000000

/-- Validator 1: the largest effective balance from Electra, registered. -/
def signer : Validator := record 2 2048000000000

/-- A bid with no value, for the payload fields of the state. -/
def emptyBid : ExecutionPayloadBid Preset.minimal .hegota where
  parentBlockHash := Vector.replicate 32 0
  parentBlockRoot := Vector.replicate 32 0
  blockHash := Vector.replicate 32 0
  prevRandao := Vector.replicate 32 0
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 79
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], fun _ => Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A sync committee of one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 1⟩, ⟨Vector.replicate 48 1⟩⟩

/-- The control state at slot 80. -/
def pre : BeaconState Preset.minimal .hegota where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨79, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[unregistered, signer] (fun _ => by decide)
  balances := ⟨#[32000000000, 2048000000000], fun _ => by decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], fun _ => by decide⟩
  currentEpochParticipation := fun _ => ⟨#[7, 0], fun _ => by decide⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0], fun _ => by decide⟩
  currentSyncCommittee := fun _ => .of committee
  nextSyncCommittee := fun _ => .of committee
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 0
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun _ => by decide⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun _ => by decide⟩
  pendingConsolidations := fun _ => ⟨#[], fun _ => by decide⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => emptyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun _ => by decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[⟨1, default⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)

/-- The validators that the upgrade assigns: validator 0 loses its activation epoch. -/
theorem computeValidators_pre :
    computeValidators controlConfig.MAX_ACTIVE_VALIDATORS
      controlConfig.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre =
      .ok #[{ unregistered with activationEpoch := FAR_FUTURE_EPOCH }, signer] := by
  decide +kernel

/-- A successful upgrade to PQ carries the current flags and the slot. -/
private theorem upgradeToPq_carried {config : Config} {p : BeaconState Preset.minimal .hegota}
    {post : BeaconState Preset.minimal .pq} (ok : upgradeToPq config p = .ok post) :
    (post.currentEpochParticipation (by decide)).data =
        (p.currentEpochParticipation (by decide)).data ∧ post.slot = p.slot := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨_, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

/-- A state whose first proposer lookahead is drawn has an upgraded form. -/
private theorem exists_of_lookahead {s : BeaconState Preset.minimal .pq}
    (drawn : ∃ lookahead, initializeProposerLookahead s = .ok lookahead) :
    ∃ post : BeaconState Preset.minimal .pq,
      (do
        let lookahead ← liftAccessor (initializeProposerLookahead s)
        pure { s with proposerLookahead := fun _ => lookahead } :
          Except TransitionError (BeaconState Preset.minimal .pq)) = .ok post := by
  obtain ⟨lookahead, drawn⟩ := drawn
  refine ⟨{ s with proposerLookahead := fun _ => lookahead }, ?_⟩
  simp only [liftAccessor, Except.mapError, drawn, bind, Except.bind, pure, Except.pure]

/-- The upgrade to PQ succeeds when it assigns validators and draws the first lookahead.

The lookahead must be drawn on every state with those validators and the slot. -/
private theorem upgradeToPq_ok_of {config : Config} {p : BeaconState Preset.minimal .hegota}
    {validators : Array Validator}
    (assigned : computeValidators config.MAX_ACTIVE_VALIDATORS
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY p = .ok validators)
    (drawn : ∀ s : BeaconState Preset.minimal .pq, s.validators.data = validators →
      s.slot = p.slot → ∃ lookahead, initializeProposerLookahead s = .ok lookahead) :
    ∃ post, upgradeToPq config p = .ok post := by
  unfold upgradeToPq
  rw [assigned]
  simp only [bind, Except.bind]
  split
  · refine exists_of_lookahead ?_
    exact drawn _ rfl rfl
  · rename_i too
    exact absurd (by decide) too

/-- The first proposer lookahead is drawn on a PQ state with the upgraded validators at epoch 10.

The signer is at the cap of the draw and active, so every draw ends. -/
private theorem lookahead_ok {s : BeaconState Preset.minimal .pq}
    (data : s.validators.data =
      #[{ unregistered with activationEpoch := FAR_FUTURE_EPOCH }, signer])
    (slot : s.slot = 80) : ∃ lookahead, initializeProposerLookahead s = .ok lookahead := by
  have epoch : getCurrentEpoch s = 10 := by
    simp only [getCurrentEpoch, slot]
    rfl
  refine initializeProposerLookahead_ok (by rw [epoch]; decide) (by decide) (by rw [epoch]; decide)
    fun offset small => ⟨by rw [data]; decide,
      ProposersDrawEnd.of_atCap (drawFits_presets _).2 ?_ ?_ (by rw [data]; decide)⟩
  · rw [data]
    decide
  · refine ⟨signer, by rw [data]; simp, ?_, by decide, by decide⟩
    have one : Preset.minimal.MIN_SEED_LOOKAHEAD.toNat = 1 := rfl
    rw [epoch]
    rcases (by omega : offset = 0 ∨ offset = 1) with rfl | rfl <;> decide

/-- The upgrade of `pre` succeeds. -/
theorem upgradeToPq_pre_ok : ∃ post, upgradeToPq controlConfig pre = .ok post :=
  upgradeToPq_ok_of computeValidators_pre fun _ data slot => lookahead_ok data slot

/-- Constructed state: the flags of `pre` sit only at active validators. -/
theorem flagsAt_pre : FlagsAt pre := by
  intro _ j flags validator found nonzero
  match j, found with
  | 0, found =>
    cases found
    exact ⟨fun _ => by decide, fun _ => by decide⟩
  | 1, found =>
    cases found
    refine ⟨fun flagged => ?_, fun flagged => ?_⟩ <;> cases flagged <;> exact absurd rfl nonzero

/-- Constructed state: every successful upgrade of `pre` sets a flag at an inactive validator. -/
theorem not_flagsAt_upgradeToPq {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq controlConfig pre = .ok post) : ¬ FlagsAt post := by
  intro holds
  have validators := upgradeToPq_validators ok
  rw [computeValidators_pre, Except.ok.injEq] at validators
  obtain ⟨flags, slot⟩ := upgradeToPq_carried ok
  have found : post.validators.data[0]? =
      some { unregistered with activationEpoch := FAR_FUTURE_EPOCH } := by
    rw [← validators]
    rfl
  have flagged : (post.currentEpochParticipation (by decide)).data[0]? = some 7 := by
    rw [flags]
    rfl
  have active := (holds (by decide) 0 7 _ found (by decide)).2 flagged
  have epoch : getCurrentEpoch post = 10 := by
    simp only [getCurrentEpoch, slot]
    rfl
  rw [epoch] at active
  exact absurd active (by decide)

/-- The next fork of a Heze state is PQ, by its upgrade. -/
private theorem upgradeNext_hegota (checks : SignatureChecks) {config : Config}
    {p : BeaconState Preset.minimal .hegota} {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config p = .ok post) :
    ∃ next, upgradeNext config checks ⟨.hegota, p⟩ = .ok next ∧ next.val = ⟨.pq, post⟩ := by
  simp only [upgradeNext, ok, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
    exists_eq_left']

/-- The control: the upgrade from Heze to PQ breaks the flags of a state where they hold.

So `FlagsActive.of_upgradeNext` without its PQ premise is false. -/
theorem upgradeNext_breaks_flagsAt (checks : SignatureChecks) :
    FlagsAt pre ∧ PendingWellFormed pre ∧
      ∃ post, upgradeNext controlConfig checks ⟨.hegota, pre⟩ = .ok post ∧
        post.val.fork = .pq ∧ ¬ FlagsAt post.val.state := by
  obtain ⟨post, ok⟩ := upgradeToPq_pre_ok
  obtain ⟨next, nextOk, value⟩ := upgradeNext_hegota checks ok
  exact ⟨flagsAt_pre, fun early => absurd early (by decide), next, nextOk, by rw [value],
    by rw [value]; exact not_flagsAt_upgradeToPq ok⟩

end EthLib.Consensus.PqFlagsUpgradeControl
