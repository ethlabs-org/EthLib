import PqRing.Finality
import EthLib.Consensus.Proofs.Transition.Totality.UpgradeNext
import EthLib.Consensus.Proofs.Transition.Totality.ProposerLookahead
import EthLib.Consensus.Proofs.Transition.Totality.SyncCommittee
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Control: a Heze key registered after the last pre-fork finalized checkpoint is a ring candidate
on two branches under two keys

Ring lane R2 (#13 r586). It shows why the agreement theorem of `PqRing.Finality` needs the shared
finalized checkpoint at or after `PQ_FORK_EPOCH`.

The common state `heze` is a constructed minimal Heze state at slot 80, the first slot of epoch 10,
with `PQ_FORK_EPOCH = 10` and finalized epoch 5 (the FFG boundary control's state, finalized
later). It is not a run from genesis. Validator 0 is registered and at the PQ cap of the draw, 8192 ETH.
Validator 1 is active from epoch 0, with eligibility epoch 0, `0x01` credentials, no exit and no
registration.

On each branch, validator 1 registers under EthLib's Heze rule `processValidatorPqRegistrationRequest`
(heze/beacon-chain.md at b002504af), key A on one and key B on the other. The Heze rule writes no
eligibility epoch (`branch_eq`). The upgrade to PQ succeeds on both (`upgrade_ok`), carries the
registrations and the finalized checkpoint, and keeps the eligibility epoch 0.

So after the upgrade, on both branches, validator 1 is registered and `isAttestingCandidate` at
the upgrade epoch and the next, passing `hasFinalizedRegistration` with `0 ≤ 5`, under key A on one
branch and key B on the other, while both share the finalized checkpoint at epoch 5
(`heze_keys_split`). The registrations happen after epoch 5, so no checkpoint they share at or
after the eligibility epoch fixes the key: only a finalized checkpoint at or after
`PQ_FORK_EPOCH` does.

**The caveat this control supports (option (a), #13 r586).** Key agreement holds from the first
PQ-era finalized checkpoint on. The exposed tail is the Heze registrations written or rewritten
after the last pre-fork finalized checkpoint: normally about two epochs, longer under pre-fork
non-finality. A tail validator's double votes on two branches whose last shared finalized
checkpoint is before the fork are not attributable under one key, so accountable safety excludes
the tail's stake from such conflicts. A tail validator cannot re-register under PQ, since the PQ
rule refuses a registered validator. The clean fix is to activate the upgrade on a finalized
epoch, a fork-scheduling choice.

Registering at slot 80 stands for a Heze block of epoch 6 to 9; the Heze rule reads no epoch, so
the slot does not change its result. The ring's upgrade sets (L8's U5) read the same candidate
predicate.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.HezeKeyControl

open Base Uint64 EthLib.Consensus.Ring

/-- The PQ data of validator 0. -/
def signerKey : Vector UInt8 64 := Vector.replicate 64 7

/-- A registered validator at the cap of the draw, active from epoch 0. -/
def signer : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 8192000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- An unregistered validator, active from epoch 0, with an execution address and no exit. -/
def reserve : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 1, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.minimal .hegota where
  parentBlockHash := Vector.replicate 32 9
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 1
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 79
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- The common Heze state, as in the FFG boundary control but finalized at epoch 5 and with
nonzero PQ data for validator 0.

Only validator 0 registered a PQ key. -/
def heze : BeaconState Preset.minimal .hegota where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[signer, reserve] (fun h => absurd h (by decide))
  balances := ⟨#[8192000000000, 32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨5, Vector.replicate 32 3⟩
  currentJustifiedCheckpoint := ⟨5, Vector.replicate 32 3⟩
  finalizedCheckpoint := ⟨5, Vector.replicate 32 3⟩
  inactivityScores := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun _ => .of (SyncCommittee.empty Preset.minimal)
  nextSyncCommittee := fun _ => .of (SyncCommittee.empty Preset.minimal)
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 9
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[⟨0, signerKey⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  attesterRecords := fun h => absurd h (by decide)

/-- The minimal config with the PQ fork at epoch 10. -/
def config : Config := { Config.minimal with PQ_FORK_EPOCH := 10 }

/-- Key A: PQ data that is not a consolidation entry. -/
def keyA : Vector UInt8 64 := Vector.replicate 64 0xAA

/-- Key B: other PQ data that is not a consolidation entry. -/
def keyB : Vector UInt8 64 := Vector.replicate 64 0xBB

/-- The Heze registration of validator 1, from the address of its credentials. -/
def requestOf (key : Vector UInt8 64) : ValidatorPQRegistrationRequest :=
  ⟨Vector.replicate 20 1, reserve.pubkey, key⟩

/-- The common state with validator 1 registered under `key`. -/
def hezeWith (key : Vector UInt8 64) : BeaconState Preset.minimal .hegota :=
  { heze with validatorPqRegistrations := fun _ => ⟨#[⟨0, signerKey⟩, ⟨1, key⟩]⟩ }

/-- In the common state validator 1 is unregistered, and the finalized epoch 5 is before the
upgrade epoch 10. -/
theorem common_reads :
    1 ∉ pqRegisteredIndices heze ∧ heze.finalizedCheckpoint.epoch = 5 ∧
      getCurrentEpoch heze = 10 ∧ upgradeDue config ⟨.hegota, heze⟩ = true := by
  refine ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

/-- Branch A: the Heze rule registers key A and changes nothing else. -/
theorem branchA_eq :
    processValidatorPqRegistrationRequest heze (by decide) (requestOf keyA) = .ok (hezeWith keyA) := by
  with_unfolding_all rfl

/-- Branch B: the Heze rule registers key B and changes nothing else. -/
theorem branchB_eq :
    processValidatorPqRegistrationRequest heze (by decide) (requestOf keyB) = .ok (hezeWith keyB) := by
  with_unfolding_all rfl

/-- A successful upgrade to PQ carries the validator registrations and the finalized checkpoint. -/
theorem upgradeToPq_carries {config : Config} {pre : BeaconState Preset.minimal .hegota}
    {post : BeaconState Preset.minimal .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data ∧
      post.finalizedCheckpoint = pre.finalizedCheckpoint := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, _, -, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  · revert ok
    cases computeAttesterRecords config.MAX_ACTIVE_VALIDATORS pre <;>
      simp [liftSsz, Except.mapError, bind, Except.bind]

/-- The upgrade from `hezeWith key` succeeds.

Validator 0 is registered, active and at the cap of the draw, so the proposer draws end. -/
theorem upgrade_okA : ∃ post, upgradeToPq config (hezeWith keyA) = .ok post := by
  refine upgradeToPq_exists_ok (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) ?_
  intro delay out outOk post validators mixes registrations offset within
  have size := (computeValidators_spec outOk).1
  have capped : ∀ validator ∈ out,
      validator.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by
    intro validator member
    obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
    have hi : i < (hezeWith keyA).validators.data.size := size ▸ ho
    rw [(computeValidators_kept outOk i hi ho).2.2.1]
    have caps : ∀ v ∈ (hezeWith keyA).validators.data,
        v.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by decide +kernel
    exact caps _ (Array.getElem_mem hi)
  have upgraded := computeValidators_registered outOk (i := 0) (v := signer) rfl
    (by decide +kernel)
  have read : post.validators.data[0]? = some (computeRegisteredValidator (hezeWith keyA) signer) := by
    rw [validators]; exact upgraded
  have offsetLe : offset ≤ 1 := within
  have registeredMember : (⟨0, signerKey⟩ : ValidatorPQRegistration) ∈
      ((hezeWith keyA).validatorPqRegistrations (by decide)).data := by
    show _ ∈ #[_, _]
    simp
  refine ⟨by rw [validators, size]; decide, ProposersDrawEnd.of_atCap
    (drawFits_presets .pq).2 (validators ▸ capped)
    ⟨_, Array.mem_of_getElem? read, ?_, fun _ => rfl,
      fun _ => ⟨⟨0, signerKey⟩, registrations ▸ registeredMember, read⟩, by decide⟩
    (by rw [validators, size]; decide)⟩
  have cases : offset = 0 ∨ offset = 1 := by omega
  rcases cases with rfl | rfl <;> decide +kernel

/-- The upgrade from `hezeWith key` succeeds.

Validator 0 is registered, active and at the cap of the draw, so the proposer draws end. -/
theorem upgrade_okB : ∃ post, upgradeToPq config (hezeWith keyB) = .ok post := by
  refine upgradeToPq_exists_ok (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) ?_
  intro delay out outOk post validators mixes registrations offset within
  have size := (computeValidators_spec outOk).1
  have capped : ∀ validator ∈ out,
      validator.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by
    intro validator member
    obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
    have hi : i < (hezeWith keyB).validators.data.size := size ▸ ho
    rw [(computeValidators_kept outOk i hi ho).2.2.1]
    have caps : ∀ v ∈ (hezeWith keyB).validators.data,
        v.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by decide +kernel
    exact caps _ (Array.getElem_mem hi)
  have upgraded := computeValidators_registered outOk (i := 0) (v := signer) rfl
    (by decide +kernel)
  have read : post.validators.data[0]? = some (computeRegisteredValidator (hezeWith keyB) signer) := by
    rw [validators]; exact upgraded
  have offsetLe : offset ≤ 1 := within
  have registeredMember : (⟨0, signerKey⟩ : ValidatorPQRegistration) ∈
      ((hezeWith keyB).validatorPqRegistrations (by decide)).data := by
    show _ ∈ #[_, _]
    simp
  refine ⟨by rw [validators, size]; decide, ProposersDrawEnd.of_atCap
    (drawFits_presets .pq).2 (validators ▸ capped)
    ⟨_, Array.mem_of_getElem? read, ?_, fun _ => rfl,
      fun _ => ⟨⟨0, signerKey⟩, registrations ▸ registeredMember, read⟩, by decide⟩
    (by rw [validators, size]; decide)⟩
  have cases : offset = 0 ∨ offset = 1 := by omega
  rcases cases with rfl | rfl <;> decide +kernel

/-- After the upgrade of branch `keyA`, validator 1 is registered and a ring candidate at the
upgrade epoch and the next, through `hasFinalizedRegistration` with eligibility 0 and finalized
epoch 5, under `keyA`. -/
theorem candidate_after_upgrade_keyA {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config (hezeWith keyA) = .ok post) :
    keyOf post 1 = some keyA ∧ post.finalizedCheckpoint = heze.finalizedCheckpoint ∧
      ∀ e ∈ [(10 : Epoch), 11], 1 ∈ registeredIndices (initialRingState post) ∧
        isAttestingCandidate (initialRingState post) 1 e := by
  obtain ⟨regs, finalized⟩ := upgradeToPq_carries ok
  have read : post.validators.data[1]? =
      some (computeRegisteredValidator (hezeWith keyA) reserve) :=
    computeValidators_registered (upgradeToPq_validators ok) rfl (by decide +kernel)
  have one : (1 : ValidatorIndex).toNat = 1 := rfl
  refine ⟨?_, finalized, fun e member => ⟨?_, ?_⟩⟩
  · unfold keyOf regsOf
    rw [regs]
    rfl
  · unfold registeredIndices initialRingState
    simp only
    rw [regs]
    decide
  · unfold isAttestingCandidate hasFinalizedRegistration initialRingState
    simp only
    rw [one, read, finalized]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide

/-- After the upgrade of branch `keyB`, validator 1 is registered and a ring candidate at the
upgrade epoch and the next, through `hasFinalizedRegistration` with eligibility 0 and finalized
epoch 5, under `keyB`. -/
theorem candidate_after_upgrade_keyB {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config (hezeWith keyB) = .ok post) :
    keyOf post 1 = some keyB ∧ post.finalizedCheckpoint = heze.finalizedCheckpoint ∧
      ∀ e ∈ [(10 : Epoch), 11], 1 ∈ registeredIndices (initialRingState post) ∧
        isAttestingCandidate (initialRingState post) 1 e := by
  obtain ⟨regs, finalized⟩ := upgradeToPq_carries ok
  have read : post.validators.data[1]? =
      some (computeRegisteredValidator (hezeWith keyB) reserve) :=
    computeValidators_registered (upgradeToPq_validators ok) rfl (by decide +kernel)
  have one : (1 : ValidatorIndex).toNat = 1 := rfl
  refine ⟨?_, finalized, fun e member => ⟨?_, ?_⟩⟩
  · unfold keyOf regsOf
    rw [regs]
    rfl
  · unfold registeredIndices initialRingState
    simp only
    rw [regs]
    decide
  · unfold isAttestingCandidate hasFinalizedRegistration initialRingState
    simp only
    rw [one, read, finalized]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide

/-- **The control.** From one Heze state finalized at epoch 5, before the upgrade epoch 10,
validator 1 registers key A on one branch and key B on the other under the Heze rule. Both
upgrades succeed, both branches keep the finalized checkpoint of epoch 5, and on both validator 1
is a registered ring candidate at epochs 10 and 11, under different keys. -/
theorem heze_keys_split : ∃ postA postB,
    processValidatorPqRegistrationRequest heze (by decide) (requestOf keyA) = .ok (hezeWith keyA) ∧
    processValidatorPqRegistrationRequest heze (by decide) (requestOf keyB) = .ok (hezeWith keyB) ∧
    upgradeToPq config (hezeWith keyA) = .ok postA ∧
    upgradeToPq config (hezeWith keyB) = .ok postB ∧
    keyOf postA 1 = some keyA ∧ keyOf postB 1 = some keyB ∧ keyA ≠ keyB ∧
    postA.finalizedCheckpoint = heze.finalizedCheckpoint ∧
    postB.finalizedCheckpoint = heze.finalizedCheckpoint ∧
    heze.finalizedCheckpoint.epoch < config.PQ_FORK_EPOCH ∧
    ∀ e ∈ [(10 : Epoch), 11],
      (1 ∈ registeredIndices (initialRingState postA) ∧
        isAttestingCandidate (initialRingState postA) 1 e) ∧
      (1 ∈ registeredIndices (initialRingState postB) ∧
        isAttestingCandidate (initialRingState postB) 1 e) := by
  obtain ⟨postA, okA⟩ := upgrade_okA
  obtain ⟨postB, okB⟩ := upgrade_okB
  obtain ⟨keyA', finA, candA⟩ := candidate_after_upgrade_keyA okA
  obtain ⟨keyB', finB, candB⟩ := candidate_after_upgrade_keyB okB
  exact ⟨postA, postB, branchA_eq, branchB_eq, okA, okB, keyA', keyB', by decide, finA, finB,
    by decide, fun e member => ⟨candA e member, candB e member⟩⟩

#print axioms common_reads
#print axioms branchA_eq
#print axioms branchB_eq
#print axioms upgrade_okA
#print axioms upgrade_okB
#print axioms candidate_after_upgrade_keyA
#print axioms candidate_after_upgrade_keyB
#print axioms heze_keys_split

end EthLib.Consensus.HezeKeyControl
