import PqRing.Keys
import EthLib.Consensus.Transition.PqRegistrations

/-!
# Control: orbit-v2 admits a validator into the orbit candidates under two keys

Ring lane R2 (#13 r551), the orbit-v2 row of `statements.md`.

**This is a control against orbit-v2, not the ring.**

The ring's `isAttestingCandidate` requires `hasFinalizedRegistration`.

That check refuses both branches here (the fifth field of `reads`).

Spec: `specs/_features/pq/beacon-chain.md` of ethlabs-org/consensus-specs.

It is at f5eee2265, on the branch `pq-fast/gloas-min-orbit-v2`.

Its orbit candidates check only `activation_eligibility_epoch < epoch` (:1354).

- `getOrbitCandidateIndices` translates `get_orbit_candidate_indices` (:1334–1356) line for line.
- The registration is `processValidatorPqRegistrationRequestPq` below, the spec's PQ form.
  Its lines are :2757–2812; the ring removed it at ff6b25d3e.
  It forbids a rewrite.
  Validator 1 is unregistered in `common`, so each branch makes a first registration.

The state `common` is a constructed minimal PQ state at slot 96, epoch `r = 12`.

It is PQ from epoch 10, with finalized epoch 10.

It is not a run from genesis.

Validator 1 is active from epoch 0, does not exit, has `0x01` credentials and no registration.

Validator 0 holds a core record.

On one branch validator 1 late-registers key A, on the other key B (`late_keys_split`).

Both requests succeed and set its eligibility epoch to `r + 1 = 13`.

On both branches it is an orbit candidate of epoch `r + 2 = 14`, under different keys.

On both branches the finalized epoch stays 10.

Its activation needed a finalized eligibility epoch long before.

The late registration rewrites that epoch afterwards.

So `is_active_validator` does not imply a finalized key.

The candidate read is evaluated right after the request.

The rest of epoch 12 is argued from the spec, not checked here.

By that argument the rest of the epoch keeps the registrations.

It also keeps validator 1's activity, eligibility and records.

Orbit-v2 writes eligibility only at :1957, from `FAR_FUTURE_EPOCH`, and at :2812.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.OrbitV2Control

open Base Uint64 Ring

variable {preset : Preset}

/-- `is_registered_validator` (f5eee2265 :1100–1111). -/
def isRegisteredValidator (state : BeaconState preset .pq) (index : ValidatorIndex) : Bool :=
  -- `index in [registration.validator_index for registration in ...]`
  ((regsOf state).map (·.validatorIndex)).contains index

/-- The registered PQ data of a validator in orbit-v2, which reads keys from the registrations.

It is the first registration that names it (f5eee2265 `get_validator_xmss_pubkey`).

The ring reads the record instead (`Ring.keyOf`). -/
def regKeyOf (state : BeaconState preset .pq) (index : ValidatorIndex) :
    Option (Vector UInt8 72) :=
  ((regsOf state).find? (·.validatorIndex == index)).map (·.pqData)

/-- `get_validator_preregistration` (f5eee2265 :1614–1623): the first preregistration of the key. -/
def getValidatorPreregistration (state : BeaconState preset .pq) (pubkey : XMSSPubkey) :
    Option ValidatorPreregistration :=
  (state.validatorPreregistrations (by decide)).data.find? (·.pubkey == pubkey)

/-! ## Writers -/

/-- The two writes of a late registration (f5eee2265 :2804–2812).

The registration joins the end, and the validator at `position` gets the eligibility epoch. -/
def writeLateRegistration (state : BeaconState preset .pq)
    (position : Fin state.validators.data.size) (eligibility : Epoch)
    (registration : ValidatorPQRegistration) : BeaconState preset .pq :=
  let registrations := (state.validatorPqRegistrations (by decide)).data
  let state := state.putValidator position.val position.isLt
    { state.validators.data[position] with activationEligibilityEpoch := eligibility }
  -- `state.validator_pq_registrations.append(...)`
  { state with validatorPqRegistrations := fun _ => ⟨registrations.push registration⟩ }

/-- `process_validator_pq_registration_request` at PQ (f5eee2265 :2757–2812, byte-identical at b002504af and fa80959a1; removed at ff6b25d3e).

The checked addition is the uint64 overflow of `current_epoch + 1`.

Python raises it after the append; either way the request fails. -/
def processValidatorPqRegistrationRequestPq (state : BeaconState preset .pq)
    (request : ValidatorPQRegistrationRequest) :
    Except TransitionError (BeaconState preset .pq) := do
  let currentEpoch := getCurrentEpoch state
  -- `if request.validator_pubkey not in validator_pubkeys: return`
  let some position := findValidatorByPubkey state request.validatorPubkey | return state
  let validatorIndex ← liftAccessor (liftArith (ofNatChecked position.val))
  let validator := state.validators.data[position]
  -- Verify the validator is active, not exiting and not registered
  unless isActiveValidator validator currentEpoch do return state
  unless validator.exitEpoch == FAR_FUTURE_EPOCH do return state
  if isRegisteredValidator state validatorIndex then return state
  -- Verify the validator has execution withdrawal credentials
  unless hasExecutionWithdrawalCredential validator do return state
  -- Verify the request comes from the validator's withdrawal address
  unless credentialAddress validator.withdrawalCredentials == request.sourceAddress do
    return state
  -- Consolidation entries are processed only at the upgrade
  if isPqConsolidation request.pqData then return state
  -- Verify no validator, preregistration or pending deposit holds the key
  let pubkey := pqKey request.pqData
  let registrations := (state.validatorPqRegistrations (by decide)).data
  if registrations.any (pqKey ·.pqData == pubkey) then return state
  if (getValidatorPreregistration state pubkey).isSome then return state
  let depositPubkey : Cryptography.Bls.BLSPubkey :=
    ⟨XMSS_DEPOSIT_PREFIX ++ pubkey⟩
  if state.validators.data.any (·.pubkey == depositPubkey) then return state
  if (state.pendingDeposits (by decide)).data.any (·.pubkey == depositPubkey) then return state
  -- `validator.activation_eligibility_epoch = current_epoch + 1`
  let eligibility ← liftAccessor (liftArith (addChecked currentEpoch 1))
  return writeLateRegistration state position eligibility ⟨validatorIndex, request.pqData⟩

/-- orbit-v2's `AttesterRecord` (f5eee2265 :797–800).

The ring's EthLib state no longer has `attester_records`.

So the control carries orbit-v2's records beside the state. -/
structure AttesterRecord where
  validatorIndex : ValidatorIndex
  attesterActivationEpoch : Epoch
  attesterExitEpoch : Epoch
  deriving DecidableEq, Repr

/-- `get_orbit_candidate_indices` (:1334–1356).

`attesterRecords` is orbit-v2's `state.attester_records`.

`state.validators[index]` raises past the registry in Python; here such an index is no candidate.
Registrations name validators of the registry, so the two agree on reachable states. -/
def getOrbitCandidateIndices (attesterRecords : List AttesterRecord)
    (state : BeaconState preset .pq) (epoch : Epoch) : List ValidatorIndex :=
  -- No validator attests before the upgrade
  if epoch < state.forkVersions.epoch then [] else
  let registered :=
    (state.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)
  let core := (attesterRecords.filter fun record =>
    record.attesterActivationEpoch ≤ epoch && epoch < record.attesterExitEpoch).map
      (·.validatorIndex)
  registered.filter fun index =>
    match state.validators.data[index.toNat]? with
    | some validator =>
      isActiveValidator validator epoch
        -- Registered by the epoch before last, so before the shuffling is fixed
        && validator.activationEligibilityEpoch < epoch
        && !core.contains index
    | none => false


/-- Credentials with prefix `0x01` that name the address `10…10`. -/
def credentials : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then 1 else if i.val < 12 then 0 else 10

/-- The address of `credentials`. -/
def address : ExecutionAddress := Vector.replicate 20 10

/-- Validator 0: registered, in the core through its record. -/
def coreValidator : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, credentials, 2048000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

/-- Validator 1: active from epoch 0 before the upgrade, not exiting, `0x01` credentials.

It is not registered. -/
def late : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, credentials, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.minimal .pq where
  parentBlockHash := Vector.replicate 32 9
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 1
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 95
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- The common state: PQ from epoch 10, at slot 96 (epoch 12), finalized epoch 10. -/
def common : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 96
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 1, 10⟩
  latestBlockHeader := ⟨95, 0, Vector.replicate 32 6, Vector.replicate 32 0,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[coreValidator, late] (fun h => absurd h (by decide))
  balances := ⟨#[2048000000000, 32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨10, Vector.replicate 32 3⟩
  currentJustifiedCheckpoint := ⟨11, Vector.replicate 32 2⟩
  finalizedCheckpoint := ⟨10, Vector.replicate 32 3⟩
  inactivityScores := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun h => absurd h.2 (by decide)
  nextSyncCommittee := fun h => absurd h.2 (by decide)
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
  validatorPqRegistrations := fun _ => ⟨#[⟨0, Vector.replicate 72 7⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  builderPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => Vector.replicate _ default
  coreEntryBalance := fun _ => 0

/-- orbit-v2's attester records in `common`: validator 0 holds a core record from epoch 10.

A late registration does not write them, so both branches keep them. -/
def records : List AttesterRecord := [⟨0, 10, FAR_FUTURE_EPOCH⟩]

/-- Key A: PQ data that is not a consolidation entry. -/
def keyA : Vector UInt8 72 := Vector.replicate 72 0xAA

/-- Key B: other PQ data that is not a consolidation entry. -/
def keyB : Vector UInt8 72 := Vector.replicate 72 0xBB

/-- The late registration of validator 1, sent from its withdrawal address. -/
def requestOf (key : Vector UInt8 72) : ValidatorPQRegistrationRequest :=
  ⟨address, late.pubkey, key⟩

/-- Branch A. -/
def branchA : Except TransitionError (BeaconState Preset.minimal .pq) :=
  processValidatorPqRegistrationRequestPq common (requestOf keyA)

/-- Branch B. -/
def branchB : Except TransitionError (BeaconState Preset.minimal .pq) :=
  processValidatorPqRegistrationRequestPq common (requestOf keyB)

/-- What the control reads of a branch at validator 1, in five fields:

- its key;
- its eligibility epoch;
- the finalized epoch;
- whether it is an orbit candidate of epoch 14;
- whether the ring's `has_finalized_registration` would accept it, `eligibility ≤ finalized`. -/
def reads (result : Except TransitionError (BeaconState Preset.minimal .pq)) :
    Option (Option (Vector UInt8 72) × Epoch × Checkpoint × Bool × Bool) :=
  match result with
  | .ok s => some (regKeyOf s 1, eligibilityOf s 1, s.finalizedCheckpoint,
      (getOrbitCandidateIndices records s 14).contains 1,
      decide (eligibilityOf s 1 ≤ s.finalizedCheckpoint.epoch))
  | .error _ => none

/-- Validator 1 is unregistered and no orbit candidate of epoch 14 in the common state. -/
theorem common_reads :
    regKeyOf common 1 = none ∧ (getOrbitCandidateIndices records common 14).contains 1 = false := by
  decide +kernel

/-- Branch A: key A, eligibility 13, finalized 10, a candidate of epoch 14.

The snapshot rule refuses it. -/
theorem branchA_reads : reads branchA = some (some keyA, 13, common.finalizedCheckpoint, true, false) := by
  decide +kernel

/-- Branch B: key B, eligibility 13, finalized 10, a candidate of epoch 14.

The snapshot rule refuses it. -/
theorem branchB_reads : reads branchB = some (some keyB, 13, common.finalizedCheckpoint, true, false) := by
  decide +kernel

/-- The control: from one state, validator 1 is an orbit candidate of epoch `r + 2 = 14`.

That holds on both branches, under two different keys, and neither registration is finalized. -/
theorem late_keys_split : ∃ a b,
    branchA = .ok a ∧ branchB = .ok b ∧
    1 ∈ getOrbitCandidateIndices records a 14 ∧ 1 ∈ getOrbitCandidateIndices records b 14 ∧
    regKeyOf a 1 = some keyA ∧ regKeyOf b 1 = some keyB ∧ keyA ≠ keyB ∧
    a.finalizedCheckpoint = common.finalizedCheckpoint ∧
    b.finalizedCheckpoint = common.finalizedCheckpoint ∧
    a.finalizedCheckpoint.epoch < eligibilityOf a 1 ∧
    b.finalizedCheckpoint.epoch < eligibilityOf b 1 := by
  have ra := branchA_reads
  have rb := branchB_reads
  unfold reads at ra rb
  split at ra <;> rename_i a ha <;> simp at ra
  split at rb <;> rename_i b hb <;> simp at rb
  obtain ⟨ka, ea, fa, ca, sa⟩ := ra
  obtain ⟨kb, eb, fb, cb, sb⟩ := rb
  refine ⟨a, b, ha, hb, ca, cb, ka, kb,
    by decide, fa, fb, ?_, ?_⟩
  · rw [ea, fa]; decide
  · rw [eb, fb]; decide

#print axioms common_reads
#print axioms branchA_reads
#print axioms branchB_reads
#print axioms late_keys_split

end EthLib.Consensus.OrbitV2Control
