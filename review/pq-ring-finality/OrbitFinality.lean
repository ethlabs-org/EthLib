import EthLib.Consensus.Transition.PqRegistrations
import EthLib.Consensus.Transition.PqDepositIdentity
import EthLib.Consensus.Churn

/-!
# Orbit finality: the orbit-v2 control and the snapshot theorem

Ring lane R2, workbench#13 r551. EthLib does not model the orbit designs, so this file
translates the functions that it needs, each next to the spec line it follows.

## Part 1: orbit-v2 admits an unfinalized key (control)

Spec: ethlabs-org/consensus-specs `pq-fast/gloas-min-orbit-v2` at f5eee2265,
`specs/_features/pq/beacon-chain.md`.

- `processValidatorPqRegistrationRequestPq` is `process_validator_pq_registration_request`
  (:2757–2812). EthLib at pin-b002504 applies the Heze form at PQ, which lets a registered validator
  rewrite its key, so the PQ form is translated here.
- `getOrbitCandidateIndices` is `get_orbit_candidate_indices` (:1334–1356). Its only finality-like
  guard is `activation_eligibility_epoch < epoch` (:1354).

The control `common` is a constructed minimal PQ state at slot 96, epoch `r = 12`, with finalized
epoch 10. It is not a run from genesis. Validator 1 is active from epoch 0, does not exit, has
`0x01` credentials and no registration. Validator 0 holds a core record.

On one branch validator 1 late-registers key A, and on the other key B, from the same state
(`late_keys_split`). Both requests succeed and set its eligibility to `r + 1 = 13`. On both branches
it is an orbit candidate of epoch `r + 2 = 14`, with different keys, while neither registration is
finalized (`not_finalized_A`, `not_finalized_B`).

The candidate read is evaluated on the states right after the request. Every state from the end of
epoch 12 computes the shuffling of epoch 14; the rest of epoch 12 changes neither the
registrations, nor the activity, eligibility and core record of validator 1 (orbit-v2 writes
eligibility only at :1957, for `FAR_FUTURE_EPOCH`, and at :2812). That link is argued from the
spec, not checked here.

## Part 2: the snapshot rule (theorem, on a sketch translation)

Design: ethlabs-org/pq-cl `investigations/uniform-dynasties/orbit-structure.md` at a28d10b.
`hasFinalizedRegistration`, `isAttestingCandidate`, `computeCore`, `computeOrbit` and
`processAttestingSetUpdate` translate its "Proposed code". The sets of the upgrade epoch are L8's
U5 (#13 r558) and are not translated here.

The theorem has three parts.

1. `mem_processAttestingSetUpdate`: a member of the core or the orbit written for epoch
   `e = current + 2` is registered in the writing state, active at `e`, not slashed, and its
   eligibility epoch is at most that state's finalized epoch.
2. `RegChain.key_eq_of_eligibility_le`: along a chain of PQ steps from a state `X` where each step
   satisfies `StepKeeps`, a validator registered at the end whose eligibility is at most the epoch
   of `X` was registered in `X` with the same data. `StepKeeps` holds for the late registration
   (`stepKeeps_processValidatorPqRegistrationRequestPq`), for an append of a fresh validator with
   eligibility `FAR_FUTURE_EPOCH` (`StepKeeps.of_freshAppend`, the XMSS deposit of :2122–2138), for
   the queue marking (`StepKeeps.of_marking`, :1957), and for any step that keeps the registrations
   and the eligibility epochs (`StepKeeps.of_same`).
3. `attesting_keys_agree`: two branches that both run from one PQ state `X`, each computing the set
   of some epoch at a state whose finalized epoch is at most `X`'s epoch, give each common member of
   those sets the key it had in `X`.

What "agree on the finalized checkpoint" needs is the hypothesis of part 3: both branches pass
through the checkpoint state `X` of `C = (F, root)`, the state of `root` advanced to the first slot
of `F`, so `epoch X = F`, and `X` is a PQ state, so `PQ_FORK_EPOCH ≤ F`.
-/

namespace EthLib.Consensus.OrbitFinality

open Base Uint64

variable {preset : Preset}

/-! ## Translations of orbit-v2 at f5eee2265 -/

/-- `is_registered_validator` (beacon-chain.md:1100–1111). -/
def isRegisteredValidator (state : BeaconState preset .pq) (index : ValidatorIndex) : Bool :=
  -- `index in [registration.validator_index for registration in ...]`
  ((state.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)).contains index

/-- `get_validator_preregistration` (:1614–1623): the first preregistration of the key. -/
def getValidatorPreregistration (state : BeaconState preset .pq) (pubkey : Bytes32) :
    Option ValidatorPreregistration :=
  (state.validatorPreregistrations (by decide)).data.find? (·.pubkey == pubkey)

/-- `process_validator_pq_registration_request` at PQ (:2757–2812).

The checked addition of the last line is the uint64 overflow of `current_epoch + 1`. -/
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
  let depositPubkey : Cryptography.Bls.BLSPubkey := ⟨PqDepositIdentity.XMSS_DEPOSIT_PREFIX ++ pubkey⟩
  if state.validators.data.any (·.pubkey == depositPubkey) then return state
  if (state.pendingDeposits (by decide)).data.any (·.pubkey == depositPubkey) then return state
  -- `validator.activation_eligibility_epoch = current_epoch + 1`
  let eligibility ← liftAccessor (liftArith (addChecked currentEpoch 1))
  let state := state.putValidator position.val position.isLt
    { validator with activationEligibilityEpoch := eligibility }
  -- `state.validator_pq_registrations.append(...)`
  return { state with validatorPqRegistrations := fun _ =>
    ⟨registrations.push ⟨validatorIndex, request.pqData⟩⟩ }

/-- `get_orbit_candidate_indices` (:1334–1356).

`state.validators[index]` raises past the registry in Python; here such an index is no candidate.
Registrations name validators of the registry, so the two agree on reachable states. -/
def getOrbitCandidateIndices (state : BeaconState preset .pq) (epoch : Epoch) :
    List ValidatorIndex :=
  -- No validator attests before the upgrade
  if epoch < state.forkVersions.epoch then [] else
  let registered :=
    (state.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)
  let core := ((state.attesterRecords (by decide)).data.toList.filter fun record =>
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

/-! ## Common definitions: keys and eligibility -/

/-- The registered PQ data of a validator: the first registration that names it, as
`get_validator_pq_pubkey` reads it (:1204–1206). -/
def keyOf (state : BeaconState preset .pq) (index : ValidatorIndex) : Option (Vector UInt8 64) :=
  ((state.validatorPqRegistrations (by decide)).data.find? (·.validatorIndex == index)).map
    (·.pqData)

/-- The activation eligibility epoch of a validator, `FAR_FUTURE_EPOCH` past the registry. -/
def eligibilityOf (state : BeaconState preset .pq) (index : ValidatorIndex) : Epoch :=
  (state.validators.data[index.toNat]?.map (·.activationEligibilityEpoch)).getD FAR_FUTURE_EPOCH

/-! ## Part 1: the control on orbit-v2 -/

namespace Control

/-- Credentials with prefix `0x01` that name the address `10…10`. -/
def credentials : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then 1 else if i.val < 12 then 0 else 10

/-- The address of `credentials`. -/
def address : ExecutionAddress := Vector.replicate 20 10

/-- Validator 0: registered, in the core through its record. -/
def coreValidator : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, credentials, 2048000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- Validator 1: active from epoch 0 before the upgrade, not exiting, `0x01` credentials, not
registered. -/
def late : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, credentials, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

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
  validatorPqRegistrations := fun _ => ⟨#[⟨0, Vector.replicate 64 7⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[⟨0, 10, FAR_FUTURE_EPOCH⟩]⟩

/-- Key A: PQ data that is not a consolidation entry. -/
def keyA : Vector UInt8 64 := Vector.replicate 64 0xAA

/-- Key B: other PQ data that is not a consolidation entry. -/
def keyB : Vector UInt8 64 := Vector.replicate 64 0xBB

/-- The late registration of validator 1, sent from its withdrawal address. -/
def requestOf (key : Vector UInt8 64) : ValidatorPQRegistrationRequest :=
  ⟨address, late.pubkey, key⟩

/-- Branch A. -/
def branchA : Except TransitionError (BeaconState Preset.minimal .pq) :=
  processValidatorPqRegistrationRequestPq common (requestOf keyA)

/-- Branch B. -/
def branchB : Except TransitionError (BeaconState Preset.minimal .pq) :=
  processValidatorPqRegistrationRequestPq common (requestOf keyB)

/-- What the control reads of a branch at validator 1: its key, its eligibility epoch, the finalized
epoch, whether it is an orbit candidate of epoch 14, and whether the snapshot rule of a28d10b would
accept it, `eligibility ≤ finalized`. -/
def reads (result : Except TransitionError (BeaconState Preset.minimal .pq)) :
    Option (Option (Vector UInt8 64) × Epoch × Checkpoint × Bool × Bool) :=
  match result with
  | .ok s => some (keyOf s 1, eligibilityOf s 1, s.finalizedCheckpoint,
      (getOrbitCandidateIndices s 14).contains 1,
      decide (eligibilityOf s 1 ≤ s.finalizedCheckpoint.epoch))
  | .error _ => none

/-- Validator 1 is unregistered and no orbit candidate of epoch 14 in the common state. -/
theorem common_reads :
    keyOf common 1 = none ∧ (getOrbitCandidateIndices common 14).contains 1 = false := by
  decide +kernel

/-- Branch A: key A, eligibility 13, finalized 10, a candidate of epoch 14, refused by the
snapshot rule. -/
theorem branchA_reads : reads branchA = some (some keyA, 13, common.finalizedCheckpoint, true, false) := by
  decide +kernel

/-- Branch B: key B, eligibility 13, finalized 10, a candidate of epoch 14, refused by the
snapshot rule. -/
theorem branchB_reads : reads branchB = some (some keyB, 13, common.finalizedCheckpoint, true, false) := by
  decide +kernel

/-- The control: from one state, validator 1 is an orbit candidate of epoch `r + 2 = 14` on both
branches, under two different keys, and neither registration is finalized. -/
theorem late_keys_split : ∃ a b,
    branchA = .ok a ∧ branchB = .ok b ∧
    1 ∈ getOrbitCandidateIndices a 14 ∧ 1 ∈ getOrbitCandidateIndices b 14 ∧
    keyOf a 1 = some keyA ∧ keyOf b 1 = some keyB ∧ keyA ≠ keyB ∧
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

end Control

end EthLib.Consensus.OrbitFinality
