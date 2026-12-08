module

public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.RegisteredEligible
public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Consensus.Proofs.Containers.Requests
public import EthLib.Serialization.Proofs.Ssz.Typed.Root

/-!
# A whole-block control at PQ, by the symbolic route

The controls are constructed-state: one closed PQ state `s0` at epoch 10 and one block `block0`
at slot 80, on the minimal preset.
None of them builds a run from genesis, and none assumes that `processBlock` succeeds.

Every root that the block checks enters the state or the block as the term `rootOf x`.
`hashTreeRoot_total` shows that the root of `x` exists, so `hashTreeRoot x = .ok (rootOf x)`.
No SHA-256 or Keccak-256 value is evaluated, and the VRF root is the climb of the reveal itself.

The parent payload carries two full withdrawal requests.
The first exits the reserve validator 0 through `initiateReserveExit`, from 14/14 to 11/11.
The second exits the registered validator 1 through `initiateValidatorExit`, at epoch 15.
`blockControl_not_registryLifecycle` and `blockControl_not_registeredEligible` read the two.
-/

namespace EthLib.Consensus.PqBlockControl

open Base Uint64 Serialization.Ssz

/-! ## 1. The roots, read from successful primitive steps -/

/-- The root of a value, or 32 zero bytes when its root fails. -/
def rootOf {α : Type} [SszType α] (a : α) : Root :=
  match SszType.hashTreeRoot a with
  | .ok r => r
  | .error _ => Vector.replicate 32 0

/-- A root that the read returns is the root that `rootOf` gives. -/
theorem rootOf_eq {α : Type} [SszType α] {a : α} {r : Root}
    (rooted : SszType.hashTreeRoot a = .ok r) : rootOf a = r := by
  unfold rootOf
  rw [rooted]

/-! ## 2. The configuration, the validators and the requests -/

/-- The minimal configuration, with PQ from epoch 9 and no wait before an exit request. -/
def blockConfig : Config :=
  { Config.minimal with PQ_FORK_EPOCH := 9, SHARD_COMMITTEE_PERIOD := 0 }

/-- The reviewer's reserve validator: compounding, unscheduled, not replaced, exit and withdrawal
14. -/
def reserveRecord : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 32000000000, false, 5, FAR_FUTURE_EPOCH, 14,
    14⟩

/-- An active compounding validator with no exit: the registered proposer. -/
def signer : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The full withdrawal request of the reserve validator, from the address in its credentials. -/
def reserveRequest : WithdrawalRequest :=
  ⟨Vector.replicate 20 2, ⟨Vector.replicate 48 7⟩, 0⟩

/-- The full withdrawal request of the signer, from the address in its credentials. -/
def signerRequest : WithdrawalRequest :=
  ⟨Vector.replicate 20 2, ⟨Vector.replicate 48 9⟩, 0⟩

/-- The requests of the parent payload: the two full withdrawal requests. -/
def parentRequests : ExecutionRequests Preset.minimal .pq :=
  { ExecutionRequests.empty Preset.minimal .pq with
    withdrawals := ⟨#[reserveRequest, signerRequest], fun h => absurd h (by decide)⟩ }

/-! ## 3. The block -/

/-- The block hash of the parent payload. -/
def parentHash : Hash32 := Vector.replicate 32 1

/-- The bid of the block: a self-build with no value, on the parent payload. -/
def childBid : ExecutionPayloadBid Preset.minimal .pq where
  parentBlockHash := parentHash
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 3
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 80
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- The VRF reveal of the block: zero secret and zero branch. -/
def vrfProof : VRFProof := Vector.replicate _ (Vector.replicate 32 0)

/-- The VRF root that the reveal opens at slot 80, as a term. -/
def vrfRoot : Root :=
  (Cryptography.Merkle.climb (m := Id) (fun _ left right => hashVrfChildren left right)
    ⟨0, (80 : UInt64).toNat⟩ (computeVrfLeaf vrfProof[0] 80) (vrfProof.toList.drop 1)).run

/-- The body: the VRF reveal, the bid and the parent requests; every list of operations empty. -/
def blockBody : BeaconBlockBody Preset.minimal .pq where
  randaoReveal := fun h => absurd h (by decide)
  vrfReveal := fun _ => vrfProof
  eth1Data := fun h => absurd h (by decide)
  graffiti := Vector.replicate 32 0
  proposerSlashings := ⟨#[], fun h => absurd h (by decide)⟩
  attesterSlashings := ⟨#[], fun h => absurd h (by decide)⟩
  attestations := ⟨#[], fun h => absurd h (by decide)⟩
  deposits := fun h => absurd h (by decide)
  voluntaryExits := fun h => absurd h (by decide)
  syncAggregate := fun h => absurd h.2 (by decide)
  executionPayload := fun h => absurd h.2 (by decide)
  blsToExecutionChanges := fun h => absurd h.2 (by decide)
  blobKzgCommitments := fun h => absurd h.2 (by decide)
  executionRequests := fun h => absurd h.2 (by decide)
  signedExecutionPayloadBid := fun _ =>
    ⟨childBid, fun h => absurd h (by decide), fun _ => Vector.replicate _ 0⟩
  payloadAttestations := fun h => absurd h.2 (by decide)
  parentExecutionRequests := fun _ => parentRequests

/-- The block at slot 80, by validator 1, on the given parent root. -/
def theBlock (parentRoot : Root) : BeaconBlock Preset.minimal .pq :=
  ⟨80, 1, parentRoot, Vector.replicate 32 0, blockBody⟩

/-! ## 4. The state -/

/-- The latest block header: slot 70, of an epoch with no pending payment. -/
def parentHeader : BeaconBlockHeader :=
  ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0, Vector.replicate 32 8⟩

/-- The bid of the parent, at slot 79, committing to the given root of requests. -/
def parentBid (requestsRoot : Root) : ExecutionPayloadBid Preset.minimal .pq :=
  { childBid with
    parentBlockHash := Vector.replicate 32 9
    blockHash := parentHash
    slot := 79
    executionRequestsRoot := requestsRoot }

/-- PQ data whose second half is the given VRF root. -/
def pqData (vrf : Root) : Vector UInt8 64 := Vector.replicate 32 (0 : UInt8) ++ vrf

/-- A closed PQ state at epoch 10: validator 0 is the reserve validator, validator 1 the
registered signer, who proposes slot 80. Its parent bid commits to `requestsRoot`. -/
def blockState (requestsRoot vrf : Root) : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := parentHeader
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[reserveRecord, signer] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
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
  proposerLookahead := fun _ => Vector.replicate _ 1
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => parentBid requestsRoot
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[⟨1, pqData vrf⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩

/-- The control state: its parent bid commits to the root of the parent requests, and the
registration of validator 1 carries the VRF root that the reveal opens. -/
def s0 : BeaconState Preset.minimal .pq := blockState (rootOf parentRequests) vrfRoot

/-- The control block: its parent root is the root of the latest block header. -/
def block0 : BeaconBlock Preset.minimal .pq := theBlock (rootOf parentHeader)

/-! ## 5. The roots exist -/

-- The lawful SSZ type of a block body needs these sizes nonzero.
instance : NeZero Preset.minimal.BYTES_PER_LOGS_BLOOM.toNat := ⟨by decide⟩
instance : NeZero Preset.minimal.SYNC_COMMITTEE_SIZE.toNat := ⟨by decide⟩
instance : NeZero Preset.minimal.MAX_COMMITTEES_PER_SLOT.toNat := ⟨by decide⟩
instance : NeZero Preset.minimal.PTC_SIZE.toNat := ⟨by decide⟩

/-- A fork-chosen list whose count and elements are sized is sized. -/
theorem forkList_sized {α : Type} [SszType α] {switch fork : Fork} {limit : Nat}
    (l : ForkList switch fork α limit) (count : l.data.size < 2 ^ 256)
    (each : ∀ a ∈ l.data.toList, CommitmentSized (SszType.desc α) (SszType.toValue a)) :
    CommitmentSized (SszType.desc (ForkList switch fork α limit)) (SszType.toValue l) := by
  have values : ∀ v ∈ l.data.toList.map SszType.toValue, CommitmentSized (SszType.desc α) v := by
    intro v member
    obtain ⟨a, inside, rfl⟩ := List.mem_map.mp member
    exact each a inside
  have length : (l.data.toList.map (SszType.toValue (α := α))).length < 2 ^ 256 := by
    simpa using count
  show CommitmentSized (if switch ≤ fork then _ else _) (.seq _)
  split
  · exact .progressiveList length values
  · exact .list length values

/-- A progressive list whose count and elements are sized is sized. -/
theorem progressiveList_sized {α : Type} [SszType α] (l : ProgressiveList α)
    (count : l.data.size < 2 ^ 256)
    (each : ∀ a ∈ l.data.toList, CommitmentSized (SszType.desc α) (SszType.toValue a)) :
    CommitmentSized (SszType.desc (ProgressiveList α)) (SszType.toValue l) := by
  have values : ∀ v ∈ l.data.toList.map SszType.toValue, CommitmentSized (SszType.desc α) v := by
    intro v member
    obtain ⟨a, inside, rfl⟩ := List.mem_map.mp member
    exact each a inside
  have length : (l.data.toList.map (SszType.toValue (α := α))).length < 2 ^ 256 := by
    simpa using count
  exact .progressiveList length values

/-- The parent requests have every count below `2^256`. -/
theorem parentRequests_sized : SszType.Sized parentRequests := by
  have gloas : Fork.glamsterdam ≤ Fork.pq := by decide
  have heze : Fork.hegota ≤ Fork.pq := by decide
  unfold SszType.Sized SszType.desc SszType.toValue ExecutionRequests.instSszType
    SszType.forkContainer
  simp [SszType.progressiveContainer, SszFields.descs, SszFields.toValues, parentRequests,
    ExecutionRequests.empty, gloas, heze]
  refine .progressiveContainer fun pair member => ?_
  simp only [List.zip_cons_cons, List.mem_cons] at member
  repeat' rcases member with rfl | member
  all_goals first
    | exact forkList_sized _ (by decide) (fun a _ => SszType.sized_of_countsBounded (by decide) a)
    | exact progressiveList_sized _ (by decide)
        (fun a _ => SszType.sized_of_countsBounded (by decide) a)

/-- The bid of the block has every count below `2^256`. -/
theorem childBid_sized : SszType.Sized childBid := by
  unfold SszType.Sized SszType.desc SszType.toValue ExecutionPayloadBid.instSszType
  simp [SszType.progressiveContainer, SszFields.descs, SszFields.toValues, childBid]
  refine .progressiveContainer fun pair member => ?_
  simp only [List.zip_cons_cons, List.mem_cons] at member
  repeat' rcases member with rfl | member
  all_goals first
    | exact SszType.sized_of_countsBounded (by decide) _
    | exact forkList_sized _ (by decide) (fun a _ => SszType.sized_of_countsBounded (by decide) a)

/-- The signed bid of the block has every count below `2^256`. -/
theorem signedBid_sized :
    CommitmentSized (SszType.desc (SignedExecutionPayloadBid Preset.minimal .pq))
      (SszType.toValue (⟨childBid, fun h => absurd h (by decide), fun _ => Vector.replicate _ 0⟩ :
        SignedExecutionPayloadBid Preset.minimal .pq)) := by
  have before : ¬ Fork.pq < Fork.pq := by decide
  unfold SszType.desc SszType.toValue instSszTypeSignedExecutionPayloadBid
  simp [SszType.container, SszFields.descs, SszFields.toValues, before]
  refine .container fun pair member => ?_
  simp only [List.zip_cons_cons, List.mem_cons] at member
  repeat' rcases member with rfl | member
  all_goals first
    | exact SszType.sized_of_countsBounded (by decide) _
    | exact childBid_sized

/-- The block body has every count below `2^256`. -/
theorem blockBody_sized : SszType.Sized blockBody := by
  have gloas : Fork.glamsterdam ≤ Fork.pq := by decide
  have altair : Fork.altair ≤ Fork.pq := by decide
  have bellatrix : Fork.bellatrix ≤ Fork.pq := by decide
  have capella : Fork.shapella ≤ Fork.pq := by decide
  have deneb : Fork.dencun ≤ Fork.pq := by decide
  have electra : Fork.pectra ≤ Fork.pq := by decide
  have samePq : ¬ Fork.pq < Fork.pq := by decide
  have heze : ¬ Fork.pq < Fork.hegota := by decide
  have beforeGloas : ¬ Fork.pq < Fork.glamsterdam := by decide
  unfold SszType.Sized SszType.desc SszType.toValue BeaconBlockBody.instSszType
    SszType.forkContainer
  simp [SszType.progressiveContainer, SszFields.descs, SszFields.toValues, blockBody, gloas,
    altair, bellatrix, capella, deneb, electra, samePq, heze, beforeGloas]
  refine .progressiveContainer fun pair member => ?_
  simp only [List.zip_cons_cons, List.mem_cons] at member
  repeat' rcases member with rfl | member
  all_goals first
    | exact SszType.sized_of_countsBounded (by decide) _
    | exact forkList_sized _ (by decide) (fun a _ => SszType.sized_of_countsBounded (by decide) a)
    | exact forkList_sized _ (by decide) (fun a member => nomatch member)
    | exact parentRequests_sized
    | exact signedBid_sized

/-- The reveal opens `vrfRoot` at slot 80. -/
theorem vrfRoot_valid : isValidVrfProof vrfRoot 80 vrfProof = true := by
  unfold isValidVrfProof vrfRoot
  exact beq_self_eq_true _

/-! ## 6. Primitive steps -/

section Steps

variable {preset : Preset} {fork : Fork} {config : Config}

/-- The first position with a key, read through the predicate instead of the recursion. -/
theorem located_at {s : BeaconState preset fork} {pubkey : Cryptography.Bls.BLSPubkey} (i : Nat)
    (inside : i < s.validators.data.size) (hit : (s.validators.data[i].pubkey == pubkey) = true)
    (earlier : ∀ j (lt : j < i),
      ((s.validators.data[j]'(Nat.lt_trans lt inside)).pubkey == pubkey) = false) :
    findValidatorByPubkey s pubkey = some ⟨i, inside⟩ :=
  Array.findFinIdx?_eq_some_iff.mpr ⟨hit, fun j lt held =>
    Bool.false_ne_true ((earlier j.val lt).symm.trans held)⟩

/-- Arbitrary-state (copy of the control in `Controls.lean`): from PQ, a full withdrawal request
from the credentials' address of a reserve validator returns the state of its reserve exit. -/
theorem processWithdrawalRequest_of_reserveExit {electra : .pectra ≤ fork} (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} {request : WithdrawalRequest}
    (full : request.amount = FULL_EXIT_REQUEST_AMOUNT)
    {position : Fin s.validators.data.size}
    (located : findValidatorByPubkey s request.validatorPubkey = some position)
    {index : ValidatorIndex} (checked : ofNatChecked position.val = .ok index)
    (credentials : (hasExecutionWithdrawalCredential s.validators.data[position] &&
      credentialAddress s.validators.data[position].withdrawalCredentials ==
        request.sourceAddress) = true)
    (exited : PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH s index = .ok (t, true)) :
    processWithdrawalRequest config s electra request = .ok t := by
  have lifted : liftAccessor (liftArith (ofNatChecked position.val)) =
      (.ok index : Except TransitionError ValidatorIndex) := by
    simp [liftAccessor, liftArith, checked, Except.mapError]
  have reserve : liftAccessor (PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH s index) =
      (.ok (t, true) : Except TransitionError _) := by
    simp [liftAccessor, exited, Except.mapError]
  unfold processWithdrawalRequest
  simp only [full, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, located, bind, Except.bind, lifted, credentials, Bool.not_true, pq,
    decide_true, Bool.true_and, reserve, pure, Except.pure]

/-- Arbitrary-state: from PQ, a full withdrawal request of a validator outside the reserve, from
its credentials' address, that may request and owes no partial withdrawal, returns the state of
`initiateValidatorExit`. -/
theorem processWithdrawalRequest_of_exit {electra : .pectra ≤ fork} (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} {request : WithdrawalRequest}
    (full : request.amount = FULL_EXIT_REQUEST_AMOUNT)
    {position : Fin s.validators.data.size}
    (located : findValidatorByPubkey s request.validatorPubkey = some position)
    {index : ValidatorIndex} (checked : ofNatChecked position.val = .ok index)
    (credentials : (hasExecutionWithdrawalCredential s.validators.data[position] &&
      credentialAddress s.validators.data[position].withdrawalCredentials ==
        request.sourceAddress) = true)
    (kept : PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH s index = .ok (s, false))
    (allowed : canRequest config s s.validators.data[position] = .ok true)
    (owed : getPendingBalanceToWithdraw s electra index = .ok 0)
    (exited : initiateValidatorExit config s index = .ok t) :
    processWithdrawalRequest config s electra request = .ok t := by
  have lifted : liftAccessor (liftArith (ofNatChecked position.val)) =
      (.ok index : Except TransitionError ValidatorIndex) := by
    simp [liftAccessor, liftArith, checked, Except.mapError]
  have reserve : liftAccessor (PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH s index) =
      (.ok (s, false) : Except TransitionError _) := by
    simp [liftAccessor, kept, Except.mapError]
  have pending : liftAccessor (getPendingBalanceToWithdraw s electra index) =
      (.ok 0 : Except TransitionError Gwei) := by
    simp [liftAccessor, owed, Except.mapError]
  have exit : liftAccessor (initiateValidatorExit config s index) =
      (.ok t : Except TransitionError _) := by
    simp [liftAccessor, exited, Except.mapError]
  unfold processWithdrawalRequest
  simp only [full, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, located, bind, Except.bind, lifted, credentials, pq, decide_true, Bool.true_and,
    reserve, allowed, pending, exit]

/-- A fold of two elements in `Except`, as two binds. -/
theorem foldlM_pair {ε α β : Type} (f : β → α → Except ε β) (init : β) (a b : α) :
    #[a, b].foldlM f init = (f init a >>= fun x => f x b >>= fun y => pure y) :=
  rfl

end Steps

/-- Heze is at or before PQ. -/
theorem hezePq : Fork.hegota ≤ Fork.pq := by decide

/-- The VRF root of validator 1 is the second half of its registration. -/
theorem vrfRoot_of {st : BeaconState Preset.minimal .pq} {vr : Root}
    (regs : (st.validatorPqRegistrations hezePq).data = #[⟨1, pqData vr⟩]) :
    getValidatorVrfRoot st hezePq 1 = vr := by
  unfold getValidatorVrfRoot
  rw [regs]
  have found : #[(⟨1, pqData vr⟩ : ValidatorPQRegistration)].find? (·.validatorIndex == 1) =
      some ⟨1, pqData vr⟩ := rfl
  rw [found]
  ext i hi
  simp only [Vector.getElem_ofFn, pqData]
  rw [Vector.getElem_append_right (by omega) (by omega)]
  simp

/-- From PQ the RANDAO reveal of validator 1 is valid when the reveal opens the VRF root of its
registration. -/
theorem randaoValid {checks : SignatureChecks} {st : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq} {proposer : Validator} {vr : Root}
    (regs : (st.validatorPqRegistrations hezePq).data = #[⟨1, pqData vr⟩])
    (slot : st.slot = 80) (reveal : body.vrfReveal (Nat.le_refl _) = vrfProof)
    (opened : isValidVrfProof vr 80 vrfProof = true) :
    randaoRevealValid blockConfig checks st body 1 proposer = .ok true := by
  unfold randaoRevealValid
  rw [dite_eq_right (show ¬ Fork.pq < Fork.pq by decide)]
  simp only [vrfRoot_of regs, slot, reveal, opened]
  rfl

/-- One step of a sequence, given the value of the first as an explicit argument. -/
theorem step_ok {ε α β : Type} (a : α) {x : Except ε α} {g : α → Except ε β} {y : β}
    (first : x = .ok a) (rest : g a = .ok y) : x >>= g = .ok y :=
  bind_ok_iff.mpr ⟨a, first, rest⟩

/-- One step of a sequence, given the value of the first. -/
theorem bind_ok_of {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {a : α} {y : β}
    (first : x = .ok a) (rest : g a = .ok y) : x >>= g = .ok y :=
  bind_ok_iff.mpr ⟨a, first, rest⟩

/-- A sized value has its `rootOf` as its root. -/
theorem hashTreeRoot_rootOf {α : Type} [SszType α] [LawfulSszType α] {a : α}
    (sized : SszType.Sized a) : SszType.hashTreeRoot a = .ok (rootOf a) := by
  obtain ⟨r, rooted⟩ := SszType.hashTreeRoot_total sized
  rw [rootOf_eq rooted]
  exact rooted

/-- The reserve validator after its reserve exit, with exit and withdrawal 11. -/
def reserveExited : Validator := { reserveRecord with exitEpoch := 11, withdrawableEpoch := 11 }

/-- The state after the reserve exit of validator 0. -/
def sA : BeaconState Preset.minimal .pq := s0.putValidator 0 (by decide) reserveExited

/-- Constructed-state: the reserve exit of validator 0 succeeds and writes 11/11. -/
theorem reserveExitA :
    PqDeposits.initiateReserveExit blockConfig.PQ_FORK_EPOCH s0 0 = .ok (sA, true) := by
  have read : getValidator s0 0 = .ok reserveRecord := rfl
  have epoch : getCurrentEpoch s0 = 10 := rfl
  unfold PqDeposits.initiateReserveExit
  rw [read, epoch]
  rfl

/-- Constructed-state: the request of validator 0 runs its reserve exit. -/
theorem stepA : processWithdrawalRequest blockConfig s0 (by decide) reserveRequest = .ok sA :=
  processWithdrawalRequest_of_reserveExit (by decide) rfl
    (located_at 0 (by decide) (by decide) fun _ lt => absurd lt (Nat.not_lt_zero _)) rfl
    (by decide) reserveExitA

/-- The state after the exit of validator 1: exit 15, withdrawal `15 + 256`, half the churn
of epoch 15 spent. -/
def sB : BeaconState Preset.minimal .pq :=
  ({ sA with exitBalanceToConsume := fun _ => 32000000000, earliestExitEpoch := fun _ => 15 } :
    BeaconState Preset.minimal .pq).putValidator 1 (by decide)
    { signer with exitEpoch := 15, withdrawableEpoch := 271 }

/-- Constructed-state: validator 1 is not in the reserve, so its reserve exit does nothing. -/
theorem reserveExitB :
    PqDeposits.initiateReserveExit blockConfig.PQ_FORK_EPOCH sA 1 = .ok (sA, false) := by
  have read : getValidator sA 1 = .ok signer := rfl
  have epoch : getCurrentEpoch sA = 10 := rfl
  unfold PqDeposits.initiateReserveExit
  rw [read, epoch]
  rfl

/-- Constructed-state: validator 1 may request an exit. -/
theorem canRequestB : canRequest blockConfig sA signer = .ok true := by
  have epoch : getCurrentEpoch sA = 10 := rfl
  unfold canRequest
  rw [epoch]
  rfl

/-- Constructed-state: validator 1 owes no partial withdrawal. -/
theorem owedB : getPendingBalanceToWithdraw sA (by decide) 1 = .ok 0 := by
  rfl

/-- Two arrays of two entries zip entry by entry. -/
theorem zip_pair {α β : Type} (a b : α) (c d : β) : #[a, b].zip #[c, d] = #[(a, c), (b, d)] := by
  apply Array.toList_inj.mp
  simp

/-- With only the second validator marked, the sum is its effective balance. -/
theorem sumMarked_pair (v w : Validator) :
    sumMarked #[v, w] #[false, true] = w.effectiveBalance.toNat := by
  unfold sumMarked
  rw [zip_pair]
  simp

/-- Constructed-state: before the exit of validator 1, only it is active, with 32 ETH. -/
theorem activeBalanceB :
    getTotalActiveBalance (removeValidatorPqRegistration sA 1) = .ok 32000000000 := by
  have epoch : getCurrentEpoch (removeValidatorPqRegistration sA 1) = 10 := rfl
  have active : getActiveValidatorIndicesChecked (removeValidatorPqRegistration sA 1) 10 =
      .ok [1] := rfl
  have data : (removeValidatorPqRegistration sA 1).validators.data =
      #[reserveExited, signer] := rfl
  unfold getTotalActiveBalance getTotalBalance
  rw [epoch, active]
  simp only [bind, Except.bind]
  rw [data, show markIndices (Array.size #[reserveExited, signer]) [1] = #[false, true] from rfl,
    sumMarked_pair]
  rfl

/-- Constructed-state: the exit churn of epoch 10 is the minimum, 64 ETH. -/
theorem exitChurnB :
    exitChurnLimit blockConfig (removeValidatorPqRegistration sA 1) = .ok 64000000000 := by
  unfold exitChurnLimit getExitChurnLimit
  rw [ite_eq_left (by decide), activeBalanceB]
  rfl

/-- The first exit epoch from epoch 10 is `10 + 1 + 4`. -/
theorem exitEpochB : liftArith (computeActivationExitEpoch Preset.minimal 10) = .ok 15 := rfl

/-- The epoch of the state before the exit of validator 1. -/
theorem epochR : getCurrentEpoch (removeValidatorPqRegistration sA 1) = 10 := rfl

/-- Constructed-state: the exit of validator 1 takes epoch 15 and half its churn. -/
theorem exitQueueB : computeExitEpochAndUpdateChurn blockConfig (removeValidatorPqRegistration sA 1)
    (by decide) signer.effectiveBalance = .ok ({ removeValidatorPqRegistration sA 1 with
      exitBalanceToConsume := fun _ => 32000000000, earliestExitEpoch := fun _ => 15 }, 15) := by
  unfold computeExitEpochAndUpdateChurn
  rw [epochR, exitEpochB, exitChurnB]
  rfl

/-- Constructed-state: the exit of validator 1 succeeds, at epoch 15. -/
theorem exitB : initiateValidatorExit blockConfig sA 1 = .ok sB := by
  have read : getValidator sA 1 = .ok signer := rfl
  unfold initiateValidatorExit
  rw [read]
  simp only [bind, Except.bind]
  rw [ite_eq_right (by decide)]
  unfold exitQueue
  rw [dite_eq_left (show Fork.pectra ≤ Fork.pq by decide), exitQueueB]
  rfl

/-- Constructed-state: the request of validator 1 runs its exit. -/
theorem stepB : processWithdrawalRequest blockConfig sA (by decide) signerRequest = .ok sB :=
  processWithdrawalRequest_of_exit (by decide) rfl
    (located_at 1 (by decide) (by decide) fun j lt => by
      obtain rfl : j = 0 := by omega
      revert lt
      decide)
    rfl (by decide) reserveExitB canRequestB owedB exitB

/-- Constructed-state: the requests of the parent payload run the two withdrawal requests. -/
theorem requestsStep :
    processParentRequests blockConfig SignatureChecks.acceptAll s0 (by decide) parentRequests =
      .ok sB := by
  unfold processParentRequests
  refine bind_ok_of (a := s0) rfl ?_
  refine bind_ok_of (a := sB) ?_ ?_
  · exact (foldlM_pair _ _ reserveRequest signerRequest).trans
      (bind_ok_of stepA (bind_ok_of stepB rfl))
  rfl

/-- The state after the parent payload. -/
def s1 : BeaconState Preset.minimal .pq :=
  { sB with
    executionPayloadAvailability := fun _ => ⟨(Vector.replicate _ false).set 6 true (by decide)⟩
    latestBlockHash := fun _ => parentHash }

/-- The state after the header. -/
def s2 : BeaconState Preset.minimal .pq :=
  { s1 with
    latestBlockHeader := ⟨80, 1, rootOf parentHeader, Vector.replicate 32 0, rootOf blockBody⟩ }

/-- The state after the withdrawals, which are none. -/
def s3 : BeaconState Preset.minimal .pq :=
  { s2 with
    payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
    builderPendingWithdrawals := fun _ => ⟨#[]⟩
    pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
    nextWithdrawalValidatorIndex := fun _ => 0 }

/-- Constructed-state: after the parent payload, the parent is full. -/
theorem parentFull : isParentBlockFull s2 (by decide) = true := rfl

/-- Constructed-state: no queued builder withdrawal. -/
theorem builderWithdrawalsNone : getBuilderWithdrawals s2 (by decide) 0 #[] = .ok (#[], 0, 0) := rfl

/-- Constructed-state: no queued partial withdrawal. -/
theorem partialWithdrawalsNone :
    getPendingPartialWithdrawals s2 (by decide) 0 #[] = .ok (#[], 0, 0) := rfl

/-- Constructed-state: no builder to sweep. -/
theorem builderSweepNone : getBuildersSweepWithdrawals s2 (by decide) 0 #[] = .ok (#[], 0, 0) := rfl

/-- Constructed-state: the sweep visits both validators and withdraws nothing. -/
theorem validatorSweepNone :
    getValidatorsSweepWithdrawals s2 (by decide) 0 #[] = .ok (#[], 0, 2) := rfl

/-- Constructed-state: applying no withdrawal moves the sweep back to validator 0. -/
theorem withdrawalsApplied :
    applyExpectedWithdrawals s2 (by decide) ⟨#[], 0, 0, 0, 2⟩ = .ok s3 := rfl

/-- Constructed-state: the state expects no withdrawal. -/
theorem expectedNone : getExpectedWithdrawals s2 (by decide) = .ok ⟨#[], 0, 0, 0, 2⟩ := by
  unfold getExpectedWithdrawals
  dsimp only
  rw [dite_eq_left (show Fork.glamsterdam ≤ Fork.pq by decide)]
  apply step_ok _ builderWithdrawalsNone
  dsimp only
  rw [dite_eq_left (show Fork.pectra ≤ Fork.pq by decide)]
  apply step_ok _ partialWithdrawalsNone
  dsimp only
  rw [dite_eq_left (show Fork.glamsterdam ≤ Fork.pq by decide)]
  apply step_ok _ builderSweepNone
  dsimp only
  apply step_ok _ validatorSweepNone
  rfl

/-- Constructed-state: the parent payload is full and applies its requests. -/
theorem parentStep
    (requestsRooted : SszType.hashTreeRoot parentRequests = .ok (rootOf parentRequests)) :
    processParentExecutionPayload blockConfig SignatureChecks.acceptAll s0 (by decide)
      blockBody = .ok s1 := by
  unfold processParentExecutionPayload
  dsimp only
  split
  · rename_i empty
    exact (empty rfl).elim
  apply step_ok (rootOf parentRequests)
  · unfold parentRequestsRoot
    rw [dite_eq_left (show Fork.pq ≤ Fork.pq by decide)]
    split
    · rename_i early
      exact absurd early (by decide : ¬ computeEpochAtSlot Preset.minimal 79 < 9)
    · exact liftSsz_ok.mpr requestsRooted
  apply step_ok (())
  · exact ensure_ok_iff.mpr rfl
  unfold applyParentExecutionPayload
  apply step_ok (())
  · rfl
  apply step_ok (())
  · rfl
  apply step_ok (())
  · rfl
  apply step_ok (())
  · rfl
  apply step_ok (())
  · rfl
  apply step_ok (s0)
  · exact rfl
  apply step_ok (sB)
  · exact requestsStep
  apply bind_ok_of
  · rfl
  rfl

/-- Constructed-state: the header passes with the computed roots and the lookahead proposer. -/
theorem headerStep (headerRooted : SszType.hashTreeRoot parentHeader = .ok (rootOf parentHeader))
    (bodyRooted : SszType.hashTreeRoot blockBody = .ok (rootOf blockBody)) :
    processBlockHeader s1 block0 = .ok s2 := by
  unfold processBlockHeader
  apply step_ok (())
  · rfl
  apply step_ok (())
  · rfl
  apply step_ok (1)
  · rfl
  apply step_ok (())
  · rfl
  apply step_ok (rootOf parentHeader)
  · exact liftSsz_ok.mpr headerRooted
  apply step_ok (())
  · exact ensure_ok_iff.mpr rfl
  apply step_ok (rootOf blockBody)
  · exact liftSsz_ok.mpr bodyRooted
  apply bind_ok_of
  · rfl
  apply step_ok (())
  · rfl
  rfl

/-- Constructed-state: the withdrawals of a full parent are none here. -/
theorem withdrawalsStep (payload : Until .glamsterdam .pq (ExecutionPayload Preset.minimal .pq)) :
    processWithdrawals s2 (by decide) payload = .ok s3 := by
  unfold processWithdrawals
  rw [dite_eq_left (show Fork.glamsterdam ≤ Fork.pq by decide), ite_eq_left parentFull]
  exact step_ok _ expectedNone (liftAccessor_ok.mpr withdrawalsApplied)

/-- The state after the bid. -/
def s4 : BeaconState Preset.minimal .pq :=
  { s3 with latestExecutionPayloadBid := fun _ => childBid }

/-- Constructed-state: the self-built bid passes its checks. -/
theorem bidStep :
    processExecutionPayloadBid blockConfig SignatureChecks.acceptAll s3 (by decide)
      (blockBody.signedExecutionPayloadBid (by decide)) = .ok s4 := by
  have empty : SignedExecutionPayloadBid.signatureEmpty
      (blockBody.signedExecutionPayloadBid (by decide)) = true := by
    unfold SignedExecutionPayloadBid.signatureEmpty
    rw [dite_eq_right (show ¬ Fork.pq < Fork.pq by decide)]
    exact beq_self_eq_true _
  have builder : checkBidBuilder blockConfig SignatureChecks.acceptAll s3 (by decide)
      (blockBody.signedExecutionPayloadBid (by decide)) = .ok () := by
    unfold checkBidBuilder
    dsimp only
    split
    · exact ensure_ok_iff.mpr ⟨rfl, empty⟩
    · rename_i other
      exact absurd rfl other
  have checked : checkExecutionPayloadBid blockConfig SignatureChecks.acceptAll s3 (by decide)
      (blockBody.signedExecutionPayloadBid (by decide)) = .ok () := by
    unfold checkExecutionPayloadBid
    apply step_ok () builder
    rfl
  unfold processExecutionPayloadBid
  apply step_ok () checked
  rfl

/-! ## 7. The block runs -/

/-- Constructed-state: the block succeeds on the state. Validator 0 leaves the reserve with exit
and withdrawal 11, validator 1 gets exit 15, and the registration of validator 1 stays. -/
theorem blockRun (engine : ExecutionEngine Preset.minimal .pq) :
    ∃ t, processBlock blockConfig SignatureChecks.acceptAll engine s0 block0 = .ok t ∧
      t.validators.data[0]? = some reserveExited ∧
      t.validators.data[1]?.map (·.exitEpoch) = some 15 ∧
      (t.validatorPqRegistrations hezePq).data = #[⟨1, pqData vrfRoot⟩] := by
  have headerRooted := hashTreeRoot_rootOf (SszType.AlwaysSized.sized parentHeader)
  have requestsRooted := hashTreeRoot_rootOf parentRequests_sized
  have bodyRooted := hashTreeRoot_rootOf blockBody_sized
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- The block runs.
    unfold processBlock
    rw [dite_eq_left (show Fork.altair ≤ Fork.pq by decide)]
    unfold processBlockAltair stateBeforeOperations
    apply bind_ok_of
    · -- The steps before the operations.
      rw [dite_eq_left (show Fork.glamsterdam ≤ Fork.pq by decide)]
      apply step_ok s1 (parentStep requestsRooted)
      apply step_ok s2 (headerStep headerRooted bodyRooted)
      rw [dite_eq_left (show Fork.bellatrix ≤ Fork.pq by decide)]
      apply step_ok s4
      · unfold processBlockExecution
        rw [dite_eq_left (show Fork.glamsterdam ≤ Fork.pq by decide)]
        exact step_ok s3 (withdrawalsStep _) bidStep
      apply bind_ok_of
      · -- The RANDAO reveal.
        unfold processRandao
        apply step_ok (1)
        · rfl
        apply bind_ok_of
        · rfl
        apply step_ok (true)
        · exact randaoValid rfl rfl rfl vrfRoot_valid
        apply step_ok (())
        · rfl
        apply step_ok (Vector.replicate 32 5)
        · rfl
        apply bind_ok_of
        · rfl
        rfl
      -- Heze drops the vote on the deposit contract.
      rfl
    -- The operations, then no sync aggregate at PQ.
    apply bind_ok_of
    · unfold processOperations
      rw [dite_eq_left (show Fork.glamsterdam ≤ Fork.pq by decide)]
      rfl
    rfl
  · rfl
  · rfl
  · rfl

/-! ## 8. The two controls -/

/-- Constructed-state (A): the whole block succeeds on the constructed PQ state at epoch 10, and
the run breaks `RegistryLifecycle`. The parent payload carries the full withdrawal request of
the reserve validator (activation `FAR_FUTURE_EPOCH`, not replaced, no seat, exit and withdrawal
14), whose reserve exit rewrites its assigned exit epoch 14 to 11. -/
theorem blockControl_not_registryLifecycle (engine : ExecutionEngine Preset.minimal .pq) :
    ∃ t, processBlock blockConfig SignatureChecks.acceptAll engine s0 block0 = .ok t ∧
      t.validators.data[0]? =
        some { reserveRecord with exitEpoch := 11, withdrawableEpoch := 11 } ∧
      ¬ RegistryLifecycle s0 t := by
  obtain ⟨t, run, zero, -, -⟩ := blockRun engine
  refine ⟨t, run, zero, fun life => ?_⟩
  obtain ⟨later, found, step⟩ := life.validators 0 reserveRecord rfl
  rw [zero] at found
  obtain rfl := Option.some.inj found
  have kept := step.exitEpoch (by decide)
  exact absurd kept (by decide)

/-- Constructed-state (B): the same block succeeds on a state whose registered validators are
eligible, and leaves them not eligible. The parent payload carries the full withdrawal request of
the registered validator 1, which exits at epoch 15 while its registration stays. -/
theorem blockControl_not_registeredEligible (engine : ExecutionEngine Preset.minimal .pq) :
    RegisteredValidatorsEligible s0 hezePq ∧
      ∃ t, processBlock blockConfig SignatureChecks.acceptAll engine s0 block0 = .ok t ∧
        ¬ RegisteredValidatorsEligible t hezePq := by
  refine ⟨fun r member => ?_, ?_⟩
  · obtain rfl : r = ⟨1, pqData vrfRoot⟩ := Array.mem_singleton.mp member
    exact ⟨signer, rfl, rfl, by decide⟩
  obtain ⟨t, run, -, one, regs⟩ := blockRun engine
  refine ⟨t, run, fun held => ?_⟩
  obtain ⟨v, read, far, -⟩ :=
    held ⟨1, pqData vrfRoot⟩ (by rw [regs]; exact Array.mem_singleton.mpr rfl)
  change t.validators.data[1]? = some v at read
  rw [read] at one
  have exit : v.exitEpoch = 15 := Option.some.inj one
  rw [far] at exit
  exact absurd exit (by decide)

#print axioms blockRun
#print axioms blockControl_not_registryLifecycle
#print axioms blockControl_not_registeredEligible

end EthLib.Consensus.PqBlockControl
