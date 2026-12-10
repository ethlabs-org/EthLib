import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Signing
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Containers.Requests
import EthLib.Serialization.Proofs.Ssz.Typed.Root

/-!
# From PQ a block slashing exits a registered validator and keeps its registration

Constructed-state control for `processBlock_registeredEligible`, which holds before PQ.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.

The state `s0` is a closed PQ state at epoch 10, and `block0` a block at slot 80.

Both are on the minimal preset, under `SignatureChecks.acceptAll`.

It is not a run from genesis, and nothing assumes that `processBlock` succeeds.

Every root that the block checks enters the state or the block as the term `rootOf x`.

`hashTreeRoot_total` shows that the root of `x` exists, so `hashTreeRoot x = .ok (rootOf x)`.

No SHA-256 or Keccak-256 value is evaluated.

The route is that of the earlier whole-block control of the ordered queue.

Validator 0 is registered, active, compounding and not exiting.

Validator 1, also registered, proposes slot 80.

The block carries one proposer slashing of validator 0.

Its two headers are of slot 72 and differ in their body root.

`slashValidator` calls `initiateValidatorExit`, which gives validator 0 a finite exit.

From PQ `removeValidatorPqRegistration` keeps the list (Mutators.lean:163–169).

PQ blocks have no voluntary exits, so a slashing is the block path.

`blockSlashing_not_registeredEligible` states the result:

- the registrations of `s0` are eligible;
- the block succeeds, and the registrations stay the same;
- validator 0 has a finite exit;
- the registrations of the result are not eligible.
-/

namespace EthLib.Consensus.PqBlockSlashingControl

open Base Uint64 Serialization.Ssz

/-!
## 1.

The roots, read from successful primitive steps
-/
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


/-!
## 2.

The configuration and the validators
-/

/-- The minimal configuration, with PQ from epoch 9. -/
def blockConfig : Config :=
  { Config.minimal with PQ_FORK_EPOCH := 9 }

/-- A registered, active, compounding validator with no exit: the one the block slashes. -/
def target : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- An active compounding validator with no exit: the registered proposer. -/
def signer : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The requests of the parent payload: none. -/
def parentRequests : ExecutionRequests Preset.minimal .pq :=
  ExecutionRequests.empty Preset.minimal .pq

/-- A header of validator 0 at slot 72, with the given body root. -/
def slashedHeader (bodyRoot : Root) : SignedBeaconBlockHeader .pq :=
  ⟨⟨72, 0, Vector.replicate 32 6, Vector.replicate 32 0, bodyRoot⟩, fun h => absurd h (by decide),
    fun _ => Vector.replicate _ 0⟩

/-- Two headers of validator 0 at one slot that differ. -/
def slashing : ProposerSlashing .pq :=
  ⟨slashedHeader (Vector.replicate 32 1), slashedHeader (Vector.replicate 32 2)⟩

/-!
## 3.

The block
-/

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

/-- The body: the VRF reveal, the bid, no parent requests, and one proposer slashing. -/
def blockBody : BeaconBlockBody Preset.minimal .pq where
  randaoReveal := fun h => absurd h (by decide)
  vrfReveal := fun _ => vrfProof
  eth1Data := fun h => absurd h (by decide)
  graffiti := Vector.replicate 32 0
  proposerSlashings := ⟨#[slashing], fun h => absurd h (by decide)⟩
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

/-!
## 4.

The state
-/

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

/-- A closed PQ state at epoch 10.

Validator 0 is the registered target, and validator 1 the registered signer of slot 80.

Its parent bid commits to `requestsRoot`. -/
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
  validators := .ofData #[target, signer] (fun h => absurd h (by decide))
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
  validatorPqRegistrations := fun _ => ⟨#[⟨1, pqData vrf⟩, ⟨0, pqData vrf⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[]⟩

/-- The control state: its parent bid commits to the root of the parent requests.

The registration of validator 1 carries the VRF root that the reveal opens. -/
def s0 : BeaconState Preset.minimal .pq := blockState (rootOf parentRequests) vrfRoot

/-- The control block: its parent root is the root of the latest block header. -/
def block0 : BeaconBlock Preset.minimal .pq := theBlock (rootOf parentHeader)

/-!
## 5.

The roots exist
-/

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


/-- Heze is at or before PQ. -/
theorem hezePq : Fork.hegota ≤ Fork.pq := by decide

/-- The VRF root of validator 1 is the second half of its registration. -/
theorem vrfRoot_of {st : BeaconState Preset.minimal .pq} {vr : Root}
    (regs : (st.validatorPqRegistrations hezePq).data = #[⟨1, pqData vr⟩, ⟨0, pqData vr⟩]) :
    getValidatorVrfRoot st hezePq 1 = vr := by
  unfold getValidatorVrfRoot
  rw [regs]
  have found : #[(⟨1, pqData vr⟩ : ValidatorPQRegistration), ⟨0, pqData vr⟩].find?
      (·.validatorIndex == 1) = some ⟨1, pqData vr⟩ := rfl
  rw [found]
  ext i hi
  simp only [Vector.getElem_ofFn, pqData]
  rw [Vector.getElem_append_right (by omega) (by omega)]
  simp

/-- From PQ the RANDAO reveal of validator 1 is valid when it opens the VRF root registered. -/
theorem randaoValid {checks : SignatureChecks} {st : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq} {proposer : Validator} {vr : Root}
    (regs : (st.validatorPqRegistrations hezePq).data = #[⟨1, pqData vr⟩, ⟨0, pqData vr⟩])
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

/-- The state after the parent payload. -/
def s1 : BeaconState Preset.minimal .pq :=
  { s0 with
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
  apply step_ok (s0)
  · rfl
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


/-- The state after the RANDAO reveal, before the operations. -/
def s5 : BeaconState Preset.minimal .pq :=
  match writeCircularRooted s4.randaoMixes 10 (blockBody.mixReveal (Vector.replicate 32 5)) with
  | .ok randaoMixes => { s4 with randaoMixes }
  | .error _ => s4

/-- Under `acceptAll`, a PQ header signature passes on every state.

The domain and the signing root exist, and the leanXMSS check accepts. -/
theorem headerChecked (st : BeaconState Preset.minimal .pq) (pubkey : Cryptography.Bls.BLSPubkey)
    (signed : SignedBeaconBlockHeader .pq) :
    checkHeaderSignature blockConfig SignatureChecks.acceptAll st pubkey signed = .ok () := by
  obtain ⟨domain, computed⟩ := computeDomain_total blockConfig DOMAIN_BEACON_PROPOSER
    (st.forkVersions.versionAt (computeEpochAtSlot Preset.minimal signed.message.slot))
    st.genesisValidatorsRoot
  have domainOk : getDomain blockConfig st DOMAIN_BEACON_PROPOSER
      (some (computeEpochAtSlot Preset.minimal signed.message.slot)) = .ok domain := by
    simp [getDomain, computed, Except.mapError]
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total signed.message (SszType.AlwaysSized.sized _) domain
  unfold checkHeaderSignature
  simp only [liftAccessor, domainOk, Except.mapError, liftSsz, rooted, bind, Except.bind]
  rfl

/-- What the control reads of the state after the slashing.

Validator 0 has a finite exit, and the registrations are those of `s0`. -/
def slashedAndKept (t : BeaconState Preset.minimal .pq) : Bool :=
  (t.validators.data[0]?.any (·.exitEpoch != FAR_FUTURE_EPOCH)) &&
    (t.validatorPqRegistrations hezePq).data == (s0.validatorPqRegistrations hezePq).data

/-- Constructed-state: the slashing of validator 0 on `s5` succeeds.

It gives the validator a finite exit and keeps the registrations. -/
theorem slashed : ∃ t, slashValidator blockConfig s5 0 = .ok t ∧ slashedAndKept t = true := by
  have key : (match slashValidator blockConfig s5 0 with
      | .ok t => slashedAndKept t
      | .error _ => false) = true := by
    decide +kernel
  revert key
  cases slashValidator blockConfig s5 0 with
  | ok t => exact fun key => ⟨t, rfl, key⟩
  | error e => exact fun key => absurd key (by simp)

/-- Constructed-state: the proposer slashing of the block slashes validator 0 on `s5`. -/
theorem slashingStep {t : BeaconState Preset.minimal .pq}
    (ok : slashValidator blockConfig s5 0 = .ok t) :
    processProposerSlashing blockConfig SignatureChecks.acceptAll s5 slashing = .ok t := by
  unfold processProposerSlashing
  apply step_ok (())
  · rfl
  apply step_ok (())
  · rfl
  apply step_ok (())
  · exact ensure_ok_iff.mpr (by decide)
  apply step_ok target
  · rfl
  apply step_ok (())
  · rfl
  apply step_ok (()) (headerChecked _ _ _)
  apply step_ok (()) (headerChecked _ _ _)
  change liftAccessor (slashValidator blockConfig s5 0) = _
  simp [liftAccessor, ok, Except.mapError]

/-!
## 7.

The block runs
-/

/-- Constructed-state: the block succeeds on the state, with the state that the slashing gives. -/
theorem blockRun (engine : ExecutionEngine Preset.minimal .pq) {t : BeaconState Preset.minimal .pq}
    (ok : slashValidator blockConfig s5 0 = .ok t) :
    processBlock blockConfig SignatureChecks.acceptAll engine s0 block0 = .ok t := by
  have headerRooted := hashTreeRoot_rootOf (SszType.AlwaysSized.sized parentHeader)
  have requestsRooted := hashTreeRoot_rootOf parentRequests_sized
  have bodyRooted := hashTreeRoot_rootOf blockBody_sized
  unfold processBlock
  rw [dite_eq_left (show Fork.altair ≤ Fork.pq by decide)]
  unfold processBlockAltair stateBeforeOperations
  apply bind_ok_of (a := s5)
  · -- The steps before the operations.
    rw [dite_eq_left (show Fork.glamsterdam ≤ Fork.pq by decide)]
    apply step_ok s1 (parentStep requestsRooted)
    apply step_ok s2 (headerStep headerRooted bodyRooted)
    rw [dite_eq_left (show Fork.bellatrix ≤ Fork.pq by decide)]
    apply step_ok s4
    · unfold processBlockExecution
      rw [dite_eq_left (show Fork.glamsterdam ≤ Fork.pq by decide)]
      exact step_ok s3 (withdrawalsStep _) bidStep
    apply bind_ok_of (a := s5)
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
  -- The operations: the one proposer slashing, then no other operation and no sync aggregate.
  apply bind_ok_of (a := t)
  · unfold processOperations
    rw [dite_eq_left (show Fork.glamsterdam ≤ Fork.pq by decide)]
    unfold processOperationsGloas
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
    apply step_ok t
    · exact step_ok t (slashingStep ok) rfl
    rfl
  rfl

/-!
## 8.

The control
-/

/-- Constructed-state: the registrations of `s0` are eligible, and the block succeeds.

The registrations stay the same, and validator 0 has a finite exit.

So the registrations of the result are not eligible. -/
theorem blockSlashing_not_registeredEligible (engine : ExecutionEngine Preset.minimal .pq) :
    RegisteredValidatorsEligible s0 hezePq ∧
      ∃ t, processBlock blockConfig SignatureChecks.acceptAll engine s0 block0 = .ok t ∧
        (t.validatorPqRegistrations hezePq).data = (s0.validatorPqRegistrations hezePq).data ∧
        t.validators.data[0]?.any (·.exitEpoch != FAR_FUTURE_EPOCH) = true ∧
        ¬ RegisteredValidatorsEligible t hezePq := by
  refine ⟨fun r member => ?_, ?_⟩
  · simp only [s0, blockState, Array.mem_def, List.mem_cons, List.mem_nil_iff, or_false]
      at member
    rcases member with rfl | rfl
    · exact ⟨signer, rfl, rfl, by decide⟩
    · exact ⟨target, rfl, rfl, by decide⟩
  obtain ⟨t, ok, read⟩ := slashed
  simp only [slashedAndKept, Bool.and_eq_true, beq_iff_eq] at read
  obtain ⟨exited, regs⟩ := read
  refine ⟨t, blockRun engine ok, regs, exited, fun held => ?_⟩
  obtain ⟨v, found, far, -⟩ :=
    held ⟨0, pqData vrfRoot⟩ (by rw [regs]; simp [s0, blockState])
  change t.validators.data[0]? = some v at found
  rw [found] at exited
  simp [far] at exited

#print axioms blockSlashing_not_registeredEligible

end EthLib.Consensus.PqBlockSlashingControl
