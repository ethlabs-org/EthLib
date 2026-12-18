import EthLib.Consensus.Proofs.Transition.Totality.UpgradePqRun
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.RingHolds
import EthLib.Consensus.Proofs.UpgradeAttestingSets

/-!
# At the epoch before PQ, the Heze and PQ justifying steps read different sets

Control for the `boundary` premise of the run-indexed FFG theorems.

It was ported to the current library for pq-orbit-swarm task 354.

`boundary` asks that the justifying steps of a checkpoint of epoch `PQ_FORK_EPOCH - 1` read one set.

Those steps read `justificationVoters`.

The Heze step at the end of that epoch reads the validators active there.

The PQ step at the end of `PQ_FORK_EPOCH` reads the core of the attesting set of that epoch.

The spec upgrades a Heze state to Izar (`upgrade_to_izar`).

Then it upgrades the Izar state to PQ (`upgrade_to_pq`).

The upgrade to PQ writes the attesting set of the epoch before it as an empty set.

That is `writeUpgradePreviousSet`, PQ `initialize_attesting_sets` at spec 196f71028.

It is at fork.md:480-493 there.

The library proves the general part, for every successful upgrade and every length of the ring.

`upgradeToPq_previousSet` shows that a successful read of the epoch before is the empty set.

This control cites it, and does not prove its own form.

`not_stepJustifies_beforePq` shows that, on a run from genesis, no PQ step passes that epoch's test.

So the FFG theorems need no `boundary` premise; this control shows why the two reads still differ.

One constructed Heze state `heze` sits at slot 80, the first slot of epoch 10.

It is on the minimal preset.

It is not a run from genesis.

With `IZAR_FORK_EPOCH = PQ_FORK_EPOCH = 10`, the upgrades to Izar and to PQ are due there.

The upgrade to Izar keeps the slot, so the upgrade to PQ is due at the Izar state, at slot 80.

Epoch 9 is `PQ_FORK_EPOCH - 1`.

It has eight validators, all registered, active from epoch 0 and not exiting.

Each has an effective balance of 2048 ETH, the cap of the PQ draws since spec c49bb00df.

At the cap every draw accepts the candidate it reads.

So the draws of the upgrade end whatever the hashes, and the proof evaluates no hash.

The empty set at the epoch before does not depend on the balances.

- `upgrades_heze_ok`: the upgrades from `heze` to Izar and then to PQ succeed.
- `upgradeDue_izar`: the upgrade to PQ is due at the Izar state at slot 80, as the Izar one was.
- `heze_reads_all`: the Heze read at epoch 9 holds all eight validators.
- `pq_reads_empty`: after any successful upgrades from `heze`, the PQ read at epoch 9 is empty.
- `boundary_sets_differ`: so the two reads differ, after every successful pair of upgrades.
- `boundary_sets_differ_exists`: such upgrades exist, so the statement is not vacuous.

On a run the Heze step reads its state at slot 79, and the PQ step reads its state at slot 87.

Neither the Heze epoch processing nor the PQ slots of epoch 10 are checked here.

That those states give the reads of `heze` and of the upgraded state is argued, not checked.
-/

namespace EthLib.Consensus.BoundaryControl

open Base Uint64 Serialization.Ssz

/-! ## The constructed state -/

/-- A validator at the cap of the PQ draws, 2048 ETH, active from epoch 0 and not exiting. -/
def member (key : UInt8) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, Vector.replicate 32 2, 2048000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

/-- The registration of validator `i`, written at slot 0, so finalized. -/
def registration (i : Nat) : ValidatorPQRegistration :=
  ⟨i.toUInt64, Vector.replicate 80 (100 + i).toUInt8, i.toUInt64, 0, 0⟩

/-- Validator 1's registration: 32 zero bytes, then the BLS key of validator 0.

Before pq-orbit dcf80de99 this was a consolidation entry into validator 0, which the upgrade merged.

From that commit it is a registration whose key is these bytes. `NoMergeControl` reads it.

From spec af30c331f the handler stores such a request as a consolidation.

This constructed state keeps it as a self-registration, the form that the control reads. -/
def prefixRegistration : ValidatorPQRegistration :=
  ⟨1, Vector.ofFn fun i : Fin 80 => if i.val < 32 then 0 else 1, 1, 0, 0⟩

/-- A bid with no value, to fill the bid field of the state. -/
def hezeBid : ExecutionPayloadBid Preset.minimal .hegota where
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
  blobKzgCommitments := ⟨#[], by decide⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- The Heze state at slot 80, the first slot of epoch 10, with eight registered validators. -/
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
  validators := .ofData #[member 1, member 2, member 3, member 4, member 5, member 6, member 7,
    member 8] (fun h => absurd h (by decide))
  balances := ⟨Array.replicate 8 2048000000000, fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨Array.replicate 8 0, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨Array.replicate 8 0, fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨Array.replicate 8 0, fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun _ => .of committee
  nextSyncCommittee := fun _ => .of committee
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
  latestExecutionPayloadBid := fun _ => hezeBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], by decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[registration 0, prefixRegistration, registration 2,
    registration 3, registration 4, registration 5, registration 6, registration 7]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  builderPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The minimal config with the Izar and PQ forks at epoch 10. -/
def config : Config := { Config.minimal with IZAR_FORK_EPOCH := 10, PQ_FORK_EPOCH := 10 }

/-- The upgrade to Izar is due at `heze`, and the upgrade to PQ at the slot it reaches. -/
theorem upgradeDue_heze : upgradeDue config ⟨.hegota, heze⟩ = true := by decide +kernel

#print axioms upgradeDue_heze

/-! ## The upgrade from `heze` succeeds -/

/-- What the upgrade reads of the state after the registration filter.

It keeps the validators, registers all eight, has no payment to settle, and computes its quorum. -/
def MergedFacts (m : BeaconState Preset.minimal .hegota) : Prop :=
  m.validators.data = heze.validators.data ∧
    (∀ i < 8, (pqRegisteredIndices m).contains i = true) ∧
    (∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount = 0) ∧
    (match getBuilderPaymentQuorumThreshold m with | .ok _ => true | .error _ => false) = true

instance (m : BeaconState Preset.minimal .hegota) : Decidable (MergedFacts m) := by
  unfold MergedFacts
  infer_instance

/-- The state after the registration filter of `heze` has `MergedFacts`. -/
theorem mergedFacts_heze : decide (MergedFacts (removeUnfinalizedPqRegistrations heze)) = true := by
  decide +kernel

/-- Each validator of `heze` is unslashed and at the cap of the PQ draws.

It is active at epochs 10 and 11. -/
theorem heze_validators : ∀ v ∈ heze.validators.data, v.slashed = false ∧
    v.effectiveBalance.toNat = drawCap Preset.minimal .pq ∧
    isActiveValidator v 10 = true ∧ isActiveValidator v 11 = true := by
  decide +kernel

/-- The epoch of `heze` is 10. -/
theorem epoch_heze : getCurrentEpoch heze = 10 := by decide +kernel

/-- An offset of at most one from epoch 10 is epoch 10 or 11. -/
theorem epoch_offset {offset : Nat} (within : offset ≤ 1) :
    getCurrentEpoch heze + offset.toUInt64 = 10 ∨ getCurrentEpoch heze + offset.toUInt64 = 11 := by
  rw [epoch_heze]
  have cases : offset = 0 ∨ offset = 1 := by omega
  rcases cases with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- A validator of `heze` is active at the upgrade epoch and the next. -/
theorem active_offset {v : Validator} (member : v ∈ heze.validators.data) {offset : Nat}
    (within : offset ≤ 1) :
    isActiveValidator v (getCurrentEpoch heze + offset.toUInt64) = true := by
  obtain ⟨-, -, ten, eleven⟩ := heze_validators v member
  rcases epoch_offset within with same | same <;> rw [same] <;> assumption

/-- Each validator of `heze` is not exiting. -/
theorem heze_exits : ∀ v ∈ heze.validators.data, v.exitEpoch = FAR_FUTURE_EPOCH := by
  decide +kernel

/-- What a validator of `heze` keeps through the upgrade to Izar.

It is unslashed, at the cap of the draws, not exiting, and active at epochs 10 and 11. -/
def Kept (v : Validator) : Prop :=
  v.slashed = false ∧ v.effectiveBalance.toNat = drawCap Preset.minimal .pq ∧
    v.exitEpoch = FAR_FUTURE_EPOCH ∧ isActiveValidator v 10 = true ∧ isActiveValidator v 11 = true

/-- The upgrade to Izar from a state whose filtered state has `MergedFacts` keeps `Kept`.

The filtered state has the validators of `heze`, and all eight are registered.

So `compute_validators` changes only their keys. -/
theorem izar_validators {pre : BeaconState Preset.minimal .hegota}
    {mid : BeaconState Preset.minimal .izar} (izar : upgradeToIzar config pre = .ok mid)
    (filtered : MergedFacts (removeUnfinalizedPqRegistrations pre)) :
    mid.validators.data.size = 8 ∧ ∀ v ∈ mid.validators.data, Kept v := by
  have computed := upgradeToIzar_validators izar rfl
  obtain ⟨validators, registered, -, -⟩ := filtered
  obtain ⟨size, -⟩ := computeValidators_spec computed
  have eight : heze.validators.data.size = 8 := by decide
  refine ⟨by rw [size, validators, eight], fun v member => ?_⟩
  obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
  have hi : i < heze.validators.data.size := by rw [← validators, ← size]; exact ho
  have found : (removeUnfinalizedPqRegistrations pre).validators.data[i]? =
      some heze.validators.data[i] := by
    rw [validators]
    exact Array.getElem?_eq_getElem hi
  have upgraded := computeValidators_registered computed found (registered i (eight ▸ hi))
  rw [Array.getElem?_eq_getElem ho, Option.some.injEq] at upgraded
  rw [upgraded]
  have inHeze := Array.getElem_mem hi
  obtain ⟨unslashed, atCap, ten, eleven⟩ := heze_validators _ inHeze
  have far := heze_exits _ inHeze
  unfold Kept
  exact ⟨unslashed, atCap, far, ten, eleven⟩

/-- The upgrade to Izar from a state at epoch 10 whose filtered state has `MergedFacts` succeeds.

After the filter the state keeps the validators of `heze`, and all eight are registered.

They are at the cap of the draws, so the proposer draws end.

Every slot of epochs 10 and 11 has a committee member at the cap, so the committee draws end. -/
theorem izar_ok {pre : BeaconState Preset.minimal .hegota} (atTen : getCurrentEpoch pre = 10)
    (finalized : PqFinalizedNotAhead pre)
    (filtered : MergedFacts (removeUnfinalizedPqRegistrations pre)) :
    ∃ mid, upgradeToIzar config pre = .ok mid := by
  refine upgradeToIzar_exists_ok (by decide) (by rw [atTen]; decide) (by decide)
    (by rw [atTen]; decide) (by decide) (by rw [atTen]; decide) ?_ finalized
  intro m mergeOk
  have preHeze : getCurrentEpoch pre = getCurrentEpoch heze := by rw [atTen, epoch_heze]
  have epoch : getCurrentEpoch m = getCurrentEpoch heze := by
    rw [removeUnfinalizedPqRegistrations_epoch mergeOk, preHeze]
  have facts : MergedFacts m := mergeOk ▸ filtered
  obtain ⟨validators, registered, zero, quorum⟩ := facts
  have sameCap : drawCap Preset.minimal .izar = drawCap Preset.minimal .pq := rfl
  refine ⟨fun payment member nonzero => absurd (zero payment member) nonzero, ?_, ?_, ?_⟩
  · -- The quorum reads the total active balance, which the kernel computes.
    revert quorum
    cases getBuilderPaymentQuorumThreshold m with
    | ok q => exact fun _ => ⟨q, rfl⟩
    | error => simp
  · -- The proposers: every validator after the upgrade is at the cap, and validator 0 is active.
    intro delay out outOk post postValidators _ offset within
    have size := (computeValidators_spec outOk).1
    have few : post.validators.data.size ≤ 2 ^ 40 := by
      rw [postValidators, size, validators]
      decide
    have capped : ∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap Preset.minimal .izar := by
      intro validator member
      rw [postValidators] at member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept outOk i hi ho).2.1, sameCap]
      have inHeze : m.validators.data[i] ∈ heze.validators.data := by
        rw [← validators]
        exact Array.getElem_mem hi
      exact (heze_validators _ inHeze).2.1.le
    have found : m.validators.data[0]? = some (member 1) := by
      rw [validators]
      rfl
    have upgraded := computeValidators_registered outOk found (registered 0 (by decide))
    have inHeze : member 1 ∈ heze.validators.data := by decide +kernel
    obtain ⟨-, atCap, -⟩ := heze_validators _ inHeze
    refine ⟨few, ProposersDrawEnd.of_atCap (drawFits_presets .izar).2 capped
      ⟨upgradePqKeys (upgradePqData m 0) (computeRegisteredValidator m (member 1)),
        Array.mem_of_getElem? (postValidators ▸ upgraded), ?_, fun _ => rfl, atCap⟩ few⟩
    rw [preHeze]
    exact active_offset inHeze within
  · -- The committees: every slot of the epoch has active members, all at the cap.
    intro post ok offset within
    obtain ⟨-, -, computed, -, -, -, slot, -⟩ := upgradeToIzarMergedLookahead_steps ok
    have size := (computeValidators_spec computed).1
    have offsetLe : offset ≤ 1 := within
    have few : post.validators.data.size ≤ 2 ^ 40 := by
      rw [size, validators]
      decide
    have atCap : ∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat = drawCap Preset.minimal .izar := by
      intro validator member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept computed i hi ho).2.1, sameCap]
      have inHeze : m.validators.data[i] ∈ heze.validators.data := by
        rw [← validators]
        exact Array.getElem_mem hi
      exact (heze_validators _ inHeze).2.1
    -- Eight registered, unslashed validators are active at the epoch.
    have live : IzarUpgradeLiveAt m (getCurrentEpoch pre + offset.toUInt64) := by
      refine ⟨List.range 8, List.nodup_range, by decide, fun i inRange => ?_⟩
      have lt := List.mem_range.mp inRange
      have hi : i < heze.validators.data.size := by
        have : heze.validators.data.size = 8 := by decide
        omega
      have inHeze := Array.getElem_mem hi
      obtain ⟨unslashed, -, -⟩ := heze_validators _ inHeze
      refine ⟨heze.validators.data[i], by rw [validators]; exact Array.getElem?_eq_getElem hi,
        registered i lt, unslashed, ?_⟩
      rw [preHeze]
      exact active_offset inHeze offsetLe
    have enough := slots_le_active_of_upgradeToIzarMergedLookahead ok few live
    have wellFormed := AttestingSetsWellFormed.of_lt (by decide) post
    refine ⟨PtcDrawsEnd.of_atCap (drawFits_presets .izar).2 (fun v member => (atCap v member).le)
      (PtcDrawable.full_of_active_atCap wellFormed.inRange wellFormed.active (by decide) enough
        fun v member _ => atCap v member) few ?_ wellFormed.nodup wellFormed.inRange,
      wellFormed.nodup, wellFormed.inRange, fun pq => absurd pq (by decide), few, ?_⟩
    · rw [size, validators]
      decide
    · rw [size, validators]
      decide

#print axioms izar_ok

/-- Upgrading an Izar state at epoch 10 to PQ succeeds when its registry is small and at the cap.

Each validator is at the cap of the draws, so the proposer draws end.

`SLOTS_PER_EPOCH` unslashed validators, not exiting, are active at epochs 10 and 11.

So every slot of those epochs has a member of the attesting set at the cap. -/
theorem pq_ok {mid : BeaconState Preset.minimal .izar} (atTen : getCurrentEpoch mid = 10)
    (small : mid.validators.data.size ≤ 16)
    (atCap : ∀ v ∈ mid.validators.data, v.effectiveBalance.toNat = drawCap Preset.minimal .pq)
    (live : ∀ {offset : Nat}, offset ≤ 1 →
      PqUpgradeLiveAt mid (getCurrentEpoch mid + offset.toUInt64)) :
    ∃ post, upgradeToPq config mid = .ok post := by
  have few : mid.validators.data.size ≤ 2 ^ 40 := Nat.le_trans small (by decide)
  refine upgradeToPq_exists_ok (fun v member => ?_) (by decide) (by rw [atTen]; decide)
    (by decide) (by rw [atTen]; decide) (by rw [atTen]; decide) (by decide) (by decide) ?_ ?_
  · refine UInt64.le_iff_toNat_le.mpr ?_
    rw [atCap v member]
    decide
  · -- The proposers: every validator is at the cap, and a live one is active.
    intro post postValidators _ offset within
    have postFew : post.validators.data.size ≤ 2 ^ 40 := by rw [postValidators]; exact few
    obtain ⟨indices, -, enough, each⟩ := live (offset := offset) within
    obtain ⟨i, listed⟩ : ∃ i, i ∈ indices := by
      cases indices with
      | nil => exact absurd enough (by decide)
      | cons i _ => exact ⟨i, List.mem_cons_self⟩
    obtain ⟨v, found, unslashed, -, active⟩ := each i listed
    have member : v ∈ mid.validators.data := Array.mem_of_getElem? found
    refine ⟨postFew, ProposersDrawEnd.of_atCap (drawFits_presets .pq).2
      (fun v member => (atCap v (postValidators ▸ member)).le)
      ⟨v, by rw [postValidators]; exact member, active, fun _ => unslashed, atCap v member⟩
      postFew⟩
  · -- The committees: every slot of the epoch has members of the attesting set, all at the cap.
    intro post ok offset within
    have wellFormed := upgradeToPqLookahead_attestingSetsWellFormed ok
    obtain ⟨ring, -⟩ := RingHolds.of_upgradeToPqLookahead (by decide) ok
    obtain ⟨postValidators, slot⟩ := upgradeToPqLookahead_validators ok
    have epochPost : getCurrentEpoch post = getCurrentEpoch mid := by
      simp only [getCurrentEpoch, slot]
    have offsetLe : offset ≤ 1 := within
    have postSmall : post.validators.data.size ≤ 16 := by rw [postValidators]; exact small
    have postFew : post.validators.data.size ≤ 2 ^ 40 := Nat.le_trans postSmall (by decide)
    have postCap : ∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat = drawCap Preset.minimal .pq :=
      fun v member => atCap v (postValidators ▸ member)
    have enough := slots_le_active_of_upgradeToPqLookahead (by decide) (by decide) ok offsetLe
      (live offsetLe)
    refine ⟨PtcDrawsEnd.of_atCap (drawFits_presets .pq).2 (fun v member => (postCap v member).le)
      (PtcDrawable.full_of_active_atCap wellFormed.inRange wellFormed.active (by decide) enough
        fun v member _ => postCap v member) postFew ?_ wellFormed.nodup wellFormed.inRange,
      wellFormed.nodup, wellFormed.inRange, fun pq => (ring pq _).mpr ?_, postFew, ?_⟩
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ postSmall) (by decide)
    · unfold inWindow
      rw [epochPost, atTen]
      have cases : offset = 0 ∨ offset = 1 := by omega
      rcases cases with rfl | rfl <;> decide
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ postSmall))
        (by decide)

#print axioms pq_ok

/-- Eight `Kept` validators make the upgrade to PQ from an Izar state at epoch 10 live.

They are unslashed, not exiting, and active at epochs 10 and 11. -/
theorem live_of_kept {mid : BeaconState Preset.minimal .izar} (atTen : getCurrentEpoch mid = 10)
    (eight : mid.validators.data.size = 8) (kept : ∀ v ∈ mid.validators.data, Kept v)
    {offset : Nat} (within : offset ≤ 1) :
    PqUpgradeLiveAt mid (getCurrentEpoch mid + offset.toUInt64) := by
  refine ⟨List.range 8, List.nodup_range, by decide, fun i inRange => ?_⟩
  have hi : i < mid.validators.data.size := by rw [eight]; exact List.mem_range.mp inRange
  have member := Array.getElem_mem hi
  obtain ⟨unslashed, -, far, ten, eleven⟩ := kept _ member
  refine ⟨mid.validators.data[i], Array.getElem?_eq_getElem hi, unslashed, far, ?_⟩
  have cases : offset = 0 ∨ offset = 1 := by omega
  rcases cases with rfl | rfl <;> rw [atTen] <;> assumption


/-- The upgrades from a state at epoch 10 whose filtered state has `MergedFacts` succeed.

The upgrade to Izar succeeds (`izar_ok`), and keeps the slot and eight `Kept` validators.

The upgrade to PQ then succeeds on the Izar state (`pq_ok`). -/
theorem upgrade_ok {pre : BeaconState Preset.minimal .hegota} (atTen : getCurrentEpoch pre = 10)
    (finalized : PqFinalizedNotAhead pre)
    (filtered : MergedFacts (removeUnfinalizedPqRegistrations pre)) :
    ∃ mid post, upgradeToIzar config pre = .ok mid ∧ upgradeToPq config mid = .ok post := by
  obtain ⟨mid, izar⟩ := izar_ok atTen finalized filtered
  obtain ⟨eight, kept⟩ := izar_validators izar filtered
  have epoch : getCurrentEpoch mid = 10 := by
    unfold getCurrentEpoch
    rw [upgradeToIzar_slot izar]
    exact atTen
  obtain ⟨post, ok⟩ := pq_ok epoch (by rw [eight]; decide) (fun v member => (kept v member).2.1)
    (live_of_kept epoch eight kept)
  exact ⟨mid, post, izar, ok⟩

#print axioms upgrade_ok

/-- The upgrades from `heze` succeed. -/
theorem upgrades_heze_ok :
    ∃ mid post, upgradeToIzar config heze = .ok mid ∧ upgradeToPq config mid = .ok post :=
  upgrade_ok epoch_heze (by unfold PqFinalizedNotAhead; decide +kernel)
    (of_decide_eq_true mergedFacts_heze)

#print axioms upgrades_heze_ok

/-- The upgrade to Izar keeps the slot 80 of `heze`. -/
theorem slot_izar {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar config heze = .ok mid) : mid.slot = 80 :=
  (upgradeToIzar_slot izar).trans rfl

/-- The upgrade to PQ is due at the Izar state, at the slot of the upgrade to Izar.

With `IZAR_FORK_EPOCH = PQ_FORK_EPOCH`, both upgrades run at slot 80. -/
theorem upgradeDue_izar {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar config heze = .ok mid) : upgradeDue config ⟨.izar, mid⟩ = true := by
  unfold upgradeDue
  simp only [slot_izar izar]
  decide

#print axioms upgradeDue_izar

/-! ## The two reads of epoch 9 -/

/-- The last Heze step reads every validator active at epoch 9: all eight. -/
theorem heze_reads_all : justificationVoters heze 9 = [0, 1, 2, 3, 4, 5, 6, 7] := by
  decide +kernel

#print axioms heze_reads_all

/-- The upgrade to PQ keeps the slot too, so both upgrades from `heze` run at slot 80. -/
theorem slot_post {mid : BeaconState Preset.minimal .izar} {post : BeaconState Preset.minimal .pq}
    (izar : upgradeToIzar config heze = .ok mid) (ok : upgradeToPq config mid = .ok post) :
    post.slot = 80 := by
  obtain ⟨_, _, lookaheadOk, -, rfl⟩ := upgradeToPq_redraw ok
  exact (upgradeToPqLookahead_validators lookaheadOk).2.trans (slot_izar izar)

#print axioms slot_post

/-- The two upgrades from `heze` keep the slot, so the epoch of the PQ state is 10. -/
theorem epoch_post {mid : BeaconState Preset.minimal .izar} {post : BeaconState Preset.minimal .pq}
    (izar : upgradeToIzar config heze = .ok mid) (ok : upgradeToPq config mid = .ok post) :
    getCurrentEpoch post = 10 := by
  unfold getCurrentEpoch
  rw [slot_post izar ok]
  decide

#print axioms epoch_post

/-- After any successful upgrades from `heze`, the attesting set of epoch 9 is the empty set.

The ring of three sets holds epoch 9, and `upgradeToPq_previousSet` gives its content. -/
theorem pq_previousSet_empty {mid : BeaconState Preset.minimal .izar}
    {post : BeaconState Preset.minimal .pq}
    (izar : upgradeToIzar config heze = .ok mid) (ok : upgradeToPq config mid = .ok post) :
    getAttestingSet post (by decide) 9 = .ok (.empty 9) := by
  have epoch := epoch_post izar ok
  have held := RingHolds.of_upgradeToPq (by decide) ok
  obtain ⟨set, read⟩ := (held (by decide) 9).mpr (by rw [epoch]; unfold inWindow; decide)
  have empty := upgradeToPq_previousSet ok (attestingSet := set) (by rw [epoch]; exact read)
  rw [epoch] at empty
  rw [read, empty]
  rfl

#print axioms pq_previousSet_empty

/-- After any successful upgrades from `heze`, the PQ read at epoch 9 is empty. -/
theorem pq_reads_empty {mid : BeaconState Preset.minimal .izar}
    {post : BeaconState Preset.minimal .pq}
    (izar : upgradeToIzar config heze = .ok mid) (ok : upgradeToPq config mid = .ok post) :
    justificationVoters post 9 = [] := by
  simp only [justificationVoters, (show Fork.pq ≤ .pq by decide), ↓reduceDIte,
    pq_previousSet_empty izar ok]
  rfl

#print axioms pq_reads_empty

/-- So the two justifying reads of epoch 9 differ, after every successful pair of upgrades.

The Heze read has eight validators, and the PQ read has none. -/
theorem boundary_sets_differ {mid : BeaconState Preset.minimal .izar}
    {post : BeaconState Preset.minimal .pq}
    (izar : upgradeToIzar config heze = .ok mid) (ok : upgradeToPq config mid = .ok post) :
    (justificationVoters heze 9).toFinset ≠ (justificationVoters post 9).toFinset := by
  rw [heze_reads_all, pq_reads_empty izar ok]
  decide

#print axioms boundary_sets_differ

/-- Successful upgrades from `heze` to Izar and then to PQ exist.

The PQ read of epoch 9 differs from the Heze read. -/
theorem boundary_sets_differ_exists : ∃ mid post, upgradeToIzar config heze = .ok mid ∧
    upgradeToPq config mid = .ok post ∧
    (justificationVoters heze 9).toFinset ≠ (justificationVoters post 9).toFinset := by
  obtain ⟨mid, post, izar, ok⟩ := upgrades_heze_ok
  exact ⟨mid, post, izar, ok, boundary_sets_differ izar ok⟩

#print axioms boundary_sets_differ_exists

end EthLib.Consensus.BoundaryControl
