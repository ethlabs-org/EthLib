import EthLib.Consensus.Proofs.Transition.Totality.UpgradePqRun
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.UpgradeAttestingSets

/-!
# At the epoch before PQ, the Heze and PQ justifying steps read different sets

Control for the `boundary` premise of the run-indexed FFG theorems.

It was ported to the current library for pq-orbit-swarm task 354.

`boundary` asks that the justifying steps of a checkpoint of epoch `PQ_FORK_EPOCH - 1` read one set.

Those steps read `justificationVoters`.

The Heze step at the end of that epoch reads the validators active there.

The PQ step at the end of `PQ_FORK_EPOCH` reads the core of the attesting set of that epoch.

The upgrade writes the attesting set of the epoch before it as an empty set.

That is `writeUpgradePreviousSet`, PQ `initialize_attesting_sets` at spec 196f71028.

It is at fork.md:480-493 there.

The general part holds for every successful upgrade on a ring of three sets:

- `upgradeAttestingSets_previous`: the upgrade's writes leave the empty set at the epoch before.
- `upgradeToPq_previousSet_empty`: so does the whole upgrade to PQ.

One constructed Heze state `heze` sits at slot 80, the first slot of epoch 10.

It is on the minimal preset.

It is not a run from genesis.

With `PQ_FORK_EPOCH = 10` the upgrade to PQ is due there (`upgradeDue_heze`).

Epoch 9 is `PQ_FORK_EPOCH - 1`.

It has eight validators, all registered, active from epoch 0 and not exiting.

Each has an effective balance of 8192 ETH, the cap of the PQ draws.

At the cap every draw accepts the candidate it reads.

So the draws of the upgrade end whatever the hashes, and the proof evaluates no hash.

That balance is above the Heze cap of 2048 ETH, so a Heze run does not reach this state.

The empty set at the epoch before does not depend on the balances.

- `upgradeToPq_heze_ok`: the upgrade from `heze` succeeds.
- `heze_reads_all`: the Heze read at epoch 9 holds all eight validators.
- `pq_reads_empty`: after any successful upgrade from `heze`, the PQ read at epoch 9 is empty.
- `boundary_sets_differ`: so the two reads differ, after every successful upgrade.
- `boundary_sets_differ_exists`: such an upgrade exists, so the statement is not vacuous.

On a run the Heze step reads its state at slot 79, and the PQ step reads its state at slot 87.

Neither the Heze epoch processing nor the PQ slots of epoch 10 are checked here.

That those states give the reads of `heze` and of the upgraded state is argued, not checked.
-/

namespace EthLib.Consensus.BoundaryControl

open Base Uint64 Serialization.Ssz

section Upgrade

variable {preset : Preset} {config : Config}

/-! ## Every successful upgrade leaves the epoch before it empty -/

/-- Writing an upgrade set at an epoch in another position of the ring keeps the read of `read`. -/
theorem getAttestingSet_writeUpgradeAttestingSetWith {upgradeCore : List ValidatorIndex}
    {p q : BeaconState preset .pq} {written read : Epoch}
    (ok : writeUpgradeAttestingSetWith config upgradeCore p written = .ok q)
    (other : written % preset.ATTESTING_SET_EPOCHS ≠ read % preset.ATTESTING_SET_EPOCHS) :
    getAttestingSet q (by decide) read = getAttestingSet p (by decide) read := by
  unfold writeUpgradeAttestingSetWith at ok
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, -, ring, ringOk, rfl⟩ := ok
  unfold getAttestingSet
  dsimp only
  rw [readCircular_writeCircular_of_ne ringOk other]

/-- On a ring of three sets, the upgrade's writes leave the empty set at the epoch before its own.

It writes that set first, then the sets of its own epoch and the next, at the two other positions.
-/
theorem upgradeAttestingSets_previous (three : preset.ATTESTING_SET_EPOCHS = 3)
    {p q : BeaconState preset .pq} (ok : upgradeAttestingSets config p = .ok q)
    (later : GENESIS_EPOCH < getCurrentEpoch p) :
    getAttestingSet q (by decide) (getCurrentEpoch p - 1) =
      .ok (.empty (getCurrentEpoch p - 1)) := by
  have room := upgradeAttestingSets_next ok
  unfold upgradeAttestingSets at ok
  obtain ⟨middle, middleOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨next, nextOk, ok⟩ := bind_ok_iff.mp ok
  have nextEq := (addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  simp only [UInt64.toNat_one] at nextEq
  -- The epoch before is the empty set that the first write stores.
  unfold writeUpgradePreviousSet at middleOk
  simp only [later, ↓reduceIte] at middleOk
  obtain ⟨ring, ringOk, middleOk⟩ := bind_ok_iff.mp middleOk
  simp only [pure, Except.pure, Except.ok.injEq] at middleOk
  subst middleOk
  have held : getAttestingSet { p with attestingSets := fun _ => ring } (by decide)
      (getCurrentEpoch p - 1) = .ok (.empty (getCurrentEpoch p - 1)) := by
    unfold getAttestingSet
    dsimp only
    rw [readCircular_writeCircular ringOk]
    simp [AttestingSet.empty, bind, Except.bind, pure, Except.pure]
  -- The two later writes are at the positions of the upgrade epoch and the next.
  have one : (1 : UInt64) ≤ getCurrentEpoch p := by
    have := UInt64.lt_iff_toNat_lt.mp later
    exact UInt64.le_iff_toNat_le.mpr (by simp [GENESIS_EPOCH] at this ⊢; omega)
  have oneNat := UInt64.le_iff_toNat_le.mp one
  have before := UInt64.toNat_sub_of_le _ _ one
  simp only [UInt64.toNat_one] at before oneNat
  have apart : ∀ written : Epoch, (written.toNat = (getCurrentEpoch p).toNat ∨
      written.toNat = (getCurrentEpoch p).toNat + 1) →
      written % preset.ATTESTING_SET_EPOCHS ≠
        (getCurrentEpoch p - 1) % preset.ATTESTING_SET_EPOCHS := by
    intro written near same
    have nat := congrArg UInt64.toNat same
    rw [UInt64.toNat_mod, UInt64.toNat_mod, before, three] at nat
    change written.toNat % 3 = ((getCurrentEpoch p).toNat - 1) % 3 at nat
    omega
  simp only [List.foldlM_cons, List.foldlM_nil] at ok
  obtain ⟨first, firstOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨second, secondOk, ok⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  rw [getAttestingSet_writeUpgradeAttestingSetWith secondOk (apart next (.inr nextEq)),
    getAttestingSet_writeUpgradeAttestingSetWith firstOk (apart _ (.inl rfl)), held]

/-- The merged upgrade up to the proposer lookahead leaves the epoch before it empty.

The lookahead writes no set. -/
theorem upgradeToPqMergedLookahead_previousSet_empty (three : preset.ATTESTING_SET_EPOCHS = 3)
    {m : BeaconState preset .hegota} {mid : BeaconState preset .pq}
    (ok : upgradeToPqMergedLookahead config m = .ok mid)
    (later : GENESIS_EPOCH < getCurrentEpoch m) :
    getAttestingSet mid (by decide) (getCurrentEpoch m - 1) =
      .ok (.empty (getCurrentEpoch m - 1)) := by
  unfold upgradeToPqMergedLookahead at ok
  obtain ⟨validators, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i sets setsOk
  split at ok
  · cases ok
  rename_i lookahead _
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  have read := upgradeAttestingSets_previous three setsOk later
  rw [SetsKept.getAttestingSet_eq
    (SetsKept.of_eq (state := sets)
      (after := { sets with proposerLookahead := fun _ => lookahead }))]
  exact read

/-- On a ring of three sets, every successful upgrade to PQ after epoch 0 empties the epoch before.

The ranking of the upgrade core, the proposer lookahead and the payload committees write no set. -/
theorem upgradeToPq_previousSet_empty (three : preset.ATTESTING_SET_EPOCHS = 3)
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) (later : GENESIS_EPOCH < getCurrentEpoch pre) :
    getAttestingSet post (by decide) (getCurrentEpoch pre - 1) =
      .ok (.empty (getCurrentEpoch pre - 1)) := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨-, -, merged, mergedOk, upgraded⟩ := ok
  rw [liftAccessor, mapError_ok_iff] at mergedOk
  have epoch : getCurrentEpoch merged = getCurrentEpoch pre :=
    mergeConsolidationRegistrations_epoch (pre := removeUnfinalizedRegistrations pre) mergedOk
  obtain ⟨mid, window, midOk, -, rfl⟩ := upgradeToPqMerged_redraw upgraded
  rw [← epoch] at later ⊢
  have read := upgradeToPqMergedLookahead_previousSet_empty three midOk later
  rw [SetsKept.getAttestingSet_eq
    (SetsKept.of_eq (state := mid) (after := { mid with ptcWindow := fun _ => window }))]
  exact read

#print axioms upgradeToPq_previousSet_empty

end Upgrade

/-! ## The constructed state -/

/-- A validator at the cap of the PQ draws, 8192 ETH, active from epoch 0 and not exiting. -/
def member (key : UInt8) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, Vector.replicate 32 2, 8192000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

/-- The registration of validator `i`, written at slot 0, so finalized. -/
def registration (i : Nat) : ValidatorPQRegistration :=
  ⟨i.toUInt64, Vector.replicate 72 (100 + i).toUInt8, 0⟩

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
  balances := ⟨Array.replicate 8 8192000000000, fun h => absurd h (by decide)⟩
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
  validatorPqRegistrations := fun _ => ⟨#[registration 0, registration 1, registration 2,
    registration 3, registration 4, registration 5, registration 6, registration 7]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  builderPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The minimal config with the PQ fork at epoch 10. -/
def config : Config := { Config.minimal with PQ_FORK_EPOCH := 10 }

/-- The upgrade to PQ is due at `heze`. -/
theorem upgradeDue_heze : upgradeDue config ⟨.hegota, heze⟩ = true := by decide +kernel

#print axioms upgradeDue_heze

/-! ## The upgrade from `heze` succeeds -/

/-- What the upgrade reads of the state after the merge of consolidation entries.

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

/-- The merge succeeds on `heze` and gives a state with `MergedFacts`. -/
theorem mergedFacts_heze :
    (match mergeConsolidationRegistrations (removeUnfinalizedRegistrations heze) with
      | .ok m => decide (MergedFacts m) | .error _ => false) = true := by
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

/-- The upgrade from `heze` succeeds.

All eight validators are registered and at the cap of the draws, so the proposer draws end.

Every slot of epochs 10 and 11 has a committee member at the cap, so the committee draws end. -/
theorem upgradeToPq_heze_ok : ∃ post, upgradeToPq config heze = .ok post := by
  refine upgradeToPq_exists_ok_of_lookahead (by decide +kernel) minSeedLookahead_pos_minimal
    (by decide) (by decide) (by decide) (by unfold BalancesMatch; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) (by decide) ?_
    (by unfold PqFinalizedNotAhead; decide +kernel)
  intro m mergeOk
  have facts := mergedFacts_heze
  rw [mergeOk] at facts
  obtain ⟨validators, registered, zero, quorum⟩ := of_decide_eq_true facts
  have epoch : getCurrentEpoch m = getCurrentEpoch heze :=
    mergeConsolidationRegistrations_epoch mergeOk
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
        validator.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by
      intro validator member
      rw [postValidators] at member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept outOk i hi ho).2.1]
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
    refine ⟨few, ProposersDrawEnd.of_atCap (drawFits_presets .pq).2 capped
      ⟨upgradePqKeys (upgradePqData m 0) (computeRegisteredValidator m (member 1)),
        Array.mem_of_getElem? (postValidators ▸ upgraded), ?_, fun _ => rfl, atCap⟩ few⟩
    exact active_offset inHeze within
  · -- The committees: every slot of the epoch has members, all at the cap.
    intro post ok offset within
    have wellFormed := upgradeToPqMergedLookahead_attestingSetsWellFormed ok
    obtain ⟨ring, -⟩ := RingHolds.of_upgradeToPqMergedLookahead (by decide) ok
    obtain ⟨-, -, computed, -, -, -, slot, -⟩ := upgradeToPqMergedLookahead_steps ok
    have size := (computeValidators_spec computed).1
    have epochPost : getCurrentEpoch post = getCurrentEpoch heze := by
      rw [← epoch]
      simp only [getCurrentEpoch, slot]
    have offsetLe : offset ≤ 1 := within
    have few : post.validators.data.size ≤ 2 ^ 40 := by
      rw [size, validators]
      decide
    have atCap : ∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat = drawCap Preset.minimal .pq := by
      intro validator member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept computed i hi ho).2.1]
      have inHeze : m.validators.data[i] ∈ heze.validators.data := by
        rw [← validators]
        exact Array.getElem_mem hi
      exact (heze_validators _ inHeze).2.1
    -- Eight registered, unslashed validators are active at the epoch.
    have live : PqUpgradeLiveAt m (getCurrentEpoch m + offset.toUInt64) := by
      refine ⟨List.range 8, List.nodup_range, by decide, fun i inRange => ?_⟩
      have lt := List.mem_range.mp inRange
      have hi : i < heze.validators.data.size := by
        have : heze.validators.data.size = 8 := by decide
        omega
      have inHeze := Array.getElem_mem hi
      obtain ⟨unslashed, -, -⟩ := heze_validators _ inHeze
      refine ⟨heze.validators.data[i], by rw [validators]; exact Array.getElem?_eq_getElem hi,
        registered i lt, unslashed, ?_⟩
      rw [epoch]
      exact active_offset inHeze offsetLe
    have enough := slots_le_active_of_upgradeToPqMergedLookahead (by decide) (by decide) ok
      offsetLe live
    rw [epoch] at enough
    refine ⟨PtcDrawsEnd.of_atCap (drawFits_presets .pq).2 (fun v member => (atCap v member).le)
      (PtcDrawable.full_of_active_atCap wellFormed.inRange wellFormed.active (by decide) enough
        fun v member _ => atCap v member) few ?_ wellFormed.nodup wellFormed.inRange,
      wellFormed.nodup, wellFormed.inRange, fun pq => (ring pq _).mpr ?_, few, ?_⟩
    · rw [size, validators]
      decide
    · unfold inWindow
      rw [epochPost]
      rcases epoch_offset offsetLe with same | same <;> rw [same, epoch_heze] <;> decide
    · rw [size, validators]
      decide

#print axioms upgradeToPq_heze_ok

/-! ## The two reads of epoch 9 -/

/-- The last Heze step reads every validator active at epoch 9: all eight. -/
theorem heze_reads_all : justificationVoters heze 9 = [0, 1, 2, 3, 4, 5, 6, 7] := by
  decide +kernel

#print axioms heze_reads_all

/-- After any successful upgrade from `heze`, the attesting set of epoch 9 is the empty set. -/
theorem pq_previousSet_empty {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config heze = .ok post) :
    getAttestingSet post (by decide) 9 = .ok (.empty 9) := by
  have read := upgradeToPq_previousSet_empty (by decide) ok (by decide +kernel)
  rwa [epoch_heze] at read

#print axioms pq_previousSet_empty

/-- After any successful upgrade from `heze`, the PQ read at epoch 9 is empty. -/
theorem pq_reads_empty {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config heze = .ok post) : justificationVoters post 9 = [] := by
  simp only [justificationVoters, (show Fork.pq ≤ .pq by decide), ↓reduceDIte,
    pq_previousSet_empty ok]
  rfl

#print axioms pq_reads_empty

/-- So the two justifying reads of epoch 9 differ, after every successful upgrade from `heze`.

The Heze read has eight validators, and the PQ read has none. -/
theorem boundary_sets_differ {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config heze = .ok post) :
    (justificationVoters heze 9).toFinset ≠ (justificationVoters post 9).toFinset := by
  rw [heze_reads_all, pq_reads_empty ok]
  decide

#print axioms boundary_sets_differ

/-- A successful upgrade from `heze` exists.

Its PQ read of epoch 9 differs from the Heze read. -/
theorem boundary_sets_differ_exists : ∃ post, upgradeToPq config heze = .ok post ∧
    (justificationVoters heze 9).toFinset ≠ (justificationVoters post 9).toFinset := by
  obtain ⟨post, ok⟩ := upgradeToPq_heze_ok
  exact ⟨post, ok, boundary_sets_differ ok⟩

#print axioms boundary_sets_differ_exists

end EthLib.Consensus.BoundaryControl
