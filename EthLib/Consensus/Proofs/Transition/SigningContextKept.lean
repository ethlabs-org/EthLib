module

public import EthLib.Consensus.Proofs.Transition.ForkVersions
public import EthLib.Consensus.Proofs.Transition.RunAttestingSets
public import EthLib.Consensus.Proofs.Transition.RunKept
public import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
public import EthLib.Consensus.Proofs.Transition.TargetSlots
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# Proofs: a run of slots and blocks within one fork keeps what a signature check reads

A signature check reads the keys of the signers, the fork versions and the genesis validators root.

Before PQ it reads their BLS keys, and from PQ their XMSS keys.

Within one fork, slots and blocks keep the keys of the registry as a prefix of the later keys.

They keep the fork versions and the genesis validators root.

So do the steps of a block up to each of its attestations.

Two such runs from one state carry the committee check and the indexed check of an attestation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- Two states of one fork, of which the second keeps what a signature check reads in the first.

The keys of the first registry are a prefix of the keys of the second.

From PQ so are the key fields, which hold the XMSS keys.

The fork versions and the genesis validators root are the same. -/
structure SigningContextKept (state after : BeaconState preset fork) : Prop where
  keys : validatorKeys state <+: validatorKeys after
  forkVersions : after.forkVersions = state.forkVersions
  genesisValidatorsRoot : after.genesisValidatorsRoot = state.genesisValidatorsRoot
  keyFields : .pq ≤ fork → validatorKeyFields state <+: validatorKeyFields after

theorem SigningContextKept.refl (state : BeaconState preset fork) :
    SigningContextKept state state :=
  ⟨List.prefix_refl _, rfl, rfl, fun _ => List.prefix_refl _⟩

theorem SigningContextKept.trans {first second third : BeaconState preset fork}
    (one : SigningContextKept first second) (two : SigningContextKept second third) :
    SigningContextKept first third :=
  ⟨one.keys.trans two.keys, two.forkVersions.trans one.forkVersions,
    two.genesisValidatorsRoot.trans one.genesisValidatorsRoot,
    fun pq => (one.keyFields pq).trans (two.keyFields pq)⟩

/-- A frame keeps what a signature check reads. -/
theorem SigningContextKept.of_frame (frame : Frame state after) : SigningContextKept state after :=
  ⟨frame.pubkeysPrefix, frame.forkVersions, frame.genesisValidatorsRoot,
    fun _ => frame.keyFieldsPrefix⟩

/-- One slot keeps what a signature check reads. -/
theorem signingContextKept_advanceSlot (computed : advanceSlot config checks state = .ok after) :
    SigningContextKept state after :=
  let ⟨versions, root, _⟩ := advanceSlot_kept computed
  ⟨(keys_advanceSlot computed).1, versions, root, fun _ => keyFields_advanceSlot computed⟩

/-- A block keeps what a signature check reads. -/
theorem signingContextKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    SigningContextKept state after :=
  .of_frame (frame_processBlock computed)

/-- Advancing to a later slot keeps what a signature check reads. -/
theorem signingContextKept_processSlots {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) :
    SigningContextKept state after :=
  relation_of_processSlots SigningContextKept SigningContextKept.refl
    (fun one two => one.trans two) (fun ok => signingContextKept_advanceSlot ok) computed

/-- The state transition of a block keeps what a signature check reads. -/
theorem signingContextKept_stateTransition {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    SigningContextKept state after :=
  relation_of_stateTransition SigningContextKept SigningContextKept.refl
    (fun one two => one.trans two) (fun ok => signingContextKept_advanceSlot ok)
    (fun ok => signingContextKept_processBlock ok) computed

/-- Steps of a chain that start and end at one fork keep what a signature check reads.

No upgrade lies between, so the fork versions stay. -/
theorem SigningContextKept.of_chainSteps {first last : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, first⟩ ⟨fork, last⟩) :
    SigningContextKept first last := by
  generalize final : (⟨fork, last⟩ : ForkedBeaconState preset) = reached at steps
  induction steps generalizing last with
  | refl =>
    simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at final
    exact final ▸ .refl _
  | tail rest step ih =>
    subst final
    -- The fork never drops, so each step starts and ends at `fork`: it is a slot or a block.
    obtain ⟨middle, rfl⟩ := fork_eq_of_chainSteps rest step
    rcases ChainStep.slot_or_block step with slot | ⟨_, _, block⟩
    · exact (ih rfl).trans (signingContextKept_advanceSlot slot)
    · exact (ih rfl).trans (signingContextKept_processBlock block)

/-- A state at which a block runs an attestation follows the state before the block by a run. -/
theorem runKept_attestationsPrefix {block : BeaconBlock preset fork}
    {input proposersDone first mid : BeaconState preset fork}
    -- The steps of the block before its operations lead from `state` to `input`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block lead from `input` to `proposersDone`.
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- The attester slashings of the block lead from `proposersDone` to `first`.
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    {parentSlot : Slot} {earlier : List (Attestation preset fork)}
    -- Earlier attestations, such as those of the block, lead from `first` to `mid`.
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok mid) :
    -- The state `mid` follows `state` by a run of slots and blocks within one fork.
    RunKept state mid ∧
      -- The state `mid` keeps what a signature check reads in `state`.
      SigningContextKept state mid :=
  let ⟨frame, active, mixes⟩ := kept_attestationsPrefix started proposers slashings attested
  -- No step before an attestation writes the fork epoch or the attesting sets.
  have sets : SetsKept state mid :=
    ((setsKept_operationsInput started).trans <|
      foldlM_ok_rel SetsKept SetsKept.refl (fun one two => one.trans two)
        (fun _ _ _ ok => setsKept_processProposerSlashing ok) proposers).trans <|
    (foldlM_ok_rel SetsKept SetsKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => setsKept_processAttesterSlashing ok) slashings).trans <|
    foldlM_ok_rel SetsKept SetsKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => setsKept_processAttestation ok) attested
  have attends : ForkActiveKept (activityFixedEpoch state) state mid := by
    intro epoch le position
    have same := active epoch le position
    simp only [isActiveAt] at same
    simpa only [isActiveAtFork, isActiveValidatorAtFork] using same
  ⟨.of_frame frame sets attends mixes, .of_frame frame⟩

/-- Two states that keep the signing context of one state read one domain at each epoch. -/
theorem SigningContextKept.getDomain_eq {common one other : BeaconState preset fork}
    -- Both states keep the signing context of `common`.
    (toOne : SigningContextKept common one) (toOther : SigningContextKept common other)
    (domainType : DomainType) (epoch : Epoch) :
    -- They read the same domain of the type at the epoch.
    getDomain config other domainType (some epoch) =
      getDomain config one domainType (some epoch) := by
  simp only [getDomain, Option.getD_some, toOne.forkVersions, toOther.forkVersions,
    toOne.genesisValidatorsRoot, toOther.genesisValidatorsRoot]

/-- An indexed attestation valid in one state is valid in another after the same state.

Before PQ the check reads the BLS keys of the signers, and from PQ their XMSS keys. -/
theorem SigningContextKept.isValidIndexedAttestation {common one other : BeaconState preset fork}
    {indexed : IndexedAttestation preset fork}
    -- The state `one` keeps what a signature check reads in the common state.
    (toOne : SigningContextKept common one)
    -- The state `other` keeps what a signature check reads in the common state.
    (toOther : SigningContextKept common other)
    -- The signers are in the registry of the common state.
    (inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < common.validators.data.size)
    -- The indexed attestation is valid in `one`.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true) :
    -- The indexed attestation is valid in `other`.
    isValidIndexedAttestation config checks other indexed = .ok true :=
  isValidIndexedAttestation_of_common_keys valid toOne.keys toOther.keys
    (toOther.forkVersions.trans toOne.forkVersions.symm)
    (toOther.genesisValidatorsRoot.trans toOne.genesisValidatorsRoot.symm) inside
    fun pq index member =>
      (getValidatorXmssPubkey_eq_of_keyFields_prefix (toOther.keyFields pq)
        (Nat.le_trans (by decide) pq) (inside index member)).trans
      (getValidatorXmssPubkey_eq_of_keyFields_prefix (toOne.keyFields pq)
        (Nat.le_trans (by decide) pq) (inside index member)).symm

/-- From Electra, two runs in one fork carry the checks of an attestation.

Each run must end before the mix that seeds the attestation's epoch is written again.

From PQ it must also not write over the attesting set of that epoch, which is a separate limit.

With three sets and a lookahead of one, ending at most one epoch after that epoch suffices. -/
theorem RunKept.attestationChecks
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {common one other : BeaconState preset fork}
    {attestation : Attestation preset fork}
    -- The state `one` follows the common state by a run of slots and blocks within one fork.
    (oneRun : RunKept common one)
    -- The state `other` follows the common state by a run of slots and blocks within one fork.
    (otherRun : RunKept common other)
    -- The state `one` keeps what a signature check reads in the common state.
    (oneContext : SigningContextKept common one)
    -- The state `other` keeps what a signature check reads in the common state.
    (otherContext : SigningContextKept common other)
    -- The epoch of the slot is at most the last epoch of the lookahead of the common state.
    (final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The activity of that epoch is fixed in the common state.
    (fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch common)
    -- The run to `one` ends before the mix that the seed of that epoch reads is written again.
    (oneInRing : (getCurrentEpoch one).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run to `other` ends before that mix is written again.
    (otherInRing : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From PQ, no epoch transition of either run writes the ring slot of that epoch.
    (ring : .pq ≤ fork →
      RingApart common one (computeEpochAtSlot preset attestation.data.slot) ∧
        RingApart common other (computeEpochAtSlot preset attestation.data.slot))
    -- From PQ, every member of an attesting set of the common state is in its registry.
    --
    -- `Run.attestationChecks` proves this along a chain whose start has it.
    (inRange : AttestingSetsInRange common)
    -- The target is the epoch of the slot.
    (slotEpoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The attestation passes the committee check in `one`.
    (checked : checkAttestationCommittees one attestation = .ok ())
    -- In `one`, the attestation has an indexed form that is valid.
    (valid : ∃ indexed, getIndexedAttestation one attestation = .ok indexed ∧
      isValidIndexedAttestation config checks one indexed = .ok true) :
    -- The attestation passes the committee check in `other`.
    checkAttestationCommittees other attestation = .ok () ∧
      -- In `other`, the attestation has an indexed form `indexed`.
      ∃ indexed, getIndexedAttestation other attestation = .ok indexed ∧
        -- That indexed form is valid in `other`.
        isValidIndexedAttestation config checks other indexed = .ok true := by
  obtain ⟨kept, count⟩ := oneRun.committees_agree otherRun final fixed oneInRing otherInRing
    ring
  refine ⟨kept.checkAttestationCommittees electra count slotEpoch checked, ?_⟩
  obtain ⟨indexed, indexedOk, validOk⟩ := valid
  -- Both runs read the attesters of the common state, so the indexed form is the same.
  have oneAttesters := oneRun.getAttestingIndices_eq final fixed oneInRing
    fun pq => (ring pq).1
  have otherAttesters := otherRun.getAttestingIndices_eq final fixed otherInRing
    fun pq => (ring pq).2
  have sameIndexed : getIndexedAttestation other attestation =
      getIndexedAttestation one attestation := by
    simp only [getIndexedAttestation, oneAttesters, otherAttesters]
  obtain ⟨attesters, attestersOk, signers⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
  rw [oneAttesters] at attestersOk
  -- Each signer is among the active indices that the common state reads for the epoch of the slot.
  --
  -- Before PQ those are positions of its registry.
  --
  -- From PQ they are the members of the held attesting set, which `inRange` puts in the registry.
  have inside : ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < common.validators.data.size := by
    intro index member
    rw [signers, List.toList_toArray] at member
    exact lt_size_of_mem_getActiveValidatorIndices inRange
      (mem_getActiveValidatorIndices_of_getAttestingIndices attestersOk member)
  exact ⟨indexed, sameIndexed.trans indexedOk,
    SigningContextKept.isValidIndexedAttestation oneContext otherContext inside validOk⟩

/-- A slot that ends with the set of an epoch did not write over that set.

The epoch is at most the lookahead of the start, and the transition writes a later epoch. -/
private theorem ringApart_of_advanceSlot (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (ok : advanceSlot config checks s = .ok t) {e : Epoch}
    (final : e.toNat ≤ (getCurrentEpoch s).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (held : ∃ a, getAttestingSet t pq e = .ok a) : RingApart s t e := by
  intro c low high same
  obtain ⟨a, held⟩ := held
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
  have slot : run.cached.slot = s.slot := by rw [cached]
  have current : getCurrentEpoch run.cached = getCurrentEpoch s := by
    simp only [getCurrentEpoch, slot]
  have lowN := UInt64.le_iff_toNat_le.mp low
  have highN := UInt64.lt_iff_toNat_lt.mp high
  rw [getCurrentEpoch_toNat] at lowN highN
  change _ < run.next.toNat / _ at highN
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨boundary, crossed⟩ | ⟨inside, -⟩
  · have step := nextSlot_epoch_of_boundary run.next_toNat boundary
    obtain ⟨w, written, wNat, -, reads⟩ := processEpoch_getAttestingSet_exact pq crossed
    have sameSlot : e % preset.ATTESTING_SET_EPOCHS = w % preset.ATTESTING_SET_EPOCHS := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, UInt64.toNat_mod, same, wNat, current, getCurrentEpoch_toNat]
      congr 3; omega
    have read := (reads e).2 sameSlot
    have ne : e ≠ w := fun h => by
      have := congrArg UInt64.toNat h
      rw [current] at wNat; omega
    rw [ite_eq_right ne] at read
    change getAttestingSet run.epoched pq e = _ at held
    rw [read] at held; cases held
  · have := nextSlot_epoch_of_inside run.next_toNat inside
    omega

/-- From PQ, a run that ends with the set of a nearby epoch never wrote over that set. -/
private theorem ringApart_of_held (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, s⟩ ⟨fork, t⟩) {e : Epoch}
    (final : e.toNat ≤ (getCurrentEpoch s).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (held : ∃ a, getAttestingSet t pq e = .ok a) : RingApart s t e := by
  generalize last : (⟨fork, t⟩ : ForkedBeaconState preset) = y at steps
  induction steps generalizing t with
  | refl =>
    simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at last
    subst last
    intro c low high
    exact absurd high (UInt64.not_lt.mpr low)
  | tail rest step ih =>
    subst last
    obtain ⟨m, rfl⟩ := fork_eq_of_chainSteps rest step
    have later := UInt64.le_iff_toNat_le.mp (runKept_of_chainSteps rest).later
    rcases ChainStep.slot_or_block step with slot | ⟨_, _, block⟩
    · have second := ringApart_of_advanceSlot pq slot (Nat.le_trans final (by omega)) held
      have first := ih (getAttestingSet_advanceSlot pq slot second ▸ held) rfl
      intro c low high
      by_cases h : c < getCurrentEpoch m
      · exact first c low h
      · exact second c (UInt64.not_lt.mp h) high
    · have first := ih (getAttestingSet_processBlock pq block e ▸ held) rfl
      have same : getCurrentEpoch t = getCurrentEpoch m := (frame_processBlock block).epochs.1
      exact fun c low high => first c low (same ▸ high)

/-- From PQ, a run after which an attestation is valid never wrote over the set of its epoch.

A valid attestation has a signer, and its signers come from that set. -/
private theorem ringApart_of_valid (pq : .pq ≤ fork) {common one : BeaconState preset fork}
    {attestation : Attestation preset fork}
    -- The branch runs from the common state to `one`, within one fork.
    (toOne : Run config checks ⟨fork, common⟩ ⟨fork, one⟩)
    -- The epoch of the slot is at most the last epoch of the lookahead of the common state.
    (final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- In `one`, the attestation has an indexed form that is valid.
    (valid : ∃ indexed, getIndexedAttestation one attestation = .ok indexed ∧
      isValidIndexedAttestation config checks one indexed = .ok true) :
    -- No epoch transition of the branch writes the ring slot of that epoch.
    RingApart common one (computeEpochAtSlot preset attestation.data.slot) := by
  obtain ⟨indexed, indexedOk, validOk⟩ := valid
  obtain ⟨signers, attestersOk, same⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
  apply ringApart_of_held pq toOne.chainSteps final
  have nonempty : indexed.attestingIndices.data.toList ≠ [] := by
    intro empty
    simp [isValidIndexedAttestation, empty, pure, Except.pure] at validOk
  obtain ⟨v, member⟩ := List.exists_mem_of_ne_nil _ nonempty
  have active := mem_getActiveValidatorIndices_of_getAttestingIndices attestersOk
    (attester := v) (by simpa [same] using member)
  cases read : getAttestingSet one pq (computeEpochAtSlot preset attestation.data.slot) with
  | ok a => exact ⟨a, rfl⟩
  | error e => simp [getActiveValidatorIndices, pq, read] at active

/-- From Electra, two branches of one chain agree that an attestation passes its checks.

If the attesting sets of the start name only validators, so do those of the common state.

A start before PQ always meets this, and a start from PQ must be given it.

The branches have the limits of `RunKept.attestationChecks` for the mixes.

The limit for the ring is asked only of the branch to `other`.

The valid attestation in `one` shows that the branch to `one` kept the attesting set. -/
theorem Run.attestationChecks
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {start : ForkedBeaconState preset} {common one other : BeaconState preset fork}
    {attestation : Attestation preset fork}
    -- From PQ, the attesting sets of the start name only validators; before PQ none is read.
    (sets : AttestingSetsInRange start.state)
    -- The chain runs from the start to the common state, across any upgrades.
    (toCommon : Run config checks start ⟨fork, common⟩)
    -- Within one fork, one branch runs from the common state to `one`.
    (toOne : Run config checks ⟨fork, common⟩ ⟨fork, one⟩)
    -- Within that fork, another branch runs from the common state to `other`.
    (toOther : Run config checks ⟨fork, common⟩ ⟨fork, other⟩)
    -- The epoch of the slot is at most the last epoch of the lookahead of the common state.
    (final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The activity of that epoch is fixed in the common state.
    (fixed : computeEpochAtSlot preset attestation.data.slot ≤ activityFixedEpoch common)
    -- The branch to `one` ends before the mix that the seed of that epoch reads is written again.
    (oneInRing : (getCurrentEpoch one).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The branch to `other` ends before that mix is written again.
    (otherInRing : (getCurrentEpoch other).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From PQ, no epoch transition of the branch to `other` writes the ring slot of that epoch.
    (ring : .pq ≤ fork → RingApart common other (computeEpochAtSlot preset attestation.data.slot))
    -- The target is the epoch of the slot.
    (slotEpoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The attestation passes the committee check in `one`.
    (checked : checkAttestationCommittees one attestation = .ok ())
    -- In `one`, the attestation has an indexed form that is valid.
    (valid : ∃ indexed, getIndexedAttestation one attestation = .ok indexed ∧
      isValidIndexedAttestation config checks one indexed = .ok true) :
    -- The attestation passes the committee check in `other`.
    checkAttestationCommittees other attestation = .ok () ∧
      -- In `other`, the attestation has an indexed form `indexed`.
      ∃ indexed, getIndexedAttestation other attestation = .ok indexed ∧
        -- That indexed form is valid in `other`.
        isValidIndexedAttestation config checks other indexed = .ok true :=
  (runKept_of_chainSteps toOne.chainSteps).attestationChecks electra
    (runKept_of_chainSteps toOther.chainSteps) (.of_chainSteps toOne.chainSteps)
    (.of_chainSteps toOther.chainSteps) final fixed oneInRing otherInRing
    (fun pq => ⟨ringApart_of_valid pq toOne final valid, ring pq⟩)
    (toCommon.attestingSetsInRange sets) slotEpoch checked valid

end EthLib.Consensus
