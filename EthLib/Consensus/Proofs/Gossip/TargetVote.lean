module

public import EthLib.Consensus.Gossip.TargetVote
public import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement
public import EthLib.Consensus.Proofs.Gossip.Crossing
public import EthLib.Consensus.Proofs.Transition.RunKept
public import EthLib.Consensus.Proofs.Transition.TargetSlots
public import EthLib.Consensus.Proofs.Transition.ValidatorVrfKeys

/-!
# Proofs: votes checked in the state of their target

This is about a proposed rule for the Izar vote topic, which no specification has adopted.

- When one node accepts a vote, no node that agrees on the shared blocks rejects it.
- No such node rejects the vote of an honest attester, whatever the heads of the two nodes are.
- A node that can compute what the rule reads accepts that vote.
- The limit on targets lets a vote through when it is for a block after its target, or for a leaf.

"Not rejected" means accepted, ignored or an error.

An error says that the node cannot compute the state of the target, or lacks a block of the chain.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The duties of an attester within one epoch -/

/-- What the vote of an attester reads, kept from one Izar state to a later one. -/
structure DutiesKept (state after : BeaconState preset .pq) : Prop where
  run : RunKept state after
  source : after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint
  forkVersions : after.forkVersions = state.forkVersions
  genesisValidatorsRoot : after.genesisValidatorsRoot = state.genesisValidatorsRoot

theorem DutiesKept.trans {first second third : BeaconState preset .pq}
    (one : DutiesKept first second) (two : DutiesKept second third) : DutiesKept first third :=
  ⟨one.run.trans two.run, two.source.trans one.source, two.forkVersions.trans one.forkVersions,
    two.genesisValidatorsRoot.trans one.genesisValidatorsRoot⟩

/-- A slot that does not end an epoch keeps the justified checkpoint. -/
private theorem advanceSlot_source {state after : BeaconState preset .pq}
    (computed : advanceSlot config checks state = .ok after)
    (same : getCurrentEpoch after = getCurrentEpoch state) :
    after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have frame := frame_processSlot run.cachedOk
  change run.epoched.currentJustifiedCheckpoint = _
  obtain ⟨boundary, -⟩ | ⟨-, unchanged⟩ := epochIfLast_cases run.epochedOk
  · have step := nextSlot_epoch_of_boundary run.next_toNat boundary
    have sameNat := congrArg UInt64.toNat same
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at sameNat
    change run.next.toNat / preset.SLOTS_PER_EPOCH.toNat = _ at sameNat
    omega
  · rw [unchanged, frame.currentJustified]

/-- A run from an Izar state stays at Izar, and within one epoch it keeps the duties. -/
private theorem dutiesKept_of_run' {first last : ForkedBeaconState preset}
    (run : Run config checks first last) :
    ∀ state : BeaconState preset .pq, first = ⟨.pq, state⟩ →
      ∃ after : BeaconState preset .pq, last = ⟨.pq, after⟩ ∧
        getCurrentEpoch state ≤ getCurrentEpoch after ∧
        (getCurrentEpoch after = getCurrentEpoch state → DutiesKept state after) := by
  induction run with
  | nil =>
    rintro state rfl
    exact ⟨state, rfl, UInt64.le_refl _, fun _ => ⟨RunKept.refl _, rfl, rfl, rfl⟩⟩
  | snoc _ step before =>
    intro state start
    obtain ⟨middle, rfl, later, kept⟩ := before state start
    cases step with
    | slot computed =>
      rw [advanceSlotAcross_of_before (by simp [Config.nextFork])] at computed
      cases advanced : advanceSlot config checks middle with
      | error => rw [advanced] at computed; cases computed
      | ok after =>
        rw [advanced] at computed
        cases computed
        have one := runKept_advanceSlot advanced
        refine ⟨after, rfl, UInt64.le_trans later one.later, fun same => ?_⟩
        have inside : getCurrentEpoch middle = getCurrentEpoch state :=
          UInt64.le_antisymm (same ▸ one.later) later
        have versions := advanceSlot_kept advanced
        exact (kept inside).trans ⟨one, advanceSlot_source advanced (same.trans inside.symm),
          versions.1, versions.2.1⟩
    | block engine signed _ computed =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
      have frame := frame_processBlock blockRun.processedOk
      have one := runKept_processBlock blockRun.processedOk
      refine ⟨_, rfl, UInt64.le_trans later one.later, fun same => ?_⟩
      have inside : getCurrentEpoch middle = getCurrentEpoch state :=
        UInt64.le_antisymm (same ▸ one.later) later
      exact (kept inside).trans ⟨one, frame.currentJustified, frame.forkVersions,
        frame.genesisValidatorsRoot⟩

/-- **Slots and blocks within one epoch keep what a vote reads.** -/
theorem dutiesKept_of_run {state after : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, state⟩ ⟨.pq, after⟩)
    (same : getCurrentEpoch after = getCurrentEpoch state) : DutiesKept state after := by
  obtain ⟨other, equal, -, kept⟩ := dutiesKept_of_run' run state rfl
  cases equal
  exact kept same

/-! ## Checks that never reject -/

/-- Whether an outcome is not a reject: it accepts, ignores or is an error. -/
def NeverRejects (outcome : Except ForkChoiceError ValidationResult) : Prop :=
  ∀ reason, outcome ≠ .ok (.reject reason)

private theorem neverRejects_bind {α : Type} {first : Except ForkChoiceError α}
    {next : α → Except ForkChoiceError ValidationResult}
    (rest : ∀ value, first = .ok value → NeverRejects (next value)) :
    NeverRejects (first >>= next) := by
  cases first with
  | error => intro reason equal; cases equal
  | ok value => exact rest value rfl

private theorem neverRejects_andThenM {first : ValidationResult}
    {next : Unit → Except ForkChoiceError ValidationResult}
    (kept : ∀ reason, first ≠ .reject reason) (rest : first = accept → NeverRejects (next ())) :
    NeverRejects (first.andThenM next) := by
  cases first with
  | accept => exact rest rfl
  | ignore => intro reason equal; cases equal
  | reject reason => exact absurd rfl (kept reason)

private theorem neverRejects_ignoreUnless {condition : Bool} {text : String}
    {next : Unit → Except ForkChoiceError ValidationResult}
    (rest : condition = true → NeverRejects (next ())) :
    NeverRejects ((ignoreUnless condition text).andThenM next) := by
  cases condition with
  | true => exact rest rfl
  | false => intro reason equal; cases equal

private theorem neverRejects_rejectUnless {condition : Bool} {text : String}
    {next : Unit → Except ForkChoiceError ValidationResult}
    (holds : condition = true) (rest : NeverRejects (next ())) :
    NeverRejects ((rejectUnless condition text).andThenM next) := by
  subst holds
  exact rest

namespace CrossingView

/-! ## What two nodes share -/

/-- Whether two nodes agree on each block and each state that both hold.

Two honest nodes do, since a root names one block and its state follows from its chain.

They can hold different blocks, and have different heads, clocks and finalized checkpoints. -/
structure Agree (one two : CrossingView preset) : Prop where
  headers : ∀ (root : Root) (first second : Slot × Root),
    one.header? root = some first → two.header? root = some second → first = second
  states : ∀ (root : Root) (first second : ForkedBeaconState preset),
    one.state? root = some first → two.state? root = some second → first = second

variable {one two : CrossingView preset}

/-- Two nodes that agree give a block the same ancestor at a slot, when both reach it. -/
theorem Agree.ancestor (agree : Agree one two) (root : Root) (slot : Slot) {first second : Root}
    (firstOf : one.ancestor root slot = .ok first)
    (secondOf : two.ancestor root slot = .ok second) : first = second := by
  fun_induction one.ancestor root slot generalizing second with
  | case1 | case3 | case5 => cases firstOf
  | case2 root blockSlot parentRoot found low =>
    have reached : root = first := Except.ok.inj firstOf
    rw [CrossingView.ancestor] at secondOf
    split at secondOf
    · cases secondOf
    · rename_i otherSlot otherParent otherFound
      cases agree.headers root _ _ found otherFound
      rw [ite_eq_left low] at secondOf
      exact reached.symm.trans (Except.ok.inj secondOf)
  | case4 root blockSlot parentRoot found high parentSlot above parentFound lower step =>
    rw [CrossingView.ancestor] at secondOf
    split at secondOf
    · cases secondOf
    · rename_i otherSlot otherParent otherFound
      cases agree.headers root _ _ found otherFound
      rw [ite_eq_right high] at secondOf
      split at secondOf
      · cases secondOf
      · split at secondOf
        · exact step firstOf secondOf
        · cases secondOf

theorem Agree.checkpointBlock (agree : Agree one two) {root first second : Root} {epoch : Epoch}
    (firstOf : one.checkpointBlock root epoch = .ok first)
    (secondOf : two.checkpointBlock root epoch = .ok second) : first = second := by
  unfold CrossingView.checkpointBlock at firstOf secondOf
  obtain ⟨start, startOf, firstOf⟩ := bind_ok_iff.mp firstOf
  obtain ⟨other, otherOf, secondOf⟩ := bind_ok_iff.mp secondOf
  cases startOf.symm.trans otherOf
  exact agree.ancestor root start firstOf secondOf

private theorem state?_of_blockState {view : CrossingView preset} {root : Root}
    {state : ForkedBeaconState preset} (stateOf : view.blockState root = .ok state) :
    view.state? root = some state := by
  unfold blockState at stateOf
  split at stateOf
  · rename_i found
    cases stateOf
    exact found
  · cases stateOf

/-- **Two nodes that agree compute the same state for a target.** -/
theorem Agree.targetState (agree : Agree one two) {target : Checkpoint}
    {first second : BeaconState preset .pq}
    (firstOf : one.targetState config checks target = .ok first)
    (secondOf : two.targetState config checks target = .ok second) : first = second := by
  unfold CrossingView.targetState at firstOf secondOf
  obtain ⟨start, startOf, firstOf⟩ := bind_ok_iff.mp firstOf
  obtain ⟨other, otherOf, secondOf⟩ := bind_ok_iff.mp secondOf
  cases startOf.symm.trans otherOf
  obtain ⟨base, baseOf, firstOf⟩ := bind_ok_iff.mp firstOf
  obtain ⟨otherBase, otherBaseOf, secondOf⟩ := bind_ok_iff.mp secondOf
  cases agree.states target.root _ _ (state?_of_blockState baseOf)
    (state?_of_blockState otherBaseOf)
  exact Except.ok.inj (firstOf.symm.trans secondOf)

/-! ## The checks that depend only on the vote -/

/-- What the checks of a vote read in the state of its target, each when it can be computed. -/
structure TargetChecks (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (vote : SingleAttestationPq) : Prop where
  count : ∀ count, getCommitteeCountPerSlotChecked state vote.data.target.epoch = .ok count →
    vote.committeeIndex < count
  member : ∀ committee, getBeaconCommittee state vote.data.slot vote.committeeIndex =
    .ok committee → vote.attesterIndex ∈ committee
  signed : ∀ attester signingRoot, getValidator state vote.attesterIndex = .ok attester →
    signingRootAtEpoch config state DOMAIN_BEACON_ATTESTER vote.data.target.epoch vote.data =
      .ok signingRoot →
    checks.xmssVerify attester.xmssPubkey (pqSigningMessage signingRoot) vote.signature = true
  source : vote.data.source = state.currentJustifiedCheckpoint

/-- Whether a vote passes each check that can reject it, but for those of blocks and payloads. -/
structure Sound (config : Config) (checks : SignatureChecks) (view : CrossingView preset)
    (vote : SingleAttestationPq) : Prop where
  index : isValidDataIndex .pq vote.data.index = true
  epoch : vote.data.target.epoch = computeEpochAtSlot preset vote.data.slot
  target : ∀ root, view.checkpointBlock vote.data.beaconBlockRoot vote.data.target.epoch =
    .ok root → root = vote.data.target.root
  sameSlot : ∀ slot parent, view.header? vote.data.beaconBlockRoot = some (slot, parent) →
    slot = vote.data.slot → vote.data.index = 0
  state : ∀ state, view.targetState config checks vote.data.target = .ok state →
    TargetChecks config checks state vote

/-- **A sound vote is not rejected.**

The receiver did not find the voted block invalid, which follows when all nodes judge blocks alike.

When the vote sees a payload, the receiver did not find that payload invalid.

The outcome can be an error. -/
theorem Sound.neverRejects {view : CrossingView preset} {vote : SingleAttestationPq} {seen : Seen}
    {statuses : PayloadStatuses} {currentTimeMs : UInt64} (sound : Sound config checks view vote)
    (blockValid : (view.header? vote.data.beaconBlockRoot).isSome →
      (view.state? vote.data.beaconBlockRoot).isSome)
    (payloadValid : vote.data.index = 1 →
      statuses.get vote.data.beaconBlockRoot ≠ PAYLOAD_STATUS_INVALIDATED) :
    NeverRejects (view.validateSingleAttestationAtTarget config checks seen statuses vote
      currentTimeMs 0) := by
  unfold validateSingleAttestationAtTarget
  refine neverRejects_ignoreUnless fun _ => ?_
  refine neverRejects_andThenM (by simp [dataIndexOutcome, sound.index, rejectUnless]) fun _ => ?_
  refine neverRejects_andThenM ?_ fun known => ?_
  · intro reason equal
    unfold votedBlockOutcome at equal
    cases header : (view.header? vote.data.beaconBlockRoot).isSome with
    | false => simp [header, ignoreUnless, andThen] at equal
    | true => simp [header, blockValid header, ignoreUnless, rejectUnless, andThen] at equal
  refine neverRejects_bind fun time timeOf => ?_
  refine neverRejects_andThenM ?_ fun _ => ?_
  · rintro reason rfl
    exact voteTimeOutcome_ne_reject timeOf
  refine neverRejects_rejectUnless (by simp [sound.epoch]) ?_
  refine neverRejects_ignoreUnless fun _ => ?_
  refine neverRejects_ignoreUnless fun _ => ?_
  refine neverRejects_bind fun finalizedBlock _ => ?_
  refine neverRejects_ignoreUnless fun _ => ?_
  refine neverRejects_bind fun targetBlock targetOf => ?_
  refine neverRejects_rejectUnless (by simp [sound.target _ targetOf]) ?_
  refine neverRejects_bind fun plausible _ => ?_
  refine neverRejects_ignoreUnless fun _ => ?_
  refine neverRejects_bind fun state stateOf => ?_
  have passes := sound.state state stateOf
  refine neverRejects_bind fun count countOf => ?_
  refine neverRejects_rejectUnless
    (by simpa using passes.count count (mapError_ok_iff.mp countOf)) ?_
  refine neverRejects_rejectUnless (by simp) ?_
  refine neverRejects_bind fun committee committeeOf => ?_
  refine neverRejects_rejectUnless
    (by simpa using passes.member committee (mapError_ok_iff.mp committeeOf)) ?_
  refine neverRejects_bind fun attester attesterOf => ?_
  refine neverRejects_bind fun signingRoot signingRootOf => ?_
  refine neverRejects_rejectUnless
    (passes.signed attester signingRoot (mapError_ok_iff.mp attesterOf) signingRootOf) ?_
  refine neverRejects_rejectUnless (by simp [passes.source]) ?_
  unfold payloadOutcome
  split
  · intro reason equal; cases equal
  · rename_i slot parent header
    refine neverRejects_rejectUnless ?_ ?_
    · by_cases same : slot = vote.data.slot
      · simp [sound.sameSlot slot parent header same]
      · simp [same]
    · split
      · intro reason equal; cases equal
      · rename_i sees
        have sees : vote.data.index = 1 := by simpa using sees
        refine neverRejects_ignoreUnless fun _ => ?_
        intro reason equal
        have valid := payloadValid sees
        cases validated : (statuses.get vote.data.beaconBlockRoot !=
          PAYLOAD_STATUS_NOT_VALIDATED) <;>
          simp [validated, valid, ignoreUnless, rejectUnless, andThen, pure, Except.pure] at equal

/-- What makes a vote sound at one node, with the values that the checks computed there. -/
theorem Sound.of_values {view : CrossingView preset} {vote : SingleAttestationPq}
    {state : BeaconState preset .pq} {header : Slot × Root} (agree : Agree one view)
    (index : isValidDataIndex .pq vote.data.index = true)
    (epoch : vote.data.target.epoch = computeEpochAtSlot preset vote.data.slot)
    (target : one.checkpointBlock vote.data.beaconBlockRoot vote.data.target.epoch =
      .ok vote.data.target.root)
    (block : one.header? vote.data.beaconBlockRoot = some header)
    (sameSlot : header.1 = vote.data.slot → vote.data.index = 0)
    (stateOf : one.targetState config checks vote.data.target = .ok state)
    (passes : TargetChecks config checks state vote) : Sound config checks view vote where
  index := index
  epoch := epoch
  target root rootOf := (agree.checkpointBlock target rootOf).symm
  sameSlot slot parent found same := by
    cases agree.headers _ _ _ block found
    exact sameSlot same
  state other otherOf := agree.targetState stateOf otherOf ▸ passes

/-- **When one node accepts a vote, no node that agrees with it rejects the vote.**

The two nodes can have different heads, clocks, finalized checkpoints and messages seen.

The receiver did not find the voted block or the payload that the vote sees invalid.

The outcome at the receiver can be an error. -/
theorem neverRejects_of_accepted {vote : SingleAttestationPq} {firstSeen seen : Seen}
    {firstStatuses statuses : PayloadStatuses} {firstTimeMs currentTimeMs subnetId : UInt64}
    (agree : Agree one two)
    (accepted : one.validateSingleAttestationAtTarget config checks firstSeen firstStatuses vote
      firstTimeMs subnetId = .ok accept)
    (blockValid : (two.header? vote.data.beaconBlockRoot).isSome →
      (two.state? vote.data.beaconBlockRoot).isSome)
    (payloadValid : vote.data.index = 1 →
      statuses.get vote.data.beaconBlockRoot ≠ PAYLOAD_STATUS_INVALIDATED) :
    NeverRejects (two.validateSingleAttestationAtTarget config checks seen statuses vote
      currentTimeMs 0) := by
  refine Sound.neverRejects ?_ blockValid payloadValid
  unfold validateSingleAttestationAtTarget at accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨index, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨time, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨epoch, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨finalizedBlock, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨targetBlock, targetOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨target, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨plausible, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨state, stateOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨count, countOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨inRange, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨committee, committeeOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨member, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨attester, attesterOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨signingRoot, signingRootOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨signed, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨source, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  have named : targetBlock = vote.data.target.root := by simpa using target
  rw [named] at targetOf
  unfold payloadOutcome at accepted
  split at accepted
  · cases accepted
  · rename_i slot parent block
    obtain ⟨sameSlot, -⟩ := andThenM_eq_ok_accept.mp accepted
    refine Sound.of_values agree (by simpa [dataIndexOutcome] using index) (by simpa using epoch)
      targetOf block ?_ stateOf ⟨?_, ?_, ?_, by simpa using source⟩
    · intro same
      have same : slot = vote.data.slot := same
      simpa only [rejectUnless_eq_accept, same, bne_self_eq_false, Bool.false_or, beq_iff_eq]
        using sameSlot
    · intro other otherOf
      cases countOf.symm.trans (mapError_ok_iff.mpr otherOf)
      simpa using inRange
    · intro other otherOf
      cases committeeOf.symm.trans (mapError_ok_iff.mpr otherOf)
      simpa using member
    · intro other otherRoot otherOf otherRootOf
      cases attesterOf.symm.trans (mapError_ok_iff.mpr otherOf)
      cases signingRootOf.symm.trans otherRootOf
      simpa using signed

private theorem ancestor_head (view : CrossingView preset) (head root : Root) (slot : Slot) :
    ({ view with head } : CrossingView preset).ancestor root slot = view.ancestor root slot := by
  have headers : ∀ block, ({ view with head } : CrossingView preset).header? block =
    view.header? block := fun _ => rfl
  fun_induction view.ancestor root slot with
  | case1 root missing =>
    rw [CrossingView.ancestor]
    split <;> simp_all
  | case2 root blockSlot parentRoot found low =>
    rw [CrossingView.ancestor]
    split <;> simp_all
  | case3 root blockSlot parentRoot found high missing =>
    rw [CrossingView.ancestor]
    split
    · simp_all
    · rename_i same
      cases found.symm.trans same
      rw [ite_eq_right high]
      split <;> simp_all
  | case4 root blockSlot parentRoot found high parentSlot above parentFound lower step =>
    rw [CrossingView.ancestor]
    split
    · simp_all
    · rename_i same
      cases found.symm.trans same
      rw [ite_eq_right high]
      split
      · simp_all
      · rename_i parentSame
        cases parentFound.symm.trans parentSame
        rw [dite_eq_left lower]
        exact step
  | case5 root blockSlot parentRoot found high parentSlot above parentFound notLower =>
    rw [CrossingView.ancestor]
    split
    · simp_all
    · rename_i same
      cases found.symm.trans same
      rw [ite_eq_right high]
      split
      · simp_all
      · rename_i parentSame
        cases parentFound.symm.trans parentSame
        rw [dite_eq_right notLower]

/-- **Changing the head of a node changes no verdict of the proposed rule.** -/
theorem validateSingleAttestationAtTarget_head (view : CrossingView preset) (head : Root)
    {vote : SingleAttestationPq} {seen : Seen} {statuses : PayloadStatuses}
    {currentTimeMs subnetId : UInt64} :
    ({ view with head } : CrossingView preset).validateSingleAttestationAtTarget config checks seen
        statuses vote currentTimeMs subnetId =
      view.validateSingleAttestationAtTarget config checks seen statuses vote currentTimeMs
        subnetId := by
  unfold validateSingleAttestationAtTarget CrossingView.checkpointBlock
  simp only [ancestor_head]
  rfl

/-! ## Targets that the limit lets through -/

/-- A block is its own ancestor at its slot and at each later one. -/
private theorem ancestor_self {view : CrossingView preset} {root parentRoot : Root}
    {blockSlot slot : Slot} (header : view.header? root = some (blockSlot, parentRoot))
    (low : blockSlot ≤ slot) : view.ancestor root slot = .ok root := by
  rw [CrossingView.ancestor]
  split
  · simp_all
  · rename_i same
    cases header.symm.trans same
    rw [ite_eq_left low]

/-- The ancestor of a block at a slot is at or below the slot.

When it is another block, a child of it on the chain is above the slot. -/
private theorem ancestor_child {view : CrossingView preset} {root found : Root} {slot : Slot}
    (reached : view.ancestor root slot = .ok found) :
    (∃ low parent, view.header? found = some (low, parent) ∧ low ≤ slot) ∧
      (found ≠ root → ∃ child childSlot top parent, view.header? child = some (childSlot, found) ∧
        slot < childSlot ∧ view.ancestor root childSlot = .ok child ∧
        view.header? root = some (top, parent) ∧ childSlot ≤ top) := by
  fun_induction view.ancestor root slot with
  | case1 | case3 | case5 => cases reached
  | case2 root blockSlot parentRoot header low =>
    have same : root = found := Except.ok.inj reached
    exact ⟨⟨blockSlot, parentRoot, same ▸ header, low⟩, fun differ => absurd same.symm differ⟩
  | case4 root blockSlot parentRoot header high parentSlot above parentFound lower step =>
    obtain ⟨below, child⟩ := step reached
    refine ⟨below, fun _ => ?_⟩
    by_cases same : found = parentRoot
    · exact ⟨root, blockSlot, blockSlot, parentRoot, same ▸ header, UInt64.not_le.mp high,
        ancestor_self header (UInt64.le_refl _), header, UInt64.le_refl _⟩
    · obtain ⟨child, childSlot, top, parent, childHeader, later, onChain, topHeader, under⟩ :=
        child same
      cases parentFound.symm.trans topHeader
      have notHere : ¬ blockSlot ≤ childSlot :=
        UInt64.not_le.mpr (UInt64.lt_of_le_of_lt under lower)
      refine ⟨child, childSlot, blockSlot, parentRoot, childHeader, later, ?_, header,
        UInt64.le_of_lt (UInt64.not_le.mp notHere)⟩
      rw [CrossingView.ancestor]
      split
      · simp_all
      · rename_i sameHeader
        cases header.symm.trans sameHeader
        rw [ite_eq_right notHere]
        split
        · simp_all
        · rename_i sameParent
          cases parentFound.symm.trans sameParent
          rw [dite_eq_left lower]
          exact onChain

private theorem mem_importedChildren {view : CrossingView preset} {root child : Root} {slot : Slot}
    (header : view.header? child = some (slot, root)) (valid : (view.state? child).isSome) :
    (slot, child) ∈ view.importedChildren root := by
  have held : child ∈ view.heze.blockStates.keys ++ view.izar.blockStates.keys := by
    unfold state? at valid
    rw [List.mem_append, Std.TreeMap.mem_keys, Std.TreeMap.mem_keys]
    cases izar : view.izar.blockStates[child]? with
    | some => exact .inr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [izar]))
    | none =>
      rw [izar] at valid
      exact .inl (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simpa using valid))
  exact List.mem_filterMap.mpr ⟨child, held, by simp [header]⟩

/-- **A vote for a block after its target always passes the limit on targets.**

The voted block is another block than the target, so it is after the start of the target epoch.

The node holds the state of each ancestor of the voted block. -/
theorem isPlausibleTarget_of_later_block {view : CrossingView preset} {root : Root}
    {target : Checkpoint} (targetOf : view.checkpointBlock root target.epoch = .ok target.root)
    (later : root ≠ target.root)
    (valid : ∀ block slot, view.ancestor root slot = .ok block → (view.state? block).isSome) :
    view.isPlausibleTarget target = .ok true := by
  unfold checkpointBlock at targetOf
  obtain ⟨start, startOf, reached⟩ := bind_ok_iff.mp targetOf
  obtain ⟨⟨low, parent, header, below⟩, child⟩ := ancestor_child reached
  obtain ⟨child, childSlot, _, _, childHeader, above, onChain, -, -⟩ := child later.symm
  have member := mem_importedChildren childHeader (valid child childSlot onChain)
  have known : view.isCheckpointOfKnownChain target = .ok true := by
    unfold isCheckpointOfKnownChain
    simp only [startOf, header, bind, Except.bind, pure, Except.pure]
    split
    · rename_i high
      simp [UInt64.le_antisymm below high]
    · have some_ : (view.importedChildren target.root).any
          (fun (childSlot, _) => decide (start < childSlot)) = true :=
        List.any_eq_true.mpr ⟨_, member, by simpa using above⟩
      simp only [some_, Bool.or_true]
  simp [isPlausibleTarget, known, bind, Except.bind, pure, Except.pure]

/-- **A vote for a block with no known valid child passes the limit on targets.**

The block is its own target, so it is at or before the start of the target epoch. -/
theorem isPlausibleTarget_of_leaf {view : CrossingView preset} {target : Checkpoint}
    (targetOf : view.checkpointBlock target.root target.epoch = .ok target.root)
    (leaf : view.importedChildren target.root = []) :
    view.isPlausibleTarget target = .ok true := by
  unfold checkpointBlock at targetOf
  obtain ⟨start, startOf, reached⟩ := bind_ok_iff.mp targetOf
  obtain ⟨⟨low, parent, header, below⟩, -⟩ := ancestor_child reached
  have known : view.isCheckpointOfKnownChain target = .ok true := by
    unfold isCheckpointOfKnownChain
    simp only [startOf, header, leaf, bind, Except.bind, pure, Except.pure]
    split
    · rename_i high
      simp [UInt64.le_antisymm below high]
    · simp
  simp [isPlausibleTarget, known, bind, Except.bind, pure, Except.pure]

/-! ## The vote of an honest attester -/

/-- The vote that an honest attester makes from its own node.

It takes its duty and the source from `duty`, the state of its head in the epoch of the vote.

It names the checkpoint block of its head as the target.

A vote for a block of its own slot has index 0.

The state of the target is the start of `duty`.

Slots and blocks of the epoch lead from one to the other. -/
structure HonestVote (config : Config) (checks : SignatureChecks) (view : CrossingView preset)
    (duty : BeaconState preset .pq) (vote : SingleAttestationPq) where
  index : isValidDataIndex .pq vote.data.index = true
  epoch : vote.data.target.epoch = computeEpochAtSlot preset vote.data.slot
  target : view.checkpointBlock vote.data.beaconBlockRoot vote.data.target.epoch =
    .ok vote.data.target.root
  header : Slot × Root
  block : view.header? vote.data.beaconBlockRoot = some header
  sameSlot : header.1 = vote.data.slot → vote.data.index = 0
  start : BeaconState preset .pq
  startOf : view.targetState config checks vote.data.target = .ok start
  run : Run config checks ⟨.pq, start⟩ ⟨.pq, duty⟩
  startEpoch : getCurrentEpoch start = vote.data.target.epoch
  dutyEpoch : getCurrentEpoch duty = vote.data.target.epoch
  /-- Its committee, below the count of committees per slot. -/
  committee : Array ValidatorIndex
  committeeOf : getBeaconCommittee duty vote.data.slot vote.committeeIndex = .ok committee
  member : vote.attesterIndex ∈ committee
  inRange : vote.committeeIndex < getCommitteeCountPerSlot duty vote.data.target.epoch
  /-- Its record, with the XMSS key that signed the data. -/
  attester : Validator
  attesterOf : getValidator duty vote.attesterIndex = .ok attester
  signingRoot : Root
  signingRootOf : signingRootAtEpoch config duty DOMAIN_BEACON_ATTESTER vote.data.target.epoch
    vote.data = .ok signingRoot
  signed : checks.xmssVerify attester.xmssPubkey (pqSigningMessage signingRoot) vote.signature =
    true
  source : vote.data.source = duty.currentJustifiedCheckpoint

/-- The duties that an honest attester reads from its head hold in the state of its target. -/
theorem HonestVote.targetChecks {view : CrossingView preset} {duty : BeaconState preset .pq}
    {vote : SingleAttestationPq} (honest : HonestVote config checks view duty vote)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    TargetChecks config checks honest.start vote := by
  have same : getCurrentEpoch duty = getCurrentEpoch honest.start :=
    honest.dutyEpoch.trans honest.startEpoch.symm
  have kept := dutiesKept_of_run honest.run same
  obtain ⟨committees, counts⟩ := kept.run.committees_count_of_sameEpoch same
    (epoch := vote.data.target.epoch) (by rw [honest.startEpoch]; omega)
    (le_activityFixedEpoch maxLookahead (by rw [honest.startEpoch]; omega))
    (by rw [honest.dutyEpoch]; omega)
  refine ⟨?_, ?_, ?_, honest.source.trans kept.source⟩
  · intro count countOf
    rw [getCommitteeCountPerSlotChecked_ok countOf, ← counts]
    exact honest.inRange
  · intro committee committeeOf
    rw [← committees _ _ honest.epoch.symm, honest.committeeOf] at committeeOf
    cases committeeOf
    exact honest.member
  · intro attester signingRoot attesterOf signingRootOf
    have roots : signingRootAtEpoch config honest.start DOMAIN_BEACON_ATTESTER
        vote.data.target.epoch vote.data = signingRootAtEpoch config duty DOMAIN_BEACON_ATTESTER
          vote.data.target.epoch vote.data := by
      unfold signingRootAtEpoch getDomain
      simp only [Option.getD_some, kept.forkVersions, kept.genesisValidatorsRoot]
    rw [roots, honest.signingRootOf] at signingRootOf
    cases signingRootOf
    have found : honest.start.validators.data[vote.attesterIndex.toNat]? = some attester :=
      getValidator_eq_ok_iff.mp attesterOf
    obtain ⟨later, laterOf, key, -⟩ :=
      honest.run.validator_xmssPubkey_vrfRoot_fixed (by simp [PqUncrossed]) found
    have dutyOf := getValidator_eq_ok_iff.mp honest.attesterOf
    cases dutyOf.symm.trans laterOf
    rw [← key]
    exact honest.signed

/-- **No honest node rejects an honest vote, whatever the heads of the two nodes are.**

The attester votes from its own node, and the receiver has any head, clock and finality.

The two nodes agree on the blocks and the states that both hold.

The receiver did not find the voted block or the payload that the vote sees invalid.

It can still ignore the vote, for example when it does not know the block.

It can also give an error, when it cannot compute what the rule reads (`HonestVote.accepted`). -/
theorem HonestVote.neverRejects {duty : BeaconState preset .pq} {vote : SingleAttestationPq}
    {seen : Seen} {statuses : PayloadStatuses} {currentTimeMs : UInt64}
    (honest : HonestVote config checks one duty vote) (agree : Agree one two)
    (blockValid : (two.header? vote.data.beaconBlockRoot).isSome →
      (two.state? vote.data.beaconBlockRoot).isSome)
    (payloadValid : vote.data.index = 1 →
      statuses.get vote.data.beaconBlockRoot ≠ PAYLOAD_STATUS_INVALIDATED)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    NeverRejects (two.validateSingleAttestationAtTarget config checks seen statuses vote
      currentTimeMs 0) :=
  (Sound.of_values agree honest.index honest.epoch honest.target honest.block honest.sameSlot
    honest.startOf (honest.targetChecks maxLookahead ring)).neverRejects blockValid payloadValid

/-- **A node that can compute what the rule reads accepts an honest vote, whatever its head is.**

- It has seen no vote of the attester for the epoch, and its clock allows the slot.
- It knows the voted block and its state, and the target passes the limit.
- Its finalized checkpoint is on the chain of the vote, and not after the target.
- It has verified the payload that the vote sees, if any.
- The attester was in the registry at the start of the epoch. -/
theorem HonestVote.accepted {duty : BeaconState preset .pq} {vote : SingleAttestationPq}
    {seen : Seen} {statuses : PayloadStatuses} {currentTimeMs : UInt64} {targetBlock : Root}
    {state : BeaconState preset .pq}
    (honest : HonestVote config checks one duty vote) (agree : Agree one two)
    (fresh : (vote.data.target.epoch, vote.attesterIndex) ∉ seen.attestationValidatorEpochs)
    (known : (two.header? vote.data.beaconBlockRoot).isSome)
    (valid : (two.state? vote.data.beaconBlockRoot).isSome)
    (clock : voteTimeOutcome config two.izar vote.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok accept)
    (izar : config.IZAR_FORK_EPOCH ≤ vote.data.target.epoch)
    (finalizedBefore : two.izar.finalizedCheckpoint.epoch ≤ vote.data.target.epoch)
    (finalizedOn : two.checkpointBlock vote.data.beaconBlockRoot
      two.izar.finalizedCheckpoint.epoch = .ok two.izar.finalizedCheckpoint.root)
    (targetOf : two.checkpointBlock vote.data.beaconBlockRoot vote.data.target.epoch =
      .ok targetBlock)
    (plausible : two.isPlausibleTarget vote.data.target = .ok true)
    (stateOf : two.targetState config checks vote.data.target = .ok state)
    (registered : vote.attesterIndex.toNat < honest.start.validators.data.size)
    (payload : vote.data.index = 1 → two.isPayloadVerified vote.data.beaconBlockRoot = true ∧
      statuses.get vote.data.beaconBlockRoot ≠ PAYLOAD_STATUS_NOT_VALIDATED ∧
      statuses.get vote.data.beaconBlockRoot ≠ PAYLOAD_STATUS_INVALIDATED)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    two.validateSingleAttestationAtTarget config checks seen statuses vote currentTimeMs 0 =
      .ok accept := by
  cases agree.targetState honest.startOf stateOf
  cases agree.checkpointBlock honest.target targetOf
  have passes := honest.targetChecks maxLookahead ring
  have same : getCurrentEpoch duty = getCurrentEpoch honest.start :=
    honest.dutyEpoch.trans honest.startEpoch.symm
  have kept := dutiesKept_of_run honest.run same
  obtain ⟨committees, -⟩ := kept.run.committees_count_of_sameEpoch same
    (epoch := vote.data.target.epoch) (by rw [honest.startEpoch]; omega)
    (le_activityFixedEpoch maxLookahead (by rw [honest.startEpoch]; omega))
    (by rw [honest.dutyEpoch]; omega)
  have committeeOf : getBeaconCommittee honest.start vote.data.slot vote.committeeIndex =
      .ok honest.committee := by
    rw [← committees _ _ honest.epoch.symm, honest.committeeOf]
  have countOf : getCommitteeCountPerSlotChecked honest.start vote.data.target.epoch =
      .ok (getCommitteeCountPerSlot honest.start vote.data.target.epoch) := by
    unfold getBeaconCommittee at committeeOf
    obtain ⟨pair, shuffleOf, -⟩ := bind_ok_iff.mp committeeOf
    rw [honest.epoch]
    exact getCommitteeCountPerSlotChecked_of_attesterShuffle shuffleOf
  have attesterOf : getValidator honest.start vote.attesterIndex =
      .ok honest.start.validators.data[vote.attesterIndex.toNat] :=
    getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem registered)
  have rootOf : signingRootAtEpoch config honest.start DOMAIN_BEACON_ATTESTER
      vote.data.target.epoch vote.data = .ok honest.signingRoot := by
    rw [← honest.signingRootOf]
    unfold signingRootAtEpoch getDomain
    simp only [Option.getD_some, kept.forkVersions, kept.genesisValidatorsRoot]
  obtain ⟨⟨slot, parent⟩, headerOf⟩ := Option.isSome_iff_exists.mp known
  have first := agree.headers _ _ _ honest.block headerOf
  have sameSlot : slot = vote.data.slot → vote.data.index = 0 := by
    simpa [first] using honest.sameSlot
  have payloadPasses : two.payloadOutcome statuses vote.data = .ok accept := by
    unfold payloadOutcome
    simp only [headerOf]
    by_cases sees : vote.data.index = 1
    · obtain ⟨verified, validated, notInvalid⟩ := payload sees
      have later : slot ≠ vote.data.slot := fun equal => by
        have := sameSlot equal
        rw [sees] at this
        cases this
      simp [sees, later, verified, validated, notInvalid, ignoreUnless, rejectUnless, andThen,
        pure, Except.pure]
    · by_cases here : slot = vote.data.slot
      · simp [here, sameSlot here, pure, Except.pure]
      · simp [sees, here, pure, Except.pure]
  have voted : two.votedBlockOutcome vote.data.beaconBlockRoot = accept := by
    simp [votedBlockOutcome, known, valid, ignoreUnless, rejectUnless, andThen]
  have dataIndex : dataIndexOutcome .pq vote.data.index "attestation data index is non-zero"
      "attestation data index must be 0 or 1" = accept := by
    simp [dataIndexOutcome, honest.index, rejectUnless]
  have inRange := passes.count _ countOf
  have member : honest.committee.contains vote.attesterIndex = true := by
    simpa using honest.member
  have signed := passes.signed _ _ attesterOf rootOf
  have epoch : (vote.data.target.epoch == computeEpochAtSlot preset vote.data.slot) = true := by
    simp [honest.epoch]
  unfold validateSingleAttestationAtTarget
  simp only [List.contains_eq_mem, member, fresh, dataIndex, voted, clock, epoch, izar,
    finalizedBefore, finalizedOn, targetOf, plausible, stateOf, countOf, inRange, committeeOf,
    attesterOf, rootOf,
    signed, passes.source, payloadPasses, decide_true, decide_false, Bool.not_false,
    beq_self_eq_true, bind, Except.bind, Except.mapError, ignoreUnless_andThenM,
    rejectUnless_andThenM, accept_andThenM, ↓reduceIte]

end CrossingView

end EthLib.Consensus
