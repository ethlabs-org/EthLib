module

public import EthLib.Consensus.Proofs.OnChainAggregate
public import EthLib.Consensus.Proofs.ForkChoice.JustifiedVotes

/-!
# Proofs: from Electra, the common state of an on-chain aggregate from one store

The checks of the on-chain aggregate at the state of an including block need a common state.

From it the vote state and the state of the including block follow by runs.

This module takes that common state from one store, which also gives both runs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- The state of a block at an epoch is its state, advanced to the start of the epoch if earlier.
-/
private theorem Store.blockStateAtEpoch_eq_ok {checks : SignatureChecks} {root : Root}
    {epoch : Epoch} {state : BeaconState preset fork}
    (atEpoch : store.blockStateAtEpoch config checks root epoch = .ok state) :
    ∃ base start, store.blockStates[root]? = some base ∧
      computeStartSlotAtEpoch preset epoch = .ok start ∧
      lookaheadState config checks base start = .ok state := by
  unfold Store.blockStateAtEpoch at atEpoch
  cases held : store.blockState root with
  | error e => simp [held, bind, Except.bind] at atEpoch
  | ok base =>
    cases started : computeStartSlotAtEpoch preset epoch with
    | error e => simp [held, started, bind, Except.bind, Except.mapError] at atEpoch
    | ok start =>
      simp only [held, started, bind, Except.bind, Except.mapError] at atEpoch
      exact ⟨base, start, Store.blockState_ok_iff.mp held, rfl, atEpoch⟩

/-- A run that keeps the committees and what a signature check reads. -/
private abbrev Kept (s t : BeaconState preset fork) : Prop := RunKept s t ∧ SigningContextKept s t

/-- The slots that `lookaheadState` adds keep the committees and what a signature check reads. -/
private theorem kept_lookaheadState {checks : SignatureChecks}
    {base state : BeaconState preset fork} {start : Slot}
    (ok : lookaheadState config checks base start = .ok state) : Kept base state := by
  rcases lookaheadState_eq_ok_iff.mp ok with ⟨-, slotsOk⟩ | ⟨-, rfl⟩
  · exact ⟨runKept_processSlots slotsOk, signingContextKept_processSlots slotsOk⟩
  · exact ⟨RunKept.refl _, SigningContextKept.refl _⟩

/-- The state at which an including block runs an attestation follows its parent state.

The parent state advances to the slot of the block, then runs the steps before the attestation. -/
private theorem kept_inclusion {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {parent advanced input proposersDone first mid : BeaconState preset fork}
    {inclusion : BeaconBlock preset fork} {parentSlot : Slot}
    {earlier : List (Attestation preset fork)}
    (slotsOk : processSlots config checks parent inclusion.slot = .ok advanced)
    (started : OperationsInput config checks engine advanced inclusion input)
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok mid) :
    Kept parent mid :=
  let prefixKept := runKept_attestationsPrefix started proposers slashings attested
  ⟨(runKept_processSlots slotsOk).trans prefixKept.1,
    (signingContextKept_processSlots slotsOk).trans prefixKept.2⟩

/-- The target of the shared data of accepted aggregates that join is the epoch of its slot. -/
private theorem slotEpoch_of_joined (electra : .pectra ≤ fork)
    {signedAggregates : List (SignedAggregateAndProof preset fork)} {data : AttestationData}
    {attestation : Attestation preset fork}
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (store : Store preset fork)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen store statuses signed currentTimeMs =
        .ok .accept ∧
      store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch = .ok state)
    (joined : computeOnChainAggregate electra (signedAggregates.map (·.message.aggregate)) =
      .ok (some attestation)) :
    data.target.epoch = computeEpochAtSlot preset data.slot := by
  -- The on-chain aggregate exists, so some signed aggregate was accepted.
  obtain ⟨ordered, permuted, -, -, -, -, -, first, firstHead, -⟩ :=
    computeOnChainAggregate_spec joined
  obtain ⟨signed, signedMember, -⟩ :=
    List.mem_map.mp (permuted.mem_iff.mp (List.mem_map_of_mem (List.mem_of_head? firstHead)))
  exact slotEpoch_of_gossip sameData
    (fun s m => let ⟨a, b, c, d, h, _⟩ := accepted s m; ⟨a, b, c, d, h⟩)
    (List.ne_nil_of_mem signedMember)

/-- **From Electra, the on-chain aggregate passes its checks at an including block's state.**

It assumes that one reachable store holds the voted block and the including block's parent.

It assumes that the walks back from both reach one block, their common ancestor.

It assumes that the target epoch is at most that ancestor's epoch plus `MIN_SEED_LOOKAHEAD`. -/
theorem Store.Reachable.onChainAggregate_checks_of_gossip_of_ancestor (electra : .pectra ≤ fork)
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {voteNode parentNode ancestor parentAncestor : ForkChoiceNode} {voteSlot parentSlotWalk : Slot}
    {common parent advanced input proposersDone first block : BeaconState preset fork}
    {inclusion : BeaconBlock preset fork} {parentSlot : Slot}
    {earlier : List (Attestation preset fork)}
    -- Assume that the signed aggregates share one data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Assume that gossip accepts each of them, at a store whose state for their vote is `state`.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (store : Store preset fork)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen store statuses signed currentTimeMs =
        .ok .accept ∧
      store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch = .ok state)
    -- Assume that from Gloas the registry of `state` is within its limit.
    --
    -- Before Gloas its type bounds it.
    (within : .glamsterdam ≤ fork → state.RegistryWithinLimit)
    -- Assume that the preset allows fewer than `2^24` committees in an epoch.
    --
    -- Mainnet and minimal do.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- Assume that their committees differ.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    (joined : computeOnChainAggregate electra (signedAggregates.map (·.message.aggregate)) =
      .ok (some attestation))
    -- Assume that the store is built by the handlers from an anchor not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Assume that the store's state for the vote is `state`, as EthLib's gossip reads it.
    (voteState : store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch =
      .ok state)
    -- Assume that the walks back from the voted block and the including block's parent meet.
    --
    -- The block where they meet has the state `common`.
    (voteRoot : voteNode.root = data.beaconBlockRoot)
    (voteWalk : store.getAncestor voteNode voteSlot = .ok ancestor)
    (parentRoot : parentNode.root = inclusion.parentRoot)
    (parentWalk : store.getAncestor parentNode parentSlotWalk = .ok parentAncestor)
    (sameAncestor : parentAncestor.root = ancestor.root)
    (commonFound : store.blockStates[ancestor.root]? = some common)
    -- Assume that the including block runs on its parent state, to `block` before the aggregate.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some parent)
    (slotsOk : processSlots config checks parent inclusion.slot = .ok advanced)
    (started : OperationsInput config checks engine advanced inclusion input)
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok block)
    -- Assume that the target epoch is at most the epoch of `common` plus `MIN_SEED_LOOKAHEAD`.
    --
    -- The bound is not only a limit of the proof.
    --
    -- When the branches split earlier, their committees for the target epoch can differ.
    (final : data.target.epoch.toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- Assume that the preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Assume that the vote state is before the seed's mix of the target epoch is written again.
    (voteInRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Assume the same of `block`.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    checkAttestationCommittees block attestation = .ok () ∧
      ∃ indexed, getIndexedAttestation block attestation = .ok indexed ∧
        isValidIndexedAttestation config .bls block indexed = .ok true := by
  -- The store's runs from the common block keep the committees and what a check reads.
  have fromCommon : ∀ {node ancestorNode : ForkChoiceNode} {slot : Slot}
      {held : BeaconState preset fork}, store.getAncestor node slot = .ok ancestorNode →
      ancestorNode.root = ancestor.root → store.blockStates[node.root]? = some held →
      Kept common held := fun walk same held =>
    reachable.relation_of_getAncestor Kept (fun s => ⟨RunKept.refl s, SigningContextKept.refl s⟩)
      (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
      (fun ok => ⟨runKept_stateTransition ok, signingContextKept_stateTransition ok⟩)
      anchorSlot walk held (same ▸ commonFound)
  -- The vote state is the voted block's state, advanced to the start of the target epoch.
  obtain ⟨base, start, baseHeld, -, advancedOk⟩ := Store.blockStateAtEpoch_eq_ok voteState
  have toVote : Kept common state :=
    let toBase := fromCommon voteWalk rfl (voteRoot ▸ baseHeld)
    let toState := kept_lookaheadState advancedOk
    ⟨toBase.1.trans toState.1, toBase.2.trans toState.2⟩
  -- The including block runs from its parent state to `block`.
  have toBlock : Kept common block :=
    let toParent := fromCommon parentWalk sameAncestor (parentRoot ▸ parentHeld)
    let toMid := kept_inclusion slotsOk started proposers slashings attested
    ⟨toParent.1.trans toMid.1, toParent.2.trans toMid.2⟩
  -- Gossip checked that the target epoch is the epoch of the slot.
  have slotEpoch := slotEpoch_of_joined electra sameData accepted joined
  rw [slotEpoch] at final voteInRing blockInRing
  exact onChainAggregate_checks_of_gossip_of_runKept electra sameData accepted within small
    distinct joined toVote.1 toBlock.1 toVote.2 toBlock.2 final lookahead voteInRing blockInRing

/-- A state at or after the start of an epoch is at that epoch or a later one. -/
private theorem le_getCurrentEpoch_of_start_le {epoch : Epoch} {start : Slot}
    {boundary : BeaconState preset fork} {slot : Slot}
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start) (late : start ≤ boundary.slot)
    (slotEpoch : epoch = computeEpochAtSlot preset slot) :
    epoch.toNat ≤ (getCurrentEpoch boundary).toNat := by
  rw [getCurrentEpoch_toNat]
  by_cases positive : 0 < preset.SLOTS_PER_EPOCH.toNat
  · have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have lateNat := UInt64.le_iff_toNat_le.mp late
    exact (Nat.le_div_iff_mul_le positive).mpr (startNat ▸ lateNat)
  · -- With no slot in an epoch, every epoch of a slot is 0.
    have zero : preset.SLOTS_PER_EPOCH.toNat = 0 := by omega
    rw [slotEpoch]
    simp [computeEpochAtSlot, UInt64.toNat_div, zero]

/-- **From Electra, on one branch, the on-chain aggregate passes its checks at an inclusion.**

It assumes that one store built with the BLS checks holds the voted block and the including block.

It assumes that the target checkpoint block is the ancestor of each at the target epoch start.
-/
theorem Store.ForwardReachableWith.onChainAggregate_checks_of_gossip_of_target
    (electra : .pectra ≤ fork)
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    {engine : ExecutionEngine preset fork} {blockRoot : Root} {status : PayloadStatus}
    {start : Slot} {parent advanced input proposersDone first block : BeaconState preset fork}
    {inclusion : BeaconBlock preset fork} {parentSlot : Slot}
    {earlier : List (Attestation preset fork)}
    -- Assume that the signed aggregates share one data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Assume that gossip accepts each of them, at a store whose state for their vote is `state`.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (store : Store preset fork)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen store statuses signed currentTimeMs =
        .ok .accept ∧
      store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch = .ok state)
    -- Assume that from Gloas the registry of `state` is within its limit.
    --
    -- Before Gloas its type bounds it.
    (within : .glamsterdam ≤ fork → state.RegistryWithinLimit)
    -- Assume that the preset allows fewer than `2^24` committees in an epoch.
    --
    -- Mainnet and minimal do.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- Assume that their committees differ.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    (joined : computeOnChainAggregate electra (signedAggregates.map (·.message.aggregate)) =
      .ok (some attestation))
    -- Assume that the store is built with the BLS checks from an anchor not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- Assume that the store's state for the vote is `state`, as EthLib's gossip reads it.
    (voteState : store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch =
      .ok state)
    -- Assume that the target checkpoint block is the voted block's ancestor at the epoch start.
    (voteTarget : store.getCheckpointBlock data.beaconBlockRoot data.target.epoch =
      .ok data.target.root)
    -- Assume that it is also the ancestor of the including block at that start.
    (startOk : computeStartSlotAtEpoch preset data.target.epoch = .ok start)
    (found : store.blocks[blockRoot]? = some inclusion)
    (before : start < inclusion.slot)
    (blockTarget : (·.root) <$> store.getAncestor ⟨blockRoot, status⟩ start = .ok data.target.root)
    -- Assume that the including block runs on its parent state, to `block` before the aggregate.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some parent)
    (slotsOk : processSlots config .bls parent inclusion.slot = .ok advanced)
    (started : OperationsInput config .bls engine advanced inclusion input)
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config .bls) input = .ok proposersDone)
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config .bls) proposersDone = .ok first)
    (attested : earlier.foldlM (processAttestation config .bls · parentSlot ·) first = .ok block)
    -- Assume that the preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Assume that the vote state is before the seed's mix of the target epoch is written again.
    (voteInRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Assume the same of `block`.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    checkAttestationCommittees block attestation = .ok () ∧
      ∃ indexed, getIndexedAttestation block attestation = .ok indexed ∧
        isValidIndexedAttestation config .bls block indexed = .ok true := by
  have reachable := reached.reachable
  -- The target checkpoint block is held, with a state.
  have targetWalk := blockTarget
  cases walked : store.getAncestor ⟨blockRoot, status⟩ start with
  | error e => simp [walked, Functor.map, Except.map] at targetWalk
  | ok targetNode =>
  simp only [walked, Functor.map, Except.map, Except.ok.injEq] at targetWalk
  obtain ⟨targetBlock, targetFound, -⟩ := Store.getAncestor_le walked
  rw [targetWalk] at targetFound
  obtain ⟨targetBase, targetHeld, -, -⟩ := reachable.blockStatesFromParents targetFound
  -- The including side runs from the state of the target checkpoint to `block`.
  obtain ⟨boundary, boundaryOk, toAdvancedRun, toAdvancedKeys⟩ :=
    reached.target_run anchorSlot found parentHeld slotsOk startOk before blockTarget targetHeld
  have toBlock : Kept boundary block :=
    let prefixKept := runKept_attestationsPrefix started proposers slashings attested
    ⟨toAdvancedRun.trans prefixKept.1, toAdvancedKeys.trans prefixKept.2⟩
  -- The vote side runs from the same state to the vote state.
  obtain ⟨base, start', baseHeld, startOk', advancedOk⟩ := Store.blockStateAtEpoch_eq_ok voteState
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  obtain ⟨voted, votedFound⟩ := reachable.known_of_blockState baseHeld
  have toVote : Kept boundary state := by
    by_cases atOrAfter : start ≤ voted.slot
    · obtain ⟨boundary', boundaryOk', toBase⟩ := reached.relation_of_checkpointPrefix
        (checkpoint := ⟨data.target.epoch, data.target.root⟩) Kept
        (fun s => ⟨RunKept.refl s, SigningContextKept.refl s⟩)
        (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
        (fun ok => ⟨runKept_stateTransition ok, signingContextKept_stateTransition ok⟩)
        (fun midOk atOrAfter ok => relation_of_processSlots_of_stateTransition Kept
          (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
          (fun ok => ⟨runKept_processSlots ok, signingContextKept_processSlots ok⟩)
          (fun ok => ⟨runKept_processBlock ok, signingContextKept_processBlock ok⟩)
          midOk atOrAfter ok)
        anchorSlot voteTarget votedFound startOk atOrAfter targetHeld baseHeld
      rw [boundaryOk, Except.ok.injEq] at boundaryOk'
      subst boundaryOk'
      let toState := kept_lookaheadState advancedOk
      exact ⟨toBase.1.trans toState.1, toBase.2.trans toState.2⟩
    · -- A voted block before the start is its own target, and the vote state is the boundary.
      have early : voted.slot ≤ start := UInt64.le_of_lt (UInt64.not_le.mp atOrAfter)
      have own : data.target.root = data.beaconBlockRoot := by
        have own : store.getAncestor ⟨data.beaconBlockRoot, .pending⟩ start =
            .ok ⟨data.beaconBlockRoot, .pending⟩ :=
          Store.getAncestor_of_le (node := ⟨data.beaconBlockRoot, .pending⟩) votedFound early
        simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind, own,
          pure, Except.pure, Except.ok.injEq] at voteTarget
        exact voteTarget.symm
      rw [own, baseHeld, Option.some.injEq] at targetHeld
      subst targetHeld
      rw [boundaryOk, Except.ok.injEq] at advancedOk
      subst advancedOk
      exact ⟨RunKept.refl _, SigningContextKept.refl _⟩
  -- Gossip checked that the target epoch is the epoch of the slot.
  have slotEpoch := slotEpoch_of_joined electra sameData accepted joined
  -- The state of the target checkpoint is at the target epoch, so the lookahead holds.
  have late : start ≤ boundary.slot := by
    rcases lookaheadState_eq_ok_iff.mp boundaryOk with ⟨-, slotsOk⟩ | ⟨late, rfl⟩
    · exact UInt64.le_of_eq (processSlots_slot slotsOk).2.symm
    · exact late
  have final := le_getCurrentEpoch_of_start_le startOk late slotEpoch
  rw [slotEpoch] at final voteInRing blockInRing
  exact onChainAggregate_checks_of_gossip_of_runKept electra sameData accepted within small
    distinct joined toVote.1 toBlock.1 toVote.2 toBlock.2 (by omega) lookahead voteInRing
    blockInRing

end EthLib.Consensus
