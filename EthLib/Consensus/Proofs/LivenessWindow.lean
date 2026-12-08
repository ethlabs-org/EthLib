module

public import EthLib.Consensus.Proofs.LivenessContinuation

/-!
# Proofs: the slots that a gathering step flags, from the least inclusion delay

From PQ a vote is included at least two slots after its slot, as [EIP-8530] sets.

A selector `late` names the slots of the previous epoch that the gathering also asks for.

With no such slot and a delay of one slot, these are `GathersVotes` and `VotesGathered`.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-inclusion-delay
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The window -/

/-- A slot that the gathering at a state asks for, from Deneb.

It is in the current epoch, or in the previous epoch where `late` takes it.

It is before the slot of the state, by at least the least inclusion delay and at most the gap. -/
def IncludableSlot (late : Slot → Prop) (gap : Nat) {fork : Fork}
    (state : BeaconState preset fork) (slot : Slot) : Prop :=
  (computeEpochAtSlot preset slot = getCurrentEpoch state ∨
      (computeEpochAtSlot preset slot = getPreviousEpoch state ∧ late slot)) ∧
    -- Before Deneb the attestation step also bounds the slot of the state by an epoch after it.
    slot < state.slot ∧
    slot.toNat + (minAttestationInclusionDelay preset fork).toNat ≤ state.slot.toNat ∧
    state.slot.toNat ≤ slot.toNat + gap

/-- A slot of the window is before the slot of the state, even at a delay of zero. -/
theorem IncludableSlot.lt {late : Slot → Prop} {gap : Nat} {fork : Fork}
    {state : BeaconState preset fork} {slot : Slot}
    (includable : IncludableSlot late gap state slot) : slot < state.slot :=
  includable.2.1

/-- A slot of the window is at least the least inclusion delay before the slot of the state. -/
theorem IncludableSlot.delayed {late : Slot → Prop} {gap : Nat} {fork : Fork}
    {state : BeaconState preset fork} {slot : Slot}
    (includable : IncludableSlot late gap state slot) :
    slot.toNat + (minAttestationInclusionDelay preset fork).toNat ≤ state.slot.toNat :=
  includable.2.2.1

/-- A slot of the window is in the current epoch, or a slot of the previous one that `late` takes.
-/
theorem IncludableSlot.recent {late : Slot → Prop} {gap : Nat} {fork : Fork}
    {state : BeaconState preset fork} {slot : Slot}
    (includable : IncludableSlot late gap state slot) :
    computeEpochAtSlot preset slot = getCurrentEpoch state ∨
      (computeEpochAtSlot preset slot = getPreviousEpoch state ∧ late slot) :=
  includable.1

/-- With a gap of zero no slot is in the window, whatever the delay. -/
theorem not_includableSlot_zero {late : Slot → Prop} {fork : Fork}
    {state : BeaconState preset fork} (slot : Slot) : ¬IncludableSlot late 0 state slot := by
  rintro ⟨-, before, -, within⟩
  have := UInt64.lt_iff_toNat_lt.mp before
  omega

/-! ## Honest votes of the current or the previous epoch -/

/-- The vote of an honest validator, as a block carries it, for the current or the previous epoch.

It reads the same chain as `HonestVote`, at the state that carries it.

A vote for the previous epoch is at a slot that `late` takes.

Its source is the previous justified checkpoint. -/
structure HonestRecentVote (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (late : Slot → Prop) {fork : Fork}
    (state : BeaconState preset fork) (vote : ValidatorIndex × AttestationData) : Prop where
  /-- The validator is honest. -/
  honest : vote.1 ∈ honest
  /-- The target epoch is the epoch of the slot of the vote. -/
  slot : computeEpochAtSlot preset vote.2.slot = vote.2.target.epoch
  /-- The target epoch is the current one, or the previous one at a slot that `late` takes. -/
  recent : vote.2.target.epoch = getCurrentEpoch state ∨
    (vote.2.target.epoch = getPreviousEpoch state ∧ late vote.2.slot)
  /-- The head is the root of the latest block at the slot of the vote or before. -/
  head : getBlockRootAtSlot state vote.2.slot = .ok vote.2.beaconBlockRoot
  /-- The source is the justified checkpoint of the target epoch, as the state records it. -/
  source : vote.2.source =
    if vote.2.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
    else state.previousJustifiedCheckpoint
  /-- The target root is the root of the latest block at the first slot of the target epoch. -/
  targetRoot : getBlockRoot state vote.2.target.epoch = .ok vote.2.target.root
  /-- The validator sits in a committee of the slot, read at the target epoch.

  Before Electra the index names the committee, from Electra it is zero.

  From Gloas the index is the payload vote of the slot. -/
  committee : ∃ (index : CommitteeIndex) (members : Array ValidatorIndex),
    index < getCommitteeCountPerSlot config state vote.2.target.epoch ∧
      getBeaconCommittee config state vote.2.slot index = .ok members ∧ vote.1 ∈ members ∧
      vote.2.index = if .glamsterdam ≤ fork then payloadVote vote.2.slot
        else if .pectra ≤ fork then 0 else index

/-- An honest vote of the current epoch is an honest recent vote, with no `late` slot. -/
theorem HonestVote.recent {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {fork : Fork} {state : BeaconState preset fork} {vote : ValidatorIndex × AttestationData}
    (honestVote : HonestVote config honest payloadVote state vote) :
    HonestRecentVote config honest payloadVote (fun _ => False) state vote := by
  obtain ⟨member, slot, head, source, target, targetRoot, committee⟩ := honestVote
  refine ⟨member, slot.trans target.symm, .inl target, head, ?_, target ▸ targetRoot, ?_⟩
  · rw [ite_eq_left target]
    exact source
  · rw [target]
    exact committee

/-- With no `late` slot, an honest recent vote is an honest vote of the current epoch. -/
theorem HonestRecentVote.honestVote {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {fork : Fork} {state : BeaconState preset fork}
    {vote : ValidatorIndex × AttestationData}
    (recentVote : HonestRecentVote config honest payloadVote (fun _ => False) state vote) :
    HonestVote config honest payloadVote state vote := by
  obtain ⟨member, slot, recent, head, source, targetRoot, committee⟩ := recentVote
  have target : vote.2.target.epoch = getCurrentEpoch state := by
    rcases recent with current | ⟨-, never⟩
    · exact current
    · exact never.elim
  refine ⟨member, slot.trans target, head, ?_, target, target ▸ targetRoot, ?_⟩
  · rw [source, ite_eq_left target]
  · rw [← target]
    exact committee

/-- A step of an honest continuation whose blocks carry votes of the current epoch or `late` slots.

It is a slot, or the block of an honest proposer whose votes are honest recent votes. -/
def Step.HonestRecent (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (late : Slot → Prop)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    {before after : ForkedBeaconState preset} : Step config checks before after → Prop
  | .slot _ => True
  | .block _ signed _ _ => signed.message.proposerIndex ∈ honest ∧
      HonestBlock config before.state (key signed.message.proposerIndex)
        (vrfSeed signed.message.proposerIndex) signed.message ∧
      ∀ vote ∈ blockVotes config before.state signed.message,
        HonestRecentVote config honest payloadVote late before.state vote

/-- A run whose steps are all such steps. -/
def Run.HonestRecent (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (late : Slot → Prop)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    {first last : ForkedBeaconState preset} (run : Run config checks first last) : Prop :=
  ∀ {before after : ForkedBeaconState preset} (step : Step config checks before after),
    run.Contains step → step.HonestRecent config honest payloadVote late key vrfSeed

/-- An honest step is such a step, with no `late` slot. -/
theorem Step.Honest.recent {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {before after : ForkedBeaconState preset} {step : Step config checks before after}
    (honestStep : step.Honest config honest payloadVote key vrfSeed) :
    step.HonestRecent config honest payloadVote (fun _ => False) key vrfSeed := by
  cases step with
  | slot _ => trivial
  | block _ _ _ _ =>
    obtain ⟨proposer, block, votes⟩ := honestStep
    exact ⟨proposer, block, fun vote member => (votes vote member).recent⟩

/-- With no `late` slot, such a step is an honest step. -/
theorem Step.HonestRecent.honest {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32} {before after : ForkedBeaconState preset}
    {step : Step config checks before after}
    (recentStep : step.HonestRecent config honest payloadVote (fun _ => False) key vrfSeed) :
    step.Honest config honest payloadVote key vrfSeed := by
  cases step with
  | slot _ => trivial
  | block _ _ _ _ =>
    obtain ⟨proposer, block, votes⟩ := recentStep
    exact ⟨proposer, block, fun vote member => (votes vote member).honestVote⟩

/-- An honest run is such a run, with no `late` slot. -/
theorem Run.Honest.recent {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {first last : ForkedBeaconState preset} {run : Run config checks first last}
    (honestRun : run.Honest config honest payloadVote key vrfSeed) :
    run.HonestRecent config honest payloadVote (fun _ => False) key vrfSeed :=
  fun step member => (honestRun step member).recent

/-- With no `late` slot, such a run is an honest run.

So the freshness of honest runs applies to it unchanged. -/
theorem Run.HonestRecent.honest {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {first last : ForkedBeaconState preset} {run : Run config checks first last}
    (recentRun : run.HonestRecent config honest payloadVote (fun _ => False) key vrfSeed) :
    run.Honest config honest payloadVote key vrfSeed :=
  fun step member => (recentRun step member).honest

/-! ## The votes that blocks gather -/

/-- From Altair, the flags that a step from a state gives to the slots of its window.

Each honest member of each committee of such a slot then holds the timely target flag.

The committees and the flag are those of the target epoch, the epoch of the slot.

Before Altair it says nothing. -/
def GathersIncludedVotes (config : Config) (honest : Finset ValidatorIndex) (late : Slot → Prop)
    (gap : Nat) {fork : Fork} (state after : BeaconState preset fork) : Prop :=
  ∀ (altair : .altair ≤ fork) (slot : Slot), IncludableSlot late gap state slot →
    ∀ (index : CommitteeIndex) (members : Array ValidatorIndex),
      index < getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) →
      getBeaconCommittee config state slot index = .ok members →
      ∀ member ∈ members, member ∈ honest →
        TargetFlagAt (recentParticipation after altair
          (computeEpochAtSlot preset slot == getCurrentEpoch state)) member.toNat

/-- With a delay of at most one slot and no `late` slot, the window gathers the votes of the gap.
-/
theorem gathersVotes_of_gathersIncludedVotes {honest : Finset ValidatorIndex} {gap : Nat}
    {fork : Fork} {state after : BeaconState preset fork}
    (early : (minAttestationInclusionDelay preset fork).toNat ≤ 1)
    (gathers : GathersIncludedVotes config honest (fun _ => False) gap state after) :
    GathersVotes config honest gap state after := by
  intro altair slot same before within index members below committee member seated honestMember
  have includable : IncludableSlot (fun _ => False) gap state slot :=
    ⟨.inl same, before, by have := UInt64.lt_iff_toNat_lt.mp before; omega, within⟩
  have flag := gathers altair slot includable index members (by rw [same]; exact below) committee
    member seated honestMember
  simpa [recentParticipation, same] using flag

/-- The flags, at a state, of the slots of its current epoch at least the delay before it.

Each honest member of each committee of such a slot holds the timely target flag.

At the last slot of an epoch these are all its slots but the last `minAttestationInclusionDelay`.
-/
def IncludedVotesGathered (config : Config) (honest : Finset ValidatorIndex) {fork : Fork}
    (state : BeaconState preset fork) : Prop :=
  ∀ (altair : .altair ≤ fork) (slot : Slot),
    computeEpochAtSlot preset slot = getCurrentEpoch state → slot < state.slot →
    slot.toNat + (minAttestationInclusionDelay preset fork).toNat ≤ state.slot.toNat →
    ∀ (index : CommitteeIndex) (members : Array ValidatorIndex),
      index < getCommitteeCountPerSlot config state (getCurrentEpoch state) →
      getBeaconCommittee config state slot index = .ok members →
      ∀ member ∈ members, member ∈ honest →
        TargetFlagAt (state.currentEpochParticipation altair) member.toNat

/-- At the last slot of an epoch, with a delay of at most one slot, this is `VotesGathered`. -/
theorem votesGathered_of_includedVotesGathered {honest : Finset ValidatorIndex} {fork : Fork}
    {state : BeaconState preset fork}
    (early : (minAttestationInclusionDelay preset fork).toNat ≤ 1)
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (gathered : IncludedVotesGathered config honest state) :
    VotesGathered config honest state := by
  intro altair slot same notLast index members below committee member seated honestMember
  -- The slot is in the epoch of the last slot, and not the last, so it is before it.
  have epochNat : slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    have := congrArg UInt64.toNat same
    simpa only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] using this
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [zero, Nat.mod_zero] at last
      omega
    · exact positive
  have before : slot.toNat < state.slot.toNat := by
    have below := Nat.lt_mul_div_succ slot.toNat positive
    have split := Nat.div_add_mod (state.slot.toNat + 1) preset.SLOTS_PER_EPOCH.toNat
    rw [last, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero last), ← epochNat] at split
    have apart : slot.toNat ≠ state.slot.toNat := fun equal => notLast (by rw [equal]; exact last)
    omega
  exact gathered altair slot same (UInt64.lt_iff_toNat_lt.mpr before) (by omega) index members
    below committee member seated honestMember

/-- The flags of the slots of the previous epoch that `within` takes, in its participation.

Each honest member of each committee of such a slot holds the timely target flag.

The target test of the previous epoch reads these flags at the last slot of the epoch. -/
def PreviousVotesGathered (config : Config) (honest : Finset ValidatorIndex)
    (within : Slot → Prop) {fork : Fork} (state : BeaconState preset fork) : Prop :=
  ∀ (altair : .altair ≤ fork) (slot : Slot),
    computeEpochAtSlot preset slot = getPreviousEpoch state → within slot →
    ∀ (index : CommitteeIndex) (members : Array ValidatorIndex),
      index < getCommitteeCountPerSlot config state (getPreviousEpoch state) →
      getBeaconCommittee config state slot index = .ok members →
      ∀ member ∈ members, member ∈ honest →
        TargetFlagAt (state.previousEpochParticipation altair) member.toNat

end EthLib.Consensus
