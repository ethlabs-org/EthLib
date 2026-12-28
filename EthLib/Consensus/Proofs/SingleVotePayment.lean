module

public import EthLib.Consensus.Proofs.ForkChoice.ProposerPayment
public import EthLib.Consensus.Proofs.SingleVoteInclusion

/-!
# Proofs: from PQ, packed honest votes release the builder's payment

From Izar no aggregator joins votes, so a proposer packs each vote alone.

`SingleVoteInclusion.lean` follows the honest votes of a slot to blocks of the chain.

Here those votes release the payment of the slot's builder.

[EIP-7732] calls this property proposer unconditional payment.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}

/-- **From PQ, packed honest votes release the builder's payment.**

`Execution.slotPaymentReleased_of_included_votes` takes a premise `included`.

This theorem does not.

That a proposer packs each vote is an assumption, `PacksSingleVote`.

The premise `heads` replaces those on a synchronous proposal in that theorem.

`Execution.headAtDeadline_of_synchronous_proposal` proves it from them.

The quorum premise `reaches` stays, and so do the premises on flags, balances and the payment. -/
theorem Execution.slotPaymentReleased_of_packed_singles
    {sources : BlockSources preset .pq} {anchorState : BeaconState preset .pq}
    {anchorBlock : BeaconBlock preset .pq}
    {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- The network agrees on the boundary of the epoch of the slot.
    {slot : Slot} {targetRoot : Root} {boundary first middle next : BeaconState preset .pq}
    (anchored : AnchoredEpoch e (computeEpochAtSlot preset slot) targetRoot boundary)
    -- The boundary state leads to the first state of the run.
    (toFirst : Run config checks { fork := .pq, state := boundary } { fork := .pq, state := first })
    (run : Run config checks { fork := .pq, state := first } { fork := .pq, state := middle })
    -- The preset and the chain leave room.
    (chain : SingleVoteRoom anchorState boundary middle)
    -- The run ends in the next epoch, whose blocks take the source from the last one.
    --
    -- Epochs 0 and 1 end without justification, so there both checkpoints must already be equal.
    (early : JustifiedEarly boundary)
    -- Messages travel within the delay, and only the proposer can send its block first.
    {Δ horizon : ℕ} (sync : e.Synchronous Δ) (unforged : UnforgedProposals e)
    -- The horizon reaches the start of the last slot of the run.
    (bound : genesisTimeMs.toNat + middle.slot.toNat * config.SLOT_DURATION_MS.toNat ≤ horizon)
    -- Until `horizon` honest stores hold nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) horizon)
    -- No two honest stores hold different blocks at one root by then.
    (noCollision : ¬HonestCollision (e := e) horizon)
    -- Tracked voters of the slot, with a lower bound on each balance.
    (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat)
    -- Each is honest.
    (honest : ∀ v ∈ voters, v ∈ J)
    -- The list of votes of the proposal at each event.
    {votes : ℕ → List SingleAttestationPq}
    -- Each votes at the deadline of the slot, and a later honest proposer packs its vote.
    (covered : ∀ v ∈ voters, ∃ committee deadline n att indexed,
      VoteAt e v slot committee deadline n att indexed ∧
      IsAttestationDeadline .pq config genesisTimeMs slot deadline ∧
      PacksSingleVote e run votes boundary Δ deadline v att)
    -- No two votes of one list have different data with one root.
    (distinct : ¬VoteDataCollision e run votes)
    -- The root of the block of the slot.
    {root : Root}
    -- Every up-to-date store of a tracked voter heads that block at the deadline.
    (heads : ∀ v ∈ voters, ∀ k,
      IsAttestationDeadline .pq config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ∀ head, Store.getHead config ((e.world k).state v) = .ok head → head.root = root)
    -- The run starts after the slot.
    (started : slot < first.slot)
    -- The voters start with no flags for the epoch of the slot.
    (unflagged : ∀ i ∈ voters,
      ({ fork := .pq, state := first } : ForkedBeaconState preset).slotEpochFlags slot i = some 0)
    -- No payload paid the bid and no slashing cancelled it.
    (funded : 0 <
      ({ fork := .pq, state := middle } : ForkedBeaconState preset).slotPaymentAmount slot)
    -- Before each step, the state reads the root at the slot if it is not slot zero.
    (atSlot : ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      slot ≠ 0 → getBlockRootAtSlot u.state slot = .ok root ∧
        -- A different root at the preceding slot shows that the slot is not empty.
        ∃ prevRoot, getBlockRootAtSlot u.state (slot - 1) = .ok prevRoot ∧ prevRoot ≠ root)
    -- The last state reads the boundary root at the first slot of the epoch.
    (target : getBlockRoot middle (computeEpochAtSlot preset slot) = .ok targetRoot)
    -- The bound on each balance holds before each step of the run.
    (balanceLe : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ validator, u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- Each tracked vote of the epoch in the run was sent in the execution.
    (signedVotes : HonestEpochVotesSent e run voters slot)
    -- The payment facts hold at the last state.
    (holds : PaymentFacts middle (by decide))
    -- The slot step advances from `middle` to `next`.
    (computed : advanceSlot config checks middle = .ok next)
    -- The step ends an epoch.
    (ends : next.slot % preset.SLOTS_PER_EPOCH = 0)
    -- That epoch follows the epoch of the slot.
    (following : (computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch middle).toNat)
    -- The initial weight and the voters' stake reach the quorum read on `middle`.
    (reaches : ∀ quorum, getBuilderPaymentQuorumThreshold middle = .ok quorum →
      quorum.toNat ≤ ({ fork := .pq, state := first } : ForkedBeaconState preset).slotPaymentWeight
        slot + Models.stake balance voters) :
    -- The step queues the withdrawals of the released slots, including the slot.
    ∃ released, PaymentRelease middle next (by decide) released ∧ slot ∈ released := by
  have assigned : ∀ v ∈ voters, ∃ index, assignment.committee v slot = some index := by
    intro v member
    obtain ⟨_, _, _, _, _, vote, due, -⟩ := covered v member
    obtain ⟨anchor, initial, start⟩ := anchored.start
    -- The voter signs only a vote for a slot in which it has a committee.
    obtain ⟨sent, signed⟩ := vote.signed_sent initial start (honest v member)
    obtain ⟨_, -, index, seat, -⟩ := e.exists_maySign_of_signed sent signed (honest v member)
    rw [(anchored.link_of_vote (honest v member) vote rfl due).1] at seat
    exact ⟨index, seat⟩
  exact e.slotPaymentReleased_of_headAtDeadline positive chain.mixes run
    (show Fork.glamsterdam ≤ .pq by decide) started funded atSlot voters balance honest assigned
    heads unflagged
    (run.flagged_of_included chain.mixes (show Fork.altair ≤ .pq by decide) following unflagged
      target
      ((anchored.included_of_packed_singles toFirst run chain (fun _ => early) bound sync unforged
        roots noCollision honest covered).resolve_right distinct))
    balanceLe signedVotes holds computed ends following reaches

end EthLib.Consensus.Models.Network
