module

public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomPayments
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomQueues
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomWeights
public import EthLib.Consensus.Proofs.Transition.Eth1VotesRoom
public import EthLib.Consensus.Proofs.Transition.PtcMembers
public import EthLib.Consensus.Proofs.Transition.SyncKeysInside
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
-- The proofs use the private facts of a mainnet schedule and of a chain of blocks.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRun

/-!
# Proofs: the room of the payments, queues, committees and votes along a chain of blocks

A block can fail on a pending payment, on the builders or on the queued withdrawals.

From Gloas, a chain of accepted blocks keeps the bounds that rule this out.

Each block raises the bound on the builders and the one on the withdrawal index by one payload.

[EIP-7732] adds the builders and their payments.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {budget builders index : Nat}

/-- From Gloas, the bounds on the builders, the payments and the queued withdrawals.

Before Izar both kinds of committee name only validators of the registry. -/
structure PendingRoom (builders index budget : Nat) (forked : ForkedBeaconState preset) :
    Prop where
  /-- Each builder covers what it owes, and the builders are at most `builders`. -/
  payments : PaymentsWithin builders forked
  /-- The queued partial withdrawals fit, and the next withdrawal index is at most `index`. -/
  queues : QueuesWithin index forked
  /-- The budget bounds the weight that each pending payment can reach. -/
  weights : WeightsWithin budget forked
  /-- Before Izar the members of the payload timeliness committees are in the registry. -/
  committees : forked.fork < .izar → PtcMembersInside forked.state
  /-- Before Izar the keys of the sync committees are in the registry. -/
  keys : SyncKeysInside forked.state
  /-- Before Heze the votes on the deposit contract are at most one for each slot of the period. -/
  votes : Eth1VotesWithin forked.state

/-- A run of slots keeps the room of the payments and the queues, with its upgrades. -/
theorem PendingRoom.advanceSlotsAcross (positive : preset.PaymentQuorumPositive) :
    ∀ (count : Nat) {forked next : ForkedBeaconState preset},
      PendingRoom builders index budget forked →
      -- The effective balances after each slot of the run are within the budget.
      (∀ steps ≤ count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        effectiveBalanceSum reached.state ≤ budget) →
      advanceSlotsAcross config checks count forked = .ok next →
        PendingRoom builders index budget next
  | 0, forked, next, holds, _, computed => by
    simp only [Consensus.advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ holds
  | count + 1, forked, next, holds, summed, computed => by
    obtain ⟨reached, reachedOk, rest⟩ := bind_ok_iff.mp computed
    -- The rest of the run starts one slot later.
    have shifted : ∀ steps ≤ count, ∀ last,
        Consensus.advanceSlotsAcross config checks steps reached = .ok last →
          effectiveBalanceSum last.state ≤ budget := fun steps le last lastOk =>
      summed (steps + 1) (by omega) last (by
        simp only [Consensus.advanceSlotsAcross, reachedOk, bind, Except.bind]
        exact lastOk)
    exact PendingRoom.advanceSlotsAcross positive count
      ⟨holds.payments.advanceSlotAcross positive reachedOk,
        holds.queues.advanceSlotAcross reachedOk,
        holds.weights.advanceSlotAcross (shifted 0 (Nat.zero_le _) reached rfl) reachedOk,
        fun early => (holds.committees (Nat.lt_of_le_of_lt (ChainStep.slot reachedOk).fork_le
          early)).advanceSlotAcross early reachedOk,
        holds.keys.advanceSlotAcross reachedOk,
        holds.votes.advanceSlotAcross (Nat.le_trans (by decide) holds.payments.gloas) reachedOk⟩
      shifted rest

section Chain

variable {start : RunStart} {step : BlockStep} {limits : BlockLimits} {spent : ChainSpend}
  {epochs startEpoch blocks count least scale : Nat}

/-- **After a chain of blocks, slots keep the room of the payments and the queues.**

The budget is that of the chain, which bounds the effective balances. -/
theorem ChainHolds.pendingRoom_advanceSlotsAcross {last : Fork}
    {forked next : ForkedBeaconState Preset.mainnet}
    (scheduled : config.ScheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    (spentLe : spent ≤ step.allowance)
    (holds : ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch blocks
      forked.state)
    -- The slots end within the epochs of the chain.
    (within : (forked.state.slot.toNat + count) / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs)
    -- The epoch ends on the way meet the floors and the limits of the chain.
    (ends : ScenarioEndsAboveFloor config least checks forked count)
    (room : PendingRoom builders index budget forked)
    (computed : advanceSlotsAcross config checks count forked = .ok next) :
    PendingRoom builders index budget next := by
  have member : MainnetMember config := scheduled.eq
  have conditions := (numbers.conditionsAt member).spend spentLe
  have opened := ends.epochsOpen member numbers spentLe holds within
  have signers : SignersOrStakeAtEnds config checks budget
      (Preset.mainnet.epochIssuanceBeforeAltair budget + (step.spend spent).epochOrbit) forked
      count := by
    have raised := ends.signers numbers
    exact raised
  refine room.advanceSlotsAcross paymentQuorumPositive_presets.1 count
    (fun steps le reached reachedOk => ?_) computed
  have stepsWithin : (forked.state.slot.toNat + steps) / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs := (Nat.div_le_div_right (by omega)).trans within
  have reachedHolds := ChainHolds.of_advanceSlotsAcross_stake conditions (Nat.le_refl _) steps holds
    stepsWithin (fun i lt => signers i (by omega))
    (fun i lt s so b c rd pq => (opened i (by omega) s so b c rd pq).supplyOpen)
    (fun _ => member.delays) (by intro _; decide) (fun _ _ => by decide) reachedOk
  have time : (getCurrentEpoch reached.state).toNat ≤ startEpoch + epochs := by
    rwa [getCurrentEpoch_toNat, advanceSlotsAcross_slot steps reachedOk]
  have run := reachedHolds.run conditions time
  exact reachedHolds.bounded.effective_le run (by omega)

/-- **A chain of accepted blocks keeps the room of the payments and the queues.**

Each block raises the bounds on the builders and on the withdrawal index by one payload. -/
theorem ScenarioChainAboveFloor.pendingRoom {forked reached : ForkedBeaconState Preset.mainnet}
    (scheduled : config.ScheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale reached.fork)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached)
    (spentLe : spent ≤ step.allowance)
    -- The chain ends within its epochs.
    (within : reached.state.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs)
    -- The registry of builders has room for the builder deposits of every block.
    (buildersFit : builders +
      count * Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40)
    (room : PendingRoom builders index budget forked) :
    PendingRoom (builders + count * Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat)
      (index + count * Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat) budget reached := by
  have member : MainnetMember config := scheduled.eq
  generalize reachedFork : reached.fork = last at numbers
  replace reachedFork : reached.fork ≤ last := Nat.le_of_eq (congrArg _ reachedFork)
  induction chain with
  | start => simpa only [Nat.zero_mul, Nat.add_zero] using room
  | @block count prior r fork engine signed validateResult after before bounded ends floor ok ih =>
    obtain ⟨advanced, later, advancedOk, advancedSlot, blockOk⟩ := stateTransitionAcross_advanced ok
    have blockWithin : signed.message.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
        startEpoch + epochs := by rwa [← (stateTransitionAcross_slot ok).2]
    have priorLe : prior ≤ step.allowance := by
      obtain ⟨dep, load⟩ := spentLe
      simp only [ChainSpend.add_deposits, ChainSpend.add_load] at dep load
      exact ⟨by omega, by omega⟩
    have earlier := fork_le_of_chainSteps (stateTransitionAcross_chainSteps ok)
    have rFork := Nat.le_trans earlier reachedFork
    have rWithin := (Nat.div_le_div_right later.le).trans blockWithin
    have rHolds := before.holds member numbers rFork holds priorLe rWithin
    have time : (r.state.slot.toNat + (signed.message.slot.toNat - r.state.slot.toNat)) /
        Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := by
      rwa [Nat.add_sub_cancel' later.le]
    have raised : builders +
        count * Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat +
          Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40 := by
      rwa [Nat.succ_mul, ← Nat.add_assoc] at buildersFit
    have advancedRoom := rHolds.pendingRoom_advanceSlotsAcross scheduled numbers priorLe time
      ends (ih priorLe rWithin (Nat.le_trans (Nat.le_add_right _ _) raised) rFork) advancedOk
    -- The block reads attesting sets whose members are in the registry.
    have opened := ends.epochsOpen member numbers priorLe rHolds time
    have signers : SignersOrStakeAtEnds config checks budget
        (Preset.mainnet.epochIssuanceBeforeAltair budget + (step.spend prior).epochOrbit) r
        (signed.message.slot.toNat - r.state.slot.toNat) := by
      have raised := ends.signers numbers
      exact raised
    have advancedHolds := ChainHolds.of_advanceSlotsAcross_stake
      ((numbers.conditionsAt member).spend priorLe) (Nat.le_refl _) _ rHolds time signers
      (fun i lt s so b c rd pq => (opened i lt s so b c rd pq).supplyOpen)
      (fun _ => member.delays) (by intro _; decide) (fun _ _ => by decide) advancedOk
    -- The registry of validators stays within the load of the chain.
    have few : after.validators.data.size ≤ 2 ^ 40 := by
      have whole := (ScenarioChainAboveFloor.block before bounded ends floor ok).holds member
        numbers reachedFork holds spentLe within
      have size := whole.bounded.size_le
      change after.validators.data.size ≤ start.load + 2 * _ at size
      have := numbers.load
      have := spentLe.2
      omega
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]
    exact ⟨advancedRoom.payments.processBlock paymentQuorumPositive_presets.1 (by decide) few raised
        blockOk,
      advancedRoom.queues.processBlock blockOk,
      advancedRoom.weights.processBlock (by decide) (by decide) advancedHolds.sets.inRange blockOk,
      fun early => (advancedRoom.committees early).processBlock blockOk,
      advancedRoom.keys.processBlock blockOk, advancedRoom.votes.processBlock blockOk⟩

end Chain

end EthLib.Consensus
