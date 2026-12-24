module

public import EthLib.Consensus.Proofs.BlockAccepted.ChainRoom
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomPayments
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomQueues
-- The proofs use the private facts of a mainnet schedule and of a chain of blocks.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRun
-- The proofs use the private count of the blocks of a chain.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainBlock

/-!
# Proofs: a valid Izar block extends a chain of accepted blocks

A chain of accepted blocks keeps the facts of `ChainHolds`.

With the facts on the payments and the queues, they give a valid block the room that it needs.

So the block is accepted, and the chain with the block is again a chain of accepted blocks.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {config : Config} {checks : SignatureChecks} {start : RunStart} {step : BlockStep}
  {limits : BlockLimits} {spent : ChainSpend}
  {budget epochs startEpoch blocks count least scale builders index : Nat}

/-- What a chain gives a block beyond `ChainHolds`: facts on payments, queues and stored maxima. -/
structure ChainRoom (builders index : Nat) (state : BeaconState Preset.mainnet .pq) : Prop where
  /-- Each builder covers what it owes, and the builders are at most `builders`. -/
  payments : PaymentsWithin builders ⟨.pq, state⟩
  /-- The queued partial withdrawals fit, and the next withdrawal index is at most `index`. -/
  queues : QueuesWithin index ⟨.pq, state⟩
  /-- They also fit with the least balance to activate, which a request adds to them. -/
  partials : ∀ index, Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat +
    queuedPartialSum state (by decide) index < 2 ^ 64
  /-- Each effective balance is at most the maximum that its validator stores. -/
  stored : ∀ v ∈ state.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance
  /-- Each pending payment has room for the validators that may still weigh it. -/
  paid : PaymentRoom state

/-- **The facts of a chain give a block within the limits all its room**, on a mainnet schedule. -/
theorem ChainHolds.izarBlockRoom {engine : ExecutionEngine Preset.mainnet .pq}
    {state : BeaconState Preset.mainnet .pq} {block : BeaconBlock Preset.mainnet .pq}
    (scheduled : config.ScheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale .pq)
    (spentLe : spent ≤ step.allowance)
    (holds : ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch blocks
      state)
    -- One more block is within the most blocks of the chain.
    (raised : blocks + 1 ≤ Preset.mainnet.chainBlocks epochs)
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + epochs)
    (bounded : BlockBounded limits block.body)
    -- The rewards of the attestations of one block fit on top of the balances.
    (rewards : attestationBudget config (start.spend spent) (step.spend spent) limits budget epochs +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) / 448 +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 scale)) < 2 ^ 64)
    (room : ChainRoom builders index state)
    (buildersFit : builders + Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤
      2 ^ 40)
    (indexFits : index + Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat < 2 ^ 64)
    -- The balances of the builders and the builder deposits of the block sum below `2^64`.
    (deposits : builderBalanceSum state (by decide) +
      (((block.body.parentExecutionRequests (by decide)).builderDeposits
        (by decide)).data.toList.map (·.amount.toNat)).sum < 2 ^ 64)
    -- The slot has a proposer in the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size) :
    IzarBlockRoom config checks engine state block
      (attestationBudget config (start.spend spent) (step.spend spent) limits budget epochs)
      (start.scores + config.INACTIVITY_SCORE_BIAS.toNat * epochs) scale := by
  have member : MainnetMember config := scheduled.eq
  have conditions := (numbers.conditionsAt member).spend spentLe
  have covers := (numbers.covers .pq (Nat.le_refl _)).spend spentLe
  have size := holds.bounded.size_le
  change state.validators.data.size ≤ start.load + 2 * spent.load at size
  have loadLe := spentLe.2
  have few := numbers.load
  have seats := numbers.seats
  have epochRoom := conditions.run.epochRoom
  have delay : config.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat ≤
      Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
    have mainnet : Config.mainnet.MIN_BUILDER_WITHDRAWABILITY_DELAY.toNat ≤
        Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by decide
    exact mainnet
  have period : config.SHARD_COMMITTEE_PERIOD.toNat ≤
      Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
    have mainnet : Config.mainnet.SHARD_COMMITTEE_PERIOD.toNat ≤
        Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by decide
    exact mainnet
  have late : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have funded := holds.supply_le_budget conditions raised within
  -- The balances fit with one churn, and the balances of two validators fit.
  have baseRun := conditions.at (elapsed := (getCurrentEpoch state).toNat - startEpoch)
    (Nat.le_of_succ_le raised) (by omega)
  have effectiveLe := holds.bounded.effective_le baseRun (by omega)
  have churnRoom := baseRun.churnRoom
  have tripled := baseRun.tripled
  have churn : exitChurnCeiling config state ≤
      exitChurnBound Preset.mainnet config budget := by
    unfold exitChurnCeiling exitChurnBound
    omega
  have least : budget ≤ exitChurnBound Preset.mainnet config budget := by
    unfold exitChurnBound
    omega
  exact
    { start :=
        { invariant := holds.invariant
          validators := by omega
          builders :=
            { payments := room.payments.facts
              builders := (Nat.add_le_add_right room.payments.builders _).trans buildersFit
              balances := deposits
              delay := by omega }
          withdrawalIndex := Nat.lt_of_le_of_lt (Nat.add_le_add_right room.queues.index _) indexFits
          partials := holds.bounded.partialWithdrawals (by decide)
          early := fun same => by
            have := congrArg UInt64.toNat same
            omega }
      requests :=
        { exits := holds.exitRoom conditions (Nat.le_refl _) covers (by decide) raised within
            (partialExitCost_le_limits bounded ((Nat.le_add_right _ _).trans funded))
          matched := holds.invariant.balancesMatch
          served := by omega
          partials := room.partials
          balances := by omega
          doubled := by omega
          storedBound := holds.shaped.storedBound (by decide)
          capRoom := by decide }
      nodup := holds.sets.nodup
      slashings := holds.slashingRoom conditions (Nat.le_refl _) covers (by decide) (by decide)
        (by decide) raised within proposer
      attesting := fun _ turned => holds.attestationRoom conditions (Nat.le_refl _) raised within
        bounded (by omega) (by rw [member.orbitSize]; omega) rewards room.stored room.paid turned }

end EthLib.Consensus
