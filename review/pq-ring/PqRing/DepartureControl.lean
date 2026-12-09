import PqRing.EnterCoreControl
import EthLib.Consensus.Transition.Requests
import EthLib.Consensus.Transition.EpochUpdates

namespace EthLib.Consensus.Ring.DepartureControl

open Base Uint64
open EnterCoreControl (s0 validatorWith)

/-- Exercise the booking and settlement helpers, not a run from genesis. The later voluntary
exit queue leaves time for both consolidation sources to become withdrawable. -/
private def initial : BeaconState Preset.minimal .pq :=
  { s0 with
    validators := .ofData #[validatorWith 7 64000000000, validatorWith 8 32000000000,
      validatorWith 9 32000000000] (fun h => absurd h (by decide))
    balances := ⟨#[64000000000, 32000000000, 32000000000], fun h => absurd h (by decide)⟩
    earliestExitEpoch := fun _ => 2000 }

private def config : Config :=
  { Config.minimal with
    CONSOLIDATION_CHURN_LIMIT_QUOTIENT := 1
    MIN_VALIDATOR_WITHDRAWABILITY_DELAY := 4 }

/-- Book C→A while A is not exiting, then A→B while B is not exiting. Book B's exit at
32 ETH. Settle the FIFO queue at the two sources' withdrawable epochs, with a balance update
between them. Time advances here by setting the slot, not by executing the intervening blocks.
The ordered booking prefix is not shown reachable; there is no known obstruction to that
ordering. This arbitrary fixture uses a short delay and an already occupied exit queue. -/
private def chain : Except TransitionError (List Nat) := do
  let c ← liftAccessor (getValidator initial 0)
  let first ← queueConsolidation config initial (by decide) 0 c 1
  let a ← liftAccessor (getValidator first 1)
  let second ← queueConsolidation config first (by decide) 1 a 2
  let b ← liftAccessor (getValidator second 2)
  let booked ← liftAccessor (EthLib.Consensus.initiateValidatorExit config second 2)
  let cDue := (← liftAccessor (getValidator booked 0)).withdrawableEpoch
  let aDue := (← liftAccessor (getValidator booked 1)).withdrawableEpoch
  let atFirst := { booked with slot := (cDue - 1) * Preset.minimal.SLOTS_PER_EPOCH }
  let stage ← processPendingConsolidations atFirst (by decide)
  let stage ← processEffectiveBalanceUpdates stage
  let relay ← liftAccessor (getValidator stage 1)
  let atSecond := { stage with slot := (aDue - 1) * Preset.minimal.SLOTS_PER_EPOCH }
  let last ← processPendingConsolidations atSecond (by decide)
  let last ← processEffectiveBalanceUpdates last
  let target ← liftAccessor (getValidator last 2)
  return [c.effectiveBalance.toNat, a.effectiveBalance.toNat, b.effectiveBalance.toNat,
    relay.effectiveBalance.toNat, target.effectiveBalance.toNat,
    if cDue < relay.exitEpoch && aDue < target.exitEpoch then 1 else 0]

/-- The two sources book 96 ETH altogether but transfer 64 + 96 ETH. B is still active
when its effective balance reaches 128 ETH. In particular the last hop moved 64 ETH more
than its own booking. The example does not create stake. -/
theorem chained_transfers : (match chain with
    | .ok xs => xs == [64000000000, 32000000000, 32000000000, 96000000000, 128000000000, 1]
    | .error _ => false) = true := by decide +kernel

/-- A 1-Gwei reward crosses the upward band and makes a whole ETH of opening raw balance
effective. This is the ordinary update rule at an uncapped core validator. -/
theorem opening_headroom : (match updatedEffectiveBalance Preset.mainnet 2048000000000
    33250000000 32000000000, updatedEffectiveBalance Preset.mainnet 2048000000000
    33250000001 32000000000 with
    | .ok x, .ok y => x == 32000000000 && y == 33000000000
    | _, _ => false) = true := by decide +kernel

/-- Validator 0 books an exit, then proposes while still active. Slashing validator 1 pays
the proposer the default whistleblower's full 32 ETH / 4096 outside epoch reward processing. -/
private def blockCredit : Except AccessorError (List Nat) := do
  let booked ← EthLib.Consensus.initiateValidatorExit config initial 0
  let proposer ← getBeaconProposerIndex booked
  let record ← getValidator booked proposer
  let opening ← getBalance booked proposer
  let paid ← slashValidator config booked 1
  let closing ← getBalance paid proposer
  return [proposer.toNat, if getCurrentEpoch booked < record.exitEpoch &&
    record.exitEpoch < FAR_FUTURE_EPOCH then 1 else 0, opening.toNat, closing.toNat]

theorem booked_proposer_block_credit : (match blockCredit with
    | .ok xs => xs == [0, 1, 64000000000, 64007812500]
    | .error _ => false) = true := by decide +kernel

#print axioms chained_transfers
#print axioms opening_headroom
#print axioms booked_proposer_block_credit

end EthLib.Consensus.Ring.DepartureControl
