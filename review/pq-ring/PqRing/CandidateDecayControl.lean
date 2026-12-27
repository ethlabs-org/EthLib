import PqRing.TargetExitControl
import EthLib.Consensus.Proofs.Transition.CandidateDecay
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInheritedCarries

/-!
# The slashing and cheap terms of the candidate decay cannot be dropped

This is the control of pq-orbit-swarm task 422.

`Run.candidates_decay` bounds the open candidates that drop by three terms.

Its terms are the slashed candidates, the cheap departures and the queue budgets divided by `p`.

Each of the two theorems below gives states on the minimal preset, at the PQ rules.

In each, open candidates drop while the queue budgets through the epoch read are 0.

So a bound without the slashing term, or without the cheap term, fails on them.

Both start from `p0` of `TargetExitControl`, at slot 80, epoch 10.

Its exit queue is open at epoch 20 with nothing left, and its consolidation queue at epoch 0.

Its attesting set is empty, so the exit churn is the minimum, 64 ETH.

The consolidation churn is 0.

- `cheap_bookings_spend_no_churn`: two open candidates with no effective balance book exits.
  Both leave at epoch 20, and the exit queue stays at epoch 20 with nothing left.
  Through epoch 20 both queue budgets are 0, and no validator is slashed.
  Only the cheap term counts the two.
- `slashing_drops_within_lookahead`: `slash_validator` on V, an open candidate of epoch 10.
  V stops being a candidate of epoch 14, which is `10 + MAX_SEED_LOOKAHEAD`, at once.
  Its exit is booked at epoch 21, after 14, so no departure lands by 14.
  Through epoch 14 both queue budgets are 0.
  Only the slashing term counts V.

The controls apply the spec functions to one state each, not a run of blocks.
-/

namespace EthLib.Consensus.CandidateDecayControl

open Base Uint64 Serialization.Ssz TargetExitControl DirectSafety

/-- A validator with no effective balance: active from genesis, not exiting, not slashed. -/
def drained (key : UInt8) : Validator :=
  { pubkey := ⟨Vector.replicate 48 key⟩
    withdrawalCredentials := storedCap
    effectiveBalance := 0
    slashed := false
    activationEligibilityEpoch := 0
    activationEpoch := 0
    exitEpoch := FAR_FUTURE_EPOCH
    withdrawableEpoch := FAR_FUTURE_EPOCH
    xmssPubkey := Validator.zeroKey
    vrfRoot := Validator.zeroKey }

/-- `p0` with two drained validators in place of V and S. -/
def c0 : BeaconState Preset.minimal .pq :=
  { p0 with
    validators := .ofData #[drained 1, drained 2] rfl
    balances := ⟨#[0, 0], rfl⟩ }

/-- Both drained validators book their exits, in turn. -/
def bookBoth : Except AccessorError (BeaconState Preset.minimal .pq) := do
  let t ← initiateValidatorExit Config.minimal c0 0
  initiateValidatorExit Config.minimal t 1

/-- What the cheap control reads after the bookings.

Both exits are at epoch 20, and the exit queue is still at epoch 20 with nothing left.

Neither validator is a candidate of epoch 20, and neither is slashed. -/
def cheapFacts (t : BeaconState Preset.minimal .pq) : Bool :=
  t.validators.data.map (·.exitEpoch) == #[20, 20] &&
    t.earliestExitEpoch (by decide) == 20 && t.exitBalanceToConsume (by decide) == 0 &&
    !isCandidateAt t 20 0 && !isCandidateAt t 20 1 &&
    slashedFlagAt t 0 == some false && slashedFlagAt t 1 == some false

/-- **A booking at price 0 spends no churn, so the cheap term cannot be dropped.**

At `c0`, both validators are open candidates of epoch 10.

The exit churn is 64 ETH and the consolidation churn is 0.

Both queue budgets through epoch 20 are 0.

After both bookings neither is a candidate of epoch 20, and neither is slashed. -/
theorem cheap_bookings_spend_no_churn :
    -- Both validators are open candidates of epoch 10.
    isCandidateAt c0 10 0 = true ∧ exitUnsetAt c0 0 = true ∧
      isCandidateAt c0 10 1 = true ∧ exitUnsetAt c0 1 = true ∧
      -- The exit churn is 64 ETH and the consolidation churn is 0.
      (match getExitChurnLimit Config.minimal c0 with
        | .ok r => r == 64000000000 | .error _ => false) = true ∧
      (match getConsolidationChurnLimit Config.minimal c0 with
        | .ok r => r == 0 | .error _ => false) = true ∧
      -- Both queue budgets through epoch 20 are 0.
      queueBudget (c0.earliestExitEpoch (by decide)).toNat
          (c0.exitBalanceToConsume (by decide)).toNat 20 64000000000 +
        queueBudget (c0.earliestConsolidationEpoch (by decide)).toNat
          (c0.consolidationBalanceToConsume (by decide)).toNat 20 0 = 0 ∧
      -- After both bookings neither is a candidate of epoch 20.
      (match bookBoth with | .ok t => cheapFacts t | .error _ => false) = true := by
  decide +kernel

#print axioms cheap_bookings_spend_no_churn

/-- What the slashing control reads after `slash_validator` on V.

V is slashed and not a candidate of epoch 14, and its exit is at epoch 21. -/
def slashFacts (t : BeaconState Preset.minimal .pq) : Bool :=
  !isCandidateAt t 14 0 && slashedFlagAt t 0 == some true &&
    t.validators.data[0]?.map (·.exitEpoch) == some 21

/-- **A slashing drops a candidate within the lookahead, so the slashing term cannot be dropped.**

At `p0`, V is an open candidate of epoch 10, and `10 + MAX_SEED_LOOKAHEAD = 14` on minimal.

Both queue budgets through epoch 14 are 0.

After `slash_validator`, V is not a candidate of epoch 14, and its exit lands at 21, after 14. -/
theorem slashing_drops_within_lookahead :
    -- V is an open candidate of epoch 10, and the lookahead ends at epoch 14.
    isCandidateAt p0 10 0 = true ∧ exitUnsetAt p0 0 = true ∧ getCurrentEpoch p0 = 10 ∧
      10 + Preset.minimal.MAX_SEED_LOOKAHEAD.toNat = 14 ∧
      -- The exit churn is 64 ETH and the consolidation churn is 0.
      (match getExitChurnLimit Config.minimal p0 with
        | .ok r => r == 64000000000 | .error _ => false) = true ∧
      (match getConsolidationChurnLimit Config.minimal p0 with
        | .ok r => r == 0 | .error _ => false) = true ∧
      -- Both queue budgets through epoch 14 are 0.
      queueBudget (p0.earliestExitEpoch (by decide)).toNat
          (p0.exitBalanceToConsume (by decide)).toNat 14 64000000000 +
        queueBudget (p0.earliestConsolidationEpoch (by decide)).toNat
          (p0.consolidationBalanceToConsume (by decide)).toNat 14 0 = 0 ∧
      -- After the slashing V is not a candidate of epoch 14.
      (match slashValidator Config.minimal p0 0 with | .ok t => slashFacts t | .error _ => false)
        = true := by
  decide +kernel

#print axioms slashing_drops_within_lookahead

/-- **The elapsed form of a queue budget needs its premise.**

A queue stored at epoch 10, before the current epoch 100, is charged 95 caps through epoch 105.

Counting from the current epoch gives 5 caps.

So `queueBudget_le_elapsed` fails without `current ≤ earliest`.

This is a queue witness, not a reached run. -/
theorem stale_queue_counts_more :
    queueBudget 10 0 105 512 = 95 * 512 ∧ ¬ queueBudget 10 0 105 512 ≤ 0 + (105 - 100) * 512 := by
  decide

/-- The horizon of the draws on mainnet, with no slashing, cheap booking or carry.

The churn caps are `pinExitChurn` and `pinConsolidationChurn` at the largest PQ total.

At `p = EJECTION_BALANCE` they let 192 validators leave per epoch.

So 8,192 open candidates keep `SLOTS_PER_EPOCH` for 42 epochs, and 100,000 for 520. -/
theorem candidateHorizon_mainnet :
    let p := Config.mainnet.EJECTION_BALANCE.toNat
    let churn := Models.Network.pinExitChurn Config.mainnet Preset.mainnet +
      Models.Network.pinConsolidationChurn Config.mainnet Preset.mainnet
    churn / p = 192 ∧
      (8192 - Preset.mainnet.SLOTS_PER_EPOCH.toNat) * p / churn = 42 ∧
      (100000 - Preset.mainnet.SLOTS_PER_EPOCH.toNat) * p / churn = 520 := by
  intro p churn
  have exit := Models.Network.pinExitChurn_mainnet
  have consolidation := Models.Network.pinConsolidationChurn_mainnet
  simp only [churn, exit, consolidation, p]
  decide

end EthLib.Consensus.CandidateDecayControl
