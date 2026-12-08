import EthLib.Consensus.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Base.Proofs.Uint64
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import EthLib.Consensus.Transition.StateTransition

/-!
# A constructed-state control: a rejected PQ entrant is topped up without churn

Two pending-deposit stages at PQ on the minimal preset, with withdrawability delay 2 and
deposit churn 1. It is a constructed state, not a run reached from genesis.

- Epoch 0: a deposit of 1 Gwei to a new key loses PQ admission. The new validator keeps
  activation `FAR_FUTURE_EPOCH` and gets exit 0 and withdrawable epoch 2. A second deposit of
  9 Gwei to the same key waits, since its target exits but is not withdrawn.
- Epoch 2: the target is now withdrawn, so the 9 Gwei deposit is applied outside the churn.

`fundedStake` counts the validator at both stages, since its activation epoch is in the
future. So it rises from 1 to 10 in the second stage, with no deposit balance carried, a
churn of 1 and an empty consolidation queue: the scalar bound of `funding_pending_balances`
fails at PQ for a positive delay. Its premise `ActivationExitOrder` fails there too, at the
rejected validator (activation `FAR_FUTURE_EPOCH`, exit 0).

The file has no `module` header, so the kernel reads the bodies it evaluates. `fundedStake`
is copied from IntervalFunding, which does not build on this ref.
-/

open EthLib EthLib.Base EthLib.Consensus

macro "fill0" : tactic => `(tactic| first
    | exact default
    | exact .ofVector (Vector.replicate _ default)
    | exact ⟨Vector.replicate _ default⟩
    | exact Vector.replicate _ default
    | exact ⟨#[], by simp⟩
    | exact ⟨#[], fun _ => by simp⟩
    | exact .ofData #[] fun _ => by simp
    | exact ⟨#[]⟩
    | exact .ofVector (Vector.replicate _ ⟨default, ⟨default, default, default⟩, default⟩)
    | exact fun h => absurd h.2 (by decide)
    | exact Serialization.Ssz.Rooted.of (by constructor <;> first | exact default | exact Vector.replicate _ default | exact ⟨Vector.replicate _ default⟩))

macro "fill1" : tactic => `(tactic| first | fill0 | (constructor <;> fill0))
macro "fill2" : tactic => `(tactic| first | fill1 | (constructor <;> fill1))

def anyPqState : BeaconState Preset.minimal .pq := by
  constructor <;> first
    | fill2
    | (intro; fill2)

def cfg : Config := { Config.minimal with
  MIN_VALIDATOR_WITHDRAWABILITY_DELAY := 2
  MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS := 1
  MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT := 1 }

def dep (n : Gwei) : PendingDeposit :=
  ⟨⟨Vector.replicate 48 0⟩, Vector.replicate 32 1, n, default, 0⟩

def start : BeaconState Preset.minimal .pq := { anyPqState with
  validators := .ofData #[] fun _ => by simp
  balances := ⟨#[], by simp⟩
  inactivityScores := fun _ => ⟨#[], by simp⟩
  previousEpochParticipation := fun _ => ⟨#[], by simp⟩
  currentEpochParticipation := fun _ => ⟨#[], by simp⟩
  depositBalanceToConsume := fun _ => 0
  pendingConsolidations := fun _ => ⟨#[], fun _ => by simp⟩
  pendingDeposits := fun _ => ⟨#[dep 1, dep 9], fun _ => by decide⟩ }

def effectiveAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  ((s.state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0

def actualBalanceAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  ((s.state.balances.data[i]?).map (·.toNat)).getD 0

def fundedStake (x : ForkedBeaconState preset) : Nat :=
  (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
    let pending := if electra : .pectra ≤ x.fork then
      (x.state.pendingConsolidations electra).data.any (fun c => c.sourceIndex.toNat == i)
      else false
    if isActiveValidator v (getCurrentEpoch x.state) ||
        getCurrentEpoch x.state < v.activationEpoch || pending then
      max (effectiveAt x i) (actualBalanceAt x i)
    else 0).sum

def views (t : BeaconState Preset.minimal .pq) :=
  (t.balances.data.toList, (t.pendingDeposits (by decide)).data.toList.map PendingDeposit.amount,
    t.validators.data.toList.map fun (v : Validator) =>
      (v.activationEpoch, v.exitEpoch, v.withdrawableEpoch))

/-- The first stage, at epoch 0, and the state of epoch 2 that the second stage reads. -/
def epochTwo : Except TransitionError (BeaconState Preset.minimal .pq) := do
  let first ← processPendingDepositsAtFork cfg SignatureChecks.acceptAll start (by decide)
  return { first with slot := 16 }

set_option maxRecDepth 100000 in
theorem first_stage :
    (epochTwo.map views).toOption = some ([1], [9], [(FAR_FUTURE_EPOCH, 0, 2)]) := by
  decide +kernel

/-- The second stage: funded stake plus carry after, and the bound's right side before. -/
def scalar := do
  let s ← epochTwo
  let t ← processPendingDepositsAtFork cfg SignatureChecks.acceptAll s (by decide)
  return (views t, fundedStake ⟨.pq, t⟩ + (t.depositBalanceToConsume (by decide)).toNat,
    fundedStake ⟨.pq, s⟩ + (s.depositBalanceToConsume (by decide)).toNat +
      max cfg.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat
        cfg.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat,
    (s.pendingConsolidations (by decide)).data.size)

set_option maxRecDepth 100000 in
theorem second_stage_state :
    (scalar.map (·.1)).toOption = some ([10], [], [(FAR_FUTURE_EPOCH, 0, 2)]) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem second_stage_exceeds : (scalar.map (·.2)).toOption = some (10, 2, 0) := by
  decide +kernel

#print axioms first_stage
#print axioms second_stage_state
#print axioms second_stage_exceeds
