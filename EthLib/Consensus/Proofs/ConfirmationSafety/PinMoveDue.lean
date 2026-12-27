module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveWindow
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPartialQueue
public import EthLib.Consensus.Proofs.AccountableSafetyPq.PqPartialQueue
import all EthLib.Consensus.Proofs.AccountableSafetyPq.PqPartialQueue
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPartialQueue
import all EthLib.Consensus.Proofs.Transition.EffectiveFall

/-!
# The withdrawals that a window can pay a validator

A partial withdrawal waits for the withdrawal delay, which is longer than the window.

So the blocks of the window pay only entries that the finalized state already holds.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- What the blocks of a step take from validator `i` without a slashing. -/
def stepPaid (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  match step with
  | .slot _ => 0
  | .block (fork := _fork) engine signed due ok =>
    stepLoss i (Step.block (checks := checks) engine signed due ok)

/-- The losses of a step are its missed votes and its withdrawals. -/
theorem stepMissed_add_stepPaid (i : ℕ) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) : stepMissed i step + stepPaid i step = stepLoss i step := by
  cases step <;> simp [stepMissed, stepPaid]

/-- From PQ, a block takes only queued partial withdrawals from a validator, slashings aside. -/
private theorem stepPaid_eq (i : ℕ) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (pq : .pq ≤ x.fork) :
    stepPaid i step = stepQueuePaid step (UInt64.ofNat i) := by
  cases step with
  | slot => rfl
  | block engine signed due ok =>
    rename_i f s t
    obtain ⟨events, eventsOk⟩ :=
      (Step.block engine signed due ok : Step config checks _ _).balanceEvents_ok_any_fork
    have same : stepEvents (Step.block (checks := checks) engine signed due ok) = events := by
      simp [stepEvents, eventsOk]
    have replayed := Step.balanceEvents_block_gloas (Nat.le_trans (by decide) pq) eventsOk
    obtain ⟨parented, headed, parentOk, headerOk, partials⟩ := gloasBlock_partials_pq pq replayed
    have free := Step.block_balanceEvents_no_penalties eventsOk
    -- Without the slashings, the events charge only their partial withdrawals.
    have charge : ∀ events : List (BalanceEvent preset),
        (∀ e ∈ events, e.source ≠ .penalties ∧ e.source ≠ .inactivity) →
        charged i (events.filter fun e => decide (e.source ≠ .slashings)) =
          StakeFall.partials i events := by
      intro events
      induction events with
      | nil => exact fun _ => rfl
      | cons e rest ih =>
        intro free
        have here := free e (.head _)
        have ih := ih fun e member => free e (.tail _ member)
        rw [StakeFall.partials, List.map_cons, List.sum_cons, ← StakeFall.partials, ← ih]
        by_cases slashing : e.source = .slashings
        · rw [List.filter_cons_of_neg (by simp [slashing])]
          simp [partialPaid, slashing]
        · rw [List.filter_cons_of_pos (by simp [slashing])]
          simp [charged, penaltyFall, slashing, here.1, here.2]
    simp only [stepPaid, stepLoss, same, charge events free, partials i, stepQueuePaid]
    have electra : .pectra ≤ f := Nat.le_trans (by decide) pq
    have gloas : .glamsterdam ≤ f := Nat.le_trans (by decide) pq
    have read : withdrawalState (config := config) (checks := checks) s signed.message =
        .ok headed := by
      simp only [withdrawalState, gloas, ↓reduceDIte, parentOk, headerOk, bind, Except.bind]
    simp only [blockQueuePaid, queuePaidOf, electra, ↓reduceDIte, read, Except.map,
      Except.toOption, Option.getD_some]

/-- **The blocks up to the call's epoch take from a validator at most what is due by then.** -/
theorem paid_le_due {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
    {history : Run config checks g ⟨.pq, fin⟩} (setup : Setup history state)
    {y : ForkedBeaconState preset} (run : Run config checks ⟨.pq, fin⟩ y)
    (early : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch state).toNat) {i : ℕ}
    (small : i < 2 ^ 64) : runSum (stepPaid i) run ≤ pinDueByCall state fin i := by
  have same : ∀ {z : ForkedBeaconState preset} (run : Run config checks ⟨.pq, fin⟩ z),
      runSum (stepPaid i) run = run.pinPartialPaid (UInt64.ofNat i) := by
    intro z run
    unfold Run.pinPartialPaid
    induction run with
    | nil => rfl
    | snoc pre step ih =>
      simp only [runSum, runQueuePaid, ih, stepPaid_eq i step (Setup.pq pre)]
  have shallow := setup.shallow
  have delay := setup.delayReach
  rw [same]
  refine (run.pinPartialPaid_le_due_of_pq (Nat.le_refl _) (getCurrentEpoch state).toNat
    (by dsimp only; omega) early (UInt64.ofNat i)).trans (le_of_eq ?_)
  have electra : Fork.pectra ≤ Fork.pq := by decide
  simp only [PinPartialQueue.dueAmount, pinDueByCall, electra, ↓reduceDIte]
  congr 3
  funext w
  have index : w.validatorIndex = UInt64.ofNat i ↔ w.validatorIndex.toNat = i := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' small]
  simp [index, UInt64.le_iff_toNat_le]

end EthLib.Consensus.PinMove
