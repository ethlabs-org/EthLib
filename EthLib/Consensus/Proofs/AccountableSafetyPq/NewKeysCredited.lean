module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
public import EthLib.Consensus.Proofs.StakeFall.Ledger

/-!
# K1: a key created after `x` counts at most its credits

`joining_growth_from_admission` bounds the effective balance of a key created after `x`.

The bound is the balance increases along the run's balance path.

From PQ each step's increases are within its recorded credits (`slot_level`, `block_level`).

So the effective balance is within the replay's credits: `NewKeysCredited`.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From PQ, the balance increases along one step's path are within its recorded credits.**

A slot's path passes its state before the upgrades, which from PQ is its output. -/
theorem Step.pathCredits_le_credits {m n : ForkedBeaconState preset}
    (step : Step config checks m n) (pq : .pq ≤ m.fork) {added : List (BalanceEvent preset)}
    (ok : step.balanceEvents = .ok added) (i : Nat) :
    pathCredits i step.balancePath ≤ credits i added := by
  cases step with
  | block engine signed due computed =>
    have level := block_level pq i
      (Step.balanceEvents_block_gloas (Nat.le_trans (by decide) pq) ok)
    simp only [Step.balancePath, pathCredits]
    dsimp only at level ⊢
    omega
  | slot computed =>
    have level := slot_level computed pq i ok
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    have same := processUpgrades_eq_of_pq (forked := ⟨m.fork, advanced⟩) pq upgraded
    subst same
    simp only [Step.balancePath, advancedOk, Except.toOption, pathCredits]
    omega

/-- **From PQ, the balance increases along a run's path are within its recorded credits.**

The events must cover every step of the run. -/
theorem Run.pathCredits_le_credits {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (pq : .pq ≤ x.fork) {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    (i : Nat) :
    pathCredits i run.balancePath ≤ credits i events := by
  induction run generalizing events with
  | nil =>
    cases replayed
    simp [Run.balancePath, pathCredits]
  | @snoc m z pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have epochMZ := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    rw [ite_eq_left (by omega)] at last
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
    obtain ⟨added, addedOk, rfl⟩ := last
    have prior := ih (by omega) earlierOk
    have here := Step.pathCredits_le_credits step forkM addedOk i
    -- The path of the run joins that of its prefix and that of its last step at `m`.
    have joined : pathCredits i (pre.snoc step).balancePath =
        pathCredits i pre.balancePath + pathCredits i step.balancePath := by
      obtain ⟨initial, path⟩ := Run.balancePath_last pre
      cases step with
      | block engine signed due ok =>
        simp only [Run.balancePath, Step.balancePath, path, List.append_assoc,
          List.cons_append, List.nil_append]
        rw [EthLib.Consensus.pathCredits_append]
        simp [pathCredits]
      | slot ok =>
        obtain ⟨next, advanced, _⟩ := bind_ok_iff.mp ok
        simp only [Run.balancePath, Step.balancePath, advanced, Except.toOption,
          path, List.append_assoc, List.cons_append, List.nil_append]
        rw [EthLib.Consensus.pathCredits_append]
        simp [pathCredits]
    rw [joined, credits_append]
    omega

/-- **K1.** A key created after `x` counts at most its credits since `x`.

Its effective balance is at most its balance increases along the run.

`joining_growth_from_admission` gives this bound.

Those increases are within the replay's credits. -/
theorem newKeysCredited (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    NewKeysCredited config checks preset := by
  intro g x y genesis shared tail px _ high _ events _ cover replayed _ j large
  exact (joining_growth_from_admission shared tail genesis delay j large).trans
    (Run.pathCredits_le_credits tail px cover replayed j)

end EthLib.Consensus.DirectSafety
