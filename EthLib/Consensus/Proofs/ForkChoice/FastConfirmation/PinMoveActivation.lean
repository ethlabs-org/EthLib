module

public import EthLib.Consensus.Proofs.Transition.BlockCredits
public import EthLib.Consensus.Proofs.Transition.BlockLedger
public import EthLib.Consensus.Proofs.Transition.RunAttestingSets
public import EthLib.Consensus.Proofs.Transition.EffectiveRise
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.CoreEntryProgress
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import all EthLib.Consensus.Proofs.Transition.BlockLedger

/-!
# When a validator that joins after a state can become active

The registry updates give an activation only after the seed lookahead.

So a validator that joins after `fin` is not active, and not slashable, in the window.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base Uint64 BlockLedger

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- Each validator from position `n` on has its activation after epoch `E`. -/
def JoinsAfter (n E : ℕ) (s : BeaconState preset fork) : Prop :=
  ∀ (i : ℕ) w, n ≤ i → s.validators.data[i]? = some w → E < w.activationEpoch.toNat

private theorem JoinsAfter.of_data {n E : ℕ} {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data) (holds : JoinsAfter n E s) :
    JoinsAfter n E t := fun i w above found => holds i w above (by rw [← same]; exact found)

private theorem JoinsAfter.of_lives {n E : ℕ} (small : E < FAR_FUTURE_EPOCH.toNat)
    {s t : BeaconState preset fork} (lives : Lives s t) (holds : JoinsAfter n E s) :
    JoinsAfter n E t := by
  intro i w above found
  cases read : s.validators.data[i]? with
  | none => rw [lives.fresh i w read found]; exact small
  | some old => rw [(lives.later i old w read found).activation]; exact holds i old above read

private theorem JoinsAfter.set {n E position : ℕ} {s t : BeaconState preset fork} {v : Validator}
    (set : s.setValidatorAt position v = .ok t) (late : n ≤ position → E < v.activationEpoch.toNat)
    (holds : JoinsAfter n E s) : JoinsAfter n E t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro i w above found
  simp only [BeaconState.putValidator,
    Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set] at found
  split at found
  · rename_i same
    subst same
    cases found
    exact late above
  · exact holds i w above found

/-- The registry updates keep such activations late. -/
private theorem JoinsAfter.registry {n E : ℕ} (electra : .pectra ≤ fork)
    (small : E < FAR_FUTURE_EPOCH.toNat) {s t : BeaconState preset fork}
    (far : E ≤ (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    (ok : processRegistryUpdates config s = .ok t) (holds : JoinsAfter n E s) :
    JoinsAfter n E t := by
  refine processRegistryUpdates_invariant_of_electra electra (JoinsAfter n E)
    (fun activation activationOk m index next before ok => ?_) holds ok
  have value := (computeActivationExitEpoch_ok_iff.mp activationOk).2
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, ok⟩ := ok
  have old : n ≤ index → E < validator.activationEpoch.toNat := fun above => by
    refine before index validator above ?_
    exact getValidatorAt_eq_ok_iff.mp found
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact before.set set old
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact before.of_lives small (lives_initiateValidatorExit exited)
  split at ok
  · exact before.set (liftAccessor_ok.mp ok) fun _ => by rw [value]; omega
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ before

/-- A new validator of a deposit has no activation. -/
private theorem JoinsAfter.deposit {n E : ℕ} (small : E < FAR_FUTURE_EPOCH.toNat)
    {s t : BeaconState preset fork} {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks s deposit = .ok t) (holds : JoinsAfter n E s) :
    JoinsAfter n E t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨-, added, addedOk, outcome⟩
  · exact holds
  · exact holds.of_data (congrArg (·.data) (increaseBalance_validators raised))
  have pushed := addValidatorToRegistry_validators_eq_push addedOk
  have here : JoinsAfter n E added := by
    intro i w above found
    rw [pushed, Array.getElem?_push] at found
    split at found
    · cases found
      exact small
    · exact holds i w above found
  rcases outcome with rfl | ⟨index, validator, _, -, -, read, -, set⟩
  · exact here
  · rw [setValidator_eq_setValidatorAt] at set
    exact here.set set fun above => here _ validator above (getValidator_eq_ok_iff.mp read)

/-- An epoch keeps such activations late. -/
private theorem JoinsAfter.epoch {n E : ℕ} (pq : .pq ≤ fork)
    (small : E < FAR_FUTURE_EPOCH.toNat) {s t : BeaconState preset fork}
    (far : E ≤ (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    (ok : processEpoch config checks s = .ok t) (holds : JoinsAfter n E s) :
    JoinsAfter n E t := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  refine ((processEpoch_trace ok).transport (fun a b : BeaconState preset fork =>
      b.slot = a.slot ∧ (E ≤ (getCurrentEpoch a).toNat + preset.MAX_SEED_LOOKAHEAD.toNat →
        JoinsAfter n E a → JoinsAfter n E b))
    (fun _ => ⟨rfl, fun _ => id⟩) (fun one two => ⟨two.1.trans one.1, fun far holds =>
      two.2 (by simpa only [getCurrentEpoch, one.1] using far) (one.2 far holds)⟩) ?_).2 far holds
  intro k _ a b step
  have edge := EpochStage.action_cases.mp step
  refine ⟨edge.slot_eq, fun far holds => ?_⟩
  cases k
  case registry => exact holds.registry electra small far edge
  case pendingDeposits =>
    have computed : processPendingDeposits config checks a electra = .ok b := by
      simpa [EpochStage.action, electra, processPendingDepositsAtFork] using step
    exact processPendingDeposits_of (fun x y => JoinsAfter n E x → JoinsAfter n E y)
      (fun _ => id) (fun one two => two ∘ one) (fun ok holds => holds.deposit small ok)
      (fun _ _ _ holds => holds.of_data rfl) computed holds
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (JoinsAfter n E)
      (fun index _ _ before ok => ?_) holds edge
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨validator, found, _, _, _, _, set⟩ := ok
    exact before.set set fun above =>
      before _ validator above (getValidatorAt_eq_ok_iff.mp found)
  case pendingConsolidations =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at edge
    split at edge
    · cases edge
    split at edge
    · cases edge
    rename_i passed
    cases edge
    exact holds.of_data (congrArg (·.data) (passConsolidations_gain passed).1)
  all_goals
    exact holds.of_data
      (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))

/-- **From PQ, a validator that joins during a run is not active within the seed lookahead.** -/
theorem joins_after {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g x) (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (seedRoom : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {E : ℕ} (low : E ≤ (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    (small : E < FAR_FUTURE_EPOCH.toNat) :
    JoinsAfter x.state.validators.data.size E y.state := by
  induction run with
  | nil =>
    intro i w above found
    have := (Array.getElem?_eq_some_iff.mp found).1
    omega
  | @snoc m z pre step ih =>
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have fm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have reach := history.append pre
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, lives,
          -⟩ :=
        BlockCredits.block_balances
          (AttestingSetsWellFormed.of_run_of_lt seedRoom reach (by rw [genesis.phase0]; decide))
          (reach.invariant genesis.invariant).balancesMatch blockRun.processedOk
      exact ih.of_lives small lives
    | slot ok =>
      obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq pqM ok
      obtain ⟨run, rfl⟩ := advanceSlot_steps afterOk
      obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
      have cached : JoinsAfter x.state.validators.data.size E run.cached := by
        rw [cachedEq]
        exact ih
      suffices epoched : JoinsAfter x.state.validators.data.size E run.epoched from epoched
      rcases processEpochIfLastSlot_cases run.epochedOk with ⟨-, epochOk⟩ | ⟨-, same⟩
      · refine cached.epoch pqM small ?_ epochOk
        have same : getCurrentEpoch run.cached = getCurrentEpoch m.state := by rw [cachedEq]; rfl
        rw [same]
        omega
      · rw [same]
        exact cached

end EthLib.Consensus.PinMove
