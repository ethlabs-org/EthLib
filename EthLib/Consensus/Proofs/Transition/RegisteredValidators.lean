module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.RegisteredEligible
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Registered validators before the PQ fork

From genesis through Heze, every registered validator has execution credentials and no exit.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}

/-- From genesis, a validator with no assigned exit cannot withdraw and has not been slashed. -/
theorem Run.unassignedExit {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : Nat} {v : Validator} (found : x.state.validators.data[i]? = some v)
    (unassigned : v.exitEpoch = FAR_FUTURE_EPOCH) :
    v.withdrawableEpoch = FAR_FUTURE_EPOCH ∧ v.slashed = false := by
  refine ⟨run.withdrawable_far_of_exit_far genesis v (Array.mem_of_getElem? found) unassigned, ?_⟩
  cases flag : v.slashed with
    | false => rfl
    | true => exact (run_slashed_exit_assigned run genesis caps delay i v found flag unassigned).elim

/-- A registered validator is unslashed even if it has not activated. -/
theorem Run.registeredValidator {g : ForkedBeaconState preset} {pre : BeaconState preset .hegota}
    {checks : SignatureChecks} (run : Run config checks g ⟨.hegota, pre⟩)
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (r : ValidatorPQRegistration) (mem : r ∈ (pre.validatorPqRegistrations (by decide)).data) :
    ∃ v, pre.validators.data[r.validatorIndex.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      v.slashed = false ∧ hasExecutionWithdrawalCredential v = true := by
  obtain ⟨v, found, stays, compound⟩ :=
    (run.registeredEligible genesis (Nat.le_refl _)
      (show Fork.hegota < .izar by decide)).eligible r mem
  exact ⟨v, found, stays, (run.unassignedExit genesis caps delay found stays).2, compound⟩

/-- Every compounding validator in a reachable Heze state is within the Electra cap. -/
theorem Run.heze_compounding_balance_le {g : ForkedBeaconState preset}
    {pre : BeaconState preset .hegota} {checks : SignatureChecks}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) {v : Validator} (mem : v ∈ pre.validators.data)
    (compound : hasCompoundingWithdrawalCredential v = true) :
    v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  -- Genesis caps each balance, so it is within its bound; before PQ the bound is the cap.
  have bound :=
    (Internal.CapStep.run run caps
      fun _ late => absurd late (by show ¬Fork.izar ≤ Fork.hegota; decide)).1.capped
    (fun izar => absurd (genesis.phase0 ▸ izar) (by decide))
    (fun u member => UInt64.le_trans (genesis.effectiveBalance_capped u member)
      (withdrawalMaxEffectiveBalance_le_capBoundAt fun izar =>
        absurd (genesis.phase0 ▸ izar) (by decide))) v mem
  rw [capBoundAt_of_lt_izar (show Fork.hegota < .izar by decide)] at bound
  simpa [withdrawalMaxEffectiveBalance, show Fork.pectra ≤ .hegota by decide,
    show ¬Fork.izar ≤ .hegota by decide, getMaxEffectiveBalance, compound] using bound

/-- Registrations retain their validator guarantees between the slot advance and fork upgrade. -/
theorem Run.registeredValidator_afterSlot {g : ForkedBeaconState preset}
    {pre next : BeaconState preset .hegota} {checks : SignatureChecks}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (slot : advanceSlot config checks pre = .ok next) (r : ValidatorPQRegistration)
    (mem : r ∈ (next.validatorPqRegistrations (by decide)).data) :
    ∃ v, next.validators.data[r.validatorIndex.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      v.slashed = false ∧ hasExecutionWithdrawalCredential v = true ∧
      v.effectiveBalance ≤ getMaxEffectiveBalance preset v ∧
      v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  obtain ⟨v, found, stays, compound⟩ := (advanceSlot_registeredEligible slot
    (run.registeredEligible genesis (Nat.le_refl _)
      (show Fork.hegota < .izar by decide))).eligible r mem
  have kept := (Internal.CapStep.run run caps).1.trans
    (Internal.CapStep.slot slot).1
  have bound := kept.capped
    (fun u member => UInt64.le_trans (genesis.effectiveBalance_capped u member)
      (withdrawalMaxEffectiveBalance_le_capBoundAt u)) v (Array.mem_of_getElem? found)
  rw [capBoundAt_of_lt_pq (show Fork.hegota < .pq by decide)] at bound
  -- With compounding credentials the cap is `MAX_EFFECTIVE_BALANCE_ELECTRA`.
  --
  -- With `0x01` credentials it is `MIN_ACTIVATION_BALANCE`, which is at most that.
  have exact : v.effectiveBalance ≤ getMaxEffectiveBalance preset v := by
    simpa [withdrawalMaxEffectiveBalance, show Fork.pectra ≤ .hegota by decide,
      show ¬Fork.pq ≤ .hegota by decide] using bound
  refine ⟨v, found, stays, ?_, compound, exact, ?_⟩
  · cases flag : v.slashed with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, _, initialized⟩ := genesis
      have clean := initializeBeaconStateFromEth1_unslashed initialized
      cases old : g.state.validators.data[r.validatorIndex.toNat]? with
      | none =>
        exact (kept.appended delay _ v (Array.getElem?_eq_none_iff.mp old) found flag stays).elim
      | some w => exact (((kept.withdrawal _ w v old found).2 delay
          (clean _ (Array.mem_of_getElem? old)) flag).1 stays).elim
  · unfold getMaxEffectiveBalance at exact
    split at exact
    · exact exact
    · exact UInt64.le_trans exact caps.compounding

end EthLib.Consensus
