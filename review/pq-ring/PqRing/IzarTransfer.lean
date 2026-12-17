import PqRing.RegistrationKeysControl
import EthLib.Consensus.Transition.ForkBoundary
import Std.Data.TreeSet.Lemmas

/-!
# A constructed Heze input to the Izar transfer pass

See `specs/izar/fork.md` at d0829cea3dc0a2ac02e7121f5177ec75c961242f.
The model still runs this pass inside `upgradeToPq`, before the PQ draws.
The two requests run here. The queue, slot change and finalization are supplied by hand.
This example checks neither a run from genesis nor the later draws.
-/

namespace EthLib.Consensus.IzarTransfer

open Base RegistrationKeysControl

abbrev State := BeaconState Preset.minimal .hegota

/-- Source 2 has exited and is still in the queue. Source 1 has not exited. -/
def before : State :=
  { heze with
    slot := 32
    validators := .ofData #[target, sourceA, { sourceB with exitEpoch := 9, withdrawableEpoch := 265 }]
      (fun h => absurd h (by decide))
    pendingConsolidations := fun _ => ⟨#[⟨2, 0⟩], fun h => absurd h (by decide)⟩
    validatorPqRegistrations := fun _ => ⟨#[]⟩ }

def self : ValidatorPQRegistrationRequest := ⟨address, target.pubkey, keyData, target.pubkey, 100⟩

def writes : Except TransitionError State := do
  let first ← processValidatorPqRegistrationRequest before hezeFork self
  processValidatorPqRegistrationRequest first hezeFork (requestOf sourceA)

def pre : State :=
  { writes.toOption.get (by decide +kernel) with
    slot := 80, finalizedCheckpoint := ⟨6, Vector.replicate 32 0⟩ }

theorem registered : RegisteredValidatorsEligible pre hezeFork ∧
    PqRegistrationsDistinct pre hezeFork ∧ owners pre = [0, 1] := by
  refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
  intro r stored
  refine ⟨pre.validators.data[r.validatorIndex.toNat]?.getD target, ?_⟩
  revert r
  decide +kernel

private theorem kept : upgradeValidatorRegistrations (removeUnfinalizedRegistrations pre) =
    #[⟨0, 0, keyData, 100, 32⟩] := by
  simp only [upgradeValidatorRegistrations, nonLegacyRegistrations, Std.TreeSet.contains_ofList]
  decide +kernel

/-- Registration 1 moves 32 ETH first. Only 4 ETH of queued source 2 fits after that. -/
theorem transfer :
    getConsolidationTargets (removeUnfinalizedRegistrations pre) = [(1, 0), (2, 0)] ∧
    pre.balances.data = #[64000000000, 32000000000, 32000000000] ∧
    (match processValidatorPqRegistrations (removeUnfinalizedRegistrations pre) with
      | .error _ => false
      | .ok (m, caps) =>
        caps.get? 0 == some 100000000000 &&
        m.balances.data == #[100000000000, 0, 28000000000] &&
        m.validators.data.map (·.effectiveBalance) == #[100000000000, 0, 28000000000] &&
        m.validators.data.map (·.withdrawalCredentials) == pre.validators.data.map (·.withdrawalCredentials)) = true := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  unfold processValidatorPqRegistrations upgradeCredentials
  rw [kept]
  decide +kernel

/-- A 32 ETH self-registration with execution credentials still records a threshold. -/
theorem execution_threshold :
    (match upgradeCredentialsStep (pre, ∅) ⟨1, 1, keyData, 32, 32⟩ with
      | .ok (m, caps) => (caps.get? 1, m.validators.data[1]?.map (·.withdrawalCredentials))
      | .error _ => (none, none)) = (some 32000000000, some sourceA.withdrawalCredentials) := by
  decide +kernel

#print axioms transfer
#print axioms registered
#print axioms execution_threshold

end EthLib.Consensus.IzarTransfer
