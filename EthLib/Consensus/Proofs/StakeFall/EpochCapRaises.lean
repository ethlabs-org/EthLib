module

public import EthLib.Consensus.Proofs.StakeFall.CapRaises
public import EthLib.Consensus.Proofs.StakeFall.Opening
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.StoredBound

/-!
# Proofs: a run from Izar moves no stored maximum

Only a deposit writes a stored maximum from Izar, and it adds a validator at a new position.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **A run from Izar keeps the stored maximum at every position of its first registry.** -/
theorem _root_.EthLib.Consensus.Run.capAt_eq_of_izar {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (izar : .izar ≤ x.fork) {i : ℕ}
    (inside : i < x.state.validators.data.size) : capAt y i = capAt x i := by
  have found := Array.getElem?_eq_getElem inside
  obtain ⟨w, read, same⟩ := run.maxEffectiveBalance_eq izar found
  have late : .izar ≤ y.fork := Nat.le_trans izar (fork_le_of_chainSteps run.chainSteps)
  simp [capAt, read, found, withdrawalMaxEffectiveBalance, izar, late, same]

end EthLib.Consensus.StakeFall
