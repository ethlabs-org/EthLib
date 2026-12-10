module

public import EthLib.Consensus.Proofs.Transition.ActiveKept

/-! # Active validator membership at recent epochs -/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- At every fork, a slot keeps active index membership at each epoch both states see as recent.

At an epoch boundary the shared interval contains only the epoch just ended. -/
theorem forkActiveAt_advanceSlot
    (computed : advanceSlot config checks state = .ok after) {epoch : Epoch}
    (_low : getPreviousEpoch after ≤ epoch) (high : epoch ≤ getCurrentEpoch state) :
    ForkActiveAt epoch state after := by
  -- The active-index test is ordinary activity, which the slot keeps up to the fixed epoch.
  intro position
  have same := activeKept_advanceSlot computed epoch
    (UInt64.le_trans high (getCurrentEpoch_le_activityFixedEpoch state)) position
  simp only [isActiveAt] at same
  simpa only [isActiveAtFork, isActiveValidatorAtFork] using same

end EthLib.Consensus
