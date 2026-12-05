module

public import EthLib.Base.Uint64

/-!
# `Consensus.Transition.Height`

A justified predecessor restricts when a quorum can justify the current height.
-/

@[expose] public section

namespace EthLib.Consensus

/-- Whether the justified height is nonzero and immediately precedes the target height. -/
def isPreviousHeightJustified (justifiedHeight targetHeight : UInt64) :
    Except Base.ArithError Bool := do
  if justifiedHeight == 0 then return false
  return (← Base.Uint64.addChecked justifiedHeight 1) == targetHeight

end EthLib.Consensus
