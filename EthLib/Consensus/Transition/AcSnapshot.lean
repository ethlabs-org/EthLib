module

/-!
# `Consensus.Transition.AcSnapshot`

An available-chain snapshot cycle has at least two dynasties.

During the last dynasty the transition captures the snapshot two logical numbers ahead.

It stores the capture in a ring of three snapshots.
-/

@[expose] public section

namespace EthLib.Consensus

/-- Whether a dynasty is the last in its snapshot cycle. -/
def isLastAcSnapshotDynasty (cycleLength : {n : UInt64 // 2 ≤ n}) (dynasty : UInt64) : Bool :=
  dynasty % cycleLength.val == cycleLength.val - 1

/-- The position in the three-entry snapshot ring for the next capture. -/
def computeNextAcSnapshotIndex (cycleLength : {n : UInt64 // 2 ≤ n}) (dynasty : UInt64) : Fin 3 :=
  -- The quotient is the current logical snapshot number.
  Fin.ofNat 3 (dynasty.toNat / cycleLength.val.toNat + 2)

end EthLib.Consensus
