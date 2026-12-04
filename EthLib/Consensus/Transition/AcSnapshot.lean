module

public import EthLib.Base.Uint64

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

/-- Seat indices below this boundary use the new snapshot. -/
def snapshotBoundaryIndex (cycleLength : {n : UInt64 // 2 ≤ n})
    (dynasty committeeSize : UInt64) : UInt64 :=
  -- The product fits because the cycle offset is smaller than the cycle length.
  (dynasty % cycleLength.val) * (committeeSize / cycleLength.val)

/-- Count the seats retained from the old draw and those taken from the new draw.

Each occurrence is a seat, even when two draws give the same index.
-/
def countSnapshotSeats (cycleLength : {n : UInt64 // 2 ≤ n}) (dynasty committeeSize : UInt64)
    (oldIndices newIndices : List UInt64) : Nat :=
  let boundary := snapshotBoundaryIndex cycleLength dynasty committeeSize
  oldIndices.countP (· ≥ boundary) + newIndices.countP (· < boundary)

/-- Choose the newest eligible logical snapshot number for a proposer's epoch.

Finality must pass the seed epoch, and the proposer must wait eight epochs from the seed.

If neither newer snapshot qualifies, the cycle's own snapshot supplies the proposer.
-/
def getProposerSnapshotNumber (cycleLength : {n : UInt64 // 2 ≤ n})
    (dynasty epoch finalizedEpoch : UInt64) (seedEpochs : Vector UInt64 3) :
    Except Base.ArithError UInt64 := do
  let cycle := dynasty / cycleLength.val
  let eligible (number : UInt64) : Except Base.ArithError Bool := do
    let seed := seedEpochs[Fin.ofNat 3 number.toNat]
    -- Check finality first: an unfinalized seed never needs a delay calculation.
    if finalizedEpoch ≤ seed then return false
    return epoch ≥ (← Base.Uint64.addChecked seed 8)
  -- The cycle length is at least two, so adding two to the quotient cannot overflow.
  if isLastAcSnapshotDynasty cycleLength dynasty then
    if ← eligible (cycle + 2) then return cycle + 2
  if ← eligible (cycle + 1) then return cycle + 1
  return cycle

end EthLib.Consensus
