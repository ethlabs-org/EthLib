module

public import EthLib.Base.Uint64
public import EthLib.Consensus.Accessors
public import EthLib.Consensus.Containers.AcSnapshot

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

/-- Capture one weight per validator, in registry order.

Inactive or slashed validators retain their position with weight zero.
-/
def getAcWeights (preset : Preset) (validators : Array Validator) (epoch : Epoch) :
    Except AccessorError (AcWeights preset) := do
  let weights ← validators.mapM fun v => do
    if !isActiveValidator v epoch || v.slashed then return (0 : UInt16)
    let w ← (Base.Uint64.divChecked v.effectiveBalance preset.EFFECTIVE_BALANCE_INCREMENT).mapError
      AccessorError.arith
    -- Narrow only after checking that the increment count fits in a snapshot weight.
    if w.toNat ≥ UInt16.size then throw (.arith .overflow)
    return w.toUInt16
  if h : weights.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat then return ⟨weights, h⟩
  throw (.ssz (.overLimit preset.VALIDATOR_REGISTRY_LIMIT.toNat weights.size))

/-- Replace the retired ring entry with a capture for the next epoch's seed.

The caller captures on entry to the last dynasty of a cycle.
-/
def updateAcSnapshots (preset : Preset) (cycleLength : {n : UInt64 // 2 ≤ n})
    (dynasty : UInt64) (epoch : Epoch) (validators : Array Validator)
    (snapshots : Vector (AcSnapshot preset) 3) :
    Except AccessorError (Vector (AcSnapshot preset) 3) := do
  let weights ← getAcWeights preset validators epoch
  let seedEpoch ← (Base.Uint64.addChecked epoch 1).mapError AccessorError.arith
  -- The seed stays zero until the end of its seed epoch.
  return snapshots.set (computeNextAcSnapshotIndex cycleLength dynasty)
    ⟨weights, Vector.replicate 32 0, seedEpoch⟩

/-- Seal the next snapshot with its seed epoch's RANDAO mix.

Outside the last dynasty or the seed epoch, the ring stays unchanged.
-/
def processAcSnapshotSeedUpdate (preset : Preset) (cycleLength : {n : UInt64 // 2 ≤ n})
    (dynasty : UInt64) (epoch : Epoch) (mixes : Vector Base.Bytes32
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (snapshots : Vector (AcSnapshot preset) 3) :
    Except AccessorError (Vector (AcSnapshot preset) 3) := do
  unless isLastAcSnapshotDynasty cycleLength dynasty do return snapshots
  let index := computeNextAcSnapshotIndex cycleLength dynasty
  let snapshot := snapshots[index]
  unless epoch == snapshot.seedEpoch do return snapshots
  let seed ← readCircular mixes snapshot.seedEpoch
  return snapshots.set index { snapshot with seed }

/-- A dynasty can advance once it contains a finalized block.

At rollover the newer proposer snapshot must be due, and finality must pass the next seed epoch.
-/
def isDynastyReadyToAdvance (preset : Preset) (cycleLength : {n : UInt64 // 2 ≤ n})
    (dynasty finalizedHeight : UInt64) (slot finalizedSlot dynastyStartSlot : Slot)
    (seedEpochs : Vector Epoch 3) : Except Base.ArithError Bool := do
  -- Only a rollover with a finalized block in this dynasty needs to evaluate the delay.
  if finalizedHeight == 0 || finalizedSlot < dynastyStartSlot then return false
  unless isLastAcSnapshotDynasty cycleLength dynasty do return true
  -- The newer proposer snapshot is one ahead. Adding one fits since the divisor is at least two.
  let newer := dynasty / cycleLength.val + 1
  let due ← Base.Uint64.addChecked seedEpochs[Fin.ofNat 3 newer.toNat] 8
  if computeEpochAtSlot preset slot < due then return false
  -- The next capture is two ahead. Its seed epoch must precede the finalized epoch.
  return computeEpochAtSlot preset finalizedSlot > seedEpochs[computeNextAcSnapshotIndex
    cycleLength dynasty]

/-- Advance the dynasty and return its number, previous start slot and new start slot.

The caller checks readiness before taking this step.
-/
def advanceDynasty (dynasty : UInt64) (dynastyStartSlot slot : Slot) :
    Except Base.ArithError (UInt64 × Slot × Slot) := do
  let next ← Base.Uint64.addChecked dynasty 1
  return (next, dynastyStartSlot, slot)

end EthLib.Consensus
