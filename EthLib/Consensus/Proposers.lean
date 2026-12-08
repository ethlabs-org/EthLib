module

public import EthLib.Consensus.PayloadTimeliness
public import EthLib.Consensus.Reserve

/-!
# `Consensus.Proposers`

From Fulu: the proposers of every slot of an epoch, and the lookahead of proposers in the state.

The state keeps the proposers of the current epoch and of the epochs of the seed lookahead.

At each epoch boundary the lookahead moves by one epoch, and its last epoch is computed anew.

The proposer of a slot is drawn from the candidates with a seed of its slot.

The draw walks the candidates in shuffled order, each with a chance that grows with its balance.

From Gloas the draw is a balance-weighted selection of one candidate, on the same random bytes.

From Gloas a slashed validator is not a candidate.

From PQ a registered validator of the reserve is also a candidate.

A 64-bit overflow, or a slot with no candidate, is an error.

[EIP-7917] adds the lookahead, and [EIP-8045] drops slashed proposers.

[EIP-7917]: https://eips.ethereum.org/EIPS/eip-7917#specification
[EIP-8045]: https://eips.ethereum.org/EIPS/eip-8045#specification
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- The seed of the proposer draw of a slot: the hash of the epoch's seed and the slot. -/
def proposerSlotSeed (seed : Bytes32) (slot : Slot) : Bytes32 :=
  -- `SHA-256(seed || s as 8 bytes, little-endian)`, for the slot `s`, as EIP-7917 specifies.
  Cryptography.Hash.Sha256.hash32 ⟨seed.toArray ++ (ByteOrder.toLE 8 slot.toNat).toArray⟩

/-- The proposer of a slot, drawn from candidates with the seed of the slot.

Before Gloas it is the proposer draw; from Gloas, a balance-weighted selection of one. -/
def computeSlotProposer (state : BeaconState preset fork) (indices : Array ValidatorIndex)
    (seed : Bytes32) : Except AccessorError ValidatorIndex := do
  -- From Gloas, one candidate of a shuffled balance-weighted selection, as EIP-7732 specifies.
  if .glamsterdam ≤ fork then
    let selected ← computeBalanceWeightedSelection state indices seed 1 true
    return selected[0]
  -- Before Gloas, the proposer draw.
  else computeProposerIndex state indices seed

/-- The proposers of the slots of an epoch, drawn from candidates with a seed of the epoch. -/
def computeProposerIndices (state : BeaconState preset fork) (epoch : Epoch) (seed : Bytes32)
    (indices : Array ValidatorIndex) :
    Except AccessorError (Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat) := do
  -- Slot `s = e * SLOTS_PER_EPOCH + j` for each `j < SLOTS_PER_EPOCH`, for the epoch `e`.
  --
  -- Its proposer is drawn with the seed of the slot, as EIP-7917 specifies.
  let start ← liftArith (computeStartSlotAtEpoch preset epoch)
  (Vector.range _).mapM fun offset => do
    let slot ← liftArith (addChecked start offset.toUInt64)
    computeSlotProposer state indices (proposerSlotSeed seed slot)

/-- The candidates to propose among the active validators of an epoch, unslashed from Gloas. -/
def proposerCandidates (state : BeaconState preset fork) (active : Array ValidatorIndex) :
    Array ValidatorIndex :=
  -- From Gloas the slashed validators are not candidates, as EIP-8045 specifies.
  if .glamsterdam ≤ fork then
    active.filter fun index =>
      match state.validators.data[index.toNat]? with
      | some validator => !validator.slashed
      | none => true
  else active

/-- From PQ: the candidates to propose in an epoch, in registry order, with `PQ_FORK_EPOCH`.

A candidate is unslashed, and active or a registered validator of the reserve.

This is the candidate list of PQ `get_beacon_proposer_indices` at spec [664da33b8] and [904f6fdda].

An index of `2^64` or more is an error.

[664da33b8]: https://github.com/ethlabs-org/consensus-specs/blob/664da33b8f4a954519628f110edc2b7aeb1ffb28/specs/_features/pq/beacon-chain.md#modified-get_beacon_proposer_indices
[904f6fdda]: https://github.com/ethlabs-org/consensus-specs/blob/904f6fddaca4cc42827d7486c43f2fd28b0ff933/specs/_features/pq/beacon-chain.md#modified-get_beacon_proposer_indices
-/
def pqProposerCandidates (pqForkEpoch : Epoch) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (epoch : Epoch) : Except AccessorError (Array ValidatorIndex) := do
  -- The indices that a validator PQ registration names.
  let registered := (state.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data.foldl
    (fun (indices : Std.TreeSet Nat) r => indices.insert r.validatorIndex.toNat) {}
  let candidates := state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    -- An unslashed validator, active at the epoch, or in the reserve with a registered key.
    if !validator.slashed && (isActiveValidatorAtFork fork validator epoch ||
        (isReserveValidator pqForkEpoch validator epoch && registered.contains index))
    then some index else none
  return (← liftArith (candidates.mapM ofNatChecked)).toArray

/-- The proposers of the slots of an epoch, with `PQ_FORK_EPOCH` for the PQ candidates.

From PQ the candidates also include the registered validators of the reserve. -/
def getBeaconProposerIndices (pqForkEpoch : Epoch) (state : BeaconState preset fork)
    (epoch : Epoch) :
    Except AccessorError (Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat) := do
  -- From PQ the candidates are the active and the registered reserve validators, unslashed.
  if pq : .pq ≤ fork then
    let candidates ← pqProposerCandidates pqForkEpoch state pq epoch
    let seed ← getSeed state epoch DOMAIN_BEACON_PROPOSER
    return ← computeProposerIndices state epoch seed candidates
  -- Before PQ, the candidates among the active validators of the epoch, and its seed.
  let active ← getActiveValidatorIndicesChecked state epoch
  let seed ← getSeed state epoch DOMAIN_BEACON_PROPOSER
  computeProposerIndices state epoch seed (proposerCandidates state active.toArray)

/-- From Fulu: the proposers of the current epoch and of each epoch of the seed lookahead.

An epoch past `2^64 - 1` is an error. -/
def initializeProposerLookahead (pqForkEpoch : Epoch) (state : BeaconState preset fork) :
    Except AccessorError
    (Vector ValidatorIndex
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)) := do
  -- The proposers of epochs `e` to `e + MIN_SEED_LOOKAHEAD` in turn, for the epoch `e`.
  --
  -- EIP-7917 specifies that lookahead.
  let epochs ← (Vector.range (preset.MIN_SEED_LOOKAHEAD.toNat + 1)).mapM fun offset => do
    let epoch ← liftArith (addChecked (getCurrentEpoch state) offset.toUInt64)
    getBeaconProposerIndices pqForkEpoch state epoch
  return epochs.flatten

/-- The state with its lookahead of proposers moved by one epoch, as [EIP-7917] specifies.

[EIP-7917]: https://eips.ethereum.org/EIPS/eip-7917#specification
-/
def processProposerLookahead (pqForkEpoch : Epoch) (state : BeaconState preset fork)
    (fulu : .fusaka ≤ fork) :
    Except AccessorError (BeaconState preset fork) := do
  let lookahead := state.proposerLookahead fulu
  let perEpoch := preset.SLOTS_PER_EPOCH.toNat
  -- The proposers of epoch `e + MIN_SEED_LOOKAHEAD + 1`, for the current epoch `e`.
  let epoch ← liftArith do
    addChecked (← addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD) 1
  let last ← getBeaconProposerIndices pqForkEpoch state epoch
  -- The lookahead drops its first `SLOTS_PER_EPOCH` entries, and those proposers join its end.
  let moved := Vector.ofFn fun (position : Fin _) =>
    if kept : position.val + perEpoch < lookahead.size then lookahead[position.val + perEpoch]
    else last[position.val + perEpoch - lookahead.size]'(by
      have := position.isLt
      simp only [Vector.size] at kept ⊢
      omega)
  return { state with proposerLookahead := fun _ => moved }

end EthLib.Consensus
