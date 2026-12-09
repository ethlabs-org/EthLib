module

public import EthLib.Consensus.Mutators

/-!
# PQ attesting sets: the core and the orbit

WIP mirror of pq-fast/gloas-min-ring [ff6b25d3e].

The attesting set of an epoch is its core and its orbit. The core is the `CORE_SIZE`
candidates with the largest effective balances: those of the previous core that are still
candidates keep their place, and a candidate that outranks the smallest of them takes it, as long
as the effective balance entering the core stays within the entry budget. The orbit is
`ORBIT_SIZE` of the other candidates, drawn uniformly.

Only the base reward counts all active stake, through `getTotalActiveStake`.

[ff6b25d3e]: https://github.com/ethlabs-org/consensus-specs/blob/ff6b25d3e/specs/_features/pq/beacon-chain.md#new-update_core
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- PQ `get_total_active_stake`, at spec ff6b25d3e (WIP mirror of pq-fast/gloas-min-ring
ff6b25d3e): the total effective balance of every validator active in the current epoch, in the
attesting set or not, and at least one increment.

An active position of `2^64` or more is an overflow. -/
def getTotalActiveStake (state : BeaconState preset fork) : Except AccessorError Gwei := do
  let epoch := getCurrentEpoch state
  let active ← liftArith ((state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if isActiveValidator validator epoch then some index else none).mapM ofNatChecked)
  getTotalBalance state active

/-- The total that the base reward curve reads: from PQ every active validator's stake, as PQ
`get_base_reward_per_increment` at spec ff6b25d3e reads `get_total_active_stake`; before PQ the
total active balance.

The configuration is not read. -/
def getBaseRewardTotal (_config : Config) (state : BeaconState preset fork) :
    Except AccessorError Gwei :=
  if .pq ≤ fork then getTotalActiveStake state else getTotalActiveBalance state

/-- PQ `get_core_entry_churn_limit`, at spec ff6b25d3e: the effective balance that may enter the
core per epoch, half the consolidation churn. -/
def getCoreEntryChurnLimit (config : Config) (state : BeaconState preset fork) :
    Except AccessorError Gwei := do
  return (← getConsolidationChurnLimit config state) / 2

/-- The effective balance of the validator at an index, or an error outside the registry. -/
def effectiveBalanceAt (state : BeaconState preset fork) (index : ValidatorIndex) :
    Except AccessorError Gwei := do
  return (← getValidator state index).effectiveBalance

/-- PQ `get_core_entrants`, at spec ff6b25d3e: the candidates outside the core that are not
exiting, largest effective balance first, the lowest index first on a tie. -/
def getCoreEntrants (state : BeaconState preset fork) (core candidates : List ValidatorIndex) :
    Except AccessorError (List ValidatorIndex) := do
  let entrants ← candidates.filterMapM fun index => do
    if core.contains index then return none
    let validator ← getValidator state index
    return if validator.exitEpoch == FAR_FUTURE_EPOCH then
      some (validator.effectiveBalance, index) else none
  -- `key=lambda index: (-effective_balance, index)`.
  return (entrants.mergeSort fun (b, i) (c, j) => c < b || (b == c && i ≤ j)).map (·.2)

/-- PQ `get_smallest_core_validator_index`, at spec ff6b25d3e: the core validator with the
smallest effective balance, the highest index first on a tie.

Python's `min` of an empty core raises; here it is an error. -/
def getSmallestCoreValidatorIndex (state : BeaconState preset fork) (core : List ValidatorIndex) :
    Except AccessorError ValidatorIndex := do
  let ranked ← core.mapM fun index => return (← effectiveBalanceAt state index, index)
  match ranked with
  | [] => throw .emptyCore
  | first :: rest =>
    -- `key=lambda index: (effective_balance, -index)`.
    return (rest.foldl (fun (b, i) (c, j) => if c < b || (c == b && i < j) then (c, j) else (b, i))
      first).2

/-- PQ `can_enter_core`, at spec ff6b25d3e: the validator takes a free place in the core, or
outranks its smallest validator. The core validator wins a tie. -/
def canEnterCore (config : Config) (state : BeaconState preset fork) (core : List ValidatorIndex)
    (index : ValidatorIndex) : Except AccessorError Bool := do
  if core.length < config.CORE_SIZE.toNat then return true
  let smallest ← getSmallestCoreValidatorIndex state core
  return (← effectiveBalanceAt state smallest) < (← effectiveBalanceAt state index)

/-- PQ `enter_core`, at spec ff6b25d3e: the core with the validator added, in place of its
smallest validator if it is full.

The core is a list without repeats, standing for the spec's set. -/
def enterCore (config : Config) (state : BeaconState preset fork) (core : List ValidatorIndex)
    (index : ValidatorIndex) : Except AccessorError (List ValidatorIndex) := do
  let core ← if config.CORE_SIZE.toNat ≤ core.length then
      pure (core.erase (← getSmallestCoreValidatorIndex state core))
    else pure core
  return core.insert index

/-- The loop of PQ `update_core` over the entrants, from a core and a budget.

It returns the core and the value that `core_entry_balance` takes: the budget kept for an entrant
that waits (`balance > budget`), or 0 when the entrants run out or one cannot outrank the core
(`break`). -/
def admitEntrants (config : Config) (state : BeaconState preset fork) :
    List ValidatorIndex → List ValidatorIndex → Gwei →
      Except AccessorError (List ValidatorIndex × Gwei)
  | core, [], _ => return (core, 0)
  | core, index :: rest, budget => do
    if !(← canEnterCore config state core index) then return (core, 0)
    let balance ← effectiveBalanceAt state index
    -- Keep the budget for the entrant that waits.
    if budget < balance then return (core, budget)
    let core ← enterCore config state core index
    -- `balance ≤ budget`, so the subtraction does not wrap.
    admitEntrants config state core rest (budget - balance)

/-- PQ `update_core`, at spec ff6b25d3e (WIP mirror of pq-fast/gloas-min-ring ff6b25d3e): the
core of an epoch, sorted, and the state with `core_entry_balance` written.

The core is that of the epoch before, less those that are no longer candidates, with the entrants
that outrank its smallest validators, as the entry budget allows. The budget is what waiting
entrants accumulated plus `get_core_entry_churn_limit`. -/
def updateCore (config : Config) (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (epoch : Epoch) (candidates : List ValidatorIndex) :
    Except AccessorError (BeaconState preset fork × List ValidatorIndex) := do
  let previous := (← getAttestingSet state pq (← liftArith (subChecked epoch 1))).core
  -- `set(previous) & set(candidates)`, a list without repeats.
  let core := (previous.data.toList.filter (candidates.contains ·)).eraseDups
  let budget ← liftArith (addChecked (state.coreEntryBalance pq)
    (← getCoreEntryChurnLimit config state))
  let entrants ← getCoreEntrants state core candidates
  let (core, kept) ← admitEntrants config state core entrants budget
  return ({ state with coreEntryBalance := fun _ => kept }, core.mergeSort)

/-- PQ `compute_orbit`, at spec ff6b25d3e (WIP mirror of pq-fast/gloas-min-ring ff6b25d3e):
`ORBIT_SIZE` validators of the pool, drawn uniformly without replacement, sorted.

Draw `i` is `pool[compute_shuffled_index(i, len(pool), seed)]`, with the seed of `DOMAIN_ORBIT`. -/
def computeOrbit (config : Config) (state : BeaconState preset fork) (epoch : Epoch)
    (pool : List ValidatorIndex) : Except AccessorError (List ValidatorIndex) := do
  let seed ← getSeed state epoch DOMAIN_ORBIT
  let size := min config.ORBIT_SIZE.toNat pool.length
  let count ← liftArith (ofNatChecked pool.length)
  let drawn ← (List.range size).mapM fun i => do
    let position ← (computeShuffledIndex preset i.toUInt64 count seed).mapError .shuffle
    match pool[position.toNat]? with
    | some index => pure index
    | none => throw (.indexOutOfRange position)
  return drawn.mergeSort

/-- The parameter invariant `CORE_SIZE + ORBIT_SIZE ≤ ATTESTING_SET_LIMIT`: a full core and a full
orbit fit the SSZ bound of their lists.

The spec states it only in a note of its preset table (pq/beacon-chain.md, Misc, at ff6b25d3e) and
in its configuration tests; no spec function asserts it. `computeAttestingSet` checks each list
against the limit as the SSZ container does. -/
def AttestingSetFits (preset : Preset) (config : Config) : Prop :=
  config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat ≤ preset.ATTESTING_SET_LIMIT.toNat

instance (preset : Preset) (config : Config) : Decidable (AttestingSetFits preset config) := by
  unfold AttestingSetFits
  infer_instance

/-- The mainnet parameters fit: `6144 + 2048 ≤ 16384`. -/
theorem attestingSetFits_mainnet : AttestingSetFits Preset.mainnet Config.mainnet := by decide

/-- The minimal parameters fit: `6144 + 2048 ≤ 16384`. -/
theorem attestingSetFits_minimal : AttestingSetFits Preset.minimal Config.minimal := by decide

/-- A list of validator indices as `AttestingSetIndices`, or `listFull` past
`ATTESTING_SET_LIMIT`, where SSZ raises. -/
def toAttestingSetIndices (indices : List ValidatorIndex) :
    Except AccessorError (AttestingSetIndices preset) :=
  if bound : indices.toArray.size ≤ preset.ATTESTING_SET_LIMIT.toNat then
    .ok ⟨indices.toArray, bound⟩
  else .error (.listFull preset.ATTESTING_SET_LIMIT.toNat)

/-- PQ `compute_attesting_set`, at spec ff6b25d3e (WIP mirror of pq-fast/gloas-min-ring
ff6b25d3e): the attesting set of an epoch with a core, and an orbit drawn from the other
candidates, whose number it records.

The orbit is drawn first. The container then checks its fields in order: the core and the orbit
against `ATTESTING_SET_LIMIT`, which is where the spec checks `CORE_SIZE + ORBIT_SIZE ≤
ATTESTING_SET_LIMIT`, then the count of the pool as a `Uint64`. -/
def computeAttestingSet (config : Config) (state : BeaconState preset fork) (epoch : Epoch)
    (core candidates : List ValidatorIndex) : Except AccessorError (AttestingSet preset) := do
  let pool := candidates.filter (!core.contains ·)
  let orbit ← computeOrbit config state epoch pool
  let core ← toAttestingSetIndices core
  let orbit ← toAttestingSetIndices orbit
  let count ← liftArith (ofNatChecked pool.length)
  return ⟨epoch, core, orbit, count⟩

end EthLib.Consensus
