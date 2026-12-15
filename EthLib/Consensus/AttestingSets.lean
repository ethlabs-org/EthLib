module

public import EthLib.Consensus.Mutators

/-!
# PQ attesting sets: the core and the orbit

WIP mirror of pq-fast/gloas-min-ring 0272625d3, with the core update of pq-orbit 5f07d0fe8.

The attesting set of an epoch is its core and its orbit.

The core keeps its validators while they are active; a slashed one stays until its exit epoch.

Candidates enter it in rank order, each taking a free seat or displacing the last-ranked validator.

A free seat costs the entrant's effective balance.

A displacement adds twice the displaced validator's effective balance.

The budget is `get_core_entry_churn_limit`, the exit churn, per epoch.

It is carried only while an entrant waits, and a departure adds nothing to it.

During an inactivity leak no validator enters unless the retained core is empty.

The orbit is `ORBIT_SIZE` of the other candidates, drawn uniformly.

Only the base reward counts all active stake, through `getTotalActiveStake`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- PQ `get_total_active_stake`, at spec 0272625d3 (WIP mirror of pq-fast/gloas-min-ring 0272625d3):

the total effective balance of every validator active in the current epoch.

It counts each such validator, in the attesting set or not, and is at least one increment.

An active position of `2^64` or more is an overflow. -/
def getTotalActiveStake (state : BeaconState preset fork) : Except AccessorError Gwei := do
  let epoch := getCurrentEpoch state
  let active ← liftArith ((state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if isActiveValidator validator epoch then some index else none).mapM ofNatChecked)
  getTotalBalance state active

/-- The total that the base reward curve reads:

from PQ every active validator's stake.

PQ `get_base_reward_per_increment` at spec 0272625d3 reads it as `get_total_active_stake`.

Before PQ it is the total active balance.

The configuration is not read. -/
def getBaseRewardTotal (_config : Config) (state : BeaconState preset fork) :
    Except AccessorError Gwei :=
  if .pq ≤ fork then getTotalActiveStake state else getTotalActiveBalance state

/-- PQ `get_core_entry_churn_limit` at pq-orbit 5f07d0fe8: the exit churn.

The limit is in units of quorum drift.

An entrant's effective balance counts once, and a displaced core validator's twice.
-/
def getCoreEntryChurnLimit (config : Config) (state : BeaconState preset fork) :
    Except AccessorError Gwei :=
  getExitChurnLimit config state

/-- PQ `get_core_entry_churn_limit` before pq-orbit 5f07d0fe8, at spec `0067c1d0b`.

It is half the consolidation churn.

Only the entry loop `updateCore`, the rule before 5f07d0fe8, reads it. -/
def getCoreEntryChurnLimitBeforeDrift (config : Config) (state : BeaconState preset fork) :
    Except AccessorError Gwei := do
  return (← getConsolidationChurnLimit config state) / 2

/-- The effective balance of the validator at an index, or an error outside the registry. -/
def effectiveBalanceAt (state : BeaconState preset fork) (index : ValidatorIndex) :
    Except AccessorError Gwei := do
  return (← getValidator state index).effectiveBalance

/-- Compute the PQ core rank when the validator's effective balance is already known.

The deficit is below `MAX_EFFECTIVE_BALANCE_ELECTRA`, which PQ keeps since spec c49bb00df. -/
def coreRank (state : BeaconState preset fork) (epoch : Epoch) (index : ValidatorIndex)
    (balance : Gwei) : Except AccessorError (Gwei × Nat × ValidatorIndex) := do
  let seed ← getSeed state epoch DOMAIN_ORBIT
  let deficit ← liftArith (subChecked preset.MAX_EFFECTIVE_BALANCE_ELECTRA balance)
  -- The tie uses the first eight hash bytes as a little-endian integer.
  let hash := Cryptography.Hash.Sha256.hash32
    ⟨seed.toArray ++ (ByteOrder.toLE 8 index.toNat).toArray⟩
  let tie := ByteOrder.ofLE (Vector.ofFn fun i : Fin 8 => hash[i.val]'(by omega))
  return (deficit, tie, index)

/-- Ring PQ `get_core_rank` at a8b0e5ed6: higher balance, then lower hash, then lower index. -/
def getCoreRank (state : BeaconState preset fork) (epoch : Epoch) (index : ValidatorIndex) :
    Except AccessorError (Gwei × Nat × ValidatorIndex) := do
  coreRank state epoch index (← effectiveBalanceAt state index)

/-- Compare the balance deficit, seed hash and index in that order. -/
def coreRankBefore : (Gwei × Nat × ValidatorIndex) → (Gwei × Nat × ValidatorIndex) → Bool
  | (a, h, i), (b, k, j) => a < b || (a == b && (h < k || (h == k && i < j)))

/-- Ring PQ `get_core_entrants` at a8b0e5ed6: rank the candidates outside the core that can enter.

Only candidates that have not started to exit are ranked. -/
def getCoreEntrants (state : BeaconState preset fork) (epoch : Epoch)
    (core candidates : List ValidatorIndex) :
    Except AccessorError (List ValidatorIndex) := do
  let entrants ← candidates.filterMapM fun index => do
    if core.contains index then return none
    let validator ← getValidator state index
    if validator.exitEpoch != FAR_FUTURE_EPOCH then return none
    return some (← coreRank state epoch index validator.effectiveBalance)
  return (Base.mergeSort entrants fun a b => !coreRankBefore b a).map (·.2.2)

/-- Ring PQ `get_lowest_balance_core_validator` at a8b0e5ed6: the last validator in rank order.

Python's `max` of an empty core raises; here it is an error. -/
def getLowestBalanceCoreValidator (state : BeaconState preset fork) (epoch : Epoch)
    (core : List ValidatorIndex) :
    Except AccessorError ValidatorIndex := do
  let ranked ← core.mapM (getCoreRank state epoch)
  match ranked with
  | [] => throw .emptyCore
  | first :: rest =>
    return (rest.foldl (fun a b => if coreRankBefore a b then b else a) first).2.2

/-- Ring PQ `can_enter_core` at a8b0e5ed6: the validator can enter a free seat or outrank one.

In a full core it must rank before the last validator. -/
def canEnterCore (config : Config) (state : BeaconState preset fork) (epoch : Epoch)
    (core : List ValidatorIndex) (index : ValidatorIndex) : Except AccessorError Bool := do
  if core.length < config.CORE_SIZE.toNat then return true
  let lowest ← getLowestBalanceCoreValidator state epoch core
  return coreRankBefore (← getCoreRank state epoch index) (← getCoreRank state epoch lowest)

/-- PQ `enter_core`, at spec b46f3d41e: the core with the validator added.

When the core holds `CORE_SIZE` validators or more, the validator replaces the lowest-balance one.

The core is a list without repeats, standing for the spec's set. -/
def enterCore (config : Config) (state : BeaconState preset fork) (epoch : Epoch)
    (core : List ValidatorIndex) (index : ValidatorIndex) : Except AccessorError (List ValidatorIndex) := do
  if core.length < config.CORE_SIZE.toNat then return core.insert index
  return (core.erase (← getLowestBalanceCoreValidator state epoch core)).insert index

/-- The loop of PQ `update_core` over the entrants, at spec b46f3d41e, from a core and a budget.

Each entrant takes a free seat or the place of the lowest-balance validator.

Each entrant is charged to the budget.

It returns the core and the value that `core_entry_balance` takes.

That value is the budget kept for an entrant that waits (`balance > budget`).

It is 0 when the entrants run out or one cannot enter the core (`break`). -/
def admitEntrants (config : Config) (state : BeaconState preset fork) (epoch : Epoch) :
    List ValidatorIndex → List ValidatorIndex → Gwei →
      Except AccessorError (List ValidatorIndex × Gwei)
  | core, [], _ => return (core, 0)
  | core, index :: rest, budget => do
    if !(← canEnterCore config state epoch core index) then return (core, 0)
    let balance ← effectiveBalanceAt state index
    -- Keep the budget for the entrant that waits.
    if budget < balance then return (core, budget)
    let core ← enterCore config state epoch core index
    -- `balance ≤ budget`, so the subtraction does not wrap.
    admitEntrants config state epoch core rest (budget - balance)

/-- `is_in_inactivity_leak` as `update_core` reads it:

the finality delay, from the previous epoch, exceeds `MIN_EPOCHS_TO_INACTIVITY_PENALTY`.

The same test as `isInInactivityLeak`, with an accessor error. -/
def inInactivityLeak (state : BeaconState preset fork) : Except AccessorError Bool := do
  let delay ← liftArith (subChecked (getPreviousEpoch state) state.finalizedCheckpoint.epoch)
  return preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay

/-- PQ `update_core`, at spec 56c37e91b (WIP mirror of pq-fast/gloas-min-ring 56c37e91b).

This is the rule before pq-orbit 5f07d0fe8, which `computeCoreIndicesFrom` replaces.

The review model of `review/pq-ring` reads it; no transition calls it.

It returns the core of an epoch, sorted, and the state with `core_entry_balance` written.

The core is the previous core, less the validators that are no longer candidates.

The entrants that fill its free seats or outrank its last-ranked validators join it (`5c920fa96`).

They stay within the entry budget.

The departed balance is what the previous core validators that are no longer candidates held.

The budget is the accumulated budget, plus half the consolidation churn, plus the departed balance.

The half is `getCoreEntryChurnLimitBeforeDrift`.

During an inactivity leak no validator enters.

Then `core_entry_balance` gains the departed balance, up to `MAX_EFFECTIVE_BALANCE_ELECTRA`.

A sum past `2^64` is an overflow, where the spec's `Gwei` raises. -/
def updateCore (config : Config) (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (epoch : Epoch) (candidates : List ValidatorIndex) :
    Except AccessorError (BeaconState preset fork × List ValidatorIndex) := do
  let previous := (← getAttestingSet state pq (← liftArith (subChecked epoch 1))).core
  -- `set(previous) & set(candidates)`, a list without repeats.
  let core := (previous.data.toList.filter (candidates.contains ·)).eraseDups
  -- `set(previous) - core`: the core validators that left fund their seats.
  let left := (previous.data.toList.filter (!core.contains ·)).eraseDups
  let departed ← left.foldlM (fun sum index => do
    liftArith (addChecked sum (← effectiveBalanceAt state index))) 0
  -- The ring's core update at `bc90a2e25` lets entrants refill an empty core during a leak.
  if (← inInactivityLeak state) && !core.isEmpty then
    let kept ← liftArith (addChecked (state.coreEntryBalance pq) departed)
    -- Since spec 56c37e91b the leak banks at most one seat's worth, Electra's cap since c49bb00df.
    let kept := min kept preset.MAX_EFFECTIVE_BALANCE_ELECTRA
    return ({ state with coreEntryBalance := fun _ => kept }, Base.mergeSort core)
  let budget ← liftArith (addChecked (← liftArith (addChecked (state.coreEntryBalance pq)
    (← getCoreEntryChurnLimitBeforeDrift config state))) departed)
  let entrants ← getCoreEntrants state epoch core candidates
  let (core, kept) ← admitEntrants config state epoch core entrants budget
  return ({ state with coreEntryBalance := fun _ => kept }, Base.mergeSort core)

/-! ## The core update of pq-orbit 5f07d0fe8

`compute_core_indices_and_update_churn` keeps each previous core validator while it is active.

A slashed one stays until its exit epoch, and a departure adds no budget.

The target is the top `CORE_SIZE` by `get_core_rank` of the core and the non-exiting candidates.

Its validators outside the core enter in rank order while the budget lasts.

A free seat costs the entrant's effective balance.

A displacement of the last-ranked staying validator costs that plus twice its effective balance.
-/

/-- The indices in rank order for the core of the epoch, best first.

It is the `sorted(..., key=lambda index: get_core_rank(state, epoch, index))` of the spec.

The spec writes it in place in the core update and in `initialize_attesting_sets`.

The spec sorts a set; the callers here pass lists without repeats.
-/
def sortByCoreRank (state : BeaconState preset fork) (epoch : Epoch)
    (indices : List ValidatorIndex) : Except AccessorError (List ValidatorIndex) := do
  let ranked ← indices.mapM (getCoreRank state epoch)
  return (Base.mergeSort ranked fun a b => !coreRankBefore b a).map (·.2.2)

/-- The cost of an entrant in the entry walk of PQ `compute_core_indices_and_update_churn`.

For a free seat it is the entrant's effective balance.

When it displaces, it adds twice the effective balance of the last staying validator.

Python's `staying[-1]` of an empty list raises; here it is an error.

A product or a sum past `2^64` is an overflow, where the spec's `Gwei` raises. -/
def coreEntrantCost (state : BeaconState preset fork) (staying : List ValidatorIndex)
    (displaces : Bool) (balance : Gwei) : Except AccessorError Gwei :=
  if displaces then
    match staying.getLast? with
    | none => throw .emptyCore
    | some lowest => do
      let twice ← liftArith (mulChecked 2 (← effectiveBalanceAt state lowest))
      liftArith (addChecked balance twice)
  else pure balance

/-- The entry walk of PQ `compute_core_indices_and_update_churn`, at pq-orbit 5f07d0fe8.

`staying` is the core in rank order, best first, and `admitted` the entrants admitted so far.

An entrant displaces when `staying` and `admitted` already fill `CORE_SIZE` seats.

Then the last staying validator leaves (`coreEntrantCost`).

The walk stops at the first entrant whose cost exceeds the budget left.

It returns the validators that stay, the entrants admitted in order, and the budget left. -/
def walkCoreEntrants (config : Config) (state : BeaconState preset fork) :
    List ValidatorIndex → List ValidatorIndex → List ValidatorIndex → Gwei →
      Except AccessorError (List ValidatorIndex × List ValidatorIndex × Gwei)
  | staying, admitted, [], budget => return (staying, admitted, budget)
  | staying, admitted, index :: rest, budget => do
    let balance ← effectiveBalanceAt state index
    let displaces := decide (config.CORE_SIZE.toNat ≤ staying.length + admitted.length)
    let cost ← coreEntrantCost state staying displaces balance
    if budget < cost then return (staying, admitted, budget)
    -- `cost ≤ budget`, so the subtraction does not wrap.
    walkCoreEntrants config state (if displaces then staying.dropLast else staying)
      (admitted ++ [index]) rest (budget - cost)

/-- PQ `compute_core_indices_and_update_churn` at pq-orbit 5f07d0fe8, after it reads the candidates.

It returns the core of an epoch and the state with `core_entry_balance` written.

The core keeps the previous core validators that are still active at the epoch.

A slashed one is not a candidate, but stays until its exit epoch.

During an inactivity leak a nonempty core admits no one and keeps the previous core's order.

Then `core_entry_balance` is unchanged.

Otherwise the budget is the carried balance plus `get_core_entry_churn_limit`.

The target is the top `CORE_SIZE` of the core and the candidates that are not exiting.

Its validators outside the core enter in rank order (`walkCoreEntrants`).

The budget left is kept only while an entrant waits.

The core is the validators that stay and the entrants admitted, in rank order, best first.

It is not cut to `CORE_SIZE`.

A sum past `2^64` is an overflow, where the spec's `Gwei` raises. -/
def computeCoreIndicesFrom (config : Config) (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (epoch : Epoch) (candidates : List ValidatorIndex) :
    Except AccessorError (BeaconState preset fork × List ValidatorIndex) := do
  let previous := (← getAttestingSet state pq (← liftArith (subChecked epoch 1))).core
  -- Core validators stay while active, slashed ones until their exit epoch.
  let active ← previous.data.toList.filterMapM fun index => do
    return if isActiveValidator (← getValidator state index) epoch then some index else none
  -- The spec's set, a list without repeats.
  let core := active.eraseDups
  if (← inInactivityLeak state) && !core.isEmpty then
    -- The previous core's order, less the validators that left; the carry is unchanged.
    return (state, previous.data.toList.filter (core.contains ·))
  let budget ← liftArith (addChecked (state.coreEntryBalance pq)
    (← getCoreEntryChurnLimit config state))
  -- The candidates that are not exiting.
  let nonExiting ← candidates.filterMapM fun index => do
    return if (← getValidator state index).exitEpoch == FAR_FUTURE_EPOCH then some index else none
  -- `core.union(nonExiting)`, a list without repeats when the candidates repeat none.
  let eligible := core ++ nonExiting.filter (!core.contains ·)
  let target := (← sortByCoreRank state epoch eligible).take config.CORE_SIZE.toNat
  let entrants := target.filter (!core.contains ·)
  let staying ← sortByCoreRank state epoch core
  let (staying, admitted, left) ← walkCoreEntrants config state staying [] entrants budget
  let kept := if admitted.length < entrants.length then left else 0
  -- The core in rank order, best first.
  return ({ state with coreEntryBalance := fun _ => kept },
    ← sortByCoreRank state epoch (staying ++ admitted))

/-- PQ `compute_core_indices_and_update_churn`, at pq-orbit 5f07d0fe8.

It returns the core of an epoch, from the candidates it reads.

It also returns the state with `core_entry_balance` written.
-/
def computeCoreIndicesAndUpdateChurn (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (epoch : Epoch) :
    Except AccessorError (BeaconState preset fork × List ValidatorIndex) := do
  computeCoreIndicesFrom config state pq epoch (← getAttestingCandidates state epoch)

/-- PQ `compute_orbit_indices`, at spec 4f23e3e64, `compute_orbit` before a92addfb4.

It draws `ORBIT_SIZE` validators of the pool uniformly without replacement, sorted.

Draw `i` is the pool's entry at `compute_shuffled_index(i, n, seed)`, for a pool of `n` validators.

The seed is that of `DOMAIN_ORBIT`.
-/
def computeOrbitIndices (config : Config) (state : BeaconState preset fork) (epoch : Epoch)
    (pool : List ValidatorIndex) : Except AccessorError (List ValidatorIndex) := do
  let seed ← getSeed state epoch DOMAIN_ORBIT
  let size := min config.ORBIT_SIZE.toNat pool.length
  let count ← liftArith (ofNatChecked pool.length)
  let drawn ← (List.range size).mapM fun i => do
    let position ← (computeShuffledIndex preset i.toUInt64 count seed).mapError .shuffle
    match pool[position.toNat]? with
    | some index => pure index
    | none => throw (.indexOutOfRange position)
  return Base.mergeSort drawn

/-- The parameter invariant `CORE_SIZE + ORBIT_SIZE ≤ ATTESTING_SET_LIMIT`:

a full core and a full orbit fit the SSZ bound of their lists.

The spec states it in only two places: a note of its preset table and its configuration tests.

The note is in pq/beacon-chain.md, Misc, at 0272625d3.

No spec function asserts it.

`computeAttestingSet` checks each list against the limit as the SSZ container does. -/
def AttestingSetFits (preset : Preset) (config : Config) : Prop :=
  config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat ≤ preset.ATTESTING_SET_LIMIT.toNat

instance (preset : Preset) (config : Config) : Decidable (AttestingSetFits preset config) := by
  unfold AttestingSetFits
  infer_instance

/-- A list of validator indices as `AttestingSetIndices`, or `listFull` past `ATTESTING_SET_LIMIT`.

SSZ raises there. -/
def toAttestingSetIndices (indices : List ValidatorIndex) :
    Except AccessorError (AttestingSetIndices preset) :=
  if bound : indices.toArray.size ≤ preset.ATTESTING_SET_LIMIT.toNat then
    .ok ⟨indices.toArray, bound⟩
  else .error (.listFull preset.ATTESTING_SET_LIMIT.toNat)

/-- The attesting set of an epoch with a core, and an orbit drawn from the other candidates.

It records the number of those candidates.

PQ `compute_attesting_set` built it before spec a92addfb4, which removed the function.

At spec fcf6be687 two functions build the same `AttestingSet` in place, so both call this.

They are `process_attesting_set_update` and `initialize_attesting_sets`.

The orbit is drawn first.

The container then checks the core and the orbit against `ATTESTING_SET_LIMIT`.

That is where the spec checks `CORE_SIZE + ORBIT_SIZE ≤ ATTESTING_SET_LIMIT`.

Last it checks the count of the pool as a `Uint64`.
-/
def computeAttestingSet (config : Config) (state : BeaconState preset fork) (epoch : Epoch)
    (core candidates : List ValidatorIndex) : Except AccessorError (AttestingSet preset) := do
  let pool := candidates.filter (!core.contains ·)
  let orbit ← computeOrbitIndices config state epoch pool
  let core ← toAttestingSetIndices core
  let orbit ← toAttestingSetIndices orbit
  let count ← liftArith (ofNatChecked pool.length)
  return ⟨epoch, core, orbit, count⟩

end EthLib.Consensus
