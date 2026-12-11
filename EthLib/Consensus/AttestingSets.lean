module

public import EthLib.Consensus.Mutators

/-!
# PQ attesting sets: the core and the orbit

WIP mirror of pq-fast/gloas-min-ring [0272625d3], with the core entry of [b46f3d41e].

The attesting set of an epoch is its core and its orbit.

The core is the `CORE_SIZE` candidates with the largest effective balances.

Those of the previous core that are still candidates keep their place.

A candidate takes a seat that a validator freed by leaving.

Or it takes the place of the lowest-balance core validator, when its effective balance is higher.

The effective balance that enters stays within the entry budget.

The budget is `get_core_entry_churn_limit` per epoch, plus what the leaving core validators held.

During an inactivity leak no validator enters unless the retained core is empty.

The orbit is `ORBIT_SIZE` of the other candidates, drawn uniformly.

Only the base reward counts all active stake, through `getTotalActiveStake`.

[0272625d3]: https://github.com/ethlabs-org/consensus-specs/blob/0272625d3/specs/_features/pq/beacon-chain.md#new-update_core
[b46f3d41e]: https://github.com/ethlabs-org/consensus-specs/blob/b46f3d41e616ac5375f90184a0a934905f3b2d86/specs/_features/pq/beacon-chain.md#new-update_core
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- PQ `get_total_active_stake`, at spec 0272625d3 (WIP mirror of pq-fast/gloas-min-ring
0272625d3): the total effective balance of every validator active in the current epoch, in the
attesting set or not, and at least one increment.

An active position of `2^64` or more is an overflow. -/
def getTotalActiveStake (state : BeaconState preset fork) : Except AccessorError Gwei := do
  let epoch := getCurrentEpoch state
  let active ← liftArith ((state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if isActiveValidator validator epoch then some index else none).mapM ofNatChecked)
  getTotalBalance state active

/-- The total that the base reward curve reads: from PQ every active validator's stake, as PQ
`get_base_reward_per_increment` at spec 0272625d3 reads `get_total_active_stake`; before PQ the
total active balance.

The configuration is not read. -/
def getBaseRewardTotal (_config : Config) (state : BeaconState preset fork) :
    Except AccessorError Gwei :=
  if .pq ≤ fork then getTotalActiveStake state else getTotalActiveBalance state

/-- PQ `get_core_entry_churn_limit` at spec `0067c1d0b`: half the consolidation churn.

It budgets the effective balance that can displace the core's last-ranked validators each epoch.

The entry budget of `update_core` adds what the leaving core validators held. -/
def getCoreEntryChurnLimit (config : Config) (state : BeaconState preset fork) :
    Except AccessorError Gwei := do
  return (← getConsolidationChurnLimit config state) / 2

/-- The effective balance of the validator at an index, or an error outside the registry. -/
def effectiveBalanceAt (state : BeaconState preset fork) (index : ValidatorIndex) :
    Except AccessorError Gwei := do
  return (← getValidator state index).effectiveBalance

/-- Compute the PQ core rank when the validator's effective balance is already known. -/
def coreRank (state : BeaconState preset fork) (epoch : Epoch) (index : ValidatorIndex)
    (balance : Gwei) : Except AccessorError (Gwei × Nat × ValidatorIndex) := do
  let seed ← getSeed state epoch DOMAIN_ORBIT
  let deficit ← liftArith (subChecked preset.MAX_EFFECTIVE_BALANCE_PQ balance)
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
  return (entrants.mergeSort fun a b => !coreRankBefore b a).map (·.2.2)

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

When the core is full (`len(core) >= CORE_SIZE`), the validator replaces the lowest-balance one.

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

/-- `is_in_inactivity_leak` as `update_core` reads it: the finality delay, from the previous
epoch, exceeds `MIN_EPOCHS_TO_INACTIVITY_PENALTY`. The same test as `isInInactivityLeak`, with an
accessor error. -/
def inInactivityLeak (state : BeaconState preset fork) : Except AccessorError Bool := do
  let delay ← liftArith (subChecked (getPreviousEpoch state) state.finalizedCheckpoint.epoch)
  return preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay

/-- PQ `update_core`, at spec 56c37e91b (WIP mirror of pq-fast/gloas-min-ring 56c37e91b).

It returns the core of an epoch, sorted, and the state with `core_entry_balance` written.

The core is the previous core, less the validators that are no longer candidates.

The entrants that fill its free seats or outrank its last-ranked validators join it (`5c920fa96`).

They stay within the entry budget.

The departed balance is what the previous core validators that are no longer candidates held.

The budget is the accumulated budget, plus `get_core_entry_churn_limit`, plus the departed balance.

During an inactivity leak no validator enters.

Then `core_entry_balance` gains the departed balance, up to `MAX_EFFECTIVE_BALANCE_PQ`.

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
  -- Ring PQ `update_core` at `bc90a2e25` lets entrants refill an empty core during a leak.
  if (← inInactivityLeak state) && !core.isEmpty then
    let kept ← liftArith (addChecked (state.coreEntryBalance pq) departed)
    -- Since spec 56c37e91b the leak banks at most one seat's worth.
    let kept := min kept preset.MAX_EFFECTIVE_BALANCE_PQ
    return ({ state with coreEntryBalance := fun _ => kept }, core.mergeSort)
  let budget ← liftArith (addChecked (← liftArith (addChecked (state.coreEntryBalance pq)
    (← getCoreEntryChurnLimit config state))) departed)
  let entrants ← getCoreEntrants state epoch core candidates
  let (core, kept) ← admitEntrants config state epoch core entrants budget
  return ({ state with coreEntryBalance := fun _ => kept }, core.mergeSort)

/-! ## The core update of spec 4f23e3e64

[8dc82d0e2] writes `update_core` as a ranked cut and an entry walk.

[a92addfb4] renames it `compute_core_indices_and_update_churn`, which reads its candidates.

The core is the top `CORE_SIZE` by `get_core_rank` of the previous core and the entrants admitted.

For a previous core of at most `CORE_SIZE` members this is the loop `updateCore` above.

`computeCoreIndicesFrom_eq_updateCore` (`Proofs.CoreUpdateEquivalence`) proves it.

[8dc82d0e2]: https://github.com/ethlabs-org/consensus-specs/commit/8dc82d0e2
[a92addfb4]: https://github.com/ethlabs-org/consensus-specs/commit/a92addfb4
-/

/-- The indices in rank order for the core of the epoch, best first.

It is the `sorted(..., key=lambda index: get_core_rank(state, epoch, index))` of spec [4f23e3e64].

The spec writes it in place in the core update and in `initialize_attesting_sets`.

Spec [1ed9f6d20] inlined `sort_by_core_rank`.

The spec sorts a set; the callers here pass lists without repeats.

[4f23e3e64]: https://github.com/ethlabs-org/consensus-specs/blob/4f23e3e64/specs/_features/pq/beacon-chain.md#new-compute_core_indices_and_update_churn
[1ed9f6d20]: https://github.com/ethlabs-org/consensus-specs/commit/1ed9f6d20
-/
def sortByCoreRank (state : BeaconState preset fork) (epoch : Epoch)
    (indices : List ValidatorIndex) : Except AccessorError (List ValidatorIndex) := do
  let ranked ← indices.mapM (getCoreRank state epoch)
  return (ranked.mergeSort fun a b => !coreRankBefore b a).map (·.2.2)

/-- The entry walk of PQ `compute_core_indices_and_update_churn`, at spec 4f23e3e64.

It admits the entrants in order while the budget lasts, and returns them and the budget left.

It stops at the first entrant whose effective balance exceeds the budget left. -/
def fundCoreEntrants (state : BeaconState preset fork) :
    List ValidatorIndex → Gwei → Except AccessorError (List ValidatorIndex × Gwei)
  | [], budget => return ([], budget)
  | index :: rest, budget => do
    let balance ← effectiveBalanceAt state index
    if budget < balance then return ([], budget)
    -- `balance ≤ budget`, so the subtraction does not wrap.
    let (admitted, left) ← fundCoreEntrants state rest (budget - balance)
    return (index :: admitted, left)

/-- PQ `compute_core_indices_and_update_churn` at spec 4f23e3e64, after it reads the candidates.

It returns the core of an epoch and the state with `core_entry_balance` written.

The core keeps the previous core validators that are still candidates; the others depart.

During an inactivity leak a nonempty core admits no one, and keeps the previous core's order.

Then `core_entry_balance` gains the departed balance, up to `MAX_EFFECTIVE_BALANCE_PQ`.

Otherwise the target is the top `CORE_SIZE` of the core and the candidates that are not exiting.

Its validators outside the core enter in rank order while the entry budget lasts.

The budget is the carried balance, the core entry churn and the departed balance.

The budget left is kept only while an entrant waits.

The core is the top `CORE_SIZE` of the core and the entrants admitted, in rank order, best first.

Since spec [6a19d9df1] it is stored in that order, not sorted by index.

The spec sums `departed` over the list `previous_core`; here over that list without repeats.

A stored core repeats no index (`AttestingSetsNodup`), so the two agree on every reachable state.

A sum past `2^64` is an overflow, where the spec's `Gwei` raises.

[6a19d9df1]: https://github.com/ethlabs-org/consensus-specs/commit/6a19d9df1
-/
def computeCoreIndicesFrom (config : Config) (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (epoch : Epoch) (candidates : List ValidatorIndex) :
    Except AccessorError (BeaconState preset fork × List ValidatorIndex) := do
  let previous := (← getAttestingSet state pq (← liftArith (subChecked epoch 1))).core
  -- `set(previous_core).intersection(candidates)`, a list without repeats.
  let core := (previous.data.toList.filter (candidates.contains ·)).eraseDups
  let departed := (previous.data.toList.filter (!core.contains ·)).eraseDups
  let departedBalance ← departed.foldlM (fun sum index => do
    liftArith (addChecked sum (← effectiveBalanceAt state index))) 0
  if (← inInactivityLeak state) && !core.isEmpty then
    let kept ← liftArith (addChecked (state.coreEntryBalance pq) departedBalance)
    let kept := min kept preset.MAX_EFFECTIVE_BALANCE_PQ
    -- The previous core's order, less the validators that departed.
    return ({ state with coreEntryBalance := fun _ => kept },
      previous.data.toList.filter (core.contains ·))
  let budget ← liftArith (addChecked (← liftArith (addChecked (state.coreEntryBalance pq)
    (← getCoreEntryChurnLimit config state))) departedBalance)
  -- The candidates that are not exiting.
  let nonExiting ← candidates.filterMapM fun index => do
    return if (← getValidator state index).exitEpoch == FAR_FUTURE_EPOCH then some index else none
  -- `core.union(nonExiting)`, a list without repeats when the candidates repeat none.
  let eligible := core ++ nonExiting.filter (!core.contains ·)
  let target := (← sortByCoreRank state epoch eligible).take config.CORE_SIZE.toNat
  let entrants := target.filter (!core.contains ·)
  let (admitted, left) ← fundCoreEntrants state entrants budget
  let kept := if admitted.length < entrants.length then left else 0
  -- Each entrant takes a free seat or displaces the lowest-ranked core validator.
  let ranked ← sortByCoreRank state epoch (core ++ admitted)
  -- The core in rank order, best first ([6a19d9df1]).
  return ({ state with coreEntryBalance := fun _ => kept }, ranked.take config.CORE_SIZE.toNat)

/-- PQ `compute_core_indices_and_update_churn`, at spec [4f23e3e64].

It returns the core of an epoch, from the candidates it reads.

It also returns the state with `core_entry_balance` written.

[4f23e3e64]: https://github.com/ethlabs-org/consensus-specs/blob/4f23e3e64/specs/_features/pq/beacon-chain.md#new-compute_core_indices_and_update_churn
-/
def computeCoreIndicesAndUpdateChurn (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (epoch : Epoch) :
    Except AccessorError (BeaconState preset fork × List ValidatorIndex) := do
  computeCoreIndicesFrom config state pq epoch (← getAttestingCandidates state epoch)

/-- PQ `compute_orbit_indices`, at spec [4f23e3e64], `compute_orbit` before [a92addfb4].

It draws `ORBIT_SIZE` validators of the pool uniformly without replacement, sorted.

Draw `i` is `pool[compute_shuffled_index(i, len(pool), seed)]`, with the seed of `DOMAIN_ORBIT`.

[4f23e3e64]: https://github.com/ethlabs-org/consensus-specs/blob/4f23e3e64/specs/_features/pq/beacon-chain.md#new-compute_orbit_indices
[a92addfb4]: https://github.com/ethlabs-org/consensus-specs/commit/a92addfb4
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
  return drawn.mergeSort

/-- The parameter invariant `CORE_SIZE + ORBIT_SIZE ≤ ATTESTING_SET_LIMIT`: a full core and a full
orbit fit the SSZ bound of their lists.

The spec states it only in a note of its preset table (pq/beacon-chain.md, Misc, at 0272625d3) and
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

/-- The attesting set of an epoch with a core, and an orbit drawn from the other candidates.

It records the number of those candidates.

PQ `compute_attesting_set` built it before spec [a92addfb4], which removed the function.

At spec 4f23e3e64 two functions build the same `AttestingSet` in place, so both call this.

They are `process_attesting_set_update` and `initialize_attesting_sets`.

The orbit is drawn first.

The container then checks the core and the orbit against `ATTESTING_SET_LIMIT`.

That is where the spec checks `CORE_SIZE + ORBIT_SIZE ≤ ATTESTING_SET_LIMIT`.

Last it checks the count of the pool as a `Uint64`.

[a92addfb4]: https://github.com/ethlabs-org/consensus-specs/commit/a92addfb4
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
