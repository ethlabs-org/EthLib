import EthLib.Consensus.Churn
import EthLib.Consensus.Shuffle
import EthLib.Consensus.Participation
import EthLib.Consensus.WeakSubjectivity
import EthLib.Consensus.Transition.EpochRewards
import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Builders
import Mathlib.Data.List.Dedup

/-!
# The PQ attesting-set ring (core + orbit), from the spec branch

This file translates the ring of consensus-specs `pq-fast/gloas-min-ring` at [48c8fb1c7].

It does so line for line, on the PQ state of this branch.

It began as a sketch of the core and orbit ring design, which is not public.

Below, `beacon-chain.md`, `fork.md`, `fork-choice.md` and `weak-subjectivity.md` name files.

They are the files of `specs/_features/pq` at 48c8fb1c7.

The `[New in PQ:…]` and `[Modified in PQ:…]` tags below are those of `pq-orbit` 21ca930a0.

A docstring that names 48c8fb1c7 quotes the tag at that commit.

Ring lanes state their properties against these names.

They do so in their own files under `review/pq-ring/PqRing/`.

A rename needs an integrator ruling.

The code mirror of these functions in `EthLib.Consensus` uses the same names.

That mirror is R5, on `work/fradamt/pq-ring`.

## How the model sits on the b002504af model

- `RingState` wraps `BeaconState preset .pq` with the two new fields of the spec.
  They are `attesting_sets` and `core_entry_balance`.
  The wrapped state now holds its own copies of both fields.
  No ring reader reads the beacon state's copies after `upgradeToPqMerged`.
  That call itself reads its sets to redraw the PTC.
- `getActiveValidatorIndices` is the spec's modified `get_active_validator_indices`.
  Every churn limit and the weak subjectivity period read the attesting set's total through it.
  The spec's note to that function says so.
  So the model has its own churn readers.
  They are `getExitChurnLimit`, `getActivationChurnLimit` and `getConsolidationChurnLimit`.
  They use the Gloas formulas of `EthLib.Consensus.Churn` over that total.
  Only the base reward reads all active stake (`getTotalActiveStake`).
- `ORBIT_SIZE` and `CORE_SIZE` are configuration values of the spec, and fields of `RingConfig`.
  `EthLib.Consensus.Config` now has both fields as well.
  The ring reads only `RingConfig.CORE_SIZE` and `RingConfig.ORBIT_SIZE`.
- Python sets are lists without duplicates.
  `set(a) & set(b)` is `(a.filter (b.contains ·)).dedup`.
  `set.add` is `List.insert`, and `set.remove` is `List.erase`.
- A validator read at an index outside the registry raises in Python.
  The balance and exit readers return 0 and `FAR_FUTURE_EPOCH` there.
  Every index they read is a candidate, so inside the registry.
- uint64 overflow, which raises in Python, is `RingError.arith`.
  The `assert` of `get_attesting_set` is `RingError.staleAttestingSet`.
  `min` of an empty core is `RingError.emptyCore`.

## Schedule (beacon-chain.md, Modified `process_epoch`)

`processAttestingSetUpdate` runs after `process_proposer_lookahead` and before `process_ptc_window`.

The model does not yet place it in the epoch schedule of `EthLib.Consensus.Transition`.

## Not translated

- The gossip check of `validate_beacon_attestation_gossip` (p2p-interface.md, afb73c398).
  Its epoch checks now run before any committee is read.
  The committees come from the head state processed to the target epoch.
  A target two epochs before the head state's is ignored (20877fe42).
  The model has no gossip layer.
- The warning not to fast-confirm across the upgrade too early.
  Implementations should wait until the justified checkpoint is at or after the upgrade.
  It is in fork-choice.md and fork.md (0272625d3), as advice, not a rule.
- `apply_pending_deposit` (838e0dff4: register a new key, else exit, in one branch).
  The ring lanes read EthLib's `applyPendingDeposit` on the ring mirror.
- The store-reading functions of fork-choice.md.
  They include `get_attestation_score`, `is_head_weak`, `get_node_support_between_slots`.
  They also include `get_equivocation_score`.
  Each keeps a validator only if it is in `getForkChoiceIndices`.
  The model gives that with the store's epoch as an argument.

[48c8fb1c7]: https://github.com/ethlabs-org/consensus-specs/tree/48c8fb1c7/specs/_features/pq
-/

namespace EthLib.Consensus.Ring

open Base Uint64

/-! ## Parameters and containers (beacon-chain.md: Types, Constants, Presets, Configs) -/

/-- `ATTESTING_SET_EPOCHS`: the ring holds three epochs.

They are the previous epoch (inclusion and rewards), the current one and the next (duties). -/
def ATTESTING_SET_EPOCHS : Nat := 3

/-- `DOMAIN_ORBIT`: the seed domain of the orbit draw, `0x12000000`. -/
def DOMAIN_ORBIT : DomainType := #v[0x12, 0x00, 0x00, 0x00]

/-- `ATTESTING_SET_LIMIT`: the SSZ limit of the core and of the orbit (`AttestingSetIndices`).

It is `2^14` in both presets. -/
def ATTESTING_SET_LIMIT : Nat := 2 ^ 14

/-- The ring's configuration values that `Config` lacks. -/
structure RingConfig where
  /-- `CORE_SIZE`: the size of the core. -/
  CORE_SIZE : UInt64
  /-- `ORBIT_SIZE`: the most validators drawn into the orbit of an epoch. -/
  ORBIT_SIZE : UInt64

/-- The spec's requirement on the configuration: `CORE_SIZE + ORBIT_SIZE ≤ ATTESTING_SET_LIMIT`. -/
def RingConfig.Valid (rc : RingConfig) : Prop :=
  rc.CORE_SIZE.toNat + rc.ORBIT_SIZE.toNat ≤ ATTESTING_SET_LIMIT

/-- The mainnet ring configuration: `CORE_SIZE = 7 * 2^10` and `ORBIT_SIZE = 2^10`.

These are 7,168 and 1,024, the values of configs/mainnet.yaml at pq-orbit fb56b74f1. -/
def RingConfig.mainnet : RingConfig := ⟨7168, 2 ^ 10⟩

/-- The minimal ring configuration (configs/minimal.yaml), the same as mainnet. -/
def RingConfig.minimal : RingConfig := ⟨7168, 2 ^ 10⟩

/-- The mainnet ring configuration meets the spec's requirement: 7168 + 1024 ≤ 16384. -/
theorem RingConfig.mainnet_valid : RingConfig.mainnet.Valid := by
  unfold RingConfig.Valid; decide

/-- The minimal ring configuration meets the spec's requirement. -/
theorem RingConfig.minimal_valid : RingConfig.minimal.Valid := by
  unfold RingConfig.Valid; decide

/-- `AttestingSet`: the epoch, and the core and the orbit of that epoch.

It also holds how many validators the orbit was drawn from. -/
structure AttestingSet where
  epoch : Epoch
  core : List ValidatorIndex
  orbit : List ValidatorIndex
  orbitCandidateCount : UInt64
  deriving DecidableEq, Repr

/-- `AttestingSet(epoch=epoch)`: both lists empty, for `epoch`. The SSZ default is `empty 0`. -/
def AttestingSet.empty (epoch : Epoch) : AttestingSet := ⟨epoch, [], [], 0⟩

/-- The PQ beacon state with the ring's two new fields. -/
structure RingState (preset : Preset) where
  beacon : BeaconState preset .pq
  /-- `attesting_sets`: the sets of the previous, current and next epochs, by `epoch % 3`. -/
  attestingSets : Vector AttestingSet ATTESTING_SET_EPOCHS
  /-- `core_entry_balance`: the entry budget that waiting entrants have accumulated. -/
  coreEntryBalance : Gwei

/-- Why a ring step has no result, where the Python raises. -/
inductive RingError where
  | accessor (error : AccessorError)
  | arith (error : ArithError)
  /-- An error of an EthLib transition step that the model reuses. -/
  | transition (error : TransitionError)
  /-- The `assert` of `get_attesting_set`: the ring slot of `epoch` holds the set of `stored`. -/
  | staleAttestingSet (epoch stored : Epoch)
  /-- `min` over an empty core. -/
  | emptyCore
  /-- A core or orbit longer than `ATTESTING_SET_LIMIT`, which SSZ rejects. -/
  | attestingSetFull (length : Nat)
  /-- A list read at a position past its end. -/
  | positionOutOfRange (position : UInt64) (length : Nat)
  deriving Repr

variable {preset : Preset}

/-- An accessor error as a ring error. -/
def accessor {α : Type} (result : Except AccessorError α) : Except RingError α :=
  result.mapError .accessor

/-- An arithmetic error as a ring error. -/
def arith {α : Type} (result : Except ArithError α) : Except RingError α :=
  result.mapError .arith

/-- A transition error as a ring error. -/
def transition {α : Type} (result : Except TransitionError α) : Except RingError α :=
  result.mapError .transition

/-- `epoch % ATTESTING_SET_EPOCHS`, the slot of an epoch in the ring. -/
def ringPosition (epoch : Epoch) : Fin ATTESTING_SET_EPOCHS :=
  ⟨epoch.toNat % ATTESTING_SET_EPOCHS, Nat.mod_lt _ (by decide)⟩

/-- `state.attesting_sets[epoch % ATTESTING_SET_EPOCHS]`, read with no check. -/
def RingState.setAt (s : RingState preset) (epoch : Epoch) : AttestingSet :=
  s.attestingSets[ringPosition epoch]

/-- `state.attesting_sets[epoch % ATTESTING_SET_EPOCHS] = set`. -/
def RingState.withSet (s : RingState preset) (epoch : Epoch) (set : AttestingSet) :
    RingState preset :=
  let position := ringPosition epoch
  { s with attestingSets := s.attestingSets.set position.val set position.isLt }

/-- `state.validators[index].effective_balance`, 0 outside the registry. -/
def effectiveBalanceOf (s : RingState preset) (index : ValidatorIndex) : Gwei :=
  (s.beacon.validators.data[index.toNat]?.map (·.effectiveBalance)).getD 0

/-- `state.validators[index].exit_epoch`, `FAR_FUTURE_EPOCH` outside the registry. -/
def exitEpochOf (s : RingState preset) (index : ValidatorIndex) : Epoch :=
  (s.beacon.validators.data[index.toNat]?.map (·.exitEpoch)).getD FAR_FUTURE_EPOCH

/-! ## Accessors (beacon-chain.md) -/

/-- `get_attesting_set`: the set of `epoch`; the ring slot must hold the set of `epoch`.

The check catches a read outside the epochs the state holds.

Without it, such a read would return the set of an epoch three apart.

Past genesis, the upgrade writes an empty set for the epoch before it (48c8fb1c7).

So no epoch before the fork is read another way. -/
def getAttestingSet (s : RingState preset) (epoch : Epoch) : Except RingError AttestingSet := do
  let set := s.setAt epoch
  unless set.epoch == epoch do throw (.staleAttestingSet epoch set.epoch)
  return set

/-- `get_active_validator_indices` [Modified in PQ:EIP8558]: the attesting set of `epoch`, sorted.

It holds the core and the orbit together. -/
def getActiveValidatorIndices (s : RingState preset) (epoch : Epoch) :
    Except RingError (List ValidatorIndex) := do
  let set ← getAttestingSet s epoch
  return (set.core ++ set.orbit).mergeSort (· ≤ ·)

/-- `get_eligible_validator_indices` [Modified in PQ:EIP8558], in registry order.

They are the previous epoch's attesting set and the slashed validators not yet withdrawable. -/
def getEligibleValidatorIndices (s : RingState preset) :
    Except RingError (List ValidatorIndex) := do
  let previousEpoch := getPreviousEpoch s.beacon
  let attestingIndices ← getActiveValidatorIndices s previousEpoch
  let next ← arith (addChecked previousEpoch 1)
  return s.beacon.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if attestingIndices.contains index.toUInt64 ||
        (validator.slashed && next < validator.withdrawableEpoch) then some index.toUInt64
    else none

/-- `get_attesting_candidates`: the validators active at `epoch` and not slashed.

They are in index order (53bf6bfad).

Every active validator is registered.

The upgrade exits those that did not register.

A deposit that registers no key exits its validator.

A position of `2^64` or more wraps, where the spec's `ValidatorIndex(index)` fails. -/
def getAttestingCandidates (s : RingState preset) (epoch : Epoch) : List ValidatorIndex :=
  s.beacon.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if isActiveValidator validator epoch && !validator.slashed then some index.toUInt64 else none

/-- `get_total_active_balance`: the attesting set's total, as every churn limit reads it. -/
def getTotalActiveBalance (s : RingState preset) : Except RingError Gwei := do
  let active ← getActiveValidatorIndices s (getCurrentEpoch s.beacon)
  accessor (getTotalBalance s.beacon active)

/-- `get_total_active_stake`: the effective balance of every active validator.

It counts each, in the attesting set or not.

A position of `2^64` or more wraps, where the spec fails. -/
def getTotalActiveStake (s : RingState preset) : Except RingError Gwei :=
  let epoch := getCurrentEpoch s.beacon
  accessor (getTotalBalance s.beacon
    (s.beacon.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if isActiveValidator validator epoch then some index.toUInt64 else none))

/-- `get_base_reward_per_increment` [Modified in PQ:EIP8558]: over all active stake. -/
def getBaseRewardPerIncrement (s : RingState preset) : Except RingError Gwei := do
  accessor (Consensus.getBaseRewardPerIncrement preset (← getTotalActiveStake s))

/-! ## Churn limits over the attesting set -/

/-- `get_exit_churn_limit` (Gloas, EIP-8061), over the attesting set's total. -/
def getExitChurnLimit (config : Config) (s : RingState preset) : Except RingError Gwei := do
  let total ← getTotalActiveBalance s
  return roundToIncrement preset
    (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
      (← arith (divChecked total config.CHURN_LIMIT_QUOTIENT_GLOAS)))

/-- `get_activation_churn_limit` (Gloas, EIP-8061), over the attesting set's total. -/
def getActivationChurnLimit (config : Config) (s : RingState preset) : Except RingError Gwei := do
  return min config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS (← getExitChurnLimit config s)

/-- `get_consolidation_churn_limit` (Gloas, EIP-8061), over the attesting set's total. -/
def getConsolidationChurnLimit (config : Config) (s : RingState preset) :
    Except RingError Gwei := do
  let total ← getTotalActiveBalance s
  return roundToIncrement preset (← arith (divChecked total config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT))

/-- `get_core_entry_churn_limit`: half the consolidation churn.

It is the effective balance that may enter the core per epoch.

An entrant takes a free seat, or displaces the core's lowest-balance validator.

An entrant that fills a seat freed by an exit or a slashing is still charged to the budget.

The budget of `update_core` adds the departed validators' effective balance (b46f3d41e). -/
def getCoreEntryChurnLimit (config : Config) (s : RingState preset) : Except RingError Gwei := do
  return (← getConsolidationChurnLimit config s) / 2

/-- `compute_weak_subjectivity_period` [Modified in PQ:EIP8558] (weak-subjectivity.md).

It weighs exit churn at 1, as weak-subjectivity.md does at 48c8fb1c7.

It weighs activation churn at 1/3, and consolidation churn and core entry churn at 1.

Its total is the stake of the attesting set. -/
def computeWeakSubjectivityPeriod (config : Config) (s : RingState preset) :
    Except RingError Epoch := do
  let t ← getTotalActiveBalance s
  -- The note at 48c8fb1c7 gives the reason for an exit weight of 1: an exit also frees a core seat.
  --
  -- An entrant fills that seat, funded by the effective balance that left (b46f3d41e).
  --
  -- The refill counts as an activation at 1/3, on top of the 2/3 that Gloas gives an exit.
  let delta ← arith (addChecked (← getExitChurnLimit config s)
    ((← getActivationChurnLimit config s) / 3))
  let delta ← arith (addChecked delta (← getConsolidationChurnLimit config s))
  let delta ← arith (addChecked delta (← getCoreEntryChurnLimit config s))
  arith (balanceChurnPeriod config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY t delta)

/-! ## The core (beacon-chain.md) -/

/-- `get_core_entrants`: the candidates outside `core` that are not exiting.

They are sorted highest effective balance first, lowest index first on a tie.

The sort is stable, as Python's `sorted`. -/
def getCoreEntrants (s : RingState preset) (core candidates : List ValidatorIndex) :
    List ValidatorIndex :=
  let entrants := candidates.filter fun index =>
    !core.contains index && exitEpochOf s index == FAR_FUTURE_EPOCH
  -- `key=lambda index: (-effective_balance, index)`.
  entrants.mergeSort fun i j =>
    effectiveBalanceOf s j < effectiveBalanceOf s i ||
      (effectiveBalanceOf s i == effectiveBalanceOf s j && i ≤ j)

/-- `i` comes before `j` in `key=lambda index: (effective_balance, -index)`. -/
def ranksBelow (s : RingState preset) (i j : ValidatorIndex) : Bool :=
  effectiveBalanceOf s i < effectiveBalanceOf s j ||
    (effectiveBalanceOf s i == effectiveBalanceOf s j && j < i)

/-- `get_lowest_balance_core_validator`: the core validator with the lowest effective balance.

On a tie it is the one with the highest index.

Python's `min` of an empty set raises. -/
def getLowestBalanceCoreValidator (s : RingState preset) (core : List ValidatorIndex) :
    Except RingError ValidatorIndex :=
  match core with
  | [] => throw .emptyCore
  | first :: rest => return rest.foldl (fun best i => if ranksBelow s i best then i else best) first

/-- `can_enter_core` (b46f3d41e): the validator can enter `core`.

The core has a free seat, or its lowest-balance validator has a lower effective balance.

The core validator wins a tie. -/
def canEnterCore (rc : RingConfig) (s : RingState preset) (core : List ValidatorIndex)
    (index : ValidatorIndex) : Except RingError Bool := do
  if core.length < rc.CORE_SIZE.toNat then return true
  let lowest ← getLowestBalanceCoreValidator s core
  return effectiveBalanceOf s lowest < effectiveBalanceOf s index

/-- `enter_core` (b46f3d41e): add `index` to `core`.

When `core` is full, `index` replaces its lowest-balance validator. -/
def enterCore (rc : RingConfig) (s : RingState preset) (core : List ValidatorIndex)
    (index : ValidatorIndex) : Except RingError (List ValidatorIndex) := do
  if core.length < rc.CORE_SIZE.toNat then return core.insert index
  let core := core.erase (← getLowestBalanceCoreValidator s core)
  return core.insert index

/-- The loop of `update_core` over the entrants, from a core and a budget (b46f3d41e).

Each entrant takes a free seat or the place of the lowest-balance core validator.

Each entrant is charged to the budget.

It returns the core and, when an entrant waits (`balance > budget`), the budget kept for it.

It returns `none` when the entrants run out or one cannot enter the core (`break`). -/
def admitEntrants (rc : RingConfig) (s : RingState preset) :
    List ValidatorIndex → List ValidatorIndex → Gwei →
      Except RingError (List ValidatorIndex × Option Gwei)
  | core, [], _ => return (core, none)
  | core, index :: rest, budget => do
    if !(← canEnterCore rc s core index) then return (core, none)
    let balance := effectiveBalanceOf s index
    -- Keep the budget for the entrant that waits.
    if budget < balance then return (core, some budget)
    let core ← enterCore rc s core index
    -- `balance ≤ budget`, so the subtraction does not wrap.
    admitEntrants rc s core rest (budget - balance)

/-- `departed` of `update_core` (b46f3d41e): what the core validators that left held.

They are the validators of `previous` that are not in `core`.

A sum past `2^64` is an overflow. -/
def departedBalance (s : RingState preset) (previous core : List ValidatorIndex) :
    Except RingError Gwei :=
  arith ((previous.filter (!core.contains ·)).dedup.foldlM
    (fun sum index => addChecked sum (effectiveBalanceOf s index)) 0)

/-- `update_core` (b46f3d41e): the previous core, less the validators that are no longer candidates.

The entrants that fill its free seats or outrank its lowest-balance validators join it.

They stay within the entry budget.

The budget is `core_entry_balance`, plus `get_core_entry_churn_limit`, plus the departed balance.

It writes `core_entry_balance`: the kept budget when an entrant waits, 0 otherwise.

During an inactivity leak (9bc9e0553) no validator enters.

Then `core_entry_balance` gains the departed balance, so the freed seats refill after the leak.

It gains at most up to `MAX_EFFECTIVE_BALANCE_PQ` (56c37e91b).

The core is sorted. -/
def updateCore (config : Config) (rc : RingConfig) (s : RingState preset) (epoch : Epoch)
    (candidates : List ValidatorIndex) :
    Except RingError (RingState preset × List ValidatorIndex) := do
  let previous := (← getAttestingSet s (← arith (subChecked epoch 1))).core
  let core := (previous.filter (candidates.contains ·)).dedup
  -- The effective balance of the core validators that left funds their seats.
  let departed ← departedBalance s previous core
  -- No entrants while finality is stalled.
  if ← transition (isInInactivityLeak s.beacon) then
    let kept ← arith (addChecked s.coreEntryBalance departed)
    return ({ s with coreEntryBalance := min kept preset.MAX_EFFECTIVE_BALANCE_PQ },
      core.mergeSort (· ≤ ·))
  let budget ← arith (addChecked s.coreEntryBalance (← getCoreEntryChurnLimit config s))
  let budget ← arith (addChecked budget departed)
  let (core, waiting) ← admitEntrants rc s core (getCoreEntrants s core candidates) budget
  return ({ s with coreEntryBalance := waiting.getD 0 }, core.mergeSort (· ≤ ·))

/-- During an inactivity leak, `update_core` admits no entrant.

It reads the previous epoch and the set stored for it.

The core is that set's core less the validators that are no longer candidates, sorted.

The entry budget is not reset: `core_entry_balance` gains the departed balance (b46f3d41e).

It keeps at most `MAX_EFFECTIVE_BALANCE_PQ` (56c37e91b). -/
theorem updateCore_of_leak {config : Config} {rc : RingConfig} {s : RingState preset}
    {epoch : Epoch} {candidates : List ValidatorIndex}
    (leak : isInInactivityLeak s.beacon = .ok true) {result}
    (ok : updateCore config rc s epoch candidates = .ok result) :
    ∃ (previousEpoch : Epoch) (previousSet : AttestingSet) (departed kept : Gwei),
      arith (subChecked epoch 1) = .ok previousEpoch ∧
      getAttestingSet s previousEpoch = .ok previousSet ∧
      departedBalance s previousSet.core
        ((previousSet.core.filter (candidates.contains ·)).dedup) = .ok departed ∧
      addChecked s.coreEntryBalance departed = .ok kept ∧
      result = ({ s with coreEntryBalance := min kept preset.MAX_EFFECTIVE_BALANCE_PQ },
        ((previousSet.core.filter (candidates.contains ·)).dedup).mergeSort (· ≤ ·)) := by
  unfold updateCore at ok
  simp only [transition, leak, Except.mapError, bind, Except.bind, pure, Except.pure,
    ite_true] at ok
  split at ok
  · cases ok
  · rename_i previousEpoch previousEpochOk
    split at ok
    · cases ok
    · rename_i previousSet previousSetOk
      split at ok
      · cases ok
      · rename_i departed departedOk
        split at ok
        · cases ok
        · rename_i kept keptOk
          refine ⟨previousEpoch, previousSet, departed, kept, previousEpochOk, previousSetOk,
            departedOk, ?_, (Except.ok.inj ok).symm⟩
          unfold arith Except.mapError at keptOk
          split at keptOk
          · cases keptOk
          · rename_i value valueOk
            cases keptOk
            exact valueOk

/-! ## The orbit and the set (beacon-chain.md) -/

/-- `compute_orbit`: `min(ORBIT_SIZE, len(pool))` validators of `pool`.

They are drawn uniformly without replacement, and sorted.

Draw `i` is `pool[compute_shuffled_index(i, len(pool), seed)]`. -/
def computeOrbit (rc : RingConfig) (s : RingState preset) (epoch : Epoch)
    (pool : List ValidatorIndex) : Except RingError (List ValidatorIndex) := do
  let seed ← accessor (getSeed s.beacon epoch DOMAIN_ORBIT)
  let size := min rc.ORBIT_SIZE.toNat pool.length
  let count ← arith (ofNatChecked pool.length)
  let drawn ← (List.range size).mapM fun i => do
    let position ← accessor ((computeShuffledIndex preset i.toUInt64 count seed).mapError .shuffle)
    match pool[position.toNat]? with
    | some index => pure index
    | none => throw (.positionOutOfRange position pool.length)
  return drawn.mergeSort (· ≤ ·)

/-- `compute_attesting_set`: the attesting set of `epoch`.

It is `core`, and an orbit drawn from the other candidates. -/
def computeAttestingSet (rc : RingConfig) (s : RingState preset) (epoch : Epoch)
    (core candidates : List ValidatorIndex) : Except RingError AttestingSet := do
  let pool := candidates.filter (!core.contains ·)
  let orbit ← computeOrbit rc s epoch pool
  let count ← arith (ofNatChecked pool.length)
  -- `AttestingSetIndices` holds at most `ATTESTING_SET_LIMIT` indices.
  if ATTESTING_SET_LIMIT < core.length then throw (.attestingSetFull core.length)
  if ATTESTING_SET_LIMIT < orbit.length then throw (.attestingSetFull orbit.length)
  return ⟨epoch, core, orbit, count⟩

/-! ## The epoch steps (beacon-chain.md) -/

/-- `process_attesting_set_update`: fix the attesting set of the epoch after next. -/
def processAttestingSetUpdate (config : Config) (rc : RingConfig) (s : RingState preset) :
    Except RingError (RingState preset) := do
  let epoch ← arith (do addChecked (← addChecked (getCurrentEpoch s.beacon) preset.MIN_SEED_LOOKAHEAD) 1)
  let candidates := getAttestingCandidates s epoch
  let (s, core) ← updateCore config rc s epoch candidates
  return s.withSet epoch (← computeAttestingSet rc s epoch core candidates)

/-- `scale_orbit_deltas`: the deltas, with those of the previous epoch's orbit scaled.

Each such delta is multiplied by `orbit_candidate_count` and floor-divided by `len(orbit)`.

`process_rewards_and_penalties` applies it to each flag's deltas.

It does not apply it to the inactivity penalties. -/
def scaleOrbitDeltas (s : RingState preset) (rewards penalties : List Gwei) :
    Except RingError (List Gwei × List Gwei) := do
  let set ← getAttestingSet s (getPreviousEpoch s.beacon)
  let scale (deltas : List Gwei) (index : ValidatorIndex) : Except RingError (List Gwei) := do
    let some delta := deltas[index.toNat]? | throw (.positionOutOfRange index deltas.length)
    let scaled ← arith (do
      divChecked (← mulChecked delta set.orbitCandidateCount) set.orbit.length.toUInt64)
    return deltas.set index.toNat scaled
  set.orbit.foldlM (init := (rewards, penalties)) fun (rewards, penalties) index => do
    return (← scale rewards index, ← scale penalties index)

/-! ## Rewards and penalties (PQ beacon-chain.md)

`get_flag_index_deltas` at `6a1619b43` divides by the previous epoch's attesting stake.

The base reward still reads all current active stake.

The per-validator steps are EthLib's `addFlagDelta` and `addInactivityScorePenalty`. -/

/-- `get_unslashed_participating_indices`: the members of the attesting set of `epoch`.

They are those with the flag set and not slashed.

`epoch` is the previous or the current epoch. -/
def getUnslashedParticipatingIndices (s : RingState preset) (flagIndex : UInt64) (epoch : Epoch) :
    Except RingError (List ValidatorIndex) := do
  let current := getCurrentEpoch s.beacon
  let previous := getPreviousEpoch s.beacon
  unless epoch = previous ∨ epoch = current do
    throw (.accessor (.epochNotRecent epoch previous current))
  let participation :=
    if epoch = current then (s.beacon.currentEpochParticipation (by decide)).data
    else (s.beacon.previousEpochParticipation (by decide)).data
  let active ← getActiveValidatorIndices s epoch
  let participating ← active.filterM fun index => do
    let some flags := participation[index.toNat]? | throw (.accessor (.indexOutOfRange index))
    return hasFlag flags flagIndex
  participating.filterM fun index => do
    return !(← accessor (getValidator s.beacon index)).slashed

/-- `get_flag_index_deltas`: the rewards and penalties of one flag before orbit scaling.

The denominator counts the previous epoch's core and orbit. -/
def getFlagIndexDeltas (s : RingState preset) (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    Except RingError (Array Gwei × Array Gwei) := do
  let size := s.beacon.validators.data.size
  let epoch := getPreviousEpoch s.beacon
  let participating ← getUnslashedParticipatingIndices s flagIndex.val.toUInt64 epoch
  let participatingBalance ← accessor (getTotalBalance s.beacon participating)
  let previous ← getActiveValidatorIndices s epoch
  let increment := preset.EFFECTIVE_BALANCE_INCREMENT
  let activeIncrements := (← accessor (getTotalBalance s.beacon previous)) / increment
  let stake ← getTotalActiveStake s
  let zeros : Array Gwei := Array.replicate size 0
  let eligible ← getEligibleValidatorIndices s
  transition (eligible.foldlM (addFlagDelta s.beacon flagIndex (markIndices size participating) stake
    (participatingBalance / increment) activeIncrements) (zeros, zeros))

/-- `get_inactivity_penalty_deltas` (Bellatrix): the penalties of eligible validators.

Only those that missed the timely target pay one, by their inactivity score.

There are no rewards, and no orbit scaling. -/
def getInactivityPenaltyDeltas (config : Config) (s : RingState preset) :
    Except RingError (Array Gwei × Array Gwei) := do
  let size := s.beacon.validators.data.size
  let matching ← getUnslashedParticipatingIndices s TIMELY_TARGET_FLAG_INDEX
    (getPreviousEpoch s.beacon)
  let eligible ← getEligibleValidatorIndices s
  let penalties ← transition (eligible.foldlM
    (addInactivityScorePenalty config s.beacon (by decide) (markIndices size matching))
    (Array.replicate size 0))
  return (Array.replicate size 0, penalties)

/-- The deltas `process_rewards_and_penalties` applies, in its order.

First come each flag's deltas with the orbit scaled, by flag index.

Then come the inactivity deltas, unscaled. -/
def getRewardsAndPenaltiesDeltas (config : Config) (s : RingState preset) :
    Except RingError (List (List Gwei × List Gwei)) := do
  let flagDeltas ← (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM fun flagIndex => do
    let (rewards, penalties) ← getFlagIndexDeltas s flagIndex
    scaleOrbitDeltas s rewards.toList penalties.toList
  let (rewards, penalties) ← getInactivityPenaltyDeltas config s
  return flagDeltas ++ [(rewards.toList, penalties.toList)]

/-- `process_rewards_and_penalties` [Modified in PQ] at 48c8fb1c7.

It does nothing at the genesis epoch.

Otherwise it applies each list of deltas in turn, by increasing index, reward then penalty.

`pq-orbit` 21ca930a0 leaves it unmodified and scales the orbit in `get_flag_index_deltas`. -/
def processRewardsAndPenalties (config : Config) (s : RingState preset) :
    Except RingError (RingState preset) := do
  if getCurrentEpoch s.beacon = GENESIS_EPOCH then return s
  let deltas ← getRewardsAndPenaltiesDeltas config s
  let beacon ← transition (deltas.foldlM
    (fun beacon (rewards, penalties) => applyAllDeltas beacon (rewards.toArray, penalties.toArray))
    s.beacon)
  return { s with beacon }

/-! ## Attestations (beacon-chain.md, Modified `process_attestation`)

The ring changes one line of the Gloas `process_attestation`.

The proposer's reward for a newly set flag counts the attester's base reward.

It counts it through `get_attester_base_reward` (1dd41bfa6).

The model gives that step, the flag loop and the proposer reward.

The checks, committees, signature and builder payment weight before and after it are Gloas's. -/

/-- `get_attester_base_reward`: the base reward of `index` for attesting at `epoch`.

For a validator of the orbit it is multiplied as its flag rewards are.

That is by `orbit_candidate_count` over `len(orbit)`.

The base reward reads all active stake. -/
def getAttesterBaseReward (s : RingState preset) (index : ValidatorIndex) (epoch : Epoch) :
    Except RingError Gwei := do
  let baseReward ← accessor (getBaseReward s.beacon (← getTotalActiveStake s) index)
  let set ← getAttestingSet s epoch
  if !set.orbit.contains index then return baseReward
  -- `index` is in the orbit, so `len(orbit)` is not 0.
  arith (do divChecked (← mulChecked baseReward set.orbitCandidateCount) set.orbit.length.toUInt64)

/-- One flag of one attester in the loop of `process_attestation`.

It sets the flag if the attestation earns it and the attester does not hold it.

Then it adds `get_attester_base_reward · weight` to the proposer reward numerator. -/
def addAttesterFlag (s : RingState preset) (targetEpoch : Epoch) (earned : List UInt64)
    (index : ValidatorIndex) (step : ParticipationFlags × Gwei)
    (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) : Except RingError (ParticipationFlags × Gwei) := do
  let (flags, numerator) := step
  let flagIndex := flag.val.toUInt64
  if flagIndex ∈ earned ∧ hasFlag flags flagIndex = false then
    let reward ← getAttesterBaseReward s index targetEpoch
    let weighted ← arith (mulChecked reward (participationFlagWeight .pq flag))
    return (addFlag flags flagIndex, ← arith (addChecked numerator weighted))
  else return (flags, numerator)

/-- The flag loop and the proposer reward of `process_attestation`.

It gives the participation of the target epoch with each attester's earned flags set.

It also gives the proposer reward.

It is `numerator // denominator`.

The denominator is `(WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR // PROPOSER_WEIGHT`.
-/
def attestationProposerReward (s : RingState preset) (targetEpoch : Epoch) (earned : List UInt64)
    (attesters : List ValidatorIndex) (participation : Array ParticipationFlags) :
    Except RingError (Array ParticipationFlags × Gwei) := do
  let (participation, numerator) ← attesters.foldlM (init := (participation, (0 : Gwei)))
    fun (participation, numerator) index => do
      let some flags := participation[index.toNat]? | throw (.accessor (.indexOutOfRange index))
      let (flags, numerator) ← (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).foldlM
        (addAttesterFlag s targetEpoch earned index) (flags, numerator)
      return (participation.set! index.toNat flags, numerator)
  let denominator := (WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT
  return (participation, numerator / denominator)

/-! ## Exits and registry updates

The ring drops the PQ modification of `process_registry_updates` (b002504af :1843–1870).

Without that modification ("no activations"), the ring runs Electra's pass.

Its exit books churn of the attesting set's total.

That is Gloas `compute_exit_epoch_and_update_churn` over `getExitChurnLimit`.

At PQ an exit keeps the registration (beacon-chain.md).

`EthLib.Consensus.processRegistryUpdates` now runs Electra's pass at `.pq` too.

The model keeps its own pass over `RingState`. -/

/-- `compute_exit_epoch_and_update_churn` (Gloas, EIP-8061).

The churn of exits is over the attesting set's total. -/
def computeExitEpochAndUpdateChurn (config : Config) (s : RingState preset) (exitBalance : Gwei) :
    Except RingError (RingState preset × Epoch) := do
  let firstEpoch ← arith (computeActivationExitEpoch preset (getCurrentEpoch s.beacon))
  let perEpochChurn ← getExitChurnLimit config s
  let (epoch, left) ← arith (churnQueue (s.beacon.earliestExitEpoch (by decide)) firstEpoch
    perEpochChurn (s.beacon.exitBalanceToConsume (by decide)) exitBalance)
  return ({ s with beacon := { s.beacon with
    exitBalanceToConsume := fun _ => left, earliestExitEpoch := fun _ => epoch } }, epoch)

/-- `initiate_validator_exit` [Modified in PQ:EIP8530] starts an exit at the exit queue's epoch.

An exit already started is kept, and the registration stays. -/
def initiateValidatorExit (config : Config) (s : RingState preset) (index : ValidatorIndex) :
    Except RingError (RingState preset) := do
  let validator ← accessor (getValidator s.beacon index)
  if validator.exitEpoch != FAR_FUTURE_EPOCH then return s
  let (s, exitEpoch) ← computeExitEpochAndUpdateChurn config s validator.effectiveBalance
  let withdrawableEpoch ← arith (addChecked exitEpoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
  let beacon ← accessor (s.beacon.setValidator index { validator with exitEpoch, withdrawableEpoch })
  return { s with beacon }

/-- `process_registry_updates` (Electra, unmodified at PQ in 1dd41bfa6).

It is one pass over the registry that queues, ejects and activates.

The attesting sets and `core_entry_balance` stay. -/
def processRegistryUpdates (config : Config) (s : RingState preset) :
    Except RingError (RingState preset) := do
  let currentEpoch := getCurrentEpoch s.beacon
  let activationEpoch ← arith (computeActivationExitEpoch preset currentEpoch)
  (List.range s.beacon.validators.data.size).foldlM (init := s) fun s position => do
    let validator ← accessor (getValidatorAt s.beacon position)
    if isEligibleForActivationQueue preset .pq validator then
      let activationEligibilityEpoch ← arith (addChecked currentEpoch 1)
      let beacon ← accessor (s.beacon.setValidatorAt position
        { validator with activationEligibilityEpoch })
      return { s with beacon }
    else if isActiveValidator validator currentEpoch &&
        validator.effectiveBalance ≤ config.EJECTION_BALANCE then
      initiateValidatorExit config s (← arith (ofNatChecked position))
    else if isEligibleForActivation s.beacon validator then
      let beacon ← accessor (s.beacon.setValidatorAt position { validator with activationEpoch })
      return { s with beacon }
    else return s

/-! ## Committees and fast confirmation (fork-choice.md, Modified `get_slot_committee`) -/

/-- `get_committee_count_per_slot`, over the attesting set of `epoch`. -/
def getCommitteeCountPerSlot (s : RingState preset) (epoch : Epoch) : Except RingError UInt64 := do
  return committeeCountOf preset (← arith (ofNatChecked (← getActiveValidatorIndices s epoch).length))

/-- `get_beacon_committee`, cut from the attesting set of the slot's epoch. -/
def getBeaconCommittee (s : RingState preset) (slot : Slot) (index : CommitteeIndex) :
    Except RingError (Array ValidatorIndex) := do
  let epoch := computeEpochAtSlot preset slot
  let perSlot ← getCommitteeCountPerSlot s epoch
  let active ← getActiveValidatorIndices s epoch
  let seed ← accessor (getSeed s.beacon epoch DOMAIN_BEACON_ATTESTER)
  let position ← arith (do addChecked (← mulChecked (slot % preset.SLOTS_PER_EPOCH) perSlot) index)
  let count ← arith (mulChecked perSlot preset.SLOTS_PER_EPOCH)
  accessor ((computeCommittee preset active.toArray seed position count).mapError .shuffle)

/-- The committee part of `get_slot_committee` [Modified in PQ:EIP8558].

It gives the members of every committee of `slot`, read from the shuffling source `source`.

The spec takes as source the state of the head's ancestor at `slot`.

If that state is from an earlier epoch, it is processed to the start of the slot's epoch.

The model has no ring store, so lanes take that choice of source as a named hypothesis.

The code mirror (R5) discharges it. -/
def getSlotCommitteeOf (source : RingState preset) (slot : Slot) :
    Except RingError (Std.TreeSet ValidatorIndex) := do
  let count ← getCommitteeCountPerSlot source (computeEpochAtSlot preset slot)
  (List.range count.toNat).foldlM (init := ∅) fun participants i => do
    let committee ← getBeaconCommittee source slot i.toUInt64
    return committee.foldl (·.insert ·) participants

/-! ## Fork choice (fork-choice.md, 7f27e3d9f) -/

/-- `get_fork_choice_indices`: the validators whose latest messages fork choice counts.

That is for a store at epoch `storeEpoch` (`get_current_store_epoch(store)`).

Take `state` at most one epoch behind.

Then they are the attesting sets of its epoch and the next together.

When it is further behind, they are the core of its epoch only.

The justified checkpoint state is that far behind when justification is delayed.

The result is sorted, without duplicates. -/
def getForkChoiceIndices (storeEpoch : Epoch) (s : RingState preset) :
    Except RingError (List ValidatorIndex) := do
  let epoch := getCurrentEpoch s.beacon
  let nextEpoch ← arith (addChecked epoch 1)
  if nextEpoch < storeEpoch then
    return (← getAttestingSet s epoch).core.dedup.mergeSort (· ≤ ·)
  let current ← getActiveValidatorIndices s epoch
  let next ← getActiveValidatorIndices s nextEpoch
  return (current ++ next).dedup.mergeSort (· ≤ ·)

/-- `calculate_committee_fraction` [Modified in PQ:EIP8558].

It is `committee_percent` percent of a slot's share of the unslashed stake of an attesting set.

That set is the one of the epoch after that of `state`.

The proposer boost and the reorg thresholds read it. -/
def calculateCommitteeFraction (s : RingState preset) (committeePercent : UInt64) :
    Except RingError Gwei := do
  let next ← arith (addChecked (getCurrentEpoch s.beacon) 1)
  let indices ← (← getActiveValidatorIndices s next).filterM fun index => do
    return !(← accessor (getValidator s.beacon index)).slashed
  let totalBalance ← accessor (getTotalBalance s.beacon indices)
  let committeeWeight ← arith (divChecked totalBalance preset.SLOTS_PER_EPOCH)
  arith (do divChecked (← mulChecked committeeWeight committeePercent) 100)

/-- The end of `compute_committee_weight_between_slots` [Modified in PQ:EIP8558].

It is the total balance, in `balance_source`, of the participants of the counted slots.

Fork choice counts the votes of those slots.

The spec drops the shortcut that returned the whole epoch's total. -/
def committeeWeightOf (storeEpoch : Epoch) (balanceSource : RingState preset)
    (participants : List ValidatorIndex) : Except RingError Gwei := do
  let voters ← getForkChoiceIndices storeEpoch balanceSource
  accessor (getTotalBalance balanceSource.beacon (participants.filter (voters.contains ·)))

/-! ## The fork upgrade (fork.md, `compute_upgrade_attesting_set` and `upgrade_to_pq`) -/

/-- The ring at the end of `upgrade_to_pq` before its sets: every set the SSZ default, no budget. -/
def initialRingState (post : BeaconState preset .pq) : RingState preset :=
  ⟨post, Vector.replicate ATTESTING_SET_EPOCHS (.empty 0), 0⟩

/-- `compute_upgrade_attesting_set`: the set of `epoch` at the upgrade.

Its core is the largest candidates that are not exiting, at most `CORE_SIZE` of them.

It has no entry budget.

Its orbit is drawn from the others. -/
def computeUpgradeAttestingSet (rc : RingConfig) (post : RingState preset)
    (epoch : Epoch) : Except RingError AttestingSet := do
  let candidates := getAttestingCandidates post epoch
  let core := (getCoreEntrants post [] candidates).take rc.CORE_SIZE.toNat
  computeAttestingSet rc post epoch (core.mergeSort (· ≤ ·)) candidates

/-- The ring's part of `upgrade_to_pq`.

It writes an empty set for the epoch before the upgrade, when there is one.

Then it writes the sets of the upgrade epoch and the next. -/
def upgradeAttestingSets (rc : RingConfig) (post : BeaconState preset .pq) :
    Except RingError (RingState preset) := do
  let s := initialRingState post
  let epoch := getCurrentEpoch post
  -- The epoch before the upgrade is left to Heze: no validator attests in it (48c8fb1c7).
  let s := if GENESIS_EPOCH < epoch then s.withSet (epoch - 1) (.empty (epoch - 1)) else s
  -- The attesting sets of the upgrade epoch and the next.
  let next ← arith (addChecked epoch 1)
  [epoch, next].foldlM (init := s) fun s nextEpoch => do
    return s.withSet nextEpoch (← computeUpgradeAttestingSet rc s nextEpoch)

/-! ## Proposers (beacon-chain.md, Modified `get_beacon_proposer_indices`) -/

/-- `get_beacon_proposer_indices` [Modified in PQ:EIP8558]: proposers drawn by effective balance.

They are drawn from the attesting candidates of `epoch`, in the attesting set or not (b471df7f2). -/
def getBeaconProposerIndices (s : RingState preset) (epoch : Epoch) :
    Except RingError (Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat) := do
  let indices := getAttestingCandidates s epoch
  let seed ← accessor (getSeed s.beacon epoch DOMAIN_BEACON_PROPOSER)
  accessor (computeProposerIndices s.beacon epoch seed indices.toArray)

/-- The proposer lookahead of the upgrade.

It holds the proposers of the upgrade epoch and of the next `MIN_SEED_LOOKAHEAD` epochs, in turn. -/
def initializeProposerLookahead (s : RingState preset) :
    Except RingError
      (Vector ValidatorIndex ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)) := do
  let epochs ← (Vector.range (preset.MIN_SEED_LOOKAHEAD.toNat + 1)).mapM fun offset => do
    getBeaconProposerIndices s (← arith (addChecked (getCurrentEpoch s.beacon) offset.toUInt64))
  return epochs.flatten

/-! ## The fork upgrade (fork.md, `compute_validators` and `upgrade_to_pq`) -/

/-- `compute_validators` [New in PQ:EIP8530] (fork.md at 1747ff569).

It gives the validators of the merged Heze state their XMSS keys and VRF roots (`upgradePqKeys`).

A validator registered in `get_validator_pq_registrations` keeps its epochs and its registered key.

Any other one takes the key derived from its BLS key, and exits at the upgrade epoch.

Unless slashed, it is withdrawable `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY` epochs later.

Each validator takes its sweep threshold from `sweepThresholds` (`upgradeSweepThreshold`). -/
def computeValidators (config : Config) (sweepThresholds : Std.TreeMap Nat Gwei)
    (pre : BeaconState preset .hegota) : Except RingError (Array Validator) := do
  let epoch := getCurrentEpoch pre
  let registered := pqRegisteredIndices pre
  pre.validators.data.toList.zipIdx.toArray.mapM fun (validator, index) => do
    let keyed := upgradeSweepThreshold preset sweepThresholds index
      (upgradePqKeys (upgradePqData pre index) validator)
    if registered.contains index then return keyed
    let exitEpoch := min validator.exitEpoch epoch
    let withdrawableEpoch ← if validator.slashed then pure validator.withdrawableEpoch
      else do
        let late ← arith (addChecked epoch config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)
        pure (min validator.withdrawableEpoch late)
    return { keyed with exitEpoch, withdrawableEpoch }

/-- `compute_builders` [New in PQ:EIP8530] (fork.md at 1747ff569), as EthLib computes it.

It gives the builders of the merged Heze state their XMSS keys.

A registered one keeps its epochs; any other one is withdrawable at the upgrade epoch, or sooner. -/
def computeBuilders (pre : BeaconState preset .hegota) : Builders .pq :=
  EthLib.Consensus.computeBuilders pre

/-- The builder that pays a pending payment, `pre.builders[payment.withdrawal.builder_index]`. -/
def paymentBuilder (pre : BeaconState preset .hegota) (payment : BuilderPendingPayment) :
    Except RingError Builder :=
  let index := payment.withdrawal.builderIndex
  match (pre.builders (by decide)).data[index.toNat]? with
  | some builder => .ok builder
  | none => .error (.positionOutOfRange index (pre.builders (by decide)).data.size)

/-- `compute_builder_pending_withdrawals` [New in PQ:EIP8530] (fork.md): the builder withdrawals.

The pending payments of unregistered builders that reached the quorum are appended. -/
def computeBuilderPendingWithdrawals (pre : BeaconState preset .hegota) :
    Except RingError BuilderPendingWithdrawals := do
  let builderPubkeys := (pre.builderPqRegistrations (by decide)).data.toList.map (·.builderPubkey)
  let quorum ← accessor (getBuilderPaymentQuorumThreshold pre)
  let paid ← (pre.builderPendingPayments (by decide)).elements.toList.filterMapM fun payment => do
    if payment.withdrawal.amount == 0 then return none
    let builder ← paymentBuilder pre payment
    if !builderPubkeys.contains builder.pubkey && quorum ≤ payment.weight then
      return some payment.withdrawal
    return none
  return ⟨(pre.builderPendingWithdrawals (by decide)).data ++ paid.toArray⟩

/-- `compute_builder_pending_payments` [New in PQ:EIP8530] (fork.md): the builder pending payments.

Those of unregistered builders are cleared. -/
def computeBuilderPendingPayments (pre : BeaconState preset .hegota) :
    Except RingError (BuilderPendingPayments preset) := do
  let builderPubkeys := (pre.builderPqRegistrations (by decide)).data.toList.map (·.builderPubkey)
  let payments ← (pre.builderPendingPayments (by decide)).elements.mapM fun payment => do
    if payment.withdrawal.amount == 0 then return payment
    let builder ← paymentBuilder pre payment
    if !builderPubkeys.contains builder.pubkey then return BuilderPendingPayment.empty
    return payment
  return .ofVector payments

/-- `upgrade_to_pq` (fork.md at 1747ff569), line for line.

It runs EthLib's `processValidatorPqRegistrations`, which merges the consolidation entries.

It passes the thresholds that the pass returns to `compute_validators` and `upgradeToPqMerged`.

It builds the PQ state with the ring's `compute_validators`, and carries the departure queues.

It writes the attesting sets of the upgrade epoch and the next, and draws the proposer lookahead.

It carries the fork versions, the balances, the participation and the registrations.

It also carries the payload and PTC fields.

Those fields come from EthLib's `upgradeToPqMerged` on the merged state.

That lets the model build on both EthLib bases.

That call can fail where the spec does not.

The call builds EthLib's attesting sets, then draws the proposers from the registry.

The proposer draw scans the active, unslashed validators, not the sets.

Since 196f71028 it then redraws the PTC of the upgrade epoch and the next from those sets.

The upgrade at 48c8fb1c7 does not redraw: it only cuts Heze's PTC to `PTC_SIZE_PQ` members.

No ring reader reads the attesting sets it writes into the beacon state after the call. -/
def upgradeToPqRing (config : Config) (rc : RingConfig) (pre : BeaconState preset .hegota) :
    Except RingError (RingState preset) := do
  -- `epoch = heze.get_current_epoch(pre)` comes first (fork.md :499 at 3d396fa7a).
  --
  -- It fails for `SLOTS_PER_EPOCH = 0` even when no consolidation entry moves.
  let _ ← arith (divChecked pre.slot preset.SLOTS_PER_EPOCH)
  let (pre, sweepThresholds) ← accessor (processValidatorPqRegistrations pre)
  let validators ← computeValidators config sweepThresholds pre
  -- The builders that did not register exit (as in EIP-8530).
  let builders := computeBuilders pre
  let payments ← computeBuilderPendingPayments pre
  let builderWithdrawals ← computeBuilderPendingWithdrawals pre
  -- The fields the ring carries from the Heze state are those of EthLib's `upgradeToPqMerged`.
  --
  -- Both EthLib bases export it (the b002504af main line and the ring mirror).
  --
  -- The ring's own fields are written over them.
  --
  -- So this also fails where `upgradeToPqMerged` fails: see the note above.
  --
  -- The window of payload timeliness committees comes from it too, drawn on EthLib's sets.
  --
  -- PQ-FORK records that mirror gap.
  --
  -- It is in the entry "The upgrade redraws the PTC of the upgrade epoch and the next".
  let base ← transition (upgradeToPqMerged config sweepThresholds pre)
  let post : BeaconState preset .pq := { base with
    validators := .ofData validators fun before => absurd before (by decide)
    -- The departure queues carry over from the merged Heze state (fork.md at 1747ff569).
    proposerLookahead := fun _ => Vector.replicate _ 0
    builders := fun _ => builders
    builderPendingPayments := fun _ => payments
    builderPendingWithdrawals := fun _ => builderWithdrawals }
  -- The attesting sets of the upgrade epoch and the next.
  let s ← upgradeAttestingSets rc post
  -- The proposers of the upgrade epoch and the next.
  let lookahead ← initializeProposerLookahead s
  return { s with beacon := { s.beacon with proposerLookahead := fun _ => lookahead } }

end EthLib.Consensus.Ring
