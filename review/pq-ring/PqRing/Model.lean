import EthLib.Consensus.Churn
import EthLib.Consensus.Shuffle
import EthLib.Consensus.Participation
import EthLib.Consensus.WeakSubjectivity
import EthLib.Consensus.Transition.EpochRewards
import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Transition.PqRegistrations
import EthLib.Consensus.Transition.BuilderRequests
import Mathlib.Data.List.Dedup

/-!
# The PQ attesting-set ring (core + orbit), from the spec branch

This file translates the ring of consensus-specs `pq-fast/gloas-min-ring` at [fa80959a1] (WIP,
one commit on b002504af) line for line, on the b002504af PQ state of this branch. It began as a
sketch of pq-cl `investigations/uniform-dynasties/orbit-structure.md` at a28d10b. `beacon-chain.md`,
`fork.md` and `weak-subjectivity.md` below are the files of `specs/_features/pq` at fa80959a1.

Ring lanes state their properties against these names in their own files under
`review/pq-ring/PqRing/` (#13 r554). A rename needs a ruling on #13. The code mirror of these
functions in `EthLib.Consensus` (R5, `work/fradamt/pq-ring`) uses the same names.

## How the model sits on the b002504af model

- `RingState` wraps `BeaconState preset .pq` with the two new fields of the spec
  (`attesting_sets`, `core_entry_balance`). The b002504af attester records stay in the wrapped
  state, and nothing here reads them.
- `getActiveValidatorIndices` is the spec's modified `get_active_validator_indices`. Every churn
  limit and the weak subjectivity period read the attesting set's total through it, as the
  spec's note to that function says; so the model has its own churn readers
  (`getExitChurnLimit`, `getActivationChurnLimit`, `getConsolidationChurnLimit`), with the Gloas
  formulas of `EthLib.Consensus.Churn` over that total. Only the base reward reads all active
  stake (`getTotalActiveStake`).
- `ORBIT_SIZE` is a configuration value of the spec that `EthLib.Consensus.Config` lacks, so it is
  a field of `RingConfig`. `MAX_ACTIVE_VALIDATORS` is 6144 in the spec and still `2^14` in
  `Config.mainnet` and `Config.minimal`; `ringMainnetConfig` and `ringMinimalConfig` carry 6144.
- Python sets are lists without duplicates: `set(a) & set(b)` is `(a.filter (b.contains ·)).dedup`,
  `set.add` is `List.insert`, `set.remove` is `List.erase`.
- A validator read at an index outside the registry raises in Python. The predicates below return
  `false` there, and the balance and exit readers return 0 and `FAR_FUTURE_EPOCH`, as
  `isRefillCandidate` does. Every index they read is a registered candidate.
- uint64 overflow, which raises in Python, is `RingError.arith`; the `assert` of
  `get_attesting_set` is `RingError.staleAttestingSet`; `min` of an empty core is
  `RingError.emptyCore`.

## Schedule (beacon-chain.md, Modified `process_epoch`)

`processAttestingSetUpdate` runs after `process_proposer_lookahead` and before
`process_ptc_window`. The model does not yet place it in the epoch schedule of
`EthLib.Consensus.Transition`.

[fa80959a1]: https://github.com/ethlabs-org/consensus-specs/tree/fa80959a1/specs/_features/pq
-/

namespace EthLib.Consensus.Ring

open Base Uint64

/-! ## Parameters and containers (beacon-chain.md: Types, Constants, Presets, Configs) -/

/-- `ATTESTING_SET_EPOCHS`: the ring holds epochs `current - 2` (fast confirmation) to
`current + 1` (duties). -/
def ATTESTING_SET_EPOCHS : Nat := 4

/-- `DOMAIN_ORBIT`: the seed domain of the orbit draw, `0x12000000`. -/
def DOMAIN_ORBIT : DomainType := #v[0x12, 0x00, 0x00, 0x00]

/-- The ring's configuration value that `Config` lacks. -/
structure RingConfig where
  /-- `ORBIT_SIZE`: the most validators drawn into the orbit of an epoch. -/
  ORBIT_SIZE : UInt64

/-- The mainnet ring configuration: `ORBIT_SIZE = 2^11`. -/
def RingConfig.mainnet : RingConfig := ⟨2 ^ 11⟩

/-- The minimal ring configuration: `ORBIT_SIZE = 2^11`, as on mainnet. -/
def RingConfig.minimal : RingConfig := ⟨2 ^ 11⟩

/-- The mainnet configuration with the ring's core of 6144 (configs/mainnet.yaml). -/
def ringMainnetConfig : Config := { Config.mainnet with MAX_ACTIVE_VALIDATORS := 6144 }

/-- The minimal configuration with the ring's core of 6144 (configs/minimal.yaml). -/
def ringMinimalConfig : Config := { Config.minimal with MAX_ACTIVE_VALIDATORS := 6144 }

/-- `AttestingSet`: the epoch, the core and the orbit of that epoch, and how many validators the
orbit was drawn from. -/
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
  /-- `attesting_sets`: the sets of epochs `current - 2` to `current + 1`, by `epoch % 4`. -/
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

/-- The registered validators, in registration order:
`[registration.validator_index for registration in state.validator_pq_registrations]`. -/
def registeredIndices (s : RingState preset) : List ValidatorIndex :=
  (s.beacon.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)

/-- `state.validators[index].effective_balance`, 0 outside the registry. -/
def effectiveBalanceOf (s : RingState preset) (index : ValidatorIndex) : Gwei :=
  (s.beacon.validators.data[index.toNat]?.map (·.effectiveBalance)).getD 0

/-- `state.validators[index].exit_epoch`, `FAR_FUTURE_EPOCH` outside the registry. -/
def exitEpochOf (s : RingState preset) (index : ValidatorIndex) : Epoch :=
  (s.beacon.validators.data[index.toNat]?.map (·.exitEpoch)).getD FAR_FUTURE_EPOCH

/-! ## Predicates (beacon-chain.md :1014–1058) -/

/-- `has_finalized_registration`: the validator's eligibility epoch, which a late registration
also sets, is at or before the finalized epoch. -/
def hasFinalizedRegistration (s : RingState preset) (index : ValidatorIndex) : Bool :=
  match s.beacon.validators.data[index.toNat]? with
  | some validator => validator.activationEligibilityEpoch ≤ s.beacon.finalizedCheckpoint.epoch
  | none => false

/-- `is_attesting_candidate`: the validator is active at `epoch`, not slashed, and its
registration is finalized. The caller passes registered indices. -/
def isAttestingCandidate (s : RingState preset) (index : ValidatorIndex) (epoch : Epoch) :
    Bool :=
  match s.beacon.validators.data[index.toNat]? with
  | some validator =>
    if !isActiveValidator validator epoch || validator.slashed then false
    else hasFinalizedRegistration s index
  | none => false

/-! ## Accessors (beacon-chain.md :1131–1240) -/

/-- `get_attesting_set`: the set of `epoch`. Before the fork it is `AttestingSet(epoch=epoch)`;
otherwise the ring slot must hold the set of `epoch`. -/
def getAttestingSet (s : RingState preset) (epoch : Epoch) : Except RingError AttestingSet := do
  if epoch < s.beacon.forkVersions.epoch then return .empty epoch
  let set := s.setAt epoch
  unless set.epoch == epoch do throw (.staleAttestingSet epoch set.epoch)
  return set

/-- `get_active_validator_indices` [Modified in PQ]: the attesting set of `epoch`, core and
orbit together, sorted. -/
def getActiveValidatorIndices (s : RingState preset) (epoch : Epoch) :
    Except RingError (List ValidatorIndex) := do
  let set ← getAttestingSet s epoch
  return (set.core ++ set.orbit).mergeSort (· ≤ ·)

/-- `is_attesting_validator`: the validator is in the attesting set of `epoch`. -/
def isAttestingValidator (s : RingState preset) (index : ValidatorIndex) (epoch : Epoch) :
    Except RingError Bool := do
  return (← getActiveValidatorIndices s epoch).contains index

/-- `get_eligible_validator_indices` [Modified in PQ]: the previous epoch's attesting set, and
the slashed validators not yet withdrawable, in registry order. -/
def getEligibleValidatorIndices (s : RingState preset) :
    Except RingError (List ValidatorIndex) := do
  let previousEpoch := getPreviousEpoch s.beacon
  let attestingIndices ← getActiveValidatorIndices s previousEpoch
  let next ← arith (addChecked previousEpoch 1)
  return s.beacon.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if attestingIndices.contains index.toUInt64 ||
        (validator.slashed && next < validator.withdrawableEpoch) then some index.toUInt64
    else none

/-- `get_attesting_candidates`: the registered validators that can be in the attesting set of
`epoch`, in registration order. -/
def getAttestingCandidates (s : RingState preset) (epoch : Epoch) : List ValidatorIndex :=
  (registeredIndices s).filter (isAttestingCandidate s · epoch)

/-- `get_total_active_balance`: the attesting set's total, as every churn limit reads it. -/
def getTotalActiveBalance (s : RingState preset) : Except RingError Gwei := do
  let active ← getActiveValidatorIndices s (getCurrentEpoch s.beacon)
  accessor (getTotalBalance s.beacon active)

/-- `get_total_active_stake`: the effective balance of every active validator, in the attesting
set or not. A position of `2^64` or more wraps, where the spec fails. -/
def getTotalActiveStake (s : RingState preset) : Except RingError Gwei :=
  let epoch := getCurrentEpoch s.beacon
  accessor (getTotalBalance s.beacon
    (s.beacon.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if isActiveValidator validator epoch then some index.toUInt64 else none))

/-- `get_base_reward_per_increment` [Modified in PQ]: over all active stake. -/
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

/-- `get_core_entry_churn_limit`: the effective balance that may enter the core per epoch, half
the consolidation churn. -/
def getCoreEntryChurnLimit (config : Config) (s : RingState preset) : Except RingError Gwei := do
  return (← getConsolidationChurnLimit config s) / 2

/-- `compute_weak_subjectivity_period` [Modified in PQ] (weak-subjectivity.md): exit churn at
2/3, activation churn at 1/3, consolidation churn and core entry churn at 1, over the attesting
set's total. -/
def computeWeakSubjectivityPeriod (config : Config) (s : RingState preset) :
    Except RingError Epoch := do
  let t ← getTotalActiveBalance s
  let exitPart := (← arith (mulChecked 2 (← getExitChurnLimit config s))) / 3
  let delta ← arith (addChecked exitPart ((← getActivationChurnLimit config s) / 3))
  let delta ← arith (addChecked delta (← getConsolidationChurnLimit config s))
  let delta ← arith (addChecked delta (← getCoreEntryChurnLimit config s))
  arith (balanceChurnPeriod config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY t delta)

/-! ## The core (beacon-chain.md :1286–1336, :1473–1527) -/

/-- `get_core_entrants`: the candidates outside `core` that are not exiting, by effective
balance from the largest, then by index. The sort is stable, as Python's `sorted`. -/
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

/-- `get_smallest_core_validator_index`: the core validator with the smallest effective balance,
the highest index on a tie. Python's `min` of an empty set raises. -/
def getSmallestCoreValidatorIndex (s : RingState preset) (core : List ValidatorIndex) :
    Except RingError ValidatorIndex :=
  match core with
  | [] => throw .emptyCore
  | first :: rest => return rest.foldl (fun best i => if ranksBelow s i best then i else best) first

/-- `can_enter_core`: a free place, or more effective balance than the smallest core validator.
The core validator wins a tie. -/
def canEnterCore (config : Config) (s : RingState preset) (core : List ValidatorIndex)
    (index : ValidatorIndex) : Except RingError Bool := do
  if core.length < config.MAX_ACTIVE_VALIDATORS.toNat then return true
  let smallest ← getSmallestCoreValidatorIndex s core
  return effectiveBalanceOf s smallest < effectiveBalanceOf s index

/-- `enter_core`: add `index`, in place of the smallest core validator if the core is full. -/
def enterCore (config : Config) (s : RingState preset) (core : List ValidatorIndex)
    (index : ValidatorIndex) : Except RingError (List ValidatorIndex) := do
  let core ← if config.MAX_ACTIVE_VALIDATORS.toNat ≤ core.length then
      pure (core.erase (← getSmallestCoreValidatorIndex s core))
    else pure core
  return core.insert index

/-- The loop of `update_core` over the entrants, from a core and a budget.

It returns the core and, when an entrant waits for budget (`balance > budget`), the budget kept
for it. It returns `none` when the entrants run out or one cannot outrank the core (`break`). -/
def admitEntrants (config : Config) (s : RingState preset) :
    List ValidatorIndex → List ValidatorIndex → Gwei →
      Except RingError (List ValidatorIndex × Option Gwei)
  | core, [], _ => return (core, none)
  | core, index :: rest, budget => do
    if !(← canEnterCore config s core index) then return (core, none)
    let balance := effectiveBalanceOf s index
    -- Keep the budget for the entrant that waits.
    if budget < balance then return (core, some budget)
    let core ← enterCore config s core index
    -- `balance ≤ budget`, so the subtraction does not wrap.
    admitEntrants config s core rest (budget - balance)

/-- `update_core`: the core of the epoch before, less those no longer candidates, with entrants
that outrank its smallest validators, as the entry budget allows. It writes
`core_entry_balance`: the kept budget when an entrant waits, 0 otherwise. The core is sorted. -/
def updateCore (config : Config) (s : RingState preset) (epoch : Epoch)
    (candidates : List ValidatorIndex) :
    Except RingError (RingState preset × List ValidatorIndex) := do
  let previous := (← getAttestingSet s (← arith (subChecked epoch 1))).core
  let core := (previous.filter (candidates.contains ·)).dedup
  let budget ← arith (addChecked s.coreEntryBalance (← getCoreEntryChurnLimit config s))
  let (core, waiting) ← admitEntrants config s core (getCoreEntrants s core candidates) budget
  return ({ s with coreEntryBalance := waiting.getD 0 }, core.mergeSort (· ≤ ·))

/-! ## The orbit and the set (beacon-chain.md :1528–1570) -/

/-- `compute_orbit`: `ORBIT_SIZE` validators of `pool`, drawn uniformly without replacement,
sorted. Draw `i` is `pool[compute_shuffled_index(i, len(pool), seed)]`. -/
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

/-- `compute_attesting_set`: the set of `epoch` with `core`, and an orbit drawn from the other
candidates. -/
def computeAttestingSet (rc : RingConfig) (s : RingState preset) (epoch : Epoch)
    (core candidates : List ValidatorIndex) : Except RingError AttestingSet := do
  let pool := candidates.filter (!core.contains ·)
  let orbit ← computeOrbit rc s epoch pool
  let count ← arith (ofNatChecked pool.length)
  return ⟨epoch, core, orbit, count⟩

/-! ## The epoch steps (beacon-chain.md :1682–1752) -/

/-- `process_attesting_set_update`: fix the attesting set of the epoch after next. -/
def processAttestingSetUpdate (config : Config) (rc : RingConfig) (s : RingState preset) :
    Except RingError (RingState preset) := do
  let epoch ← arith (do addChecked (← addChecked (getCurrentEpoch s.beacon) preset.MIN_SEED_LOOKAHEAD) 1)
  let candidates := getAttestingCandidates s epoch
  let (s, core) ← updateCore config s epoch candidates
  return s.withSet epoch (← computeAttestingSet rc s epoch core candidates)

/-- `scale_orbit_deltas`: the deltas with those of the previous epoch's orbit times
`orbit_candidate_count`, floor-divided by `len(orbit)`. `process_rewards_and_penalties` applies
it to each flag's deltas, and not to the inactivity penalties. -/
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

/-! ## Rewards and penalties (altair and bellatrix beacon-chain.md, unmodified at PQ)

`get_flag_index_deltas` and `get_inactivity_penalty_deltas` are those of Altair and Bellatrix;
at PQ they read the ring through `get_active_validator_indices` (participation),
`get_eligible_validator_indices`, `get_total_active_balance` (the attesting set) and
`get_base_reward` (all active stake). The per-validator steps are EthLib's `addFlagDelta` and
`addInactivityScorePenalty`, which take those inputs as arguments. -/

/-- A transition error as a ring error. -/
def transition {α : Type} (result : Except TransitionError α) : Except RingError α :=
  result.mapError .transition

/-- `get_unslashed_participating_indices`: the attesting set of `epoch` with the flag set and
not slashed. `epoch` is the previous or the current epoch. -/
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

/-- `get_flag_index_deltas`: the rewards and penalties of one flag for the previous epoch, before
the orbit scaling. Base rewards read all active stake; the reward's denominator counts the
attesting set. -/
def getFlagIndexDeltas (s : RingState preset) (flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    Except RingError (Array Gwei × Array Gwei) := do
  let size := s.beacon.validators.data.size
  let participating ← getUnslashedParticipatingIndices s flagIndex.val.toUInt64
    (getPreviousEpoch s.beacon)
  let participatingBalance ← accessor (getTotalBalance s.beacon participating)
  let increment := preset.EFFECTIVE_BALANCE_INCREMENT
  let activeIncrements := (← getTotalActiveBalance s) / increment
  let stake ← getTotalActiveStake s
  let zeros : Array Gwei := Array.replicate size 0
  let eligible ← getEligibleValidatorIndices s
  transition (eligible.foldlM (addFlagDelta s.beacon flagIndex (markIndices size participating) stake
    (participatingBalance / increment) activeIncrements) (zeros, zeros))

/-- `get_inactivity_penalty_deltas` (Bellatrix): the penalty of each eligible validator that
missed the timely target, by its inactivity score. There are no rewards, and no orbit scaling. -/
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

/-- The deltas `process_rewards_and_penalties` applies, in its order: each flag's deltas with the
orbit scaled, by flag index, then the inactivity deltas, unscaled. -/
def getRewardsAndPenaltiesDeltas (config : Config) (s : RingState preset) :
    Except RingError (List (List Gwei × List Gwei)) := do
  let flagDeltas ← (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM fun flagIndex => do
    let (rewards, penalties) ← getFlagIndexDeltas s flagIndex
    scaleOrbitDeltas s rewards.toList penalties.toList
  let (rewards, penalties) ← getInactivityPenaltyDeltas config s
  return flagDeltas ++ [(rewards.toList, penalties.toList)]

/-- `process_rewards_and_penalties` [Modified in PQ]: nothing at the genesis epoch; otherwise
each list of deltas in turn, each validator by increasing index, reward then penalty. -/
def processRewardsAndPenalties (config : Config) (s : RingState preset) :
    Except RingError (RingState preset) := do
  if getCurrentEpoch s.beacon = GENESIS_EPOCH then return s
  let deltas ← getRewardsAndPenaltiesDeltas config s
  let beacon ← transition (deltas.foldlM
    (fun beacon (rewards, penalties) => applyAllDeltas beacon (rewards.toArray, penalties.toArray))
    s.beacon)
  return { s with beacon }

/-! ## Exits and registry updates

fa80959a1 drops the PQ modification of `process_registry_updates` (b002504af :1843–1870, "no
activations"), so the ring runs Electra's pass. Its exit books churn of the attesting set's total
(Gloas `compute_exit_epoch_and_update_churn` over `getExitChurnLimit`), and at PQ an exit keeps the
registration (beacon-chain.md :1396–1423). `EthLib.Consensus.processRegistryUpdates` does not
serve: at `.pq` it takes the b002504af branch with no activations, and its exits read the
record-based total. -/

/-- `compute_exit_epoch_and_update_churn` (Gloas, EIP-8061), with the churn of exits over the
attesting set's total. -/
def computeExitEpochAndUpdateChurn (config : Config) (s : RingState preset) (exitBalance : Gwei) :
    Except RingError (RingState preset × Epoch) := do
  let firstEpoch ← arith (computeActivationExitEpoch preset (getCurrentEpoch s.beacon))
  let perEpochChurn ← getExitChurnLimit config s
  let (epoch, left) ← arith (churnQueue (s.beacon.earliestExitEpoch (by decide)) firstEpoch
    perEpochChurn (s.beacon.exitBalanceToConsume (by decide)) exitBalance)
  return ({ s with beacon := { s.beacon with
    exitBalanceToConsume := fun _ => left, earliestExitEpoch := fun _ => epoch } }, epoch)

/-- `initiate_validator_exit` [Modified in PQ]: the exit, if not started, at the epoch of the exit
queue; the registration stays. -/
def initiateValidatorExit (config : Config) (s : RingState preset) (index : ValidatorIndex) :
    Except RingError (RingState preset) := do
  let validator ← accessor (getValidator s.beacon index)
  if validator.exitEpoch != FAR_FUTURE_EPOCH then return s
  let (s, exitEpoch) ← computeExitEpochAndUpdateChurn config s validator.effectiveBalance
  let withdrawableEpoch ← arith (addChecked exitEpoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
  let beacon ← accessor (s.beacon.setValidator index { validator with exitEpoch, withdrawableEpoch })
  return { s with beacon }

/-- `process_registry_updates` (Electra, unmodified at PQ in fa80959a1): one pass over the
registry that queues, ejects and activates. The attesting sets and `core_entry_balance` stay. -/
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

/-- The committee part of `get_slot_committee` [Modified in PQ]: the members of every committee
of `slot`, read from the shuffling source `source`.

The spec takes as source the state of the head's ancestor at `slot`, processed to the start of
the slot's epoch if it is from an earlier one. The model has no ring store, so lanes take that
choice of source as a named hypothesis (#13 r588), which the code mirror (R5) discharges. -/
def getSlotCommitteeOf (source : RingState preset) (slot : Slot) :
    Except RingError (Std.TreeSet ValidatorIndex) := do
  let count ← getCommitteeCountPerSlot source (computeEpochAtSlot preset slot)
  (List.range count.toNat).foldlM (init := ∅) fun participants i => do
    let committee ← getBeaconCommittee source slot i.toUInt64
    return committee.foldl (·.insert ·) participants

/-! ## The fork upgrade (fork.md, `compute_upgrade_attesting_set` and `upgrade_to_pq`) -/

/-- The ring at the end of `upgrade_to_pq` before its sets: every set the SSZ default, no budget. -/
def initialRingState (post : BeaconState preset .pq) : RingState preset :=
  ⟨post, Vector.replicate ATTESTING_SET_EPOCHS (.empty 0), 0⟩

/-- `compute_upgrade_attesting_set`: the set of `epoch` at the upgrade, the largest
`MAX_ACTIVE_VALIDATORS` candidates as the core, with no entry budget, and an orbit drawn from the
others. -/
def computeUpgradeAttestingSet (config : Config) (rc : RingConfig) (post : RingState preset)
    (epoch : Epoch) : Except RingError AttestingSet := do
  let candidates := getAttestingCandidates post epoch
  let core := (getCoreEntrants post [] candidates).take config.MAX_ACTIVE_VALIDATORS.toNat
  computeAttestingSet rc post epoch (core.mergeSort (· ≤ ·)) candidates

/-- `merge_consolidation_registrations` (fork.md :145–206): consolidate each validator that
registered a consolidation entry into its target, and remove every consolidation entry.

A target qualifies if it holds a key registration, has compounding credentials and the source's
withdrawal address. The target takes the source's balance; the source is exited at the upgrade
epoch with no balance and no effective balance. Each target's effective balance is then set from
its balance, up to `MAX_EFFECTIVE_BALANCE_PQ`, and a target above `MAX_EFFECTIVE_BALANCE_ELECTRA`
stores `MAX_EFFECTIVE_BALANCE_PQ` as its maximum. Pending consolidations into a source and partial
withdrawals of a source move to its target. `target_of` is a list of (source, target) pairs; a
later entry for a source replaces the earlier one, as a dict assignment does. -/
def mergeConsolidationRegistrations (pre : BeaconState preset .hegota) :
    Except RingError (BeaconState preset .hegota) := do
  let epoch := getCurrentEpoch pre
  let registrations := (pre.validatorPqRegistrations (by decide)).data.toList
  let keyHolders := (registrations.filter (!isPqConsolidation ·.pqData)).map (·.validatorIndex)
  let (pre, targetOf) ← registrations.foldlM
      (init := (pre, ([] : List (ValidatorIndex × ValidatorIndex))))
      fun (pre, targetOf) registration => do
    if !isPqConsolidation registration.pqData then return (pre, targetOf)
    -- `validator_pubkeys.index(target_pubkey)`; the merge changes no public key.
    let some position := findValidatorByPubkey pre (pqConsolidationTarget registration.pqData)
      | return (pre, targetOf)
    let target ← arith (ofNatChecked position.val)
    let source := registration.validatorIndex
    let targetValidator ← accessor (getValidator pre target)
    let sourceValidator ← accessor (getValidator pre source)
    if !keyHolders.contains target then return (pre, targetOf)
    if !hasCompoundingWithdrawalCredential targetValidator then return (pre, targetOf)
    if credentialAddress targetValidator.withdrawalCredentials !=
        credentialAddress sourceValidator.withdrawalCredentials then return (pre, targetOf)
    let pre ← accessor (increaseBalance pre target (← accessor (getBalance pre source)))
    let pre ← accessor (pre.setBalance source 0)
    let pre ← accessor (pre.setValidator source
      { sourceValidator with effectiveBalance := 0, exitEpoch := epoch, withdrawableEpoch := epoch })
    return (pre, targetOf.filter (·.1 != source) ++ [(source, target)])
  -- `for target in set(target_of.values())`: each target once; the order does not matter.
  let pre ← (targetOf.map (·.2)).dedup.foldlM (init := pre) fun pre target => do
    let balance ← accessor (getBalance pre target)
    let targetValidator ← accessor (getValidator pre target)
    let effectiveBalance := min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
      preset.MAX_EFFECTIVE_BALANCE_PQ
    let targetValidator := { targetValidator with effectiveBalance }
    -- A target consolidated above the default cap keeps its effective balance.
    let targetValidator := if effectiveBalance > preset.MAX_EFFECTIVE_BALANCE_ELECTRA then
        setMaxEffectiveBalance preset targetValidator preset.MAX_EFFECTIVE_BALANCE_PQ
      else targetValidator
    accessor (pre.setValidator target targetValidator)
  let lookup (index : ValidatorIndex) : Option ValidatorIndex :=
    (targetOf.find? (·.1 == index)).map (·.2)
  let kept := (pre.validatorPqRegistrations (by decide)).data.filter (!isPqConsolidation ·.pqData)
  let consolidations := (pre.pendingConsolidations (by decide)).data.map fun consolidation =>
    match lookup consolidation.targetIndex with
    | some target => { consolidation with targetIndex := target }
    | none => consolidation
  let withdrawals := (pre.pendingPartialWithdrawals (by decide)).data.map fun withdrawal =>
    match lookup withdrawal.validatorIndex with
    | some target => { withdrawal with validatorIndex := target }
    | none => withdrawal
  return { pre with
    validatorPqRegistrations := fun _ => ⟨kept⟩
    pendingConsolidations := fun _ => ⟨consolidations, fun h => absurd h (by decide)⟩
    pendingPartialWithdrawals := fun _ => ⟨withdrawals, fun h => absurd h (by decide)⟩ }

/-- The ring's part of `upgrade_to_pq`: the sets of the upgrade epoch and the next. Those of the
two epochs before stay the SSZ default, so those epochs are left to Heze. -/
def upgradeAttestingSets (config : Config) (rc : RingConfig) (post : BeaconState preset .pq) :
    Except RingError (RingState preset) := do
  let s := initialRingState post
  let epoch := getCurrentEpoch post
  let next ← arith (addChecked epoch 1)
  [epoch, next].foldlM (init := s) fun s nextEpoch => do
    return s.withSet nextEpoch (← computeUpgradeAttestingSet config rc s nextEpoch)

/-- `upgrade_to_pq` for the ring: `merge_consolidation_registrations` on the Heze state, EthLib's
`upgradeToPq` for the rest of the PQ state, then the attesting sets of the upgrade epoch and the
next. EthLib's `upgradeToPq` does not merge (UpgradePq.lean:161); the code mirror (R5) adds it. Its
attester records stay in the wrapped state, and nothing here reads them. -/
def upgradeToPqRing (config : Config) (rc : RingConfig) (pre : BeaconState preset .hegota) :
    Except RingError (RingState preset) := do
  let pre ← mergeConsolidationRegistrations pre
  let post ← transition (upgradeToPq config pre)
  upgradeAttestingSets config rc post

end EthLib.Consensus.Ring
