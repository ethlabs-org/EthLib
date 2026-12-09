import EthLib.Consensus.Churn
import EthLib.Consensus.Shuffle
import Mathlib.Data.List.Dedup

/-!
# SKETCH: the PQ attesting-set ring (core + orbit), before the spec branch

**This file is a sketch.** It translates the proposed code of pq-cl
`investigations/uniform-dynasties/orbit-structure.md` at [a28d10b] line for line, on the
b002504af PQ state of this branch. The consensus-specs ring branch is not pushed yet. Once it
lands, the definitions move into `EthLib.Consensus` against that branch, and this file goes.

Ring lanes state their properties against these names in their own files under
`review/pq-ring/` (#13 r554). **The names are stable**: a rename needs a ruling on #13.

## How the sketch sits on the b002504af model

- `RingState` wraps `BeaconState preset .pq` with the two new fields of the sketch
  (`attesting_sets`, `core_entry_balance`). The b002504af attester records stay in the wrapped
  state, and nothing here reads them.
- The ring's `get_active_validator_indices` is `getActiveValidatorIndices` below. The consolidation
  churn and the total active balance are re-read through it (`getTotalActiveBalance`,
  `getConsolidationChurnLimit`), with the Gloas rule of `EthLib.Consensus.getConsolidationChurnLimit`.
- `ORBIT_SIZE` and `DOMAIN_ORBIT` have no value in the sketch, so they are fields of `RingConfig`.
- Python sets are lists without duplicates: `set(a) & set(b)` is `(a.filter (b.contains ·)).dedup`,
  `set.add` is `List.insert`, `set.remove` is `List.erase`.
- A validator read at an index outside the registry raises in Python. The predicates below return
  `false` there, and the balance and exit readers return 0 and `FAR_FUTURE_EPOCH`, as
  `isRefillCandidate` does. Every index they read is a registered candidate.
- PROVISIONAL (#13 r555): `AttestingSet.epoch` and `getAttestingSet` follow fix (a) as the
  integrator relayed it, ahead of the spec branch head. `computeCore` still reads the previous
  core straight from the ring slot, as the sketch does. In reachable states the two reads agree
  (R3, r571). At the retranslation from the spec branch, route it through `getAttestingSet`, and
  add the fast-confirmation override as `getSlotCommittee`: a slot's committees read from the
  head's ancestor at that slot, processed to the start of the slot's epoch.
- uint64 overflow, which raises in Python, is `RingError.arith`; a failed `assert` is
  `RingError.epochOutsideRing`; `min` of an empty core is `RingError.emptyCore`.

## Schedule (sketch :271–279)

`processAttestingSetUpdate` runs in `process_epoch` after `process_effective_balance_updates` and
`process_proposer_lookahead`, and before `process_ptc_window`. The sketch does not yet place it in
the epoch schedule of `EthLib.Consensus.Transition`.

[a28d10b]: https://github.com/ethlabs-org/pq-cl/blob/a28d10b/investigations/uniform-dynasties/orbit-structure.md
-/

namespace EthLib.Consensus.Ring

open Base Uint64

/-! ## Parameters and containers (sketch :105–115, :253) -/

/-- `ATTESTING_SET_EPOCHS`: the ring holds epochs `current - 2` (fast confirmation) to
`current + 1` (duties). -/
def ATTESTING_SET_EPOCHS : Nat := 4

/-- The ring's parameters that the sketch leaves without a value. -/
structure RingConfig where
  /-- `ORBIT_SIZE`: the most validators drawn into the orbit of an epoch. -/
  ORBIT_SIZE : UInt64
  /-- `DOMAIN_ORBIT`: the seed domain of the orbit draw. -/
  DOMAIN_ORBIT : DomainType

/-- `AttestingSet`: the core and the orbit of one epoch, how many validators the orbit was
drawn from, and the epoch the set belongs to.

PROVISIONAL: `epoch` is fix (a) of the orbit thread (#13 r555), on the unpushed
pq-fast/gloas-min-ring. Its place among the fields follows the spec branch once it lands. -/
structure AttestingSet where
  core : List ValidatorIndex
  orbit : List ValidatorIndex
  orbitCandidateCount : UInt64
  epoch : Epoch
  deriving DecidableEq, Repr

/-- `AttestingSet(epoch=epoch)`: both lists empty, for `epoch`. The SSZ default is `empty 0`. -/
def AttestingSet.empty (epoch : Epoch) : AttestingSet := ⟨[], [], 0, epoch⟩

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
  /-- The `assert` of `get_active_validator_indices`: the epoch is outside the ring. -/
  | epochOutsideRing (epoch current : Epoch)
  /-- `min` over an empty core. -/
  | emptyCore
  /-- PROVISIONAL, fix (a): the ring slot of `epoch` holds the set of another epoch. -/
  | staleAttestingSet (epoch stored : Epoch)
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

/-- `state.attesting_sets[epoch % ATTESTING_SET_EPOCHS]`. -/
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

/-! ## Active indices (sketch :118–125, :256–257) -/

/-- PROVISIONAL, fix (a): `get_attesting_set`, the set of `epoch`. Before the fork it is
`AttestingSet(epoch=epoch)`; otherwise the ring slot must hold the set of `epoch`.
`getActiveValidatorIndices` and the orbit scaling read the ring only through it. -/
def getAttestingSet (s : RingState preset) (epoch : Epoch) : Except RingError AttestingSet := do
  if epoch < s.beacon.forkVersions.epoch then return .empty epoch
  let set := s.setAt epoch
  unless set.epoch == epoch do throw (.staleAttestingSet epoch set.epoch)
  return set

/-- `get_active_validator_indices` [Modified in PQ]: the attesting set of `epoch`, core and
orbit together, sorted. Before the fork it is empty, and the epoch must be in the ring. -/
def getActiveValidatorIndices (s : RingState preset) (epoch : Epoch) :
    Except RingError (List ValidatorIndex) := do
  if epoch < s.beacon.forkVersions.epoch then return []
  let current := getCurrentEpoch s.beacon
  -- `assert current_epoch <= epoch + 2 and epoch <= current_epoch + MIN_SEED_LOOKAHEAD + 1`,
  -- with Python's short circuit: the second sum is read only when the first test holds.
  unless current ≤ (← arith (addChecked epoch 2)) do throw (.epochOutsideRing epoch current)
  let upper ← arith (do addChecked (← addChecked current preset.MIN_SEED_LOOKAHEAD) 1)
  unless epoch ≤ upper do throw (.epochOutsideRing epoch current)
  let set ← getAttestingSet s epoch
  return (set.core ++ set.orbit).mergeSort (· ≤ ·)

/-- `is_attesting_validator`: the validator is in the attesting set of `epoch`. -/
def isAttestingValidator (s : RingState preset) (index : ValidatorIndex) (epoch : Epoch) :
    Except RingError Bool := do
  return (← getActiveValidatorIndices s epoch).contains index

/-- `get_total_active_balance`, read through the ring's active indices. -/
def getTotalActiveBalance (s : RingState preset) : Except RingError Gwei := do
  let active ← getActiveValidatorIndices s (getCurrentEpoch s.beacon)
  accessor (getTotalBalance s.beacon active)

/-- `get_consolidation_churn_limit`, the Gloas rule, on the ring's total active balance. -/
def getConsolidationChurnLimit (config : Config) (s : RingState preset) :
    Except RingError Gwei := do
  let total ← getTotalActiveBalance s
  return roundToIncrement preset (← arith (divChecked total config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT))

/-! ## Candidates (sketch :128–146) -/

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

/-! ## The core (sketch :149–225) -/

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

/-- `can_enter_core`: a free seat, or more effective balance than the smallest core validator.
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

/-- `get_core_entry_budget`: the accumulated budget plus half the consolidation churn. -/
def getCoreEntryBudget (config : Config) (s : RingState preset) : Except RingError Gwei := do
  let churn ← getConsolidationChurnLimit config s
  arith (addChecked s.coreEntryBalance (churn / 2))

/-- The loop of `compute_core` over the entrants, from a core and a budget.

It returns the core and, when an entrant waits for budget (`balance > budget`), the budget kept
for it. It returns `none` when the entrants run out or one cannot outrank the core (`break`). -/
def admitEntrants (config : Config) (s : RingState preset) :
    List ValidatorIndex → List ValidatorIndex → Gwei →
      Except RingError (List ValidatorIndex × Option Gwei)
  | core, [], _ => return (core, none)
  | core, index :: rest, budget => do
    if !(← canEnterCore config s core index) then return (core, none)
    let balance := effectiveBalanceOf s index
    -- Keep the budget for the entrant that waits, and stop.
    if budget < balance then return (core, some budget)
    let core ← enterCore config s core index
    -- `balance ≤ budget`, so the subtraction does not wrap.
    admitEntrants config s core rest (budget - balance)

/-- `compute_core`: the previous core less those no longer candidates, with entrants that
outrank its smallest validators, as the entry budget allows. It writes `core_entry_balance`:
the kept budget when an entrant waits, 0 otherwise. The core is sorted. -/
def computeCore (config : Config) (s : RingState preset) (epoch : Epoch)
    (candidates : List ValidatorIndex) :
    Except RingError (RingState preset × List ValidatorIndex) := do
  let previous := (s.setAt (← arith (subChecked epoch 1))).core
  let core := (previous.filter (candidates.contains ·)).dedup
  let budget ← getCoreEntryBudget config s
  let (core, waiting) ← admitEntrants config s core (getCoreEntrants s core candidates) budget
  -- No entrant waits, so nothing accumulates.
  return ({ s with coreEntryBalance := waiting.getD 0 }, core.mergeSort (· ≤ ·))

/-! ## The orbit (sketch :260–268) -/

/-- `compute_orbit`: `ORBIT_SIZE` validators of `pool`, drawn uniformly without replacement,
sorted. Draw `k` is `pool[compute_shuffled_index(k, len(pool), seed)]`. -/
def computeOrbit (rc : RingConfig) (s : RingState preset) (epoch : Epoch)
    (pool : List ValidatorIndex) : Except RingError (List ValidatorIndex) := do
  let seed ← accessor (getSeed s.beacon epoch rc.DOMAIN_ORBIT)
  let size := min rc.ORBIT_SIZE.toNat pool.length
  let count ← arith (ofNatChecked pool.length)
  let drawn ← (List.range size).mapM fun k => do
    let position ← accessor ((computeShuffledIndex preset k.toUInt64 count seed).mapError .shuffle)
    match pool[position.toNat]? with
    | some index => pure index
    | none => throw (.positionOutOfRange position pool.length)
  return drawn.mergeSort (· ≤ ·)

/-! ## The epoch step (sketch :228–243, :316) -/

/-- `process_attesting_set_update`: fix the attesting set of the epoch after next. -/
def processAttestingSetUpdate (config : Config) (rc : RingConfig) (s : RingState preset) :
    Except RingError (RingState preset) := do
  let epoch ← arith (do addChecked (← addChecked (getCurrentEpoch s.beacon) preset.MIN_SEED_LOOKAHEAD) 1)
  let candidates := (registeredIndices s).filter (isAttestingCandidate s · epoch)
  let (s, core) ← computeCore config s epoch candidates
  let pool := candidates.filter (!core.contains ·)
  let orbit ← computeOrbit rc s epoch pool
  let count ← arith (ofNatChecked pool.length)
  return s.withSet epoch ⟨core, orbit, count, epoch⟩

/-! ## Orbit reward scaling (sketch :282–300) -/

/-- The set whose orbit `process_rewards_and_penalties` scales: that of the previous epoch,
read through `getAttestingSet` (PROVISIONAL, fix (a)). -/
def RingState.previousSet (s : RingState preset) : Except RingError AttestingSet :=
  getAttestingSet s (getPreviousEpoch s.beacon)

/-- The scaling loop of `process_rewards_and_penalties` for one flag: each orbit validator's
reward and penalty times `orbit_candidate_count`, floor-divided by `len(orbit)`.
Inactivity penalties are not scaled. -/
def scaleOrbitDeltas (set : AttestingSet) (rewards penalties : List Gwei) :
    Except RingError (List Gwei × List Gwei) :=
  let scale (deltas : List Gwei) (index : ValidatorIndex) : Except RingError (List Gwei) := do
    let some delta := deltas[index.toNat]? | throw (.positionOutOfRange index deltas.length)
    let scaled ← arith (do
      divChecked (← mulChecked delta set.orbitCandidateCount) set.orbit.length.toUInt64)
    return deltas.set index.toNat scaled
  set.orbit.foldlM (init := (rewards, penalties)) fun (rewards, penalties) index => do
    return (← scale rewards index, ← scale penalties index)

/-! ## The fork upgrade (sketch :303–313) -/

/-- The ring at the end of `upgrade_to_pq` before its sets: every set empty, no budget. -/
def initialRingState (post : BeaconState preset .pq) : RingState preset :=
  ⟨post, Vector.replicate ATTESTING_SET_EPOCHS (.empty 0), 0⟩

/-- The attesting set the upgrade writes for one epoch: the top `MAX_ACTIVE_VALIDATORS` entrants
with no entry budget, and their orbit. -/
def upgradeAttestingSet (config : Config) (rc : RingConfig) (s : RingState preset)
    (epoch : Epoch) : Except RingError (RingState preset) := do
  let candidates := (registeredIndices s).filter (isAttestingCandidate s · epoch)
  let core := ((getCoreEntrants s [] candidates).take config.MAX_ACTIVE_VALIDATORS.toNat).mergeSort
    (· ≤ ·)
  let pool := candidates.filter (!core.contains ·)
  let orbit ← computeOrbit rc s epoch pool
  let count ← arith (ofNatChecked pool.length)
  return s.withSet epoch ⟨core, orbit, count, epoch⟩

/-- The ring's part of `upgrade_to_pq`: the sets of the upgrade epoch and the next. Those of the
two epochs before stay empty (left to Heze). -/
def upgradeAttestingSets (config : Config) (rc : RingConfig) (post : BeaconState preset .pq) :
    Except RingError (RingState preset) := do
  let s := initialRingState post
  let epoch := getCurrentEpoch post
  let s ← upgradeAttestingSet config rc s epoch
  upgradeAttestingSet config rc s (← arith (addChecked epoch 1))

end EthLib.Consensus.Ring
