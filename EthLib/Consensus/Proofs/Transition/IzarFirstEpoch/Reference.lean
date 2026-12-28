module

public import EthLib.Consensus.Transition.UpgradeIzar

/-!
# The first Izar epoch, computed from the Heze state

Each definition gives the result of the specification function in its comment (EIP-8530, EIP-8558).

It reads only `pre`, the Heze state just before the upgrade.

The definitions describe an upgrade that succeeds.

Write `E` for the upgrade epoch, the current epoch of `pre`.

A lookup past the registry takes the default that its definition shows, where the upgrade fails.
-/

@[expose] public section

namespace EthLib.Consensus.IzarFirstEpoch

open Base Uint64

variable {preset : Preset}

/-! ## The registry of the first Izar epoch, read from the Heze state `pre` -/

/-- `compute_start_slot_at_epoch(pre.finalized_checkpoint.epoch)`. -/
def finalizedSlot (pre : BeaconState preset .hegota) : Nat :=
  pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat

/-- The registration of validator `i` that `upgrade_validators_to_izar` applies last, if any. -/
def registration (pre : BeaconState preset .hegota) (i : Nat) : Option ValidatorPQRegistration :=
  ((pre.validatorPqRegistrations (by decide)).data.toList.filter fun r =>
    decide (r.slot.toNat ≤ finalizedSlot pre) && r.validatorIndex == r.targetIndex &&
      r.validatorIndex.toNat == i).getLast?

/-- The XMSS key of validator `i` after the upgrade; `v` is its record in `pre`. -/
def xmssPubkey (pre : BeaconState preset .hegota) (i : Nat) (v : Validator) : XMSSPubkey :=
  match registration pre i with
  | some r => pqKey r.pqData
  | none => LegacyKeccak.computeLegacyXmssPubkey v.pubkey.bytes

/-- `is_legacy_validator`. -/
def isLegacy (pre : BeaconState preset .hegota) (i : Nat) (v : Validator) : Bool :=
  xmssPubkey pre i v == LegacyKeccak.computeLegacyXmssPubkey v.pubkey.bytes

/-- The `max_effective_balance` of validator `i` after the upgrade.

A registered threshold is a 16-bit count of increments.

So its product with an increment below `2^48` Gwei does not wrap. -/
def maxEffectiveBalance (pre : BeaconState preset .hegota) (i : Nat) (v : Validator) : Gwei :=
  match registration pre i with
  | none => getMaxEffectiveBalance preset v
  -- `get_upgrade_sweep_threshold`.
  | some r =>
    let threshold : Gwei := r.sweepThreshold.toUInt64 * preset.EFFECTIVE_BALANCE_INCREMENT
    max (if threshold < preset.MIN_ACTIVATION_BALANCE ∨
        preset.MAX_EFFECTIVE_BALANCE_IZAR < threshold
      then getMaxEffectiveBalance preset v else threshold) v.effectiveBalance

/-- The pairs that `process_consolidations` collects, in order: the pending ones come first. -/
def consolidations (pre : BeaconState preset .hegota) : List (ValidatorIndex × ValidatorIndex) :=
  (pre.pendingConsolidations (by decide)).data.toList.map (fun c =>
    (c.sourceIndex, c.targetIndex)) ++
  (pre.validatorPqRegistrations (by decide)).data.toList.filterMap fun r =>
    if r.slot.toNat ≤ finalizedSlot pre ∧ r.validatorIndex ≠ r.targetIndex ∧
        (pre.validators.data[r.validatorIndex.toNat]?.map (·.exitEpoch)) = some FAR_FUTURE_EPOCH
      then some (r.validatorIndex, r.targetIndex) else none

/-- `is_valid_consolidation`. The legacy exits come later, so the dates are those of `pre`. -/
def isValidConsolidation (pre : BeaconState preset .hegota) (source target : ValidatorIndex) :
    Bool :=
  match pre.validators.data[source.toNat]?, pre.validators.data[target.toNat]? with
  | some s, some t => decide (s.activationEpoch ≤ getCurrentEpoch pre) && !s.slashed &&
      t.exitEpoch == FAR_FUTURE_EPOCH && !isLegacy pre target.toNat t
  | _, _ => false

/-- `get_pending_balance_to_withdraw(pre, i)`. -/
def pendingToWithdraw (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Nat :=
  (((pre.pendingPartialWithdrawals (by decide)).data.toList.filter (·.validatorIndex == i)).map
    (·.amount.toNat)).sum

/-- `apply_consolidation`, on the balances of all validators. -/
def applyConsolidation (pre : BeaconState preset .hegota) (balance : Nat → Nat)
    (pair : ValidatorIndex × ValidatorIndex) : Nat → Nat :=
  let (source, target) := (pair.1.toNat, pair.2.toNat)
  let cap := ((pre.validators.data[target]?).map (maxEffectiveBalance pre target ·)).getD 0 |>.toNat
  let amount := min (cap - balance target) (balance source - pendingToWithdraw pre pair.1)
  -- `decrease_balance`, then `increase_balance`.
  let lowered := fun i => if i = source then balance i - amount else balance i
  fun i => if i = target then lowered i + amount else lowered i

/-- The balances after `process_consolidations`. -/
def balance (pre : BeaconState preset .hegota) : Nat → Nat :=
  ((consolidations pre).filter fun (s, t) => isValidConsolidation pre s t).foldl
    (applyConsolidation pre) fun i => ((pre.balances.data[i]?).map (·.toNat)).getD 0

/-- The exit epoch of validator `i` after `initiate_legacy_validator_exits`.

`FAR_FUTURE_EPOCH` is the largest epoch, so the minimum covers both branches of the rule. -/
def exitEpoch (pre : BeaconState preset .hegota) (i : Nat) (v : Validator) : Epoch :=
  if isLegacy pre i v ∧ ¬ v.slashed ∧ getCurrentEpoch pre ≤ v.withdrawableEpoch
    then min v.exitEpoch (getCurrentEpoch pre) else v.exitEpoch

/-- The effective balance of validator `i` after `process_effective_balance_updates`. -/
def effectiveBalance (pre : BeaconState preset .hegota) (i : Nat) (v : Validator) : Nat :=
  let increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  let step := increment / preset.HYSTERESIS_QUOTIENT.toNat
  let old := v.effectiveBalance.toNat
  let new := balance pre i
  if new + step * preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat < old ∨
      old + step * preset.HYSTERESIS_UPWARD_MULTIPLIER.toNat < new
    then min (new - new % increment) (maxEffectiveBalance pre i v).toNat else old

/-- The effective balance at an index, 0 outside the registry. -/
def effectiveBalanceAt (pre : BeaconState preset .hegota) (i : ValidatorIndex) : Nat :=
  ((pre.validators.data[i.toNat]?).map (effectiveBalance pre i.toNat)).getD 0

/-! ## The attesting sets -/

/-- The indices whose records in `pre` satisfy a test, in increasing order. -/
def indicesOf (pre : BeaconState preset .hegota) (p : Nat → Validator → Bool) :
    List ValidatorIndex :=
  pre.validators.data.toList.zipIdx.filterMap fun (v, i) => if p i v then some i.toUInt64 else none

/-- Whether validator `i` is active at `epoch` after the upgrade. -/
def isActive (pre : BeaconState preset .hegota) (epoch : Epoch) (i : Nat) (v : Validator) : Bool :=
  decide (v.activationEpoch ≤ epoch ∧ epoch < exitEpoch pre i v)

/-- `get_attesting_candidates(post, epoch)`. -/
def candidates (pre : BeaconState preset .hegota) (epoch : Epoch) : List ValidatorIndex :=
  indicesOf pre fun i v => isActive pre epoch i v && !v.slashed

/-- The candidates of the upgrade epoch `E` that are not exiting. -/
def coreCandidates (pre : BeaconState preset .hegota) : List ValidatorIndex :=
  indicesOf pre fun i v => isActive pre (getCurrentEpoch pre) i v && !v.slashed &&
    exitEpoch pre i v == FAR_FUTURE_EPOCH

/-- The core of `E` and `E + 1`: the first `CORE_SIZE` core candidates by `get_core_rank`.

`coreRank` reads only the seed of `pre`; the balance is that after the upgrade. -/
def core (config : Config) (pre : BeaconState preset .hegota) :
    Except AccessorError (List ValidatorIndex) := do
  let ranked ← (coreCandidates pre).mapM fun i =>
    coreRank pre (getCurrentEpoch pre) i (effectiveBalanceAt pre i).toUInt64
  return ((Base.mergeSort ranked fun a b => !coreRankBefore b a).map (·.2.2)).take
    config.CORE_SIZE.toNat

/-- The attesting set of `E` or `E + 1` in `initialize_attesting_sets`.

`computeAttestingSet` reads only the seed of `pre`.

It draws the orbit from the candidates outside the core. -/
def attestingSet (config : Config) (pre : BeaconState preset .hegota) (epoch : Epoch) :
    Except AccessorError (AttestingSet preset) := do
  computeAttestingSet config pre epoch (← core config pre) (candidates pre epoch)

/-- `get_beacon_committee(post, slot, index)` for a slot of `E` or `E + 1`. -/
def committee (config : Config) (pre : BeaconState preset .hegota) (slot : Slot)
    (index : CommitteeIndex) : Except AccessorError (Array ValidatorIndex) := do
  let epoch := computeEpochAtSlot preset slot
  let members := (← attestingSet config pre epoch).members
  let perSlot := committeeCountOf preset (← liftArith (ofNatChecked members.length))
  let seed ← getSeed pre epoch DOMAIN_BEACON_ATTESTER
  let position ← liftArith do
    addChecked (← mulChecked (slot % preset.SLOTS_PER_EPOCH) perSlot) index
  let count ← liftArith (mulChecked perSlot preset.SLOTS_PER_EPOCH)
  (computeCommittee preset members.toArray seed position count).mapError .shuffle

/-- The sum of the effective balances after the upgrade over a list of indices. -/
def stakeOf (pre : BeaconState preset .hegota) (indices : List ValidatorIndex) : Nat :=
  (indices.map (effectiveBalanceAt pre)).sum

/-- `max(EFFECTIVE_BALANCE_INCREMENT, sum)` with the overflow of `get_total_balance`. -/
def IsTotal (preset : Preset) (sum : Nat) (read : Except AccessorError Gwei) : Prop :=
  ∀ total, read = .ok total ↔
    sum < 2 ^ 64 ∧ total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat sum

end EthLib.Consensus.IzarFirstEpoch
