module

public import EthLib.Consensus.Accessors

/-!
# The exits of legacy validators at the Izar upgrade

A legacy validator holds, after the upgrade, the XMSS key derived from its BLS key (Izar `is_legacy_validator`).

Anyone can derive that key, so nobody can sign for it, and the upgrade ends its duties.

`initiateLegacyValidatorExits` sets that exit on the upgraded registry.

It is `initiate_legacy_validator_exits` in izar/fork.md at ethlabs-org/consensus-specs 1880af939.

It takes `is_legacy_validator` as an argument, `isLegacy old new` for one index before and after the upgrade.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- The exit of one legacy validator at the upgrade epoch `currentEpoch`.

The conditions read `old`, the validator before the upgrade; the result rewrites `v`, the validator after it.

`withdrawable` is the upgrade epoch plus `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`. -/
def legacyValidatorExit (currentEpoch withdrawable : Epoch) (old v : Validator) : Validator :=
  -- A slashed validator keeps its dates, so that `process_slashings` applies its penalty on schedule.
  if old.slashed then v
  -- A validator already withdrawable before the fork keeps its dates.
  else if old.withdrawableEpoch < currentEpoch then v
  -- A validator that has not initiated an exit exits now.
  else if old.exitEpoch = FAR_FUTURE_EPOCH then
    { v with exitEpoch := currentEpoch, withdrawableEpoch := withdrawable }
  -- A queued exit comes forward to the upgrade epoch, and a later withdrawal date stays.
  else
    { v with exitEpoch := min old.exitEpoch currentEpoch,
             withdrawableEpoch := max old.withdrawableEpoch withdrawable }

/-- The validator at index `i` of the upgraded registry after the legacy exits.

`pre` is the registry before the upgrade, and `isLegacy` is `is_legacy_validator`.

An index that `pre` lacks fails, as the specification's read of `pre.validators` does. -/
def legacyValidatorExitAt (isLegacy : Validator → Validator → Bool)
    (currentEpoch withdrawable : Epoch) (pre : Array Validator) (i : Nat) (v : Validator) :
    Except AccessorError Validator :=
  match pre[i]? with
  | none => .error (.indexOutOfRange i.toUInt64)
  | some old =>
    if isLegacy old v then .ok (legacyValidatorExit currentEpoch withdrawable old v) else .ok v

/-- The legacy exits over the upgraded registry `post`, for a given withdrawable epoch.

The validators are visited in index order, so the first index that fails gives the error. -/
def legacyValidatorExitsWith (isLegacy : Validator → Validator → Bool)
    (currentEpoch withdrawable : Epoch) (pre post : Array Validator) :
    Except AccessorError (Array Validator) :=
  (post.toList.zipIdx.mapM fun (v, i) =>
    legacyValidatorExitAt isLegacy currentEpoch withdrawable pre i v).map List.toArray

/-- Izar `initiate_legacy_validator_exits`: the upgraded registry `post` with each legacy validator exited.

`delay` is `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`, and `pre` the registry before the upgrade.

The withdrawable epoch is computed once, before the loop, so its overflow fails even without legacy validators. -/
def initiateLegacyValidatorExits (isLegacy : Validator → Validator → Bool)
    (currentEpoch delay : Epoch) (pre post : Array Validator) :
    Except AccessorError (Array Validator) := do
  -- `Epoch(current_epoch + UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)`.
  let withdrawable ← liftArith (addChecked currentEpoch delay)
  legacyValidatorExitsWith isLegacy currentEpoch withdrawable pre post

end EthLib.Consensus
