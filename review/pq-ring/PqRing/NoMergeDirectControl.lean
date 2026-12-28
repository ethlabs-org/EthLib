import PqRing.DirectBoundaryControl

/-!
# Control: the direct upgrade merges no self-registration, whatever its data

It asks the upgrade half of `NoMergeControl` for the direct upgrade of spec `3c2f7efb5`.

`NoMergeControl` is removed from the tree.

Its last public commit is d2aa130ba (PQ-FORK.md, "Review files that are removed").

Before pq-orbit dcf80de99, PQ data that opened with zero bytes named a validator to merge into.

At `3c2f7efb5` only the indices of a registration make it a consolidation.

`upgrade_validators_to_izar` skips a record whose `validator_index != target_index`.

It applies any other finalized record as the validator's key (izar/fork.md:117-127).

`process_consolidations` first takes the Heze state's pending consolidations (izar/fork.md:235-236).

Among the registration records it skips those with equal indices.

It adds only finalized records with distinct indices whose source is not exiting (238-246).

It then validates each pair before it moves balance (248-250).

So a self-registration with 32 zero bytes, then another validator's key, merges nothing.

The validator keeps its balance, and it gets the first 40 bytes of the data as its key.

That key differs from the legacy key, so `initiate_legacy_validator_exits` leaves it.

The `#eval` takes the spec's fork case `every_validator_registered`.

It first checks that the case's own upgrade keeps validator 1 as the spec's post-state has it.

It then gives validator 1 the data of the old control: 32 zero bytes, then validator 0's key.

The control works out the expected values from the rule above, not from the code under test.

The Heze half of `NoMergeControl`, `prefix_request_ignored`, tests a Heze request handler.

It does not read the boundary, so this port leaves it out.
-/

namespace EthLib.Consensus.NoMergeDirectControl

open Base DirectBoundaryControl

/-- The state with the registration of validator 1 given new PQ data. -/
def withData (pre : BeaconState Preset.minimal .hegota) (data : PQData) :
    BeaconState Preset.minimal .hegota :=
  { pre with validatorPqRegistrations := fun heze =>
      ⟨(pre.validatorPqRegistrations heze).data.map fun r =>
        if r.validatorIndex == 1 then { r with pqData := data } else r⟩ }

/-- Run the case, then the case with the prefix data, and check validator 1 in both. -/
def noMergeRun : IO Unit := do
  let pre ← readState .hegota (casePath / "pre.ssz_snappy")
  let spec ← readState .pq (casePath / "post.ssz_snappy")
  -- The unchanged case keeps validator 1 as the spec's post-state has it.
  let .ok post := upgradeToIzar1880 izarConfig pre | throw (IO.userError "the upgrade fails")
  check (post.validators.data[1]? == spec.validators.data[1]? &&
      post.balances.data[1]? == spec.balances.data[1]?)
    "the unchanged case gives validator 1 as the spec does"
  -- Validator 1 registers for itself, with 32 zero bytes and then validator 0's key.
  let registrations := (pre.validatorPqRegistrations (by decide)).data
  check (registrations.any fun r => r.validatorIndex == 1 && r.targetIndex == 1 && r.slot == 0)
    "validator 1 has a finalized self-registration"
  let some zero := pre.validators.data[0]? | throw (IO.userError "the case has no validator 0")
  let data : PQData := Vector.ofFn fun i : Fin 80 =>
    if h : i.val < 32 then 0 else zero.pubkey.bytes[i.val - 32]'(by have := i.isLt; omega)
  let prefixed := withData pre data
  let .ok after := upgradeToIzar1880 izarConfig prefixed
    | throw (IO.userError "the upgrade with the prefix data fails")
  let some before := pre.validators.data[1]? | throw (IO.userError "the case has no validator 1")
  let some one := after.validators.data[1]? | throw (IO.userError "no validator 1 after it")
  IO.println
    s!"validator 1: balance {pre.balances.data[1]?} before, {after.balances.data[1]?} after"
  IO.println s!"validator 1: exit epoch {before.exitEpoch} before, {one.exitEpoch} after"
  check (after.balances.data[1]? == pre.balances.data[1]?) "validator 1 keeps its balance"
  check (one.exitEpoch == before.exitEpoch && one.withdrawableEpoch == before.withdrawableEpoch)
    "validator 1 keeps its exit and withdrawable epochs"
  check (one.xmssPubkey.toList == data.toList.take 40) "validator 1's key is the first 40 bytes"
  check (after.balances.data[0]? == post.balances.data[0]?)
    "validator 0 gains nothing over the unchanged case"

#eval noMergeRun

end EthLib.Consensus.NoMergeDirectControl
