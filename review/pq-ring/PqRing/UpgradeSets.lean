import PqRing.Model

/-!
# STATEMENTS (proofs pending): the upgrade's attesting sets and the registration carry-over

Ring rows U1–U6 and M5 of L8 (#13 r554, r558, r570), against `PqRing.Model`, which translates
pq-cl `investigations/uniform-dynasties/orbit-structure.md` at a28d10b (":N" is a line of it).

**This file states the rows for review (GPT a5f9, r568, r570).** Every proof is `sorry` until the
review settles the forms; no statement here is claimed proved.

- U1, U2, U5: the sets that `upgradeAttestingSet` writes for one epoch (:303–313).
- U3: the slots of F+2 and F+3, which hold F−2 and F−1, stay empty (:82).
- Burst: the first update after the upgrade adds at most one entry budget to the core, and each
  removal is a validator that left the candidates or was displaced (:65, r570 item 2).
- M5: the orbit has no duplicates when the registered indices have none (r570 item 4).
- U4 and U6 wait for R1's merged state (r558): the model's upgrade has no key merge.
-/

namespace EthLib.Consensus.Ring.UpgradeSets

open Base

variable {preset : Preset}

/-- The candidates of an epoch: the registered validators that are attesting candidates there. -/
def candidates (s : RingState preset) (e : Epoch) : List ValidatorIndex :=
  (registeredIndices s).filter (isAttestingCandidate s · e)

/-- `j` ranks after `i` in `(−EB, index)`: smaller EB, or equal EB and a higher index. -/
def ranksAfter (s : RingState preset) (i j : ValidatorIndex) : Prop :=
  effectiveBalanceOf s j < effectiveBalanceOf s i ∨
    (effectiveBalanceOf s j = effectiveBalanceOf s i ∧ i ≤ j)

/-! ## One epoch of the upgrade (U1, U2, U5) -/

/-- U1: the core that the upgrade writes for `e` is the top `MAX_ACTIVE_VALIDATORS` of the
non-exiting candidates by `(−EB, index)`, with no entry budget. -/
theorem upgradeAttestingSet_core {config : Config} {rc : RingConfig} {s s' : RingState preset}
    {e : Epoch} (ok : upgradeAttestingSet config rc s e = .ok s') :
    let core := (s'.setAt e).core
    (∀ i ∈ core, i ∈ candidates s e ∧ exitEpochOf s i = FAR_FUTURE_EPOCH) ∧
      core.length ≤ config.MAX_ACTIVE_VALIDATORS.toNat ∧
      (core.length < config.MAX_ACTIVE_VALIDATORS.toNat →
        ∀ j ∈ candidates s e, exitEpochOf s j = FAR_FUTURE_EPOCH → j ∈ core) ∧
      (∀ i ∈ core, ∀ j ∈ candidates s e, j ∉ core → exitEpochOf s j = FAR_FUTURE_EPOCH →
        ranksAfter s i j) := by
  sorry

/-- U2: the orbit that the upgrade writes for `e` is drawn from the candidates outside the core,
`min ORBIT_SIZE` of them, and the count is the size of that pool. -/
theorem upgradeAttestingSet_orbit {config : Config} {rc : RingConfig} {s s' : RingState preset}
    {e : Epoch} (ok : upgradeAttestingSet config rc s e = .ok s') :
    let set := s'.setAt e
    let pool := (candidates s e).filter (!set.core.contains ·)
    (∀ i ∈ set.orbit, i ∈ pool) ∧ (∀ i ∈ set.orbit, i ∉ set.core) ∧
      set.orbit.length = min rc.ORBIT_SIZE.toNat pool.length ∧
      set.orbitCandidateCount.toNat = pool.length ∧ set.epoch = e := by
  sorry

/-- U5, the upgrade case for R2: every member of the core or the orbit that the upgrade writes
for `e` is registered and an attesting candidate at `e`, so its registration is finalized. -/
theorem upgradeAttestingSet_members {config : Config} {rc : RingConfig}
    {s s' : RingState preset} {e : Epoch} (ok : upgradeAttestingSet config rc s e = .ok s')
    {i : ValidatorIndex} (member : i ∈ (s'.setAt e).core ∨ i ∈ (s'.setAt e).orbit) :
    i ∈ registeredIndices s ∧ isAttestingCandidate s i e = true ∧
      hasFinalizedRegistration s i = true := by
  sorry

/-! ## Both epochs (U3) -/

/-- U3: the upgrade writes the sets of `F` and `F + 1` only. It keeps the beacon state, leaves
no entry budget, and the slots of `F + 2` and `F + 3`, which hold `F − 2` and `F − 1`, keep the
empty set of epoch 0.

With `forkVersions.epoch = F` and `2 ≤ F` (r570 item 3), the active indices of `F − 2` and
`F − 1` are empty, from the first branch of `getAttestingSet`. -/
theorem upgradeAttestingSets_shape {config : Config} {rc : RingConfig}
    {post : BeaconState preset .pq} {s' : RingState preset}
    (ok : upgradeAttestingSets config rc post = .ok s') :
    let F := getCurrentEpoch post
    s'.beacon = post ∧ s'.coreEntryBalance = 0 ∧
      (s'.setAt F).epoch = F ∧ (s'.setAt (F + 1)).epoch = F + 1 ∧
      s'.setAt (F + 2) = .empty 0 ∧ s'.setAt (F + 3) = .empty 0 := by
  sorry

/-- U3, the read before the fork: with the fork epoch at `F ≥ 2`, the active indices of `F − 2`
and `F − 1` are empty. -/
theorem upgradeAttestingSets_before_fork {config : Config} {rc : RingConfig}
    {post : BeaconState preset .pq} {s' : RingState preset}
    (ok : upgradeAttestingSets config rc post = .ok s')
    (forkEpoch : post.forkVersions.epoch = getCurrentEpoch post)
    (late : 2 ≤ (getCurrentEpoch post).toNat) {e : Epoch}
    (before : e.toNat + 2 ≥ (getCurrentEpoch post).toNat) (early : e < getCurrentEpoch post) :
    getActiveValidatorIndices s' e = .ok [] := by
  sorry

/-! ## The first update after the upgrade (burst, r570 item 2) -/

/-- Burst: when the first update after the upgrade fixes the set of `F + 2` from the core of
`F + 1`, the effective balance it adds to the core is at most one entry budget, and each core
member it removes left the candidates of `F + 2` or was displaced by an entrant with more
effective balance.

`MIN_SEED_LOOKAHEAD = 1` makes the update at epoch `F` fix `F + 2`. -/
theorem first_update_burst {config : Config} {rc : RingConfig} {s s' : RingState preset}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (ok : processAttestingSetUpdate config rc s = .ok s') {budget : Gwei}
    (budgetOk : getCoreEntryBudget config s = .ok budget) :
    let e := getCurrentEpoch s.beacon + 2
    let before := (s.setAt (e - 1)).core
    let after := (s'.setAt e).core
    ((after.filter (!before.contains ·)).map (fun i => (effectiveBalanceOf s i).toNat)).sum ≤
        budget.toNat ∧
      ∀ i ∈ before, i ∉ after →
        isAttestingCandidate s i e = false ∨ i ∉ registeredIndices s ∨
          ∃ j ∈ after, j ∉ before ∧ effectiveBalanceOf s i < effectiveBalanceOf s j := by
  sorry

/-! ## No duplicates in the orbit (M5) -/

/-- M5: when the registered indices have no duplicates, neither has the orbit of the update. -/
theorem processAttestingSetUpdate_orbit_nodup {config : Config} {rc : RingConfig}
    {s s' : RingState preset} (ok : processAttestingSetUpdate config rc s = .ok s')
    (distinct : (registeredIndices s).Nodup) :
    (s'.setAt (getCurrentEpoch s.beacon + preset.MIN_SEED_LOOKAHEAD + 1)).orbit.Nodup := by
  sorry

/-- M5 at the upgrade. -/
theorem upgradeAttestingSet_orbit_nodup {config : Config} {rc : RingConfig}
    {s s' : RingState preset} {e : Epoch} (ok : upgradeAttestingSet config rc s e = .ok s')
    (distinct : (registeredIndices s).Nodup) : (s'.setAt e).orbit.Nodup := by
  sorry

end EthLib.Consensus.Ring.UpgradeSets
