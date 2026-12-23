module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsPeriod
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
public import EthLib.Consensus.Proofs.Transition.RegistryKept
import EthLib.Consensus.Proofs.Transition.DepartureQueue.PreElectra

/-!
# The accountable stake still unwithdrawable when a conflict appears at PQ

`accountable_share_direct` counts every accountable key at its weight at `x`.

A returning client needs the part still slashed or not yet withdrawable at the later finalization.

That bounds a withdrawable epoch: a slashing also needs the validator unslashed before that epoch.

An accountable key that exited after its votes may be withdrawable by then.

The exit and consolidation churns bound those keys at their booked prices (pq-orbit-swarm task 488).
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The split of the accountable keys at the left end -/

/-- The accountable keys whose position at the left end `a` is slashed, or withdrawable after `E`.

A key with no position at `a` is not in the set. -/
noncomputable def unwithdrawnAccountableKeys {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (E : Nat) : Finset BLSPubkey := by
  classical
  exact (accountableKeys shared left right).filter fun k =>
    ∃ v ∈ a.state.validators.data.toList, v.pubkey = k ∧
      (v.slashed = true ∨ E < v.withdrawableEpoch.toNat)

/-- The accountable keys whose position at the left end `a` is unslashed and withdrawable by `E`.

A key with no position at `a` is not in the set either. -/
noncomputable def exitedAccountableKeys {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (E : Nat) : Finset BLSPubkey := by
  classical
  exact (accountableKeys shared left right).filter fun k =>
    ∃ v ∈ a.state.validators.data.toList, v.pubkey = k ∧
      v.slashed = false ∧ v.withdrawableEpoch.toNat ≤ E

/-- From PQ, a reference key of `x` keeps its position at the end of a tail from `x`. -/
theorem refKeys_position {x a : ForkedBeaconState preset} (left : Run config checks x a)
    (pq : .pq ≤ x.fork) {k : BLSPubkey} (member : k ∈ refKeys x.state) :
    ∃ (j : ValidatorIndex) (old current : Validator), x.state.validators.data[j.toNat]? = some old ∧
      old.pubkey = k ∧ a.state.validators.data[j.toNat]? = some current ∧ current.pubkey = k := by
  classical
  simp only [refKeys, justificationKeys, keysAt, Finset.mem_filter, List.mem_toFinset,
    List.mem_filterMap, Option.map_eq_some_iff] at member
  obtain ⟨⟨j, -, old, found, key⟩, -⟩ := member
  obtain ⟨current, at', same⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps left.chainSteps (.of_izar_le (Nat.le_trans
      (by decide) pq))).1 found
  exact ⟨j, old, current, found, key, at', same.trans key⟩

/-- From PQ, each accountable key is unwithdrawn or exited at the left end. -/
theorem accountableKeys_subset {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (pq : .pq ≤ x.fork) (E : Nat) :
    accountableKeys shared left right ⊆
      unwithdrawnAccountableKeys shared left right E ∪
        exitedAccountableKeys shared left right E := by
  classical
  intro k member
  have reference : k ∈ refKeys x.state := (Finset.mem_filter.mp member).1
  obtain ⟨_, _, current, _, _, found, key⟩ := refKeys_position left pq reference
  have listed : current ∈ a.state.validators.data.toList := by
    simpa using Array.mem_of_getElem? found
  simp only [unwithdrawnAccountableKeys, exitedAccountableKeys, Finset.mem_union,
    Finset.mem_filter]
  cases flag : current.slashed
  · by_cases late : E < current.withdrawableEpoch.toNat
    · exact .inl ⟨member, current, listed, key, .inr late⟩
    · exact .inr ⟨member, current, listed, key, flag, by omega⟩
  · exact .inl ⟨member, current, listed, key, .inl flag⟩

/-- **The core total is at most three times the unwithdrawn and three times the exited stake.**

This is `accountable_share_direct`, with the accountable keys split at the left end `a`.

`E` is the later finalized epoch: exited keys are unslashed and withdrawable by `E` there.

The two sets cover the accountable keys, by `accountableKeys_subset`. -/
theorem accountable_unwithdrawn_share {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (room : AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1))
    (upgraded : PqInSharedPrefix x)
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state)
          (unwithdrawnAccountableKeys shared left right
            b.state.finalizedCheckpoint.epoch.toNat) +
          directChargesPq config preset (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat) +
          directObservedPq (config := config) x b.state.finalizedCheckpoint.epoch.toNat left
            right +
          3 * Models.stake (effectiveWeight x.state)
            (exitedAccountableKeys shared left right b.state.finalizedCheckpoint.epoch.toNat) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  classical
  have covered := (Models.stake_mono (w := effectiveWeight x.state)
    (accountableKeys_subset shared left right upgraded
      b.state.finalizedCheckpoint.epoch.toNat)).trans (Models.stake_union_le _ _)
  rcases accountable_share_direct shared left right parameters genesis possessed
    caps raised window order fits
    bands delays withdrawDelay twoSlots room upgraded start enoughA enoughB ordered conflict core
    with bound | collision
  · rcases bound with direct | hashes
    · exact .inl (.inl (by omega))
    · exact .inl (.inr hashes)
  · exact .inr collision

/-! ## Controls for the constant on the exited stake

Keys 0, 1 and 2 are A, B and C. Each drift counts a joining key once and a leaving key twice.

The first two controls read the drift at the justified checkpoints' sets.

That is how `Models.Ffg.accountable_safety_of_change` reads it.

There, a key that leaves after its last counted vote adds no drift.

So 3 is tight for these stake inequalities, which are not conflicting-run witnesses.

The last two read it at every state of the window, as `derivedDrift` does.

There, an exited key's departure is in the left drift, and 1 is necessary in the instance below.

With the drift charged a priori, 1 suffices with a one-epoch term (pq-orbit-swarm task 490). -/

/-- **The three-key control: the exited stake needs a constant above 0, and here 3.**

Three keys of weight 1, with quorums {A, B} and {B, C}, make B the one accountable key.

B exits on the left after its votes, so no unwithdrawn key is left.

The checkpoints' sets do not change, so the drift is 0, and `3 ≤ 3 · 0 + 2 · 0 + c · 1`.

That fails at `c = 0` and at `c = 2`, and holds at `c = 3`. -/
example :
    let w : ℕ → ℕ := fun _ => 1
    let V : Finset ℕ := {0, 1, 2}
    let accountable : Finset ℕ := ({0, 1} : Finset ℕ) ∩ {1, 2}
    let exited : Finset ℕ := {1}
    let drift := Models.stake w (V \ V) + 2 * Models.stake w (V \ V)
    Models.stake w V = 3 * Models.stake w accountable + 2 * drift ∧
      ¬ Models.stake w V ≤ 3 * Models.stake w (accountable \ exited) + 2 * drift +
        0 * Models.stake w exited ∧
      ¬ Models.stake w V ≤ 3 * Models.stake w (accountable \ exited) + 2 * drift +
        2 * Models.stake w exited ∧
      Models.stake w V ≤ 3 * Models.stake w (accountable \ exited) + 2 * drift +
        3 * Models.stake w exited := by
  decide

/-- **A second control: 3 is tight for this stake inequality, with an exited key of weight 2.**

Weights 1, 1, 2, 2 and quorums {2, 3} and {0, 1, 2}, each of two thirds, make key 2 accountable.

Key 2 exits on the left after its votes. The checkpoints' sets do not change.

So `6 ≤ 3 · 0 + 2 · 0 + c · 2` holds at `c = 3` and fails at `c = 2`. -/
example :
    let w : ℕ → ℕ := fun k => if k < 2 then 1 else 2
    let V : Finset ℕ := {0, 1, 2, 3}
    let left : Finset ℕ := {2, 3}
    let right : Finset ℕ := {0, 1, 2}
    let exited : Finset ℕ := {2}
    let drift := Models.stake w (V \ V) + 2 * Models.stake w (V \ V)
    2 * Models.stake w V ≤ 3 * Models.stake w left ∧
      2 * Models.stake w V ≤ 3 * Models.stake w right ∧
      Models.stake w V = 3 * Models.stake w (left ∩ right) + 2 * drift ∧
      ¬ Models.stake w V ≤ 3 * Models.stake w ((left ∩ right) \ exited) + 2 * drift +
        2 * Models.stake w exited ∧
      Models.stake w V ≤ 3 * Models.stake w ((left ∩ right) \ exited) + 2 * drift +
        3 * Models.stake w exited := by
  decide

/-- **The same three keys when the drift reads every state of the window, at `c = 0`.**

`derivedDrift` observes the tail's states up to the later finalization, after B's exit too.

There B's departure is charged as left stake, twice, so `3 ≤ 3 · 0 + 2 · 2` holds with `c = 0`.

So the three-key control forces a constant only when the drift reads the checkpoints alone. -/
example :
    let w : ℕ → ℕ := fun _ => 1
    let V : Finset ℕ := {0, 1, 2}
    let final : Finset ℕ := {0, 2}
    let drift := Models.stake w (final \ V) + 2 * Models.stake w (V \ final)
    Models.stake w V ≤ 3 * Models.stake w (∅ : Finset ℕ) + 2 * drift := by
  decide

/-- **When the drift reads every state of the window, 1 is necessary in this instance.**

Weights 3, 1, 3, 6 and 5. The right branch drops key 0 before its quorum {1, 2, 3}.

The left quorum is {0, 1, 2, 4}, so keys 1 and 2 are accountable, and key 2 exits after.

Each branch's drift is 6, so `18 ≤ 3 · 1 + 2 · 6 + c · 3` needs `c ≥ 1`. -/
example :
    let w : ℕ → ℕ := fun k => if k = 0 then 3 else if k = 1 then 1 else if k = 2 then 3
      else if k = 3 then 6 else 5
    let V : Finset ℕ := {0, 1, 2, 3, 4}
    let rightSet : Finset ℕ := {1, 2, 3, 4}
    let leftQuorum : Finset ℕ := {0, 1, 2, 4}
    let rightQuorum : Finset ℕ := {1, 2, 3}
    let exited : Finset ℕ := {2}
    let leftEnd := V \ exited
    let drift := max (Models.stake w (leftEnd \ V) + 2 * Models.stake w (V \ leftEnd))
      (Models.stake w (rightSet \ V) + 2 * Models.stake w (V \ rightSet))
    2 * Models.stake w V ≤ 3 * Models.stake w leftQuorum ∧
      2 * Models.stake w rightSet ≤ 3 * Models.stake w rightQuorum ∧
      Models.stake w V ≤ 3 * Models.stake w (leftQuorum ∩ rightQuorum) + 2 * drift ∧
      ¬ Models.stake w V ≤ 3 * Models.stake w ((leftQuorum ∩ rightQuorum) \ exited) +
        2 * drift + 0 * Models.stake w exited ∧
      Models.stake w V ≤ 3 * Models.stake w ((leftQuorum ∩ rightQuorum) \ exited) +
        2 * drift + 1 * Models.stake w exited := by
  decide

/-! ## The exited stake at its booked prices -/

/-- The price at which a key leaves on a tail: the tail's charge for its position at `x`.

The charge is the effective balance just before the step that books the position's exit.

A key without such a charge, as when `x` already queued its exit, keeps its weight at `x`. -/
noncomputable def exitPrice {x a : ForkedBeaconState preset} (left : Run config checks x a)
    (k : BLSPubkey) : Nat :=
  ((left.departureCharges.find? (·.index == keyPosition x.state k)).map (·.amount)).getD
    (effectiveWeight x.state k)

/-- The fixed part of the exited bound: two balances at Izar's maximum and `n` epochs of churn.

The churn of an epoch is the sum of both PQ churns. -/
def exitedChurnPq (config : Config) (preset : Preset) (n : Nat) : Nat :=
  2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    n * (pinExitChurn config preset + pinConsolidationChurn config preset)

/-- The epochs in which an exit can land after `x`'s lookahead and still be withdrawable by `E`. -/
def exitedEpochs (config : Config) (x : ForkedBeaconState preset) (E : Nat) : Nat :=
  E - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
    ((getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)

/-- A charge of a run with nodup indices is the one that `find?` returns for its index. -/
theorem find?_charge_index {l : List DepartureCharge} (nodup : (l.map (·.index)).Nodup)
    {charge : DepartureCharge} (member : charge ∈ l) :
    l.find? (·.index == charge.index) = some charge := by
  obtain ⟨found, eq⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun c : DepartureCharge => c.index == charge.index)).mpr
      ⟨charge, member, beq_self_eq_true charge.index⟩)
  have same : found.index = charge.index :=
    beq_iff_eq.mp (List.find?_some (p := fun c : DepartureCharge => c.index == charge.index) eq)
  rw [eq, List.inj_on_of_nodup_map nodup (List.mem_of_find?_eq_some eq) member same]

/-- **From PQ, a validator active at `x`'s epoch with no exit there exits after the lookahead.**

The tail keeps activity up to `x`'s fixed epoch.

So an exit by `x`'s epoch and the lookahead would end an activity the tail keeps.

It is `booked_lands_late` from an activation by `x`'s epoch. -/
theorem exit_after_lookahead (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {fork : Fork} (pq : .pq ≤ fork)
    {x y : BeaconState preset fork} (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩) {j : Nat}
    {old : Validator} (found : x.validators.data[j]? = some old)
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH) (activated : old.activationEpoch ≤ getCurrentEpoch x)
    {w : Validator} (read : y.validators.data[j]? = some w)
    (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat := by
  by_contra notLate
  have bound := getCurrentEpoch_succ_lt_farFuture twoSlots x
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have seed := window.seedRoom
  rw [window.lookahead] at seed
  have one : (1 : UInt64).toNat = 1 := rfl
  have nextNat : (getCurrentEpoch x + 1).toNat = (getCurrentEpoch x).toNat + 1 := by
    rw [UInt64.toNat_add, one, Nat.mod_eq_of_lt (by omega)]
  have activatedNat := UInt64.le_iff_toNat_le.mp activated
  -- An epoch the tail keeps, where the validator is active at `x` but not at `y`.
  let e : Epoch := if w.exitEpoch ≤ getCurrentEpoch x + 1 then getCurrentEpoch x + 1
    else w.exitEpoch
  have exitSize := w.exitEpoch.toNat_lt_size
  simp only [UInt64.size] at exitSize
  have assignedNat : w.exitEpoch.toNat ≠ 2 ^ 64 - 1 := fun same =>
    assigned (UInt64.toNat_inj.mp (same.trans farNat.symm))
  have eFacts : w.exitEpoch.toNat ≤ e.toNat ∧ (getCurrentEpoch x).toNat + 1 ≤ e.toNat ∧
      e.toNat ≤ (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat ∧
      e.toNat < 2 ^ 64 - 1 := by
    simp only [e]
    split
    · rename_i le
      rw [UInt64.le_iff_toNat_le, nextNat] at le
      rw [nextNat]
      omega
    · rename_i lt
      rw [UInt64.le_iff_toNat_le, nextNat] at lt
      omega
  have fixed : e ≤ activityFixedEpoch x := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    omega
  have kept := activeKept_of_chainSteps_of_pq tail.chainSteps (Nat.le_trans (by decide) pq) e
    fixed j
  have atX : isActiveAt x e j = true := by
    refine isActiveAt_of_unexited found unset ?_ ?_
    · rw [UInt64.le_iff_toNat_le]
      omega
    · rw [UInt64.lt_iff_toNat_lt]
      omega
  have atY : isActiveAt y e j = false := by
    cases h : isActiveAt y e j
    · rfl
    · obtain ⟨w', read', active⟩ := isActiveAt_eq_true_iff.mp h
      rw [read] at read'
      cases read'
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      have := UInt64.lt_iff_toNat_lt.mp active.2
      omega
  rw [kept, atX] at atY
  cases atY

/-- **From PQ, an exited accountable key's exit was queued at `x`, or the left tail booked it.**

The key is a reference key of `x`, so its position is active at `x`'s epoch and keeps it.

At the left end it is unslashed and withdrawable by `E`, so its exit waits the delay before `E`.

Queued at `x`, it has no charge on the tail and keeps its weight at `x` as its price.

Booked on the tail, it lands after the lookahead (`exit_after_lookahead`) at its charge's price. -/
theorem exitedKey_cases (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delays : config.UpgradeDelayFits) {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) {fork : Fork} (pq : .pq ≤ fork)
    {x a : BeaconState preset fork} (shared : Run config checks g ⟨fork, x⟩)
    (left : Run config checks ⟨fork, x⟩ ⟨fork, a⟩) (sets : AttestingSetsActive x)
    (uniqueX : PubkeysDistinct x) (uniqueA : PubkeysDistinct a) {E : Nat}
    (below : E < FAR_FUTURE_EPOCH.toNat) {k : BLSPubkey} (reference : k ∈ refKeys x)
    (exited : ∃ v ∈ a.validators.data.toList, v.pubkey = k ∧ v.slashed = false ∧
      v.withdrawableEpoch.toNat ≤ E) :
    ∃ (j : ValidatorIndex) (old : Validator), x.validators.data[j.toNat]? = some old ∧
      old.pubkey = k ∧
      ((old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
          old.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ E ∧
          exitPrice left k = effectiveWeight x k) ∨
        ∃ charge ∈ left.departureCharges, charge.index = j.toNat ∧
          (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
          charge.epoch + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ E ∧
          exitPrice left k = charge.amount) := by
  classical
  obtain ⟨j, old, current, found, key, foundA, keyA⟩ := refKeys_position left pq reference
  obtain ⟨v, listedV, keyV, unslashed, late⟩ := exited
  have listedC : current ∈ a.validators.data.toList := by
    simpa using Array.mem_of_getElem? foundA
  obtain rfl : current = v :=
    List.inj_on_of_nodup_map uniqueA listedC listedV (keyA.trans keyV.symm)
  refine ⟨j, old, found, key, ?_⟩
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have room := getCurrentEpoch_succ_lt_farFuture twoSlots x
  have izarEpoch := UInt64.le_iff_toNat_le.mp
    (shared.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
  change config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch x).toNat at izarEpoch
  -- A reference key is active at `x`'s epoch, and the left tail keeps that activity.
  have listedO : old ∈ x.validators.data.toList := by simpa using Array.mem_of_getElem? found
  have voter : old.pubkey ∈ keysAt x (justificationVoters x (getCurrentEpoch x)) := by
    rw [key]
    exact (Finset.mem_filter.mp reference).1
  have activeX := active_of_mem_keysAt_voters pq sets uniqueX listedO voter
  have kept := activeKept_of_chainSteps_of_pq left.chainSteps (Nat.le_trans (by decide) pq)
    (getCurrentEpoch x)
    (getCurrentEpoch_le_activityFixedEpoch x) j.toNat
  obtain ⟨w, foundW, activeA⟩ := isActiveAt_eq_true_iff.mp
    (kept.trans (isActiveAt_eq_true_iff.mpr ⟨old, found, activeX⟩))
  rw [foundA] at foundW
  cases foundW
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeA
  have activatedA := UInt64.le_iff_toNat_le.mp activeA.1
  have exitAfterA := UInt64.lt_iff_toNat_lt.mp activeA.2
  -- Withdrawable by `E`, so its exit is set and waits the delay.
  have exitSet : current.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
    have never := (shared.append left).withdrawable_far_of_exit_far genesis current
      (Array.mem_of_getElem? foundA) far
    change current.withdrawableEpoch = FAR_FUTURE_EPOCH at never
    rw [never] at late
    omega
  have delayA : current.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      current.withdrawableEpoch.toNat := by
    rcases (shared.append left).exit_withdrawable_delay genesis delays j.toNat current foundA
      exitSet with waits | ⟨-, unqueued⟩
    · exact waits
    · exfalso
      rcases unqueued with activationFar | atFork | before
      · rw [activationFar] at activatedA
        omega
      · rw [atFork] at exitAfterA
        omega
      · have := UInt64.lt_iff_toNat_lt.mp before.1
        omega
  by_cases unset : old.exitEpoch = FAR_FUTURE_EPOCH
  · -- The left tail booked the exit, after the lookahead.
    refine .inr ?_
    have lateExit := exit_after_lookahead window twoSlots pq left found unset
      (activationLe_of_active activeX) foundA exitSet
    obtain ⟨charge, member, index, epoch⟩ :=
      departure_charge_of_assigned_lowered left j.toNat old current found foundA unset exitSet
    have epochEq : charge.epoch = current.exitEpoch.toNat :=
      epoch.resolve_right fun ⟨_, atFork⟩ => by
      rw [atFork] at exitAfterA
      omega
    have position : keyPosition x k = charge.index := by
      rw [index, ← key]
      exact keyPosition_eq uniqueX found
    have price : exitPrice left k = charge.amount := by
      unfold exitPrice
      change ((left.departureCharges.find? (·.index == keyPosition x k)).map (·.amount)).getD
        (effectiveWeight x k) = charge.amount
      rw [position, find?_charge_index (departureCharges_run_indices left) member]
      rfl
    exact ⟨charge, member, index, by omega, by omega, price⟩
  · -- `x` queued the exit; it stays, and the tail charges no booking for it.
    refine .inl ⟨unset, ?_, ?_⟩
    · obtain ⟨later, laterFound, life⟩ :=
        (left.registryKept_of_sides (.inr (Nat.le_trans (by decide) pq))).life.validators j.toNat
          old found
      rw [foundA] at laterFound
      cases laterFound
      have same := life.exitEpoch unset
      rw [← same]
      omega
    · unfold exitPrice
      change ((left.departureCharges.find? (·.index == keyPosition x k)).map (·.amount)).getD
        (effectiveWeight x k) = effectiveWeight x k
      rw [List.find?_eq_none.mpr fun charge member hit => ?_]
      · rfl
      have hitIndex : charge.index = keyPosition x k := beq_iff_eq.mp hit
      have position : keyPosition x k = j.toNat := by
        rw [← key]
        exact keyPosition_eq uniqueX found
      obtain ⟨m, pre, -, -, v', read, far, -⟩ := Run.departureCharge_at left member
      rw [hitIndex, position] at read
      obtain ⟨later, laterFound, life⟩ :=
        (pre.registryKept_of_sides (.inr (Nat.le_trans (by decide) pq))).life.validators j.toNat
          old found
      rw [read] at laterFound
      cases laterFound
      exact unset ((life.exitEpoch unset).symm.trans far)

/-- **The exited accountable stake, at its exit prices, fits both churns to the delay before `E`.**

Each key exited at the left end `a`, so its exit lands by `E` less the withdrawal delay.

A booking of the left tail lands after `x`'s epoch and the lookahead.

So it pays the exit or the consolidation churn of those epochs (`Run.windowBookings_le_upTo`).

The bookings also take two maximal balances and `x`'s carry.

An exit that `x` already queued lands by `E` less the delay, at its weight at `x`.

`windowQueuedCoreExitStake x H` counts exits set at `x` to land by `H + 1`, so it holds those.

It needs no collision among the legacy keys of the shared run, and `E` below the far future. -/
theorem exitedAccountable_le {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (delays : config.UpgradeDelayFits)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (upgraded : PqInSharedPrefix x)
    (possessed : shared.RegistrationsPossessed)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys) (E : Nat)
    (below : E < FAR_FUTURE_EPOCH.toNat) :
    ∑ k ∈ exitedAccountableKeys shared left right E, exitPrice left k ≤
      exitedChurnPq config preset (exitedEpochs config x E) +
        pinCarryExcess (config := config) x.state +
        windowQueuedCoreExitStake x (E - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
  classical
  obtain ⟨fork, x⟩ := x
  obtain ⟨af, a⟩ := a
  have pq : .pq ≤ fork := upgraded
  obtain rfl : af = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps left.chainSteps))).trans
      (fork_eq_pq pq).symm
  have uniqueX := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed keys
  have uniqueA := Run.pubkeysDistinct_of_noLegacyKeyCollision (shared.append left) genesis
    (registrationsPossessed_append_of_izar shared left (Nat.le_trans (by decide) pq) possessed)
    (noLegacyKeyCollision_append_of_pq shared left (Nat.le_trans (by decide) pq) keys)
  have sets := (Run.attestingSetsWellFormed window.seedRoom shared
    (.of_lt (by rw [genesis.phase0]; decide) _)).active
  set X := exitedAccountableKeys shared left right E with Xeq
  set D := config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  set c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
  have reference : ∀ k ∈ X, k ∈ refKeys x := fun k member =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1
  have each := fun k (member : k ∈ X) => exitedKey_cases window twoSlots delays genesis pq shared
    left sets uniqueX uniqueA below (reference k member) (Finset.mem_filter.mp member).2
  by_cases empty : X = ∅
  · rw [empty, Finset.sum_empty]
    exact Nat.zero_le _
  obtain ⟨k0, inX0⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨-, old0, -⟩ := each k0 inX0
  have : Nonempty Validator := ⟨old0⟩
  have : Nonempty DepartureCharge := ⟨⟨0, 0, 0⟩⟩
  choose! pos old found key cases using each
  -- The keys that the left tail booked, each with its charge.
  let P : BLSPubkey → Prop := fun k => ∃ charge ∈ left.departureCharges,
    charge.index = (pos k).toNat ∧ c < charge.epoch ∧ charge.epoch + D ≤ E ∧
      exitPrice left k = charge.amount
  rw [← Finset.sum_filter_add_sum_filter_not X P]
  -- The keys that `x` queued cost their weight at `x`, within the queued exits.
  have queuedLe : ∑ k ∈ X.filter (¬ P ·), exitPrice left k ≤
      windowQueuedCoreExitStake ⟨_, x⟩ (E - D) := by
    unfold windowQueuedCoreExitStake Models.stake
    refine (Finset.sum_le_sum fun k member => ?_).trans
      (Finset.sum_le_sum_of_subset fun k member => ?_)
    · obtain ⟨inX, notP⟩ := Finset.mem_filter.mp member
      rcases cases k inX with ⟨-, -, price⟩ | booked
      · exact price.le
      · exact absurd booked notP
    · obtain ⟨inX, notP⟩ := Finset.mem_filter.mp member
      rcases cases k inX with ⟨setX, landed, -⟩ | booked
      · refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (reference k inX), old k,
          by simpa using Array.mem_of_getElem? (found k inX), key k inX, setX, by omega⟩
      · exact absurd booked notP
  -- The booked keys cost their charges, which fit the churns of the window.
  have chargeOf := fun k (member : k ∈ X.filter P) => (Finset.mem_filter.mp member).2
  choose! chg chgMember chgIndex chgAfter chgBy chgPrice using chargeOf
  obtain ⟨booked, priced, bound⟩ := Run.windowBookings_le_upTo genesis caps raised order fits pq
    shared left (E - D) ((X.filter P).image pos) fun v member => by
      obtain ⟨k, inP, rfl⟩ := Finset.mem_image.mp member
      exact ⟨chg k, chgMember k inP, chgIndex k inP, chgAfter k inP, by
        have := chgBy k inP
        omega⟩
  have nodup := departureCharges_run_indices left
  have price : ∀ k ∈ X.filter P, exitPrice left k = booked (pos k) := fun k inP => by
    obtain ⟨charge, member, index, amount⟩ :=
      priced (pos k) (Finset.mem_image_of_mem pos inP)
    have same : charge = chg k := List.inj_on_of_nodup_map nodup member (chgMember k inP)
      (index.trans (chgIndex k inP).symm)
    rw [chgPrice k inP, ← same, amount]
  have injective : Set.InjOn pos (X.filter P) := fun k one k' two same => by
    have inX := (Finset.mem_filter.mp one).1
    have inX' := (Finset.mem_filter.mp two).1
    have read := found k' inX'
    rw [← same, found k inX, Option.some.injEq] at read
    rw [← key k inX, ← key k' inX', read]
  have bookedLe : ∑ k ∈ X.filter P, exitPrice left k ≤ Models.stake booked
      ((X.filter P).image pos) := by
    unfold Models.stake
    rw [Finset.sum_image injective]
    exact (Finset.sum_congr rfl price).le
  refine (Nat.add_le_add bookedLe queuedLe).trans ?_
  have epochs : exitedEpochs config (⟨_, x⟩ : ForkedBeaconState preset) E = E - D - c := rfl
  unfold exitedChurnPq
  rw [epochs]
  exact Nat.add_le_add_right bound _

/-! ## The headline at the weight at `x` -/

/-- The fall of the exited accountable keys from their weights at `x` to their exit prices.

A key held at its booking falls to its exit price by at most its fall to its least held price.

`refKeys_fall_le` charges that fall, inside `directObservedPq` and `directChargesPq`.

The drift bound spends those terms there, so this term is charged on its own.

It stays unpriced until pq-orbit-swarm task 459. -/
noncomputable def exitedFall {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (E : Nat) : Nat :=
  ∑ k ∈ exitedAccountableKeys shared left right E, (effectiveWeight x.state k - exitPrice left k)

/-- **The core total is at most three times the unwithdrawn stake, the charges and the exits.**

This is `accountable_unwithdrawn_share`, with the exited stake read at the weight at `x`.

That weight is at most the exit prices and `exitedFall`.

`exitedAccountable_le` bounds the prices by both churns from `x`'s lookahead to `E` less the delay.

The bound adds three times `x`'s carry and `windowQueuedCoreExitStake x (E - delay)`.

That term counts the exits set at `x` to land by `E - delay + 1`.

`E` is the later finalized epoch, below the far future by the run's invariant. -/
theorem accountable_unwithdrawn_share_exited {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (room : AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1))
    (upgraded : PqInSharedPrefix x)
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state)
          (unwithdrawnAccountableKeys shared left right
            b.state.finalizedCheckpoint.epoch.toNat) +
          directChargesPq config preset (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat) +
          directObservedPq (config := config) x b.state.finalizedCheckpoint.epoch.toNat left
            right +
          3 * (exitedChurnPq config preset
              (exitedEpochs config x b.state.finalizedCheckpoint.epoch.toNat) +
            pinCarryExcess (config := config) x.state +
            windowQueuedCoreExitStake x (b.state.finalizedCheckpoint.epoch.toNat -
              config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)) +
          3 * exitedFall shared left right b.state.finalizedCheckpoint.epoch.toNat ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  -- The later finalized epoch is at most `b`'s current epoch, below the far future.
  have valid := Run.invariant genesis.invariant (shared.append right)
  have finalized : b.state.finalizedCheckpoint.epoch ≤ getCurrentEpoch b.state :=
    UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
      (UInt64.le_trans valid.settled (getPreviousEpoch_le b.state)))
  have below : b.state.finalizedCheckpoint.epoch.toNat < FAR_FUTURE_EPOCH.toNat := by
    have := getCurrentEpoch_succ_lt_farFuture twoSlots b.state
    have := UInt64.le_iff_toNat_le.mp finalized
    omega
  have exits := exitedAccountable_le shared left right genesis caps raised window order fits delays
    twoSlots upgraded possessed keys b.state.finalizedCheckpoint.epoch.toNat below
  -- At `x` the exited keys weigh at most their exit prices and their fall.
  have weigh : Models.stake (effectiveWeight x.state)
      (exitedAccountableKeys shared left right b.state.finalizedCheckpoint.epoch.toNat) ≤
      ∑ k ∈ exitedAccountableKeys shared left right b.state.finalizedCheckpoint.epoch.toNat,
        exitPrice left k +
          exitedFall shared left right b.state.finalizedCheckpoint.epoch.toNat := by
    unfold Models.stake exitedFall
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => by omega
  rcases accountable_unwithdrawn_share shared left right parameters genesis possessed
    caps raised window order fits
    bands delays withdrawDelay twoSlots room upgraded start enoughA enoughB ordered conflict core
    with bound | collision
  · rcases bound with split | hashes
    · exact .inl (.inl (by omega))
    · exact .inl (.inr hashes)
  · exact .inr collision

/-- The epochs of `exitedEpochs` are the window's, less one, the delay and the lookahead. -/
theorem exitedEpochs_eq (x : ForkedBeaconState preset) (E : Nat) :
    exitedEpochs config x E = windowEpochs x E - 1 -
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat - preset.MAX_SEED_LOOKAHEAD.toNat := by
  unfold exitedEpochs windowEpochs
  omega

/-! ## Mainnet figures of the unwithdrawn reading

Each is built from `Config.mainnet` and `Preset.mainnet`, as `directShare_mainnet` is.

The queue at `x`, the carry, the observed terms and `exitedFall` are named terms, set to 0 here. -/

/-- The fixed charges of the unwithdrawn reading over `W` window epochs, with `c` on the exits.

The exits count both churns over the window less one epoch, the delay and the lookahead. -/
def unwithdrawnChargesPq (config : Config) (preset : Preset) (c W : Nat) : Nat :=
  directChargesPq config preset W + c * exitedChurnPq config preset
    (W - 1 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat - preset.MAX_SEED_LOOKAHEAD.toNat)

/-- The same charges with the exit churn alone on the exits, the reading that is not sound.

A consolidation's source also becomes withdrawable, through the consolidation churn. -/
def exitOnlyChargesPq (config : Config) (preset : Preset) (c W : Nat) : Nat :=
  directChargesPq config preset W + c * (2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    (W - 1 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat - preset.MAX_SEED_LOOKAHEAD.toNat) *
      pinExitChurn config preset)

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**At c = 3 the lower bound on the unwithdrawn share falls below 23.33% at both windows.**

Of that ring's 58,720,256 ETH, 860 window epochs leave at least 22.08%.

967 epochs leave at least 20.52%. Both bounds are below 7/30.

The rows evaluate the bound's expression, not the accountable stake of any run.

The exits there are at most 1,856,512 ETH and 2,185,216 ETH.

Those are 599 and 706 epochs at 3,072 ETH, and 16,384 ETH. -/
theorem unwithdrawnShare_mainnet :
    2208 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - unwithdrawnChargesPq Config.mainnet Preset.mainnet 3
          wsWindowsMainnet.1) ∧
      10000 * (maxRingCore - unwithdrawnChargesPq Config.mainnet Preset.mainnet 3
          wsWindowsMainnet.1) < 2209 * (3 * maxRingCore) ∧
      2052 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - unwithdrawnChargesPq Config.mainnet Preset.mainnet 3
          wsWindowsMainnet.2) ∧
      10000 * (maxRingCore - unwithdrawnChargesPq Config.mainnet Preset.mainnet 3
          wsWindowsMainnet.2) < 2053 * (3 * maxRingCore) ∧
      30 * (maxRingCore - unwithdrawnChargesPq Config.mainnet Preset.mainnet 3
          wsWindowsMainnet.1) < 7 * (3 * maxRingCore) ∧
      exitedChurnPq Config.mainnet Preset.mainnet (wsWindowsMainnet.1 - 1 -
          Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
          Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat) = 1856512 * 10 ^ 9 ∧
      exitedChurnPq Config.mainnet Preset.mainnet (wsWindowsMainnet.2 - 1 -
          Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
          Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat) = 2185216 * 10 ^ 9 := by
  decide

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**At a hypothetical c = 1, the bound at 860 epochs would stay above 23.33%.**

The bound at 967 epochs would not.

The a priori form at c = 1 adds a one-epoch term (pq-orbit-swarm task 490).

The bound would be 24.19% at 860 epochs and 23.00% at 967. -/
theorem unwithdrawnShare_c1_mainnet :
    2419 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - unwithdrawnChargesPq Config.mainnet Preset.mainnet 1
          wsWindowsMainnet.1) ∧
      10000 * (maxRingCore - unwithdrawnChargesPq Config.mainnet Preset.mainnet 1
          wsWindowsMainnet.1) < 2420 * (3 * maxRingCore) ∧
      7 * (3 * maxRingCore) < 30 * (maxRingCore - unwithdrawnChargesPq Config.mainnet
          Preset.mainnet 1 wsWindowsMainnet.1) ∧
      2300 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - unwithdrawnChargesPq Config.mainnet Preset.mainnet 1
          wsWindowsMainnet.2) ∧
      10000 * (maxRingCore - unwithdrawnChargesPq Config.mainnet Preset.mainnet 1
          wsWindowsMainnet.2) < 2301 * (3 * maxRingCore) ∧
      30 * (maxRingCore - unwithdrawnChargesPq Config.mainnet Preset.mainnet 1
          wsWindowsMainnet.2) < 7 * (3 * maxRingCore) := by
  decide

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The exit-only reading at c = 3, which is not sound: 23.12% and 21.75%.**

It leaves out the consolidation churn, through which a consolidation's source also exits. -/
theorem exitOnlyShare_mainnet :
    2312 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - exitOnlyChargesPq Config.mainnet Preset.mainnet 3
          wsWindowsMainnet.1) ∧
      10000 * (maxRingCore - exitOnlyChargesPq Config.mainnet Preset.mainnet 3
          wsWindowsMainnet.1) < 2313 * (3 * maxRingCore) ∧
      2175 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - exitOnlyChargesPq Config.mainnet Preset.mainnet 3
          wsWindowsMainnet.2) ∧
      10000 * (maxRingCore - exitOnlyChargesPq Config.mainnet Preset.mainnet 3
          wsWindowsMainnet.2) < 2176 * (3 * maxRingCore) := by
  decide

/-! ## The unwithdrawn share of the core of 14,680,064 ETH

Each row states a share of that core: the stake that is accountable and still there to be slashed.

A key is accountable if two of its votes, or a slashing in a block, show a slashable offence.

Its stake is still there if it is slashed already or cannot withdraw by the later finalized epoch.

`c` is how many times the bound charges the accountable stake that can withdraw by then.

The state and the ceiling are those of `realCoreShare_mainnet`, and the observed terms are 0.

Each row is the lower bound on the share, and every one is below 23.33%, also at 641 epochs.

That is the longest window at which the direct reading keeps 23.33% (`realCoreWindow_mainnet`).

Each is a gap in what is proved, not a shown failure. -/

/-- The charges of `unwithdrawnChargesPq` with every churn read at the cap of a ceiling `A`. -/
def unwithdrawnChargesPqAt (config : Config) (preset : Preset) (c W : Nat) (A : Gwei) : Nat :=
  directChargesPqAt config preset W A + c * (2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    (W - 1 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat - preset.MAX_SEED_LOOKAHEAD.toNat) *
      (exitCapAt config preset A + consolidationCapAt config preset A))

/-- The charges of `exitOnlyChargesPq`, which is not sound, with every churn at a ceiling `A`. -/
def exitOnlyChargesPqAt (config : Config) (preset : Preset) (c W : Nat) (A : Gwei) : Nat :=
  directChargesPqAt config preset W A + c * (2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    (W - 1 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat - preset.MAX_SEED_LOOKAHEAD.toNat) *
      exitCapAt config preset A)

/-- **Arithmetic at a ceiling that no theorem proves for a run, so not a guarantee.**

The value of the ceiling is proved (`realCoreCeiling`), for 1,048,576 orbit candidates.

**At c = 3 the lower bound is 20.00% at 641 epochs, with the charges that are proved.**

The bound counts the stake that has left three times (`accountable_unwithdrawn_share_exited`).

It leaves at least 20.00% of the core at 641 epochs, 13.84% at 860 and 10.56% at 967. -/
theorem realCoreUnwithdrawnShare_mainnet :
    (2000 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 3 641
          (realCoreCeiling (2 ^ 20) 641)) ∧
      10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 3 641
          (realCoreCeiling (2 ^ 20) 641)) <
        2001 * (3 * capCoreMainnet)) ∧
    (1384 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 3 860
          (realCoreCeiling (2 ^ 20) 860)) ∧
      10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 3 860
          (realCoreCeiling (2 ^ 20) 860)) <
        1385 * (3 * capCoreMainnet)) ∧
    (1056 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 3 967
          (realCoreCeiling (2 ^ 20) 967)) ∧
      10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 3 967
          (realCoreCeiling (2 ^ 20) 967)) <
        1057 * (3 * capCoreMainnet)) := by
  rw [realCoreCeiling_eq (A := 27151778484587742) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 28696004371316448) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 29497402420994653) 8 (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- **Arithmetic at a ceiling that no theorem proves for a run, so not a guarantee.**

The value of the ceiling is proved (`realCoreCeiling`), for 1,048,576 orbit candidates.

**At a hypothetical c = 1, the lower bound would be 22.22% at 641 epochs.**

The bound would count the stake that has left once.

It would leave at least 22.22% of the core at 641 epochs, 17.48% at 860 and 14.96% at 967.

The proved form at c = 1 adds a one-epoch term (`accountable_unwithdrawn_share_one`). -/
theorem realCoreUnwithdrawnShare_c1_mainnet :
    (2222 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 1 641
          (realCoreCeiling (2 ^ 20) 641)) ∧
      10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 1 641
          (realCoreCeiling (2 ^ 20) 641)) <
        2223 * (3 * capCoreMainnet)) ∧
    (1748 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 1 860
          (realCoreCeiling (2 ^ 20) 860)) ∧
      10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 1 860
          (realCoreCeiling (2 ^ 20) 860)) <
        1749 * (3 * capCoreMainnet)) ∧
    (1496 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 1 967
          (realCoreCeiling (2 ^ 20) 967)) ∧
      10000 * (capCoreMainnet -
        unwithdrawnChargesPqAt Config.mainnet Preset.mainnet 1 967
          (realCoreCeiling (2 ^ 20) 967)) <
        1497 * (3 * capCoreMainnet)) := by
  rw [realCoreCeiling_eq (A := 27151778484587742) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 28696004371316448) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 29497402420994653) 8 (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- **Arithmetic at a ceiling that no theorem proves for a run, so not a guarantee.**

The value of the ceiling is proved (`realCoreCeiling`), for 1,048,576 orbit candidates.

**The exit-only reading at c = 3, which is not sound, gives 21.07% at 641 epochs.**

It leaves out the stake that leaves as a consolidation's source.

It gives 21.07% of the core at 641 epochs, 15.62% at 860 and 12.72% at 967. -/
theorem realCoreExitOnlyShare_mainnet :
    (2107 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        exitOnlyChargesPqAt Config.mainnet Preset.mainnet 3 641
          (realCoreCeiling (2 ^ 20) 641)) ∧
      10000 * (capCoreMainnet -
        exitOnlyChargesPqAt Config.mainnet Preset.mainnet 3 641
          (realCoreCeiling (2 ^ 20) 641)) <
        2108 * (3 * capCoreMainnet)) ∧
    (1562 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        exitOnlyChargesPqAt Config.mainnet Preset.mainnet 3 860
          (realCoreCeiling (2 ^ 20) 860)) ∧
      10000 * (capCoreMainnet -
        exitOnlyChargesPqAt Config.mainnet Preset.mainnet 3 860
          (realCoreCeiling (2 ^ 20) 860)) <
        1563 * (3 * capCoreMainnet)) ∧
    (1272 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        exitOnlyChargesPqAt Config.mainnet Preset.mainnet 3 967
          (realCoreCeiling (2 ^ 20) 967)) ∧
      10000 * (capCoreMainnet -
        exitOnlyChargesPqAt Config.mainnet Preset.mainnet 3 967
          (realCoreCeiling (2 ^ 20) 967)) <
        1273 * (3 * capCoreMainnet)) := by
  rw [realCoreCeiling_eq (A := 27151778484587742) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 28696004371316448) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 29497402420994653) 8 (by decide +kernel) (by decide +kernel)]
  decide +kernel

end EthLib.Consensus.DirectSafety
