module

public import EthLib.Consensus.Proofs.Transition.ActiveKeptPq
public import EthLib.Consensus.Proofs.Transition.DepositLedger
public import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
public import EthLib.Consensus.Proofs.Transition.Totality.UpgradePqRun

/-!
# Proofs: what the upgrade to PQ exits, and its carried queue entries

On the base branch the upgrade to PQ (`pq-orbit` c9ff9d9a8, fork.md:126-170) merges nothing.

Each validator is keyed, with a finalized registration, or other (pq-orbit-swarm task 432).

An other validator takes the derived key and an exit at the upgrade epoch at the latest.

This file states that partition, what it conserves and what leaves the active set.

It also states what later steps do with the queue entries of a validator that the upgrade exits.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config}

/-! ## The partition -/

/-- An index with no registration that the upgrade reads has no PQ data. -/
theorem upgradePqData_eq_none {pre : BeaconState preset .hegota} {i : Nat}
    (unregistered : (pqRegisteredIndices pre).contains i = false) : upgradePqData pre i = none := by
  unfold upgradePqData
  cases found : (getValidatorPqRegistrations pre).findRev? (·.validatorIndex.toNat == i) with
  | none => rfl
  | some r =>
    rw [Array.findRev?_eq_find?_reverse] at found
    have named := Array.find?_some found
    have member := Array.mem_reverse.mp (Array.mem_of_find?_eq_some found)
    have contains := pqRegisteredIndices_contains member
    simp only [beq_iff_eq] at named
    rw [named, unregistered] at contains
    cases contains

/-- The validator after the upgrade, from the validator `v` before it.

A keyed validator, with a registration that the upgrade reads, takes its key and keeps the rest.

Any other takes the derived key and an exit at the upgrade epoch `F` at the latest.

Unless slashed, it takes a withdrawable epoch at `F + delay` at the latest. -/
def upgradedValidator (delay epoch : Epoch) (registered : Bool) (data : Option (Vector UInt8 72))
    (v : Validator) : Validator :=
  if registered then upgradePqKeys data v
  else upgradePqKeys none
    { v with
      exitEpoch := min v.exitEpoch epoch
      withdrawableEpoch := if v.slashed then v.withdrawableEpoch
        else min v.withdrawableEpoch (epoch + delay) }

/-- `upgradedValidator` keeps the balance fields, the credentials and the activation epochs. -/
theorem upgradedValidator_kept (delay epoch : Epoch) (registered : Bool)
    (data : Option (Vector UInt8 72)) (v : Validator) :
    let w := upgradedValidator delay epoch registered data v
    w.effectiveBalance = v.effectiveBalance ∧ w.slashed = v.slashed ∧
      w.withdrawalCredentials = v.withdrawalCredentials ∧
      w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
      w.activationEpoch = v.activationEpoch := by
  cases registered <;>
    simp only [upgradedValidator, Bool.false_eq_true, ↓reduceIte, upgradePqKeys_effectiveBalance,
      upgradePqKeys_slashed, upgradePqKeys_withdrawalCredentials,
      upgradePqKeys_activationEligibilityEpoch, upgradePqKeys_activationEpoch, and_self]

/-- Without a registration, `upgradedValidator` lowers the exit and the withdrawable epoch.

A slashed validator keeps its withdrawable epoch. -/
theorem upgradedValidator_unkeyed (delay epoch : Epoch) (data : Option (Vector UInt8 72))
    (v : Validator) :
    let w := upgradedValidator delay epoch false data v
    w.exitEpoch = min v.exitEpoch epoch ∧
      w.withdrawableEpoch = if v.slashed then v.withdrawableEpoch
        else min v.withdrawableEpoch (epoch + delay) := by
  simp only [upgradedValidator, Bool.false_eq_true, ↓reduceIte, upgradePqKeys_exitEpoch,
    upgradePqKeys_withdrawableEpoch, and_self]

/-- Whether the upgrade reads a registration of validator `i`: after the finality filter. -/
def upgradeKeyed (pre : BeaconState preset .hegota) (i : Nat) : Bool :=
  (pqRegisteredIndices (removeUnfinalizedPqRegistrations pre)).contains i

/-- **Partition.** Each validator after the upgrade is `upgradedValidator` of the one before it.

The registrations read are those left after `removeUnfinalizedPqRegistrations` (fork.md:57). -/
theorem upgradeToPq_partition {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) {i : Nat} {v : Validator}
    (before : pre.validators.data[i]? = some v) :
    post.validators.data[i]? = some (upgradedValidator
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
      (getCurrentEpoch pre) (upgradeKeyed pre i)
      (upgradePqData (removeUnfinalizedPqRegistrations pre) i) v) := by
  have computed := upgradeToPq_validators (merged := removeUnfinalizedPqRegistrations pre) ok rfl
  unfold upgradeKeyed
  generalize hm : removeUnfinalizedPqRegistrations pre = merged at computed ⊢
  have epoch : getCurrentEpoch merged = getCurrentEpoch pre :=
    removeUnfinalizedPqRegistrations_epoch hm
  have same : merged.validators.data[i]? = some v := by
    subst hm
    exact before
  obtain ⟨size, each⟩ := computeValidators_spec computed
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp same
  have ho : i < post.validators.data.size := size ▸ hi
  obtain ⟨u, computedOne, eq⟩ := each i hi ho
  rw [Array.getElem?_eq_getElem ho, eq, upgradePqValidator_eq computedOne, epoch]
  unfold upgradedValidator
  cases registered : (pqRegisteredIndices merged).contains i
  · rw [upgradePqData_eq_none registered]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]

/-- **Partition of the builders.** Each builder after the upgrade is the one before it, with a key.

A builder with a registration that the upgrade reads takes its key and keeps the rest.

Any other takes the derived key and a withdrawable epoch at the upgrade epoch at the latest. -/
theorem upgradeToPq_builder_partition {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {j : Nat}
    {b : Builder} (before : (pre.builders (by decide)).data[j]? = some b) :
    (post.builders (by decide)).data[j]? = some
      (match upgradeBuilderPqData (removeUnfinalizedPqRegistrations pre) b.pubkey with
      | some key => { b with pubkey := requestPubkey key, xmssPubkey := key }
      | none =>
        { b with
          pubkey := requestPubkey (computeLegacyXmssPubkey b.pubkey.bytes)
          xmssPubkey := computeLegacyXmssPubkey b.pubkey.bytes
          withdrawableEpoch := min b.withdrawableEpoch (getCurrentEpoch pre) }) := by
  obtain ⟨-, -, builders, -⟩ := upgradeToPq_builderFields ok rfl
  rw [builders]
  unfold computeBuilders
  simp only [Array.getElem?_map]
  change Option.map _ (pre.builders (by decide)).data[j]? = _
  rw [before]
  rfl

/-! ## Conservation -/

/-- **Conservation.** The upgrade keeps each balance, effective balance and slashed flag.

It also keeps the credentials and the activation epochs. -/
theorem upgradeToPq_conserved {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) :
    post.balances.data = pre.balances.data ∧
      ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
        ∃ w, post.validators.data[i]? = some w ∧ w.effectiveBalance = v.effectiveBalance ∧
          w.slashed = v.slashed ∧ w.withdrawalCredentials = v.withdrawalCredentials ∧
          w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
          w.activationEpoch = v.activationEpoch := by
  refine ⟨upgradeToPq_balances (merged := removeUnfinalizedPqRegistrations pre) ok rfl,
    fun i v before => ⟨_, upgradeToPq_partition ok before, ?_⟩⟩
  exact upgradedValidator_kept _ _ _ _ _

/-! ## What leaves the active set -/

/-- From the upgrade epoch on, a validator is active after the upgrade iff keyed and active before.
-/
theorem isActiveValidator_upgradedValidator {delay epoch e : Epoch} {registered : Bool}
    {data : Option (Vector UInt8 72)} {v : Validator} (late : epoch ≤ e) :
    isActiveValidator (upgradedValidator delay epoch registered data v) e =
      (registered && isActiveValidator v e) := by
  unfold upgradedValidator
  cases registered
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    have below : ¬ e < min v.exitEpoch epoch :=
      UInt64.not_lt.mpr (UInt64.le_trans (Std.min_le_right) late)
    simp [isActiveValidator, upgradePqKeys, below]
  · rfl

/-- **What leaves.** A validator active before the upgrade and not after has no registration.

Both activity tests are at one epoch, from the upgrade epoch on.

Its withdrawable epoch is its old one, or, unless slashed, the smaller of that and `F + delay`. -/
theorem upgradeToPq_exited_unregistered {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) {e : Epoch} (late : getCurrentEpoch pre ≤ e)
    (wasActive : isActiveValidator v e = true) (notActive : isActiveValidator w e = false) :
    upgradeKeyed pre i = false ∧ w.exitEpoch = min v.exitEpoch (getCurrentEpoch pre) ∧
      w.withdrawableEpoch = if v.slashed then v.withdrawableEpoch
        else min v.withdrawableEpoch
          (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) := by
  have same := (upgradeToPq_partition ok before).symm.trans after
  cases Option.some.inj same
  have active := isActiveValidator_upgradedValidator
    (delay := config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)
    (registered := upgradeKeyed pre i)
    (data := upgradePqData (removeUnfinalizedPqRegistrations pre) i) (v := v) late
  rw [notActive, wasActive, Bool.and_true] at active
  have unkeyed := active.symm
  refine ⟨unkeyed, ?_⟩
  rw [unkeyed]
  exact upgradedValidator_unkeyed _ _ _ _

/-- The effective balance a validator counts in the active stake of an epoch. -/
def activeEffective (v : Validator) (e : Epoch) : Nat :=
  if isActiveValidator v e then v.effectiveBalance.toNat else 0

/-- **The active stake after the upgrade** is that of the keyed validators before it.

This holds at each epoch from the upgrade epoch on. -/
theorem upgradeToPq_activeStake {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {e : Epoch}
    (late : getCurrentEpoch pre ≤ e) :
    ((List.range post.validators.data.size).map fun i =>
        (post.validators.data[i]?.map (activeEffective · e)).getD 0).sum =
      ((List.range pre.validators.data.size).map fun i =>
        if upgradeKeyed pre i then (pre.validators.data[i]?.map (activeEffective · e)).getD 0
        else 0).sum := by
  rw [upgradeToPq_validators_size ok]
  congr 1
  apply List.map_congr_left
  intro i member
  cases before : pre.validators.data[i]? with
  | none =>
    have outside := Array.getElem?_eq_none_iff.mp before
    rw [Array.getElem?_eq_none (by rw [upgradeToPq_validators_size ok]; exact outside)]
    split <;> rfl
  | some v =>
    rw [upgradeToPq_partition ok before]
    simp only [Option.map_some, Option.getD_some, activeEffective,
      isActiveValidator_upgradedValidator late]
    rw [(upgradedValidator_kept _ _ _ _ _).1]
    cases upgradeKeyed pre i <;> simp

/-! ## The carried queue entries of a validator that the upgrade exits -/

/-- The upgrade gives a validator without a registration an exit below `FAR_FUTURE_EPOCH`.

The upgrade epoch must be below it. -/
theorem upgradeToPq_unkeyed_exiting {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (unkeyed : upgradeKeyed pre i = false)
    (notFar : getCurrentEpoch pre < FAR_FUTURE_EPOCH) :
    w.exitEpoch ≤ getCurrentEpoch pre ∧ w.exitEpoch < FAR_FUTURE_EPOCH := by
  have same := (upgradeToPq_partition ok before).symm.trans after
  cases Option.some.inj same
  rw [unkeyed, (upgradedValidator_unkeyed _ _ _ _).1]
  exact ⟨Std.min_le_right, UInt64.lt_of_le_of_lt Std.min_le_right notFar⟩

/-- **(a) A pending partial withdrawal lapses.**

An exiting validator is not eligible for a queued partial withdrawal (electra:719-727).

`getPendingPartialWithdrawals` then reads its entry and drops it with no withdrawal.

The amount stays in its balance, which the sweep pays once it is withdrawable. -/
theorem isEligibleForPartialWithdrawals_of_exiting {v : Validator} {balance : Gwei}
    (exiting : v.exitEpoch < FAR_FUTURE_EPOCH) :
    isEligibleForPartialWithdrawals preset v balance = false := by
  have ne : v.exitEpoch ≠ FAR_FUTURE_EPOCH := UInt64.ne_of_lt exiting
  simp [isEligibleForPartialWithdrawals, ne]

/-- **(c), (d) A ready consolidation moves its source's stake to its target.**

Its source is not slashed and is withdrawable by the next epoch.

The pass moves `min(b, e)` from the source to the target and goes on with the rest.

It reads nothing of the target but its balance.

So a target that the upgrade exits still receives the stake. -/
theorem passPendingConsolidations_moves {fork : Fork} {nextEpoch : Epoch}
    {state : BeaconState preset fork} {consolidation : PendingConsolidation}
    {rest : List PendingConsolidation} {source : Validator}
    (found : getValidator state consolidation.sourceIndex = .ok source)
    (unslashed : source.slashed = false) (ready : source.withdrawableEpoch ≤ nextEpoch) :
    passPendingConsolidations nextEpoch state (consolidation :: rest) = (do
      let balance ← liftAccessor (getBalance state consolidation.sourceIndex)
      let moved := min balance source.effectiveBalance
      let state ← liftAccessor (decreaseBalance state consolidation.sourceIndex moved)
      let state ← liftAccessor (increaseBalance state consolidation.targetIndex moved)
      let (state, read) ← passPendingConsolidations nextEpoch state rest
      return (state, read + 1)) := by
  have notLater : ¬ nextEpoch < source.withdrawableEpoch := UInt64.not_lt.mpr ready
  simp [passPendingConsolidations, found, liftAccessor, Except.mapError, unslashed, notLater,
    bind, Except.bind]

/-- **(c) A consolidation not yet ready blocks the queue.**

An unslashed source not withdrawable by the next epoch stops the pass, with nothing moved. -/
theorem passPendingConsolidations_blocked {fork : Fork} {nextEpoch : Epoch}
    {state : BeaconState preset fork} {consolidation : PendingConsolidation}
    {rest : List PendingConsolidation} {source : Validator}
    (found : getValidator state consolidation.sourceIndex = .ok source)
    (unslashed : source.slashed = false) (waiting : nextEpoch < source.withdrawableEpoch) :
    passPendingConsolidations nextEpoch state (consolidation :: rest) = .ok (state, 0) := by
  simp [passPendingConsolidations, found, liftAccessor, Except.mapError, unslashed, waiting,
    bind, Except.bind, pure, Except.pure]

/-- **(c) The sweep pays a withdrawable source in full.**

A validator with an address, withdrawable at the epoch and with a balance, is fully withdrawable.

So a source blocked past its withdrawable epoch is paid to its own address. -/
theorem isFullyWithdrawableValidator_of_withdrawable {fork : Base.Fork} {v : Validator}
    {balance : Gwei} {epoch : Epoch} (address : hasWithdrawalAddress fork v = true)
    (withdrawable : v.withdrawableEpoch ≤ epoch) (positive : 0 < balance) :
    isFullyWithdrawableValidator fork v balance epoch = true := by
  simp [isFullyWithdrawableValidator, address, withdrawable, positive]

/-- **(c) The withdrawable epoch of a source that the upgrade exits.**

An unslashed source without a registration becomes withdrawable at `min(W, F + delay)`.

Here `W` is its booked withdrawable epoch.

It falls below `W` only when `W > F + delay`. -/
theorem upgradeToPq_source_withdrawable {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (unkeyed : upgradeKeyed pre i = false)
    (unslashed : v.slashed = false) :
    w.withdrawableEpoch = min v.withdrawableEpoch
      (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) := by
  have same := (upgradeToPq_partition ok before).symm.trans after
  cases Option.some.inj same
  rw [unkeyed, (upgradedValidator_unkeyed _ _ _ _).2, unslashed]
  rfl

/-- **(b) A pending deposit top-up is postponed, then paid.**

A top-up queued for a validator without a registration stays, with the request form of its key.

It still reaches that validator, which exits after the upgrade.

So `process_pending_deposits` reads it with status `(true, withdrawn)`.

It postpones the deposit until the validator is withdrawn, then applies it without churn.

The sweep then pays it (`passPendingDeposits`, pq/beacon-chain.md:2004-2047). -/
theorem upgradeToPq_topUp_status {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (distinct : PubkeysDistinct post) {position : Nat} {deposit : PendingDeposit}
    (queued : deposit ∈ (pre.pendingDeposits (by decide)).data)
    (first : pre.validators.data.findIdx? (·.pubkey == deposit.pubkey) = some position)
    (unkeyed : upgradeKeyed pre position = false)
    (notFar : getCurrentEpoch pre < FAR_FUTURE_EPOCH) (fits : position < 2 ^ 64)
    (nextEpoch : Epoch) :
    ∃ after ∈ (post.pendingDeposits (by decide)).data,
      { after with pubkey := deposit.pubkey } = deposit ∧ ∃ w,
        post.validators.data[position]? = some w ∧
        depositTargetStatus post nextEpoch after.pubkey after.withdrawalCredentials =
          .ok (true, decide (w.withdrawableEpoch < nextEpoch)) := by
  obtain ⟨after, member, restored, reaches, -⟩ :=
    upgradeToPq_pendingDeposit_topUp (checks := .bls) ok distinct queued first
  obtain ⟨inside, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp first
  have before : pre.validators.data[position]? = some pre.validators.data[position] :=
    Array.getElem?_eq_getElem inside
  have later := upgradeToPq_partition ok before
  obtain ⟨-, exiting⟩ := upgradeToPq_unkeyed_exiting ok before later unkeyed notFar
  refine ⟨after, member, restored, _, later, ?_⟩
  have found : getValidator post position.toUInt64 = .ok (upgradedValidator
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY (getCurrentEpoch pre)
      (upgradeKeyed pre position) (upgradePqData (removeUnfinalizedPqRegistrations pre) position)
      pre.validators.data[position]) := by
    rw [getValidator_eq_ok_iff, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' fits]
    exact later
  simp only [depositTargetStatus, reaches after.withdrawalCredentials, ofNatChecked_of_lt fits,
    bind, Except.bind, pure, Except.pure]
  simp only [liftArith, Except.mapError]
  rw [found]
  simp only [exiting, decide_true]

/-! ## The summary -/

/-- **What the upgrade to PQ does to the validators, on the base branch.**

1. Partition: each validator is `upgradedValidator` of the one before it, keyed or other.
   Each builder is keyed, or other and withdrawable at the upgrade epoch at the latest.
2. Conservation: balances and the other fields of `upgradedValidator_kept` stay.
   The pending-deposit total falls only by the deposits that `keptAtPqUpgrade` removes.
3. The exit and consolidation churn are carried.
   From the upgrade epoch on, the active stake is that of the keyed validators.

The fate of the carried queue entries of a validator that the upgrade exits is in the lemmas above:

- `isEligibleForPartialWithdrawals_of_exiting` and `upgradeToPq_topUp_status`;
- `upgradeToPq_source_withdrawable` and `passPendingConsolidations_moves`;
- `passPendingConsolidations_blocked`. -/
theorem upgradeToPq_exits {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) :
    (∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      post.validators.data[i]? = some (upgradedValidator
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY (getCurrentEpoch pre)
        (upgradeKeyed pre i) (upgradePqData (removeUnfinalizedPqRegistrations pre) i) v)) ∧
    (∀ (j : Nat) (b : Builder), (pre.builders (by decide)).data[j]? = some b →
      ∃ c, (post.builders (by decide)).data[j]? = some c ∧ c.balance = b.balance ∧
        c.withdrawableEpoch ≤ b.withdrawableEpoch) ∧
    post.balances.data = pre.balances.data ∧
    pendingAmount (post.pendingDeposits (by decide)).data.toList +
        pendingAmount ((pre.pendingDeposits (by decide)).data.toList.filter
          fun deposit => !keptAtPqUpgrade pre deposit) =
      pendingAmount (pre.pendingDeposits (by decide)).data.toList ∧
    post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
    post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
    post.consolidationBalanceToConsume (by decide) =
      pre.consolidationBalanceToConsume (by decide) ∧
    post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) ∧
    ∀ e, getCurrentEpoch pre ≤ e →
      ((List.range post.validators.data.size).map fun i =>
          (post.validators.data[i]?.map (activeEffective · e)).getD 0).sum =
        ((List.range pre.validators.data.size).map fun i =>
          if upgradeKeyed pre i then (pre.validators.data[i]?.map (activeEffective · e)).getD 0
          else 0).sum := by
  obtain ⟨exitChurn, exitEpoch, consolidationChurn, consolidationEpoch⟩ :=
    upgradeToPq_departureQueues ok
  refine ⟨fun _ _ before => upgradeToPq_partition ok before, fun j b before => ?_,
    (upgradeToPq_conserved ok).1, (upgradeToPq_depositLedger ok).2.1, exitChurn, exitEpoch,
    consolidationChurn, consolidationEpoch, fun _ late => upgradeToPq_activeStake ok late⟩
  refine ⟨_, upgradeToPq_builder_partition ok before, ?_⟩
  split
  · exact ⟨rfl, UInt64.le_refl _⟩
  · exact ⟨rfl, Std.min_le_left⟩

end EthLib.Consensus
