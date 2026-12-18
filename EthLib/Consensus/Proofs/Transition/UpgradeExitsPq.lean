module

public import EthLib.Consensus.Proofs.Transition.ActiveKeptPq
public import EthLib.Consensus.Proofs.Transition.DepositLedger
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.RegisteredEligible
public import EthLib.Consensus.Proofs.Transition.Totality.UpgradeNext
public import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
public import EthLib.Consensus.Proofs.Transition.Totality.UpgradePqRun

/-!
# Proofs: what the upgrade to Izar exits, and its carried queue entries

On the base branch the upgrade to Izar (`pq-orbit` c9ff9d9a8, fork.md:126-170) merges nothing.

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
def upgradedValidator (delay epoch : Epoch) (registered : Bool) (data : Option (PQData))
    (v : Validator) : Validator :=
  if registered then upgradePqKeys data v
  else upgradePqKeys none
    { v with
      exitEpoch := min v.exitEpoch epoch
      withdrawableEpoch := if v.slashed then v.withdrawableEpoch
        else min v.withdrawableEpoch (epoch + delay) }

/-- `upgradedValidator` keeps the balance fields, the credentials and the activation epochs. -/
theorem upgradedValidator_kept (delay epoch : Epoch) (registered : Bool)
    (data : Option (PQData)) (v : Validator) :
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
theorem upgradedValidator_unkeyed (delay epoch : Epoch) (data : Option (PQData))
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
theorem upgradeToIzar_partition {pre : BeaconState preset .hegota} {post : BeaconState preset .izar}
    (ok : upgradeToIzar config pre = .ok post) {i : Nat} {v : Validator}
    (before : pre.validators.data[i]? = some v) :
    post.validators.data[i]? = some (upgradedValidator
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
      (getCurrentEpoch pre) (upgradeKeyed pre i)
      (upgradePqData (removeUnfinalizedPqRegistrations pre) i) v) := by
  have computed := upgradeToIzar_validators (merged := removeUnfinalizedPqRegistrations pre) ok rfl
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
theorem upgradeToIzar_builder_partition {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) {j : Nat}
    {b : Builder} (before : (pre.builders (by decide)).data[j]? = some b) :
    (post.builders (by decide)).data[j]? = some
      (match upgradeBuilderPqData (removeUnfinalizedPqRegistrations pre) b.pubkey with
      | some key => { b with pubkey := requestPubkey key, xmssPubkey := key }
      | none =>
        { b with
          pubkey := requestPubkey (computeLegacyXmssPubkey b.pubkey.bytes)
          xmssPubkey := computeLegacyXmssPubkey b.pubkey.bytes
          withdrawableEpoch := min b.withdrawableEpoch (getCurrentEpoch pre) }) := by
  obtain ⟨-, -, builders, -⟩ := upgradeToIzar_builderFields ok rfl
  rw [builders]
  unfold computeBuilders
  simp only [Array.getElem?_map]
  change Option.map _ (pre.builders (by decide)).data[j]? = _
  rw [before]
  rfl

/-! ## Conservation -/

/-- **Conservation.** The upgrade keeps each balance, effective balance and slashed flag.

It also keeps the credentials and the activation epochs. -/
theorem upgradeToIzar_conserved {pre : BeaconState preset .hegota} {post : BeaconState preset .izar}
    (ok : upgradeToIzar config pre = .ok post) :
    post.balances.data = pre.balances.data ∧
      ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
        ∃ w, post.validators.data[i]? = some w ∧ w.effectiveBalance = v.effectiveBalance ∧
          w.slashed = v.slashed ∧ w.withdrawalCredentials = v.withdrawalCredentials ∧
          w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
          w.activationEpoch = v.activationEpoch := by
  refine ⟨upgradeToIzar_balances (merged := removeUnfinalizedPqRegistrations pre) ok rfl,
    fun i v before => ⟨_, upgradeToIzar_partition ok before, ?_⟩⟩
  exact upgradedValidator_kept _ _ _ _ _

/-! ## What leaves the active set -/

/-- From the upgrade epoch on, a validator is active after the upgrade iff keyed and active before.
-/
theorem isActiveValidator_upgradedValidator {delay epoch e : Epoch} {registered : Bool}
    {data : Option (PQData)} {v : Validator} (late : epoch ≤ e) :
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
theorem upgradeToIzar_exited_unregistered {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) {e : Epoch} (late : getCurrentEpoch pre ≤ e)
    (wasActive : isActiveValidator v e = true) (notActive : isActiveValidator w e = false) :
    upgradeKeyed pre i = false ∧ w.exitEpoch = min v.exitEpoch (getCurrentEpoch pre) ∧
      w.withdrawableEpoch = if v.slashed then v.withdrawableEpoch
        else min v.withdrawableEpoch
          (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) := by
  have same := (upgradeToIzar_partition ok before).symm.trans after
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
theorem upgradeToIzar_activeStake {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) {e : Epoch}
    (late : getCurrentEpoch pre ≤ e) :
    ((List.range post.validators.data.size).map fun i =>
        (post.validators.data[i]?.map (activeEffective · e)).getD 0).sum =
      ((List.range pre.validators.data.size).map fun i =>
        if upgradeKeyed pre i then (pre.validators.data[i]?.map (activeEffective · e)).getD 0
        else 0).sum := by
  rw [upgradeToIzar_validators_size ok]
  congr 1
  apply List.map_congr_left
  intro i member
  cases before : pre.validators.data[i]? with
  | none =>
    have outside := Array.getElem?_eq_none_iff.mp before
    rw [Array.getElem?_eq_none (by rw [upgradeToIzar_validators_size ok]; exact outside)]
    split <;> rfl
  | some v =>
    rw [upgradeToIzar_partition ok before]
    simp only [Option.map_some, Option.getD_some, activeEffective,
      isActiveValidator_upgradedValidator late]
    rw [(upgradedValidator_kept _ _ _ _ _).1]
    cases upgradeKeyed pre i <;> simp

/-! ## The carried queue entries of a validator that the upgrade exits -/

/-- The upgrade gives a validator without a registration an exit below `FAR_FUTURE_EPOCH`.

The upgrade epoch must be below it. -/
theorem upgradeToIzar_unkeyed_exiting {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (unkeyed : upgradeKeyed pre i = false)
    (notFar : getCurrentEpoch pre < FAR_FUTURE_EPOCH) :
    w.exitEpoch ≤ getCurrentEpoch pre ∧ w.exitEpoch < FAR_FUTURE_EPOCH := by
  have same := (upgradeToIzar_partition ok before).symm.trans after
  cases Option.some.inj same
  rw [unkeyed, (upgradedValidator_unkeyed _ _ _ _).1]
  exact ⟨Std.min_le_right, UInt64.lt_of_le_of_lt Std.min_le_right notFar⟩

/-- **(a) A pending partial withdrawal lapses.**

An exiting validator is not eligible for a queued partial withdrawal (electra:719-727).

`getPendingPartialWithdrawals` then reads its entry and drops it with no withdrawal.

The amount stays in its balance.

It is payable if the validator has a withdrawal address and a later sweep selects its balance. -/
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

/-- **(c) The full-withdrawal test of a withdrawable record.**

A validator with an address, withdrawable at the epoch and with a balance, is fully withdrawable.

It states the test only: no theorem here gives a successful sweep visit. -/
theorem isFullyWithdrawableValidator_of_withdrawable {fork : Base.Fork} {v : Validator}
    {balance : Gwei} {epoch : Epoch} (address : hasWithdrawalAddress fork v = true)
    (withdrawable : v.withdrawableEpoch ≤ epoch) (positive : 0 < balance) :
    isFullyWithdrawableValidator fork v balance epoch = true := by
  simp [isFullyWithdrawableValidator, address, withdrawable, positive]

/-- **(c) The withdrawable epoch of a source that the upgrade exits.**

An unslashed source without a registration becomes withdrawable at `min(W, F + delay)`.

Here `W` is its booked withdrawable epoch.

It falls below `W` only when `W > F + delay`. -/
theorem upgradeToIzar_source_withdrawable {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (unkeyed : upgradeKeyed pre i = false)
    (unslashed : v.slashed = false) :
    w.withdrawableEpoch = min v.withdrawableEpoch
      (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) := by
  have same := (upgradeToIzar_partition ok before).symm.trans after
  cases Option.some.inj same
  rw [unkeyed, (upgradedValidator_unkeyed _ _ _ _).2, unslashed]
  rfl

/-- **(b) A pending deposit top-up is postponed, then credited.**

A top-up queued for a validator without a registration stays, with the request form of its key.

It still reaches that validator, which exits after the upgrade.

So `process_pending_deposits` reads it with status `(true, withdrawn)`.

It postpones the deposit until the validator is withdrawn, then applies it without churn.

It is then credited to the balance (`passPendingDeposits`, pq/beacon-chain.md:2004-2047).

It is payable if the validator has a withdrawal address and a later sweep selects its balance. -/
theorem upgradeToIzar_topUp_status {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post)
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
    upgradeToIzar_pendingDeposit_topUp (checks := .bls) ok distinct queued first
  obtain ⟨inside, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp first
  have before : pre.validators.data[position]? = some pre.validators.data[position] :=
    Array.getElem?_eq_getElem inside
  have later := upgradeToIzar_partition ok before
  obtain ⟨-, exiting⟩ := upgradeToIzar_unkeyed_exiting ok before later unkeyed notFar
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

/-! ## The lead's points on the carried entries -/

/-- **(a) The removing step.**

The queued partial withdrawal of an exiting validator is removed with no withdrawal appended.

The withdrawals so far and the next withdrawal index stay, and the read count rises by one.

So the entry pays nothing, and the amount stays in the balance: no second payment. -/
theorem getPendingPartialWithdrawals_loop_exiting {fork : Fork} {state : BeaconState preset fork}
    {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat} {pending : PendingPartialWithdrawal}
    {rest : List PendingPartialWithdrawal} {withdrawals : Array Withdrawal}
    {withdrawalIndex : WithdrawalIndex} {processed : Nat} {validator : Validator} {balance : Gwei}
    (ready : pending.withdrawableEpoch ≤ epoch) (room : prior.size + withdrawals.size < limit)
    (found : getValidator state pending.validatorIndex = .ok validator)
    (left : getBalanceAfterWithdrawals state pending.validatorIndex (prior ++ withdrawals) =
      .ok balance)
    (exiting : validator.exitEpoch < FAR_FUTURE_EPOCH) :
    getPendingPartialWithdrawals.loop state prior epoch limit (pending :: rest) withdrawals
        withdrawalIndex processed =
      getPendingPartialWithdrawals.loop state prior epoch limit rest withdrawals withdrawalIndex
        (processed + 1) := by
  have notWaiting :
      ¬ (epoch < pending.withdrawableEpoch ∨ limit ≤ prior.size + withdrawals.size) := by
    rintro (waiting | full)
    · exact absurd waiting (UInt64.not_lt.mpr ready)
    · omega
  rw [getPendingPartialWithdrawals.loop]
  simp only [notWaiting, ↓reduceIte, found, left, liftAccessor, Except.mapError, bind,
    Except.bind, isEligibleForPartialWithdrawals_of_exiting (preset := preset) (balance := balance)
      exiting, Bool.false_eq_true]

/-- **(b) A deposit to a validator that exits, at any later state.**

A deposit that reaches an exiting validator has status `(true, W < next)` (`depositTargetStatus`).

It is postponed until `W < next`, that is, until the pending-deposit pass at the end of epoch `W`.

Once applied, the deposit is credited to the balance.

It is payable if the validator has a withdrawal address and a later sweep selects its balance.
-/
theorem depositTargetStatus_of_exiting {fork : Fork} {state : BeaconState preset fork}
    {nextEpoch : Epoch} {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32}
    {position : Nat}
    {validator : Validator}
    (reaches : depositTargetPosition state pubkey withdrawalCredentials = some position)
    (fits : position < 2 ^ 64)
    (found : state.validators.data[position]? = some validator)
    (exiting : validator.exitEpoch < FAR_FUTURE_EPOCH) :
    depositTargetStatus state nextEpoch pubkey withdrawalCredentials =
      .ok (true, decide (validator.withdrawableEpoch < nextEpoch)) := by
  have read : getValidator state position.toUInt64 = .ok validator := by
    rw [getValidator_eq_ok_iff, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' fits]
    exact found
  simp only [depositTargetStatus, reaches, ofNatChecked_of_lt fits, bind, Except.bind, pure,
    Except.pure, liftArith, Except.mapError]
  rw [read]
  simp only [exiting, decide_true]

/-- **(c) A field equation for the threshold case (pq-orbit c9ff9d9a8).**

It runs no queue and no sweep: it states the withdrawable epochs that the upgrade writes.

An unkeyed, unslashed record with `W > F + D` gets `F + D`, and a keyed record keeps its `W'`.

On a reachable state no pending source is keyed (`Run.pendingSource_unkeyed`).

The statement takes a keyed record, not queue membership or order. -/
theorem upgradeToIzar_source_threshold {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) {i a : Nat}
    {v w va wa : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (unkeyed : upgradeKeyed pre i = false)
    (unslashed : v.slashed = false)
    (late : getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY <
      v.withdrawableEpoch)
    (aheadBefore : pre.validators.data[a]? = some va)
    (aheadAfter : post.validators.data[a]? = some wa) (keyed : upgradeKeyed pre a = true)
    (aheadLate : getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY + 1 <
      va.withdrawableEpoch) :
    w.withdrawableEpoch =
        getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY ∧
      wa.withdrawableEpoch = va.withdrawableEpoch ∧
      getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY + 1 <
        wa.withdrawableEpoch := by
  have withdrawable := upgradeToIzar_source_withdrawable ok before after unkeyed unslashed
  have aheadSame := (upgradeToIzar_partition ok aheadBefore).symm.trans aheadAfter
  cases Option.some.inj aheadSame
  have kept : (upgradedValidator config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
      (getCurrentEpoch pre) (upgradeKeyed pre a)
      (upgradePqData (removeUnfinalizedPqRegistrations pre) a) va).withdrawableEpoch =
        va.withdrawableEpoch := by
    rw [keyed]
    rfl
  refine ⟨?_, kept, kept ▸ aheadLate⟩
  rw [withdrawable, UInt64.min_def]
  simp [UInt64.not_le.mpr late]

/-- **(c) Below the threshold the source moves as booked.**

With `W ≤ F + D` the upgrade keeps the source's booked withdrawable epoch.

So its consolidation runs when it would have. -/
theorem upgradeToIzar_source_below_threshold {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (unkeyed : upgradeKeyed pre i = false)
    (unslashed : v.slashed = false)
    (below : v.withdrawableEpoch ≤
      getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) :
    w.withdrawableEpoch = v.withdrawableEpoch := by
  rw [upgradeToIzar_source_withdrawable ok before after unkeyed unslashed]
  rw [UInt64.min_def]
  simp [below]

/-- **(c) A source with no balance moves nothing.** This assumes a zero balance.

With a zero balance, the pass moves `min(0, e) = 0` to the target.
-/
theorem passPendingConsolidations_moves_zero {fork : Fork} {nextEpoch : Epoch}
    {state : BeaconState preset fork} {consolidation : PendingConsolidation}
    {rest : List PendingConsolidation} {source : Validator}
    (found : getValidator state consolidation.sourceIndex = .ok source)
    (unslashed : source.slashed = false) (ready : source.withdrawableEpoch ≤ nextEpoch)
    (paid : getBalance state consolidation.sourceIndex = .ok 0) :
    passPendingConsolidations nextEpoch state (consolidation :: rest) = (do
      let state ← liftAccessor (decreaseBalance state consolidation.sourceIndex 0)
      let state ← liftAccessor (increaseBalance state consolidation.targetIndex 0)
      let (state, read) ← passPendingConsolidations nextEpoch state rest
      return (state, read + 1)) := by
  rw [passPendingConsolidations_moves found unslashed ready]
  have zero : min (0 : Gwei) source.effectiveBalance = 0 := by
    rw [UInt64.min_def]
    split
    · rfl
    · rename_i above
      exact absurd (UInt64.zero_le (a := source.effectiveBalance)) above
  simp only [paid, liftAccessor, Except.mapError, bind, Except.bind, zero]

/-! ## A kernel control of the threshold case -/

/-- The mainnet delay `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`, 16,384 epochs. -/
def controlDelay : Epoch := 16384

/-- The upgrade epoch of the control. -/
def controlEpoch : Epoch := 1000

/-- A validator with execution credentials booked as a consolidation source.

Its exit is at epoch `exit`, and it becomes withdrawable 256 epochs later. -/
def controlSource (exit : Epoch) : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, Vector.ofFn fun i => if i.val = 0 then 1 else 0, 32000000000, false,
    0, 0, exit, exit + 256, Validator.zeroKey, Validator.zeroKey⟩

/-- **Arithmetic control on already-exiting records.** It runs no upgrade, queue or sweep.

It evaluates `upgradedValidator` and the sweep test on two concrete records.

A keyed record booked to exit at `F + 20,000` keeps its withdrawable epoch past `F + 16,385`.

An unkeyed record booked at `F + 20,001` gets `F + 16,384`, where the sweep test holds.

On a reachable state the keyed record cannot be a pending source (`Run.pendingSource_unkeyed`). -/
theorem threshold_control :
    let ahead := upgradedValidator controlDelay controlEpoch true none
      (controlSource (controlEpoch + 20000))
    let source := upgradedValidator controlDelay controlEpoch false none
      (controlSource (controlEpoch + 20001))
    controlEpoch + controlDelay + 1 < ahead.withdrawableEpoch ∧
      source.withdrawableEpoch = controlEpoch + controlDelay ∧
      isFullyWithdrawableValidator .pq source 1 (controlEpoch + controlDelay) = true ∧
      isFullyWithdrawableValidator .pq (controlSource (controlEpoch + 20001)) 1
        (controlEpoch + controlDelay) = false := by
  decide +kernel

/-! ## No pending consolidation source is keyed on a reachable state -/

/-- **On a reachable Heze state, no pending consolidation source is keyed.**

A Heze consolidation gives its source a finite exit (`Run.pendingConsolidation_invariant`).

Every registration names a validator with no exit (`Run.registeredEligible`).

The finality filter only removes registrations, so the upgrade reads none for a pending source. -/
theorem Run.pendingSource_unkeyed {checks : SignatureChecks} {g : ForkedBeaconState preset}
    {pre : BeaconState preset .hegota} (run : Run config checks g ⟨.hegota, pre⟩)
    (genesis : Genesis config checks g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∀ c ∈ (pre.pendingConsolidations (by decide)).data.toList,
      upgradeKeyed pre c.sourceIndex.toNat = false := by
  obtain ⟨-, exiting⟩ := run.pendingConsolidation_invariant genesis
    (show Fork.pectra ≤ Fork.hegota by decide) delay
    (fun izar => absurd izar (show ¬ Fork.izar ≤ Fork.hegota by decide))
  have eligible := (run.registeredEligible genesis (show Fork.hegota ≤ Fork.hegota by decide)
    (show Fork.hegota < Fork.izar by decide)).1
  intro c member
  obtain ⟨v, found, -, -, finite⟩ := exiting c member
  cases keyed : upgradeKeyed pre c.sourceIndex.toNat
  · rfl
  · exfalso
    obtain ⟨r, kept, named⟩ := mem_pqRegisteredIndices keyed
    -- The filter keeps a subset of the registrations.
    have inPre : r ∈ (pre.validatorPqRegistrations (by decide)).data :=
      (Array.mem_filter.mp kept).1
    obtain ⟨w, wFound, far, -⟩ := eligible r inPre
    rw [named, found, Option.some.injEq] at wFound
    subst wFound
    exact finite far

/-- **A local pair theorem: the cap keeps the order of two unkeyed sources.**

It is not a theorem about the queue or the run.

Two unslashed sources without a registration keep the order of their withdrawable epochs.

Both take `min(W, F + D)`, which is monotone in `W`. -/
theorem upgradeToIzar_sources_ordered {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) {i j : Nat}
    {vi vj wi wj : Validator} (beforeI : pre.validators.data[i]? = some vi)
    (beforeJ : pre.validators.data[j]? = some vj)
    (afterI : post.validators.data[i]? = some wi) (afterJ : post.validators.data[j]? = some wj)
    (unkeyedI : upgradeKeyed pre i = false) (unkeyedJ : upgradeKeyed pre j = false)
    (unslashedI : vi.slashed = false) (unslashedJ : vj.slashed = false)
    (ordered : vi.withdrawableEpoch ≤ vj.withdrawableEpoch) :
    wi.withdrawableEpoch ≤ wj.withdrawableEpoch := by
  rw [upgradeToIzar_source_withdrawable ok beforeI afterI unkeyedI unslashedI,
    upgradeToIzar_source_withdrawable ok beforeJ afterJ unkeyedJ unslashedJ]
  have toNatMin : ∀ a b : UInt64, (min a b).toNat = min a.toNat b.toNat := by
    intro a b
    rw [UInt64.min_def]
    split
    · rename_i le
      have := UInt64.le_iff_toNat_le.mp le
      omega
    · rename_i gt
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp gt)
      omega
  rw [UInt64.le_iff_toNat_le, toNatMin, toNatMin]
  have := UInt64.le_iff_toNat_le.mp ordered
  omega

/-! ## The summary -/

/-- **What the upgrade to Izar does to the validators, on the base branch.**

1. Partition: each validator is `upgradedValidator` of the one before it, keyed or other.
   Each builder is keyed, or other and withdrawable at the upgrade epoch at the latest.
2. Conservation: balances and the other fields of `upgradedValidator_kept` stay.
   The pending-deposit total falls only by the deposits that `keptAtPqUpgrade` removes.
3. The exit and consolidation churn are carried.
   From the upgrade epoch on, the active stake is that of the keyed validators.

The fate of the carried queue entries of a validator that the upgrade exits is in the lemmas above:

- `isEligibleForPartialWithdrawals_of_exiting` and `upgradeToIzar_topUp_status`;
- `upgradeToIzar_source_withdrawable` and `passPendingConsolidations_moves`;
- `passPendingConsolidations_blocked`. -/
theorem upgradeToIzar_exits {pre : BeaconState preset .hegota} {post : BeaconState preset .izar}
    (ok : upgradeToIzar config pre = .ok post) :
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
    upgradeToIzar_departureQueues ok
  refine ⟨fun _ _ before => upgradeToIzar_partition ok before, fun j b before => ?_,
    (upgradeToIzar_conserved ok).1, (upgradeToIzar_depositLedger ok).2.1, exitChurn, exitEpoch,
    consolidationChurn, consolidationEpoch, fun _ late => upgradeToIzar_activeStake ok late⟩
  refine ⟨_, upgradeToIzar_builder_partition ok before, ?_⟩
  split
  · exact ⟨rfl, UInt64.le_refl _⟩
  · exact ⟨rfl, Std.min_le_left⟩

end EthLib.Consensus
