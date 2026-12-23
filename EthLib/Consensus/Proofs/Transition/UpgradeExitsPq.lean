module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
public import EthLib.Consensus.Transition.UpgradeIzar

/-!
# Proofs: what the direct upgrade to Izar exits

The upgrade from Heze to Izar exits each legacy validator (`initiate_legacy_validator_exits`).

A legacy validator holds the key that anyone can derive from its BLS key.

So nobody can sign for it.

A slashed validator and one that is withdrawable before the upgrade epoch `F` keep their dates.

Any other takes an exit at the upgrade epoch `F` at the latest.

It also takes a withdrawable epoch at `F + delay` or later.

This file states those dates, what leaves the active set, and the order of the new epochs.

The upgrade also moves balances, so individual balances can change.

This file makes no claim about their sum.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config}

/-! ## The dates of the validators -/

/-- A validator that is not legacy keeps its dates. -/
theorem upgradeToIzar1880_dates_of_not_legacy {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (notLegacy : IzarUpgrade.legacy v w = false) :
    w.slashed = v.slashed ∧ w.activationEpoch = v.activationEpoch ∧
      w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch := by
  obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
  obtain ⟨slashed, -, activation, exit, withdraw⟩ := each i v w before after
  simp only [notLegacy, Bool.false_eq_true, ↓reduceIte] at exit withdraw
  exact ⟨slashed, activation, exit, withdraw⟩

/-- A legacy validator that is slashed, or withdrawable before the upgrade epoch, keeps them. -/
theorem upgradeToIzar1880_dates_of_retired {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w)
    (retired : v.slashed = true ∨ v.withdrawableEpoch < getCurrentEpoch pre) :
    w.exitEpoch = v.exitEpoch ∧ w.withdrawableEpoch = v.withdrawableEpoch := by
  obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
  obtain ⟨-, -, -, exit, withdraw⟩ := each i v w before after
  have same : legacyValidatorExit (getCurrentEpoch pre)
      (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) v v = v := by
    rcases retired with slashed | withdrawn
    · exact legacyValidatorExit_slashed slashed
    · exact legacyValidatorExit_withdrawn withdrawn
  by_cases legacy : IzarUpgrade.legacy v w = true
  · simp only [legacy, ↓reduceIte, same] at exit withdraw
    exact ⟨exit, withdraw⟩
  · simp only [legacy, Bool.false_eq_true, ↓reduceIte] at exit withdraw
    exact ⟨exit, withdraw⟩

/-- A legacy validator that has not initiated an exit exits at the upgrade epoch. -/
theorem upgradeToIzar1880_dates_of_unexited {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (legacy : IzarUpgrade.legacy v w = true)
    (unslashed : v.slashed = false) (notWithdrawn : getCurrentEpoch pre ≤ v.withdrawableEpoch)
    (unexited : v.exitEpoch = FAR_FUTURE_EPOCH) :
    w.exitEpoch = getCurrentEpoch pre ∧
      w.withdrawableEpoch =
        getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY := by
  obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
  obtain ⟨-, -, -, exit, withdraw⟩ := each i v w before after
  rw [legacyValidatorExit_active unslashed notWithdrawn unexited] at exit withdraw
  simp only [legacy, ↓reduceIte] at exit withdraw
  exact ⟨exit, withdraw⟩

/-- A legacy validator with a queued exit exits no later than the upgrade epoch.

Its withdrawable epoch is the later of its old one and the new one. -/
theorem upgradeToIzar1880_dates_of_queued {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (legacy : IzarUpgrade.legacy v w = true)
    (unslashed : v.slashed = false) (notWithdrawn : getCurrentEpoch pre ≤ v.withdrawableEpoch)
    (queued : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    w.exitEpoch = min v.exitEpoch (getCurrentEpoch pre) ∧
      w.withdrawableEpoch = max v.withdrawableEpoch
        (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) := by
  obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
  obtain ⟨-, -, -, exit, withdraw⟩ := each i v w before after
  rw [legacyValidatorExit_queued unslashed notWithdrawn queued] at exit withdraw
  simp only [legacy, ↓reduceIte] at exit withdraw
  exact ⟨exit, withdraw⟩

/-! ## What leaves the active set -/

/-- **What leaves.** A validator active before the upgrade and not after is a legacy validator.

Both activity tests are at one epoch, from the upgrade epoch on.

It is unslashed, and its exit is at the upgrade epoch at the latest. -/
theorem upgradeToIzar1880_exited_legacy {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) {e : Epoch} (late : getCurrentEpoch pre ≤ e)
    (wasActive : isActiveValidator v e = true) (notActive : isActiveValidator w e = false) :
    IzarUpgrade.legacy v w = true ∧ v.slashed = false ∧
      w.exitEpoch = min v.exitEpoch (getCurrentEpoch pre) := by
  obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
  obtain ⟨-, -, activation, exit, -⟩ := each i v w before after
  have wasLive := wasActive
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at wasLive
  have lowers : w.exitEpoch ≤ e := by
    refine UInt64.not_lt.mp fun inside => ?_
    have active : isActiveValidator w e = true := by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, activation]
      exact ⟨wasLive.1, inside⟩
    rw [active] at notActive
    cases notActive
  -- Without a lowering the exit is the old one, and the validator would still be active.
  by_cases legacy : IzarUpgrade.legacy v w = true
  · by_cases unslashed : v.slashed = false
    · by_cases notWithdrawn : getCurrentEpoch pre ≤ v.withdrawableEpoch
      · refine ⟨legacy, unslashed, ?_⟩
        by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
        · rw [(upgradeToIzar1880_dates_of_unexited ok before after legacy unslashed notWithdrawn
            far).1, far]
          have below := UInt64.le_of_lt (UInt64.lt_of_le_of_lt late (far ▸ wasLive.2))
          rw [UInt64.min_def]
          split
          · rename_i bound
            exact UInt64.le_antisymm below (by simpa using bound) ▸ rfl
          · rfl
        · exact (upgradeToIzar1880_dates_of_queued ok before after legacy unslashed notWithdrawn
            far).1
      · have withdrawn := UInt64.not_le.mp notWithdrawn
        have same := (upgradeToIzar1880_dates_of_retired ok before after (.inr withdrawn)).1
        exact absurd (same ▸ lowers) (UInt64.not_le.mpr wasLive.2)
    · have same := (upgradeToIzar1880_dates_of_retired ok before after
        (.inl (by simpa using unslashed))).1
      exact absurd (same ▸ lowers) (UInt64.not_le.mpr wasLive.2)
  · have notLegacy : IzarUpgrade.legacy v w = false := by simpa using legacy
    have same := (upgradeToIzar1880_dates_of_not_legacy ok before after notLegacy).2.2.1
    exact absurd (same ▸ lowers) (UInt64.not_le.mpr wasLive.2)

/-- A legacy, unslashed validator, not withdrawable before the upgrade, is inactive from it.

Its exit is at the upgrade epoch at the latest. -/
theorem upgradeToIzar1880_legacy_inactive {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (legacy : IzarUpgrade.legacy v w = true)
    (unslashed : v.slashed = false) (notWithdrawn : getCurrentEpoch pre ≤ v.withdrawableEpoch)
    {e : Epoch} (late : getCurrentEpoch pre ≤ e) : isActiveValidator w e = false := by
  have exit : w.exitEpoch ≤ getCurrentEpoch pre := by
    by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
    · exact UInt64.le_of_eq (upgradeToIzar1880_dates_of_unexited ok before after legacy
        unslashed notWithdrawn far).1
    · rw [(upgradeToIzar1880_dates_of_queued ok before after legacy unslashed notWithdrawn far).1]
      exact Std.min_le_right
  have inactive : ¬ e < w.exitEpoch := UInt64.not_lt.mpr (UInt64.le_trans exit late)
  simp [isActiveValidator, inactive]

/-- The upgrade never postpones an exit. -/
theorem upgradeToIzar1880_exit_le {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) : w.exitEpoch ≤ v.exitEpoch := by
  by_cases legacy : IzarUpgrade.legacy v w = true
  · by_cases unslashed : v.slashed = false
    · by_cases notWithdrawn : getCurrentEpoch pre ≤ v.withdrawableEpoch
      · by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
        · rw [(upgradeToIzar1880_dates_of_unexited ok before after legacy unslashed notWithdrawn
            far).1, far]
          refine UInt64.le_iff_toNat_le.mpr ?_
          have top := (getCurrentEpoch pre).toNat_lt
          change _ ≤ 18446744073709551615
          change _ < 18446744073709551616 at top
          omega
        · rw [(upgradeToIzar1880_dates_of_queued ok before after legacy unslashed notWithdrawn
            far).1]
          exact Std.min_le_left
      · exact UInt64.le_of_eq (upgradeToIzar1880_dates_of_retired ok before after
          (.inr (UInt64.not_le.mp notWithdrawn))).1
    · exact UInt64.le_of_eq (upgradeToIzar1880_dates_of_retired ok before after
        (.inl (by simpa using unslashed))).1
  · exact UInt64.le_of_eq (upgradeToIzar1880_dates_of_not_legacy ok before after
      (by simpa using legacy)).2.2.1

/-- A validator active after the upgrade, at any epoch, was active before it.

The upgrade keeps the activation epoch and never postpones an exit.

So the active set only shrinks.

From the upgrade epoch on it loses only legacy validators (`upgradeToIzar1880_exited_legacy`). -/
theorem upgradeToIzar1880_active_subset {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) {e : Epoch}
    (active : isActiveValidator w e = true) : isActiveValidator v e = true := by
  obtain ⟨-, -, activation, -, -⟩ := (upgradeToIzar1880_validators ok).2.2 i v w before after
  have exit := upgradeToIzar1880_exit_le ok before after
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, activation] at active ⊢
  exact ⟨active.1, UInt64.lt_of_lt_of_le active.2 exit⟩

/-! ## The order of the new withdrawable epochs -/

/-- **A local pair theorem: the upgrade keeps the order of two queued legacy exits.**

It is not a theorem about the queue or the run.

Take two unslashed legacy validators with queued exits, not withdrawable before the upgrade.

They keep the order of their withdrawable epochs.

Both take the later of their own and `F + delay`, which is monotone. -/
theorem upgradeToIzar1880_queued_ordered {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i j : Nat}
    {vi vj wi wj : Validator} (beforeI : pre.validators.data[i]? = some vi)
    (beforeJ : pre.validators.data[j]? = some vj)
    (afterI : post.validators.data[i]? = some wi) (afterJ : post.validators.data[j]? = some wj)
    (legacyI : IzarUpgrade.legacy vi wi = true) (legacyJ : IzarUpgrade.legacy vj wj = true)
    (unslashedI : vi.slashed = false) (unslashedJ : vj.slashed = false)
    (liveI : getCurrentEpoch pre ≤ vi.withdrawableEpoch)
    (liveJ : getCurrentEpoch pre ≤ vj.withdrawableEpoch)
    (queuedI : vi.exitEpoch ≠ FAR_FUTURE_EPOCH) (queuedJ : vj.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (ordered : vi.withdrawableEpoch ≤ vj.withdrawableEpoch) :
    wi.withdrawableEpoch ≤ wj.withdrawableEpoch := by
  rw [(upgradeToIzar1880_dates_of_queued ok beforeI afterI legacyI unslashedI liveI queuedI).2,
    (upgradeToIzar1880_dates_of_queued ok beforeJ afterJ legacyJ unslashedJ liveJ queuedJ).2]
  have toNatMax : ∀ a b : UInt64, (max a b).toNat = max a.toNat b.toNat := by
    intro a b
    rw [UInt64.max_def]
    split
    · rename_i le
      have := UInt64.le_iff_toNat_le.mp le
      omega
    · rename_i gt
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp gt)
      omega
  rw [UInt64.le_iff_toNat_le, toNatMax, toNatMax]
  have := UInt64.le_iff_toNat_le.mp ordered
  omega

/-! ## Generic facts about the carried queue entries of an exiting validator -/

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

end EthLib.Consensus
