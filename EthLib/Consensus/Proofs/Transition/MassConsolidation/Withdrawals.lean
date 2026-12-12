module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Caps
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Exit
public import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts

/-!
# Withdrawals of a moved source after the PQ upgrade

See electra/beacon-chain.md:699–730 and :1379–1478 at d6491af02; Heze and PQ call them unchanged.

A moved source exits at the fork, so no queued partial withdrawal pays it.

A visit of the validator sweep pays `sweepPayment` to the visited validator's own address.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-! ## Queued partial withdrawals -/

/-- A validator with a set exit epoch is not eligible for a queued partial withdrawal. -/
private theorem isEligibleForPartialWithdrawals_eq_false_of_exiting {v : Validator}
    (exiting : v.exitEpoch ≠ FAR_FUTURE_EPOCH) (balance : Gwei) :
    isEligibleForPartialWithdrawals preset v balance = false := by
  simp [isEligibleForPartialWithdrawals, exiting]

/-- From Electra, no queued partial withdrawal of a payload names an exiting validator.

`ok` assumes that the call succeeds. -/
theorem getPendingPartialWithdrawals_ne_of_exiting {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {start : WithdrawalIndex} {prior partials : Array Withdrawal}
    {next : WithdrawalIndex} {processed : Nat}
    (ok : getPendingPartialWithdrawals state electra start prior = .ok (partials, next, processed))
    {index : ValidatorIndex} {v : Validator} (found : getValidator state index = .ok v)
    (exiting : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ k (inside : k < partials.size), partials[k].validatorIndex ≠ index := by
  intro k inside same
  obtain ⟨pending, -, validator, left, -, named, read, -, eligible, -⟩ :=
    getPendingPartialWithdrawals_pays ok k inside
  rw [← named, same, found, Except.ok.injEq] at read
  subst read
  rw [isEligibleForPartialWithdrawals_eq_false_of_exiting exiting] at eligible
  cases eligible

/-- A successful upgrade exits a moved source at the upgrade epoch, below `FAR_FUTURE_EPOCH`.

So no balance makes it eligible for a queued partial withdrawal.

`ok` gives the bound: the upgrade reads the epoch after it. -/
theorem upgradeToPq_exiting_of_moved {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    {source target : ValidatorIndex}
    (selected : (source, target) ∈ getConsolidationTargets (removeUnfinalizedRegistrations pre)) :
    ∃ w, post.validators.data[source.toNat]? = some w ∧
      w.exitEpoch = getCurrentEpoch pre ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      w.withdrawableEpoch = getCurrentEpoch pre ∧
      ∀ balance, isEligibleForPartialWithdrawals preset w balance = false := by
  obtain ⟨w, found, exit, withdrawable⟩ := upgradeToPq_epochs_of_moved ok selected
  have below := upgradeToPq_epoch_lt ok
  have exiting : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [exit]
    intro far
    have := congrArg UInt64.toNat far
    simp only [FAR_FUTURE_EPOCH] at this
    rw [this] at below
    simp at below
  exact ⟨w, found, exit, exiting, withdrawable,
    isEligibleForPartialWithdrawals_eq_false_of_exiting exiting⟩

/-! ## The address through the upgrade -/

/-- `compute_validators` on one validator keeps its credentials. -/
private theorem upgradePqValidator_credentials {epoch delay : Epoch} {registered : Bool}
    {v w : Validator} (ok : upgradePqValidator epoch delay registered v = .ok w) :
    w.withdrawalCredentials = v.withdrawalCredentials := by
  unfold upgradePqValidator at ok
  cases registered
  · by_cases slashed : v.slashed = true
    · simp only [slashed, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at ok
      subst ok
      rfl
    · simp only [slashed, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure, Except.pure] at ok
      obtain ⟨_, -, _, written⟩ := ok
      simp only [Except.ok.injEq] at written
      obtain ⟨-, rfl⟩ := written
      rfl
  · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    rfl

/-- A successful upgrade keeps the address that each validator's credentials name.

The threshold pass keeps bytes 3 to 31 of the credentials, and the address is bytes 12 to 31. -/
theorem upgradeToPq_credentialAddress {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    (inRange : i < pre.validators.data.size) :
    ∃ w, post.validators.data[i]? = some w ∧
      credentialAddress w.withdrawalCredentials =
        credentialAddress pre.validators.data[i].withdrawalCredentials := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  have computed := upgradeToPq_validators ok merge
  -- The filter keeps the registry, and the pass keeps bytes 3 to 31 of each credential.
  obtain ⟨v, found, kept, -⟩ := mergeConsolidationRegistrations_credentials merge
    (i := i) (v := pre.validators.data[i]) (Array.getElem?_eq_getElem inRange)
  have hi : i < merged.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨outSize, each⟩ := computeValidators_spec computed
  have ho : i < post.validators.data.size := outSize ▸ hi
  obtain ⟨w, step, out⟩ := each i hi ho
  rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at found
  refine ⟨_, Array.getElem?_eq_getElem ho, ?_⟩
  rw [out, upgradePqKeys_withdrawalCredentials, upgradePqValidator_credentials step, found]
  -- The address is bytes 12 to 31.
  apply Vector.ext
  intro j lt
  simp only [credentialAddress, Vector.getElem_ofFn]
  exact kept (j + 12) (by omega) (by omega)

/-! ## The validator sweep -/

/-- What the sweep pays a validator it visits, given the balance `left` after earlier withdrawals.

A fully withdrawable validator takes all of `left`.

Else one with an address, whose effective balance is its cap `m` below `left`, takes `left - m`.

Any other takes nothing. -/
def sweepPayment (preset : Preset) (fork : Base.Fork) (validator : Validator) (left : Gwei)
    (epoch : Epoch) : Option Gwei :=
  if isFullyWithdrawableValidator fork validator left epoch then some left
  else if hasWithdrawalAddress fork validator &&
      validator.effectiveBalance == sweepMaxEffectiveBalance preset fork validator &&
      sweepMaxEffectiveBalance preset fork validator < left then
    some (left - sweepMaxEffectiveBalance preset fork validator)
  else none

/-- A withdrawable validator with an address and a positive balance left takes all of it. -/
theorem sweepPayment_eq_some_of_withdrawable {v : Validator} {left : Gwei} {epoch : Epoch}
    (address : hasWithdrawalAddress fork v = true) (withdrawable : v.withdrawableEpoch ≤ epoch)
    (positive : 0 < left) : sweepPayment preset fork v left epoch = some left := by
  simp [sweepPayment, isFullyWithdrawableValidator, address, withdrawable, positive]

/-- A validator that is not fully withdrawable takes nothing while its effective balance is off cap.

That holds whatever its balance above the cap. -/
theorem sweepPayment_eq_none_of_ne {v : Validator} {left : Gwei} {epoch : Epoch}
    (notFull : isFullyWithdrawableValidator fork v left epoch = false)
    (apart : v.effectiveBalance ≠ sweepMaxEffectiveBalance preset fork v) :
    sweepPayment preset fork v left epoch = none := by
  simp [sweepPayment, notFull, apart]

/-- Withdrawals that never name an index leave its balance after earlier withdrawals unchanged. -/
private theorem getBalanceAfterWithdrawals_append_of_apart {state : BeaconState preset fork}
    {index : ValidatorIndex} (prior : Array Withdrawal) {extra : Array Withdrawal}
    (apart : ∀ withdrawal ∈ extra.toList, withdrawal.validatorIndex ≠ index) :
    getBalanceAfterWithdrawals state index (prior ++ extra) =
      getBalanceAfterWithdrawals state index prior := by
  -- The checked sum skips each withdrawal of `extra`.
  have skip : ∀ (rest : List Withdrawal), (∀ w ∈ rest, w.validatorIndex ≠ index) →
      ∀ sum : Gwei, rest.foldlM (m := Except AccessorError) (fun sum withdrawal =>
        if withdrawal.validatorIndex = index then liftArith (addChecked sum withdrawal.amount)
        else pure sum) sum = pure sum := by
    intro rest
    induction rest with
    | nil => intro _ _; rfl
    | cons w rest ih =>
      intro away sum
      rw [List.foldlM_cons, ite_eq_right_of_eq_false _ _ (eq_false (away w List.mem_cons_self))]
      exact ih (fun other member => away other (List.mem_cons_of_mem _ member)) sum
  unfold getBalanceAfterWithdrawals
  simp only [Array.foldlM_append, ← Array.foldlM_toList (xs := extra), skip _ apart, bind_pure]

/-- The visited validator's withdrawal, with its address and the amount of `sweepPayment`.

Without a payment, no withdrawal names the validator. -/
private def Paid (sweep : Array Withdrawal) (index : ValidatorIndex) (address : ExecutionAddress) :
    Option Gwei → Prop
  | some amount => ∃ k, ∃ inside : k < sweep.size, sweep[k].validatorIndex = index ∧
      sweep[k].address = address ∧ sweep[k].amount = amount ∧
      ∀ j (inside : j < sweep.size), sweep[j].validatorIndex = index → j = k
  | none => ∀ k (inside : k < sweep.size), sweep[k].validatorIndex ≠ index

/-- The visit at position `p`: the validator, its balance after `prior`, and what it is paid. -/
private def Visited (state : BeaconState preset fork) (prior sweep : Array Withdrawal) (p : Nat) :
    Prop :=
  ∃ (index : ValidatorIndex) (v : Validator) (left : Gwei), index.toNat = p ∧
    getValidator state index = .ok v ∧ getBalanceAfterWithdrawals state index prior = .ok left ∧
    Paid sweep index (credentialAddress v.withdrawalCredentials)
      (sweepPayment preset fork v left (getCurrentEpoch state))

/-- Two positions of a sweep that wraps around a registry name different validators. -/
private theorem mod_ne_of_lt {start t u count : Nat} (lt : t < u) (small : u < count) :
    (start + t) % count ≠ (start + u) % count := by
  intro same
  have divides : count ∣ (start + u) - (start + t) :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same.symm)
  have := Nat.le_of_dvd (by omega) divides
  omega

/-- One visit of the sweep with room for a withdrawal, read through `sweepPayment`.

It reads the validator and its balance after the withdrawals so far.

It appends what `sweepPayment` gives, and moves on to the next position. -/
private theorem loop_step {state : BeaconState preset fork} {prior acc : Array Withdrawal}
    {epoch : Epoch} {count limit visits processed : Nat} {next : WithdrawalIndex}
    {index : ValidatorIndex} {result : Array Withdrawal × WithdrawalIndex × Nat}
    (room : ¬limit ≤ prior.size + acc.size)
    (computed : getValidatorsSweepWithdrawals.loop state prior epoch count limit (visits + 1) acc
      next index processed = .ok result) :
    ∃ v left appended following following', getValidator state index = .ok v ∧
      getBalanceAfterWithdrawals state index (prior ++ acc) = .ok left ∧
      (match sweepPayment preset fork v left epoch with
        | some amount => appended =
            acc.push ⟨next, index, credentialAddress v.withdrawalCredentials, amount⟩
        | none => appended = acc) ∧
      liftAccessor (liftArith (addChecked index 1)) = .ok following' ∧
      getValidatorsSweepWithdrawals.loop state prior epoch count limit visits appended following
        (following'.toNat % count).toUInt64 (processed + 1) = .ok result := by
  simp only [getValidatorsSweepWithdrawals.loop, room, ↓reduceIte] at computed
  obtain ⟨v, vOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨left, leftOk, computed⟩ := bind_ok_iff.mp computed
  refine ⟨v, left, ?_⟩
  unfold sweepPayment
  split at computed
  · rename_i full
    obtain ⟨⟨appended, following⟩, appendOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨following', nextOk, rest⟩ := bind_ok_iff.mp computed
    simp only [liftAccessor_ok, appendWithdrawal, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at appendOk
    obtain ⟨_, _, rfl, rfl⟩ := appendOk
    simp only [full, ↓reduceIte]
    exact ⟨_, _, following', liftAccessor_ok.mp vOk, liftAccessor_ok.mp leftOk, rfl, nextOk, rest⟩
  · rename_i notFull
    simp only [notFull, Bool.false_eq_true, ↓reduceIte]
    split at computed
    · rename_i excess
      obtain ⟨⟨appended, following⟩, appendOk, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨following', nextOk, rest⟩ := bind_ok_iff.mp computed
      simp only [liftAccessor_ok, appendWithdrawal, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at appendOk
      obtain ⟨_, _, rfl, rfl⟩ := appendOk
      simp only [excess, ↓reduceIte]
      exact ⟨_, _, following', liftAccessor_ok.mp vOk, liftAccessor_ok.mp leftOk, rfl, nextOk,
        rest⟩
    · rename_i noExcess
      obtain ⟨⟨appended, following⟩, kept, computed⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at kept
      obtain ⟨rfl, rfl⟩ := kept
      obtain ⟨following', nextOk, rest⟩ := bind_ok_iff.mp computed
      simp only [noExcess, Bool.false_eq_true, ↓reduceIte]
      exact ⟨acc, next, following', liftAccessor_ok.mp vOk, liftAccessor_ok.mp leftOk, rfl, nextOk,
        rest⟩

/-- The loop of the sweep, from position `processed` on, with the withdrawals `acc` so far.

It visits a run of positions, stops early only at the payload limit, and extends `acc`.

It pays each visited validator exactly `sweepPayment` of its balance after `prior`. -/
private theorem loop_visits {state : BeaconState preset fork} {prior : Array Withdrawal}
    {limit start : Nat} (indexable : state.RegistryIndexable) :
    ∀ (visits : Nat) (acc : Array Withdrawal) (next : WithdrawalIndex) (index : ValidatorIndex)
      (processed : Nat) {result : Array Withdrawal × WithdrawalIndex × Nat},
    index.toNat = (start + processed) % state.validators.data.size →
    processed + visits ≤ state.validators.data.size →
    (∀ k (inside : k < acc.size), ∃ t < processed,
      acc[k].validatorIndex.toNat = (start + t) % state.validators.data.size) →
    getValidatorsSweepWithdrawals.loop state prior (getCurrentEpoch state)
      state.validators.data.size limit visits acc next index processed = .ok result →
    processed ≤ result.2.2 ∧ result.2.2 ≤ processed + visits ∧
      (result.2.2 < processed + visits → limit ≤ prior.size + result.1.size) ∧
      (∃ more, result.1 = acc ++ more) ∧
      (∀ k (inside : k < result.1.size), acc.size ≤ k → ∃ t, processed ≤ t ∧ t < result.2.2 ∧
        result.1[k].validatorIndex.toNat = (start + t) % state.validators.data.size) ∧
      ∀ t, processed ≤ t → t < result.2.2 →
        Visited state prior result.1 ((start + t) % state.validators.data.size)
  | 0, acc, next, index, processed, result, _, _, _, computed => by
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    refine ⟨Nat.le_refl _, by simp, fun lt => absurd lt (by simp), ⟨#[], by simp⟩,
      fun k inside low => absurd inside (by simp; omega),
      fun t low high => absurd high (by simp; omega)⟩
  | visits + 1, acc, next, index, processed, result, position, room, named, computed => by
    by_cases full : limit ≤ prior.size + acc.size
    · simp only [getValidatorsSweepWithdrawals.loop, full, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at computed
      subst computed
      refine ⟨Nat.le_refl _, by simp, fun _ => full, ⟨#[], by simp⟩,
        fun k inside low => absurd inside (by simp; omega),
        fun t low high => absurd high (by simp; omega)⟩
    obtain ⟨v, left, appended, following, following', vOk, leftOk, step, nextOk, rest⟩ :=
      loop_step full computed
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at nextOk
    obtain ⟨_, nextValue⟩ := nextOk
    have count : processed < state.validators.data.size := by omega
    -- No earlier withdrawal names this validator, so its balance left is that after `prior`.
    have apart : ∀ withdrawal ∈ acc.toList, withdrawal.validatorIndex ≠ index := by
      intro withdrawal member same
      obtain ⟨k, inside, found⟩ := List.getElem_of_mem member
      rw [Array.getElem_toList] at found
      obtain ⟨t, earlier, value⟩ := named k (by simpa using inside)
      rw [found, same, position] at value
      exact mod_ne_of_lt earlier count value.symm
    have leftPrior : getBalanceAfterWithdrawals state index prior = .ok left := by
      rw [← getBalanceAfterWithdrawals_append_of_apart prior apart]
      exact leftOk
    -- The next visit is the next position, wrapping at the end of the registry.
    have advance : ((following'.toNat % state.validators.data.size).toUInt64).toNat =
        (start + (processed + 1)) % state.validators.data.size := by
      rw [toNat_toUInt64_of_indexable indexable (Nat.mod_lt _ (by omega)), nextValue, position,
        Nat.mod_add_mod]
      rfl
    -- The withdrawals after this visit name only visited positions.
    have named' : ∀ k (inside : k < appended.size), ∃ t < processed + 1,
        appended[k].validatorIndex.toNat = (start + t) % state.validators.data.size := by
      intro k inside
      split at step
      · subst step
        simp only [Array.size_push] at inside
        by_cases old : k < acc.size
        · rw [Array.getElem_push_lt old]
          obtain ⟨t, earlier, value⟩ := named k old
          exact ⟨t, by omega, value⟩
        · obtain rfl : k = acc.size := by omega
          rw [Array.getElem_push_eq]
          exact ⟨processed, by omega, position⟩
      · subst step
        obtain ⟨t, earlier, value⟩ := named k inside
        exact ⟨t, by omega, value⟩
    obtain ⟨low, high, stopped, ⟨more, grows⟩, later, visited⟩ :=
      loop_visits indexable visits appended following _ (processed + 1) advance (by omega) named'
        rest
    refine ⟨by omega, by omega, fun lt => stopped (by omega), ?_, ?_, ?_⟩
    · split at step
      · exact ⟨#[_] ++ more, by rw [grows, step, Array.push_eq_append, Array.append_assoc]⟩
      · exact ⟨more, by rw [grows, step]⟩
    · intro k inside low'
      by_cases old : k < appended.size
      · split at step
        · subst step
          simp only [Array.size_push] at old
          obtain rfl : k = acc.size := by omega
          refine ⟨processed, Nat.le_refl _, by omega, ?_⟩
          simp only [grows, Array.getElem_append_left (by simp : acc.size < (acc.push _).size),
            Array.getElem_push_eq]
          exact position
        · subst step
          omega
      · obtain ⟨t, after, before, value⟩ := later k inside (by omega)
        exact ⟨t, by omega, before, value⟩
    · intro t low' high'
      by_cases here : t = processed
      · subst here
        refine ⟨index, v, left, position, vOk, leftPrior, ?_⟩
        split at step
        · rename_i amount paid
          rw [paid]
          rw [step] at grows later
          have here : acc.size < result.1.size := by rw [grows]; simp; omega
          refine ⟨acc.size, here, by simp [grows], by simp [grows], by simp [grows],
            fun j inside same => ?_⟩
          -- Earlier withdrawals name earlier positions, and later ones later positions.
          by_cases old : j < acc.size
          · obtain ⟨t, earlier, value⟩ := named j old
            have read : result.1[j] = acc[j] := by
              simp only [grows]
              rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt old]
            rw [read] at same
            rw [same, position] at value
            exact absurd value.symm (mod_ne_of_lt earlier count)
          by_cases at_ : j = acc.size
          · exact at_
          obtain ⟨t, after, before, value⟩ := later j inside (by simp; omega)
          rw [same, position] at value
          exact absurd value (mod_ne_of_lt after (by omega))
        · rename_i unpaid
          rw [unpaid]
          rw [step] at grows later
          intro k inside same
          by_cases old : k < acc.size
          · obtain ⟨t, earlier, value⟩ := named k old
            have read : result.1[k] = acc[k] := by simp only [grows, Array.getElem_append_left old]
            rw [read] at same
            rw [same, position] at value
            exact mod_ne_of_lt earlier count value.symm
          · obtain ⟨t, after, before, value⟩ := later k inside (by omega)
            rw [same, position] at value
            exact mod_ne_of_lt after (by omega) value
      · exact visited t (by omega) high'

/-- A sweep whose start is past the registry visits nothing, or fails at its first visit. -/
private theorem loop_outside {state : BeaconState preset fork} {prior : Array Withdrawal}
    {limit visits : Nat} {next : WithdrawalIndex} {index : ValidatorIndex}
    {result : Array Withdrawal × WithdrawalIndex × Nat}
    (outside : state.validators.data.size ≤ index.toNat) (spare : prior.size < limit)
    (computed : getValidatorsSweepWithdrawals.loop state prior (getCurrentEpoch state)
      state.validators.data.size limit visits #[] next index 0 = .ok result) :
    visits = 0 ∧ result.2.2 = 0 := by
  cases visits with
  | zero =>
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, rfl⟩
  | succ visits =>
    have room : ¬limit ≤ prior.size + (#[] : Array Withdrawal).size := by simp; omega
    simp only [getValidatorsSweepWithdrawals.loop, room, ↓reduceIte, bind_ok_iff,
      liftAccessor_ok] at computed
    obtain ⟨_, found, _⟩ := computed
    simp [getValidator_eq_ok_iff, Array.getElem?_eq_none outside] at found

/-- From Capella, the validator sweep pays each validator it visits exactly `sweepPayment`.

From the cursor it visits `min(n, MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP)` of the `n` positions.

It stops early only when the payload is full.

`ok` assumes success, and `indexable` that each position of the registry fits 64 bits. -/
theorem getValidatorsSweepWithdrawals_visit {state : BeaconState preset fork}
    {capella : .shapella ≤ fork} (indexable : state.RegistryIndexable) {start : WithdrawalIndex}
    {prior sweep : Array Withdrawal} {next : WithdrawalIndex} {processed : Nat}
    (ok : getValidatorsSweepWithdrawals state capella start prior = .ok (sweep, next, processed)) :
    processed ≤ min state.validators.data.size preset.MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP.toNat ∧
      -- The sweep stops early only when the payload is full.
      (processed < min state.validators.data.size
          preset.MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP.toNat →
        preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat ≤ prior.size + sweep.size) ∧
      ∀ t < processed, ∃ (index : ValidatorIndex) (v : Validator) (left : Gwei),
        index.toNat = ((state.nextWithdrawalValidatorIndex capella).toNat + t) %
          state.validators.data.size ∧
        getValidator state index = .ok v ∧ getBalanceAfterWithdrawals state index prior = .ok left ∧
        -- A payment goes to the validator's own address, in the only entry that names it.
        (∀ amount, sweepPayment preset fork v left (getCurrentEpoch state) = some amount →
          ∃ k, ∃ inside : k < sweep.size, sweep[k].validatorIndex = index ∧
            sweep[k].address = credentialAddress v.withdrawalCredentials ∧
            sweep[k].amount = amount ∧
            ∀ j (inside : j < sweep.size), sweep[j].validatorIndex = index → j = k) ∧
        -- Without one, the sweep names the validator nowhere.
        (sweepPayment preset fork v left (getCurrentEpoch state) = none →
          ∀ k (inside : k < sweep.size), sweep[k].validatorIndex ≠ index) := by
  unfold getValidatorsSweepWithdrawals at ok
  simp only [bind_ok_iff, ensure_ok_iff] at ok
  obtain ⟨_, spare, loopOk⟩ := ok
  by_cases first : (state.nextWithdrawalValidatorIndex capella).toNat < state.validators.data.size
  · obtain ⟨-, high, stopped, -, -, visited⟩ := loop_visits
      (start := (state.nextWithdrawalValidatorIndex capella).toNat) indexable _ _ _
      _ _ (by simp [Nat.mod_eq_of_lt first]) (by simpa using Nat.min_le_left _ _)
      (fun _ inside => absurd inside (by simp)) loopOk
    refine ⟨by simpa using high, fun lt => stopped (by simpa using lt), fun t lt => ?_⟩
    obtain ⟨index, v, left, position, vOk, leftOk, paid⟩ := visited t (Nat.zero_le _) lt
    refine ⟨index, v, left, position, vOk, leftOk, fun amount some => ?_, fun none => ?_⟩
    · rw [some] at paid
      exact paid
    · rw [none] at paid
      exact paid
  · obtain ⟨zero, done⟩ := loop_outside (Nat.le_of_not_lt first) spare loopOk
    simp only at done
    refine ⟨by omega, fun lt => absurd lt (by omega), fun t lt => absurd lt (by omega)⟩

/-- A visit pays a withdrawable validator with an address all its positive balance after `prior`.

The withdrawal goes to the validator's own address.

`ok` assumes success, `indexable` that each position fits 64 bits, and `visited` the visit. -/
theorem getValidatorsSweepWithdrawals_full_of_visit {state : BeaconState preset fork}
    {capella : .shapella ≤ fork} (indexable : state.RegistryIndexable) {start : WithdrawalIndex}
    {prior sweep : Array Withdrawal} {next : WithdrawalIndex} {processed : Nat}
    (ok : getValidatorsSweepWithdrawals state capella start prior = .ok (sweep, next, processed))
    {t : Nat} (visited : t < processed) {index : ValidatorIndex}
    (position : index.toNat = ((state.nextWithdrawalValidatorIndex capella).toNat + t) %
      state.validators.data.size)
    {v : Validator} (found : getValidator state index = .ok v) {left : Gwei}
    (leftOk : getBalanceAfterWithdrawals state index prior = .ok left)
    (address : hasWithdrawalAddress fork v = true)
    (withdrawable : v.withdrawableEpoch ≤ getCurrentEpoch state) (positive : 0 < left) :
    ∃ k, ∃ inside : k < sweep.size, sweep[k].validatorIndex = index ∧
      sweep[k].address = credentialAddress v.withdrawalCredentials ∧ sweep[k].amount = left ∧
      ∀ j (inside : j < sweep.size), sweep[j].validatorIndex = index → j = k := by
  obtain ⟨-, -, visits⟩ := getValidatorsSweepWithdrawals_visit indexable ok
  obtain ⟨index', v', left', position', found', leftOk', paid, -⟩ := visits t visited
  -- The visit names the same validator, so it reads the same record and balance.
  have same : index' = index := UInt64.toNat_inj.mp (position'.trans position.symm)
  subst same
  rw [found, Except.ok.injEq] at found'
  rw [leftOk, Except.ok.injEq] at leftOk'
  subst found' leftOk'
  exact paid left (sweepPayment_eq_some_of_withdrawable address withdrawable positive)

/-- The expected withdrawals of a payload are its four parts, and the validator sweep comes last.

The sweep reads the builder withdrawals, the queued partials and the builder sweep before it.

With a free place left, it visited `min(n, MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP)` positions. -/
theorem getExpectedWithdrawals_sweep_visit {state : BeaconState preset fork}
    {capella : .shapella ≤ fork} (indexable : state.RegistryIndexable)
    {expected : ExpectedWithdrawals} (ok : getExpectedWithdrawals state capella = .ok expected) :
    ∃ (builders partials buildersSweep sweep : Array Withdrawal) (start next : WithdrawalIndex)
      (processed : Nat),
      expected.withdrawals = builders ++ partials ++ buildersSweep ++ sweep ∧
      -- From Electra the queued partials are a successful call after the builder withdrawals.
      (∀ electra : .pectra ≤ fork, ∃ index next' count,
        getPendingPartialWithdrawals state electra index builders = .ok (partials, next', count)) ∧
      getValidatorsSweepWithdrawals state capella start (builders ++ partials ++ buildersSweep) =
        .ok (sweep, next, processed) ∧
      (expected.withdrawals.size < preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat →
        processed = min state.validators.data.size
          preset.MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP.toNat) := by
  obtain ⟨builders, partials, buildersSweep, sweep, index1, index2, index3, index4, -, count2, -,
    count4, split, -, -, -, partialsOk, -, -, -, sweepOk⟩ := getExpectedWithdrawals_parts ok
  obtain ⟨high, stopped, -⟩ := getValidatorsSweepWithdrawals_visit indexable sweepOk
  refine ⟨builders, partials, buildersSweep, sweep, index3, index4, count4, split,
    fun electra => ⟨index1, index2, count2, partialsOk electra⟩, sweepOk, fun room => ?_⟩
  rw [split, Array.size_append] at room
  rcases Nat.lt_or_ge count4 (min state.validators.data.size
    preset.MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP.toNat) with short | long
  · have := stopped short
    omega
  · omega

end EthLib.Consensus.MassConsolidation.Ranked
