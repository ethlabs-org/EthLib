module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Mutators

/-!
# The builder payments and withdrawals of the PQ upgrade

See fork.md:412–457 at d6491af02 for the two steps that read the pending payments.

An unregistered builder's payment is cleared, and joins the withdrawals at the quorum.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset}

/-- The pending payments of a Heze state, by position. -/
abbrev upgradePayments (state : BeaconState preset .hegota) :
    Vector BuilderPendingPayment (2 * preset.SLOTS_PER_EPOCH.toNat) :=
  (state.builderPendingPayments (by decide)).elements

/-- Whether the upgrade clears a payment: it has an amount, and its builder did not register. -/
def upgradeClears (state : BeaconState preset .hegota) (payment : BuilderPendingPayment) : Bool :=
  payment.withdrawal.amount != 0 &&
    match (state.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]? with
    | some builder => !isRegisteredBuilder state builder
    | none => false

/-- The positions whose payment the upgrade appends to the withdrawals, in increasing order.

A position is appended when its payment is cleared and its weight reaches the quorum. -/
def upgradeAppended (state : BeaconState preset .hegota) (quorum : Gwei) :
    List (Fin (2 * preset.SLOTS_PER_EPOCH.toNat)) :=
  (List.finRange _).filter fun i =>
    upgradeClears state (upgradePayments state)[i] &&
      decide (quorum ≤ (upgradePayments state)[i].weight)

variable {state : BeaconState preset .hegota}

/-! ## The two steps on any Heze state -/

/-- A successful step of the payments names a builder for each payment with an amount. -/
theorem computeBuilderPendingPayments_named {payments : BuilderPendingPayments preset}
    (ok : computeBuilderPendingPayments state = .ok payments)
    (i : Fin (2 * preset.SLOTS_PER_EPOCH.toNat))
    (nonzero : (upgradePayments state)[i].withdrawal.amount ≠ 0) :
    ∃ builder, (state.builders (by decide)).data[
      (upgradePayments state)[i].withdrawal.builderIndex.toNat]? = some builder := by
  unfold computeBuilderPendingPayments at ok
  obtain ⟨ys, ysOk, -⟩ := bind_ok_iff.mp ok
  have step := vector_mapM_ok_getElem ysOk i i.isLt
  generalize (upgradePayments state)[i] = payment at step nonzero ⊢
  simp only [nonzero, beq_iff_eq, ↓reduceIte, paymentBuilder, bind, Except.bind] at step
  cases found : (state.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]? with
  | none => simp [found, throw, throwThe, MonadExceptOf.throw] at step
  | some builder => exact ⟨builder, rfl⟩

/-- A successful step of the payments clears each payment that `upgradeClears` names.

It keeps every other payment. -/
theorem computeBuilderPendingPayments_getElem {payments : BuilderPendingPayments preset}
    (ok : computeBuilderPendingPayments state = .ok payments)
    (i : Fin (2 * preset.SLOTS_PER_EPOCH.toNat)) :
    payments.elements[i] = if upgradeClears state (upgradePayments state)[i] then .empty
      else (upgradePayments state)[i] := by
  unfold computeBuilderPendingPayments at ok
  obtain ⟨ys, ysOk, done⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at done
  subst done
  have step := vector_mapM_ok_getElem ysOk i i.isLt
  rw [Serialization.Ssz.RootedVector.elements_ofVector]
  generalize (upgradePayments state)[i] = payment at step ⊢
  by_cases zero : payment.withdrawal.amount = 0
  · simp only [zero, beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
    simp [← step, upgradeClears, zero]
  · simp only [zero, beq_iff_eq, ↓reduceIte, paymentBuilder, bind, Except.bind] at step
    cases found : (state.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]? with
    | none => simp [found, throw, throwThe, MonadExceptOf.throw] at step
    | some builder =>
      cases reg : isRegisteredBuilder state builder <;>
        simp [found, reg, pure, Except.pure] at step <;>
        simp [← step, upgradeClears, zero, found, reg]

/-- A successful step of the withdrawals reads the quorum of the state. -/
theorem computeBuilderPendingWithdrawals_quorum {withdrawals : BuilderPendingWithdrawals}
    (ok : computeBuilderPendingWithdrawals state = .ok withdrawals) :
    ∃ quorum, getBuilderPaymentQuorumThreshold state = .ok quorum := by
  unfold computeBuilderPendingWithdrawals at ok
  obtain ⟨quorum, quorumOk, -⟩ := bind_ok_iff.mp ok
  exact ⟨quorum, mapError_ok_iff.mp quorumOk⟩

/-- A filter map over a vector is the map over the positions that the filter keeps. -/
private theorem vector_filterMap_eq {α β : Type} {n : Nat} (v : Vector α n) (keep : α → Bool)
    (g : α → β) :
    v.toList.filterMap (fun x => if keep x then some (g x) else none) =
      ((List.finRange n).filter fun i => keep v[i]).map fun i => g v[i] := by
  have list : v.toList = (List.finRange n).map fun i => v[i] := by
    apply List.ext_getElem <;> simp
  rw [list, List.filterMap_map]
  have general : ∀ l : List (Fin n),
      l.filterMap (fun i => if keep v[i] then some (g v[i]) else none) =
        (l.filter fun i => keep v[i]).map fun i => g v[i] := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih => by_cases kept : keep v[(j : Nat)] <;> simp_all
  exact general _

/-- A successful step of the withdrawals keeps the old ones.

After them, it appends the withdrawal of each appended position, in increasing order. -/
theorem computeBuilderPendingWithdrawals_toList {withdrawals : BuilderPendingWithdrawals}
    {quorum : Gwei} (ok : computeBuilderPendingWithdrawals state = .ok withdrawals)
    (quorumOk : getBuilderPaymentQuorumThreshold state = .ok quorum) :
    withdrawals.data.toList = (state.builderPendingWithdrawals (by decide)).data.toList ++
      (upgradeAppended state quorum).map fun i => (upgradePayments state)[i].withdrawal := by
  unfold computeBuilderPendingWithdrawals at ok
  obtain ⟨q, qOk, rest⟩ := bind_ok_iff.mp ok
  rw [liftAccessor, quorumOk] at qOk
  simp only [Except.mapError, Except.ok.injEq] at qOk
  subst qOk
  obtain ⟨added, addedOk, done⟩ := bind_ok_iff.mp rest
  simp only [pure, Except.pure, Except.ok.injEq] at done
  subst done
  have addedEq : added = (upgradePayments state).toList.filterMap fun p =>
      if upgradeClears state p && decide (quorum ≤ p.weight) then some p.withdrawal
      else none := by
    refine eq_filterMap_of_filterMapM_ok ?_ addedOk
    intro payment _ y step
    by_cases zero : payment.withdrawal.amount = 0
    · simp only [zero, beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
      simp [← step, upgradeClears, zero]
    · simp only [zero, beq_iff_eq, ↓reduceIte, paymentBuilder, bind, Except.bind] at step
      cases found : (state.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]? with
      | none => simp [found, throw, throwThe, MonadExceptOf.throw] at step
      | some builder =>
        simp only [found, pure, Except.pure, Except.ok.injEq] at step
        simp [← step, upgradeClears, zero, found]
  simp only [Array.toList_append, addedEq]
  rw [vector_filterMap_eq]
  rfl

/-- The appended positions are strictly increasing, so each one appends one withdrawal. -/
theorem upgradeAppended_pairwise (quorum : Gwei) :
    (upgradeAppended state quorum).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

/-- A position is appended exactly when its payment is cleared and reaches the quorum. -/
theorem mem_upgradeAppended {quorum : Gwei} {i : Fin (2 * preset.SLOTS_PER_EPOCH.toNat)} :
    i ∈ upgradeAppended state quorum ↔
      upgradeClears state (upgradePayments state)[i] = true ∧
        quorum ≤ (upgradePayments state)[i].weight := by
  simp [upgradeAppended]

/-- An appended position holds a cleared payment, so it has an amount. -/
theorem amount_ne_zero_of_mem_upgradeAppended {quorum : Gwei}
    {i : Fin (2 * preset.SLOTS_PER_EPOCH.toNat)} (appended : i ∈ upgradeAppended state quorum) :
    (upgradePayments state)[i].withdrawal.amount ≠ 0 := by
  have cleared := (mem_upgradeAppended.mp appended).1
  unfold upgradeClears at cleared
  intro zero
  simp only [Fin.getElem_fin] at zero
  simp [zero] at cleared

/-! ## The upgrade -/

variable {config : Config} {pre merged : BeaconState preset .hegota}
  {post : BeaconState preset .pq}

/-- The registration pass keeps the builder registrations.

It writes only validators and balances. -/
private theorem mergeConsolidationRegistrations_builderPqRegistrations
    {start : BeaconState preset .hegota} (ok : mergeConsolidationRegistrations start = .ok merged) :
    merged.builderPqRegistrations = start.builderPqRegistrations := by
  obtain ⟨_, first, -, transfers, steps⟩ := mergeConsolidationRegistrations_ok ok
  have one : first.builderPqRegistrations = start.builderPqRegistrations := by
    refine (applyUpgradeConsolidations_invariant
      (fun b => b.builderPqRegistrations = start.builderPqRegistrations) ?_ rfl transfers).1
    intro b _ _ _ _ _ _ _ _ _ held _ raised zeroed _ set
    obtain ⟨_, raised⟩ := increaseBalance_ok raised
    obtain ⟨_, rfl⟩ := setBalance_ok raised
    obtain ⟨_, rfl⟩ := setBalance_ok zeroed
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact held
  refine (upgradeRegistrationSteps_invariant
    (fun b => b.builderPqRegistrations = start.builderPqRegistrations) ?_ one steps).1
  intro b _ _ _ _ _ _ _ held _ _ set _ _
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact held

/-- The filter and the registration pass keep what the two steps read, but for the quorum. -/
private theorem merged_reads
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged) :
    upgradeClears merged = upgradeClears pre ∧ upgradePayments merged = upgradePayments pre ∧
      merged.builderPendingWithdrawals = pre.builderPendingWithdrawals ∧
      merged.builders = pre.builders := by
  obtain ⟨-, -, builders, payments, withdrawals, -⟩ := mergeConsolidationRegistrations_frame merge
  have regs := mergeConsolidationRegistrations_builderPqRegistrations merge
  -- The filter writes only the validator registrations.
  change merged.builders = pre.builders at builders
  change merged.builderPqRegistrations = pre.builderPqRegistrations at regs
  change merged.builderPendingPayments = pre.builderPendingPayments at payments
  change merged.builderPendingWithdrawals = pre.builderPendingWithdrawals at withdrawals
  refine ⟨?_, by simp only [upgradePayments, payments], withdrawals, builders⟩
  funext payment
  simp only [upgradeClears, isRegisteredBuilder, upgradeBuilderRegistrations, builders, regs]

/-- After a successful upgrade, each pending payment that `upgradeClears` names is cleared.

Every other pending payment is kept. -/
theorem upgradeToPq_builderPendingPayments_getElem (ok : upgradeToPq config pre = .ok post)
    (i : Fin (2 * preset.SLOTS_PER_EPOCH.toNat)) :
    (post.builderPendingPayments (by decide)).elements[i] =
      if upgradeClears pre (upgradePayments pre)[i] then .empty else (upgradePayments pre)[i] := by
  obtain ⟨m, mid, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨-, -, -, paid, -, -⟩ := upgradeToPq_builderFields ok merge
  obtain ⟨cleared, payments, -, -⟩ := merged_reads merge
  rw [computeBuilderPendingPayments_getElem paid i, cleared, payments]

/-- A successful upgrade reads a quorum on the merged Heze state. -/
theorem upgradeToPq_quorum (ok : upgradeToPq config pre = .ok post) :
    ∃ merged quorum,
      mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged ∧
        getBuilderPaymentQuorumThreshold merged = .ok quorum := by
  obtain ⟨m, mid, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨-, -, -, -, withdrawn, -⟩ := upgradeToPq_builderFields ok merge
  obtain ⟨quorum, quorumOk⟩ := computeBuilderPendingWithdrawals_quorum withdrawn
  exact ⟨m, quorum, merge, quorumOk⟩

/-- After a successful upgrade, the builder withdrawals start with the old ones.

Then come the withdrawals of the positions appended at the quorum of the merged state, in order. -/
theorem upgradeToPq_builderPendingWithdrawals_toList (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged)
    {quorum : Gwei} (quorumOk : getBuilderPaymentQuorumThreshold merged = .ok quorum) :
    (post.builderPendingWithdrawals (by decide)).data.toList =
      (pre.builderPendingWithdrawals (by decide)).data.toList ++
        (upgradeAppended pre quorum).map fun i => (upgradePayments pre)[i].withdrawal := by
  obtain ⟨-, -, -, -, withdrawn, -⟩ := upgradeToPq_builderFields ok merge
  obtain ⟨cleared, payments, withdrawals, -⟩ := merged_reads merge
  rw [computeBuilderPendingWithdrawals_toList withdrawn quorumOk]
  simp only [upgradeAppended, cleared, payments, withdrawals]

/-- After a successful upgrade, the builder withdrawals keep the old queue as a prefix. -/
theorem upgradeToPq_builderPendingWithdrawals_getElem?_of_lt
    (ok : upgradeToPq config pre = .ok post)
    {j : Nat} (old : j < (pre.builderPendingWithdrawals (by decide)).data.size) :
    (post.builderPendingWithdrawals (by decide)).data[j]? =
      (pre.builderPendingWithdrawals (by decide)).data[j]? := by
  obtain ⟨m, quorum, merge, quorumOk⟩ := upgradeToPq_quorum ok
  have lists := upgradeToPq_builderPendingWithdrawals_toList ok merge quorumOk
  rw [← Array.getElem?_toList, ← Array.getElem?_toList, lists,
    List.getElem?_append_left (by simpa using old)]

/-- After a successful upgrade, entry `k` after the old queue pays appended position `k`.

There is no entry past the last appended position. -/
theorem upgradeToPq_builderPendingWithdrawals_getElem?_add
    (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged)
    {quorum : Gwei} (quorumOk : getBuilderPaymentQuorumThreshold merged = .ok quorum) (k : Nat) :
    (post.builderPendingWithdrawals (by decide)).data[
        (pre.builderPendingWithdrawals (by decide)).data.size + k]? =
      ((upgradeAppended pre quorum)[k]?).map fun i => (upgradePayments pre)[i].withdrawal := by
  have lists := upgradeToPq_builderPendingWithdrawals_toList ok merge quorumOk
  rw [← Array.getElem?_toList, lists, List.getElem?_append_right (by simp)]
  simp

/-- After a successful upgrade, the builder withdrawals grow by one entry per appended position. -/
theorem upgradeToPq_builderPendingWithdrawals_size (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedRegistrations pre) = .ok merged)
    {quorum : Gwei} (quorumOk : getBuilderPaymentQuorumThreshold merged = .ok quorum) :
    (post.builderPendingWithdrawals (by decide)).data.size =
      (pre.builderPendingWithdrawals (by decide)).data.size +
        (upgradeAppended pre quorum).length := by
  have lists := upgradeToPq_builderPendingWithdrawals_toList ok merge quorumOk
  have sizes := congrArg List.length lists
  simpa using sizes

/-- After a successful upgrade, each payment with an amount names a builder.

A registered builder's payment is kept, and no quorum appends it.

An unregistered builder's payment is cleared, and appended exactly at a quorum up to its weight. -/
theorem upgradeToPq_builderPayment (ok : upgradeToPq config pre = .ok post)
    (i : Fin (2 * preset.SLOTS_PER_EPOCH.toNat))
    (nonzero : (upgradePayments pre)[i].withdrawal.amount ≠ 0) :
    ∃ builder, (pre.builders (by decide)).data[
        (upgradePayments pre)[i].withdrawal.builderIndex.toNat]? = some builder ∧
      (isRegisteredBuilder pre builder = true →
        (post.builderPendingPayments (by decide)).elements[i] = (upgradePayments pre)[i] ∧
          ∀ quorum, i ∉ upgradeAppended pre quorum) ∧
      (isRegisteredBuilder pre builder = false →
        (post.builderPendingPayments (by decide)).elements[i] = .empty ∧
          ∀ quorum, i ∈ upgradeAppended pre quorum ↔ quorum ≤ (upgradePayments pre)[i].weight) := by
  obtain ⟨m, mid, merge, -, -⟩ := upgradeToPq_merged ok
  obtain ⟨-, -, -, paid, -, -⟩ := upgradeToPq_builderFields ok merge
  obtain ⟨-, payments, -, builders⟩ := merged_reads merge
  obtain ⟨builder, found⟩ := computeBuilderPendingPayments_named paid i (by rwa [payments])
  rw [payments, builders] at found
  have after := upgradeToPq_builderPendingPayments_getElem ok i
  refine ⟨builder, found, ?_⟩
  simp only [Fin.getElem_fin] at found nonzero after ⊢
  refine ⟨fun registered => ⟨?_, fun quorum appended => ?_⟩,
    fun registered => ⟨?_, fun quorum => ?_⟩⟩
  · simpa [upgradeClears, found, registered] using after
  · have cleared := (mem_upgradeAppended.mp appended).1
    simp [upgradeClears, found, registered] at cleared
  · simpa [upgradeClears, nonzero, found, registered] using after
  · simp [mem_upgradeAppended, upgradeClears, nonzero, found, registered]

/-- After a successful upgrade, a payment with no amount is kept, and no quorum appends it. -/
theorem upgradeToPq_builderPayment_of_zero (ok : upgradeToPq config pre = .ok post)
    (i : Fin (2 * preset.SLOTS_PER_EPOCH.toNat))
    (zero : (upgradePayments pre)[i].withdrawal.amount = 0) :
    (post.builderPendingPayments (by decide)).elements[i] = (upgradePayments pre)[i] ∧
      ∀ quorum, i ∉ upgradeAppended pre quorum := by
  refine ⟨?_, fun quorum appended => amount_ne_zero_of_mem_upgradeAppended appended zero⟩
  have after := upgradeToPq_builderPendingPayments_getElem ok i
  simp only [Fin.getElem_fin] at zero after ⊢
  simpa [upgradeClears, zero] using after

/-- After a successful upgrade, the payment at an appended position is cleared.

So no payment is both kept and appended. -/
theorem upgradeToPq_builderPayment_of_mem_upgradeAppended
    (ok : upgradeToPq config pre = .ok post) {quorum : Gwei}
    {i : Fin (2 * preset.SLOTS_PER_EPOCH.toNat)} (appended : i ∈ upgradeAppended pre quorum) :
    (post.builderPendingPayments (by decide)).elements[i] = .empty ∧
      (post.builderPendingPayments (by decide)).elements[i] ≠ (upgradePayments pre)[i] := by
  have after := upgradeToPq_builderPendingPayments_getElem ok i
  simp only [(mem_upgradeAppended.mp appended).1, ↓reduceIte] at after
  refine ⟨after, fun same => amount_ne_zero_of_mem_upgradeAppended appended ?_⟩
  rw [← same, after]
  rfl

end EthLib.Consensus.MassConsolidation.Ranked
