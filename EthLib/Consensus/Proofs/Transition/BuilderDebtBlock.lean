module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtOperations
public import EthLib.Consensus.Proofs.Transition.BuilderDebtWithdrawals
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.TargetSlots
import EthLib.Consensus.Proofs.Frames
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: blocks and slots keep each builder's debt covered

The balance of each builder covers its debt, from the upgrade to Gloas on.

A block keeps it as a whole.

The slots and the fork upgrades keep it too.

[EIP-7732] adds the builders, their bids, their payments and their withdrawals.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- The mainnet and minimal presets have at least two slots in an epoch. -/
theorem twoSlotsPerEpoch_presets :
    2 ≤ Preset.mainnet.SLOTS_PER_EPOCH.toNat ∧ 2 ≤ Preset.minimal.SLOTS_PER_EPOCH.toNat := by
  decide

/-! ## The upgrades -/

/-- A state with no pending payment, no queued withdrawal and a latest bid of no value is covered.
-/
private theorem BuilderDebtCovered.of_empty {gloas : .glamsterdam ≤ fork}
    (payments : (state.builderPendingPayments gloas).elements = Vector.replicate _ .empty)
    (withdrawals : (state.builderPendingWithdrawals gloas).data = #[])
    (value : (state.latestExecutionPayloadBid gloas).value = 0) :
    BuilderDebtCovered state gloas := by
  have total : ∀ index, pendingBuilderTotal state gloas index = 0 := fun _ => by
    simp [pendingBuilderTotal, owedBy, payments, withdrawals, BuilderPendingPayment.empty]
  have late : ∀ index, lateBidValue state gloas index = 0 := fun _ => by
    simp [lateBidValue, value]
  have empty : ∀ k, paymentAt state gloas k = .empty := paymentAt_of_replicate payments
  refine ⟨fun index => ?_, fun index _ _ _ => ?_, fun position _ => ?_, fun k _ => empty k,
    fun _ index _ _ _ => by rw [total, late]⟩
  · rw [total, late]
    exact Nat.zero_le _
  · have := paymentsOwed_le_pendingBuilderTotal (state := state) (gloas := gloas) index
    rw [total] at this
    omega
  · rw [empty]
    exact ⟨rfl, .inl rfl⟩

/-- The upgrade to Gloas starts with each builder's debt covered. -/
theorem builderDebtCovered_upgradeToGloas {pre : BeaconState preset .fusaka}
    {post : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok post) :
    BuilderDebtCovered post (by decide) :=
  -- The upgrade starts with no debt, no payment and a latest bid of no value.
  have ⟨payments, withdrawals, value⟩ := upgradeToGloas_builderFields computed
  .of_empty payments withdrawals value

/-- The upgrade to Heze keeps each builder's debt covered. -/
theorem BuilderDebtCovered.upgradeToHeze {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (holds : BuilderDebtCovered pre (by decide))
    (computed : upgradeToHeze config pre = .ok post) : BuilderDebtCovered post (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp computed
  -- The upgrade copies every field that the invariant reads, and the bid keeps its value.
  have position : parentPaymentPosition (upgradeHezeFields config pre) =
      parentPaymentPosition pre := rfl
  have total : ∀ index, pendingBuilderTotal (upgradeHezeFields config pre) (by decide) index =
      pendingBuilderTotal pre (by decide) index := fun _ => rfl
  have late : ∀ index, lateBidValue (upgradeHezeFields config pre) (by decide) index =
      lateBidValue pre (by decide) index := fun _ => by
    simp only [lateBidValue, latePaymentOpen, position]
    rfl
  have balance : ∀ index, builderBalance (upgradeHezeFields config pre) (by decide) index =
      builderBalance pre (by decide) index := fun _ => rfl
  refine ⟨fun index => ?_, fun index builder found exited => ?_, fun p found => ?_,
    fun k later => ?_, fun early index builder found exited => ?_⟩
  rotate_left 4
  · rw [total, late]
    exact holds.exitedClearBeforePq (by decide) index builder found exited
  · rw [total, late, balance]
    exact holds.covered index
  · exact holds.exitedClear index builder found exited
  · exact holds.parentFresh p (position ▸ found)
  · exact holds.laterEmpty k fun parent found => later parent (position ▸ found)

/-- Take a list of payments, read against another list of withdrawals position by position.

Count what it owes each builder in the withdrawals and the payments that a step adds.

That is at most as much as the payments did. -/
private theorem owedBy_filterMap_add_le {index : BuilderIndex}
    {add : BuilderPendingPayment → Option BuilderPendingWithdrawal} :
    ∀ {xs : List BuilderPendingPayment} {ys : List BuilderPendingWithdrawal},
      ys.length = xs.length →
      (∀ k (inXs : k < xs.length) (inYs : k < ys.length),
        owedBy index (add xs[k]).toList + owedBy index [ys[k]] ≤ owedBy index [xs[k].withdrawal]) →
      owedBy index (xs.filterMap add) + owedBy index ys ≤ owedBy index (xs.map (·.withdrawal))
  | [], [], _, _ => by simp [owedBy]
  | [], _ :: _, same, _ => by simp at same
  | _ :: _, [], same, _ => by simp at same
  | x :: xs, y :: ys, same, each => by
    have head := each 0 (by simp) (by simp)
    have tail := owedBy_filterMap_add_le (index := index) (add := add) (xs := xs) (ys := ys)
      (by simpa using same) fun k inXs inYs =>
        each (k + 1) (by simpa using inXs) (by simpa using inYs)
    simp only [List.getElem_cons_zero] at head
    rw [List.filterMap_cons]
    cases added : add x with
    | none =>
      rw [added] at head
      simp only [owedBy, List.map_cons, List.sum_cons, Option.toList_none, List.map_nil,
        List.sum_nil] at head tail ⊢
      omega
    | some w =>
      rw [added] at head
      simp only [owedBy, List.map_cons, List.sum_cons, Option.toList_some, List.map_nil,
        List.sum_nil] at head tail ⊢
      omega

/-- Take a builder, and a list of withdrawals where each withdrawal to that builder has no amount.

The list owes nothing to that builder. -/
private theorem owedBy_eq_zero_of_forall {index : BuilderIndex} :
    ∀ {ws : List BuilderPendingWithdrawal},
      (∀ w ∈ ws, w.builderIndex = index → w.amount = 0) → owedBy index ws = 0
  | [], _ => rfl
  | w :: ws, each => by
    have tail := owedBy_eq_zero_of_forall (ws := ws) fun w' member => each w' (by simp [member])
    simp only [owedBy, List.map_cons, List.sum_cons] at tail ⊢
    rw [tail]
    split
    · rename_i named
      simp [each w (by simp) named]
    · rfl

/-- A loop over positions keeps an invariant that each body step moves on by one position. -/
private theorem loop_invariant {σ : Type} (I : Nat → σ → Prop) :
    ∀ {len start : Nat} {init out : σ}
      {f : (i : Nat) → i ∈ List.range' start len → σ → Except TransitionError (ForInStep σ)},
      I start init →
      (∀ i h b step, I i b → f i h b = .ok step → ∃ c, step = .yield c ∧ I (i + 1) c) →
      forIn' (List.range' start len) init f = .ok out → I (start + len) out
  | 0, _, _, _, _, held, _, ok => by
    cases ok
    exact held
  | len + 1, start, init, out, f, held, each, ok => by
    simp only [List.range'_succ, List.forIn'_cons, bind_ok_iff] at ok
    obtain ⟨step, stepOk, rest⟩ := ok
    obtain ⟨c, rfl, next⟩ := each _ _ _ _ held stepOk
    have done := loop_invariant I next (fun i h => each i (List.mem_cons_of_mem _ h)) rest
    rwa [Nat.add_right_comm] at done

/-- The upgrade to Izar clears a pending payment with an amount whose builder did not register. -/
def clearedAtIzar (pre : BeaconState preset .hegota) (payment : BuilderPendingPayment) : Bool :=
  payment.withdrawal.amount != 0 &&
    match (pre.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]? with
    | some builder => !(IzarUpgrade.builderKeys pre).contains builder.pubkey
    | none => false

/-- The builders, the payments and the withdrawal queue that the upgrade to Izar computes.

A registered builder takes its key and keeps its withdrawable epoch.

Any other builder takes its legacy key, and becomes withdrawable at the upgrade epoch.

Its payments with an amount are cleared, and those that reached the quorum join the queue. -/
theorem buildersAndPayments_ok {pre : BeaconState preset .hegota} {builders : Builders .pq}
    {payments : BuilderPendingPayments preset} {withdrawals : BuilderPendingWithdrawals}
    (ok : IzarUpgrade.buildersAndPayments pre = .ok (builders, payments, withdrawals)) :
    ∃ quorum, getBuilderPaymentQuorumThreshold pre = .ok quorum ∧
      builders.data = (pre.builders (by decide)).data.map (fun builder =>
        let data := (IzarUpgrade.builderKeys pre)[builder.pubkey]?
        let key := data.getD (LegacyKeccak.computeLegacyXmssPubkey builder.pubkey.bytes)
        { builder with
          pubkey := requestPubkey key
          xmssPubkey := key
          withdrawableEpoch := if data.isSome then builder.withdrawableEpoch
            else min builder.withdrawableEpoch (getCurrentEpoch pre) }) ∧
      payments.elements.toList = (pre.builderPendingPayments (by decide)).elements.toList.map
        (fun payment => if clearedAtIzar pre payment then .empty else payment) ∧
      withdrawals.data.toList = (pre.builderPendingWithdrawals (by decide)).data.toList ++
        (pre.builderPendingPayments (by decide)).elements.toList.filterMap (fun payment =>
          if clearedAtIzar pre payment && decide (quorum ≤ payment.weight) then
            some payment.withdrawal else none) := by
  unfold IzarUpgrade.buildersAndPayments at ok
  obtain ⟨quorum, quorumOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨queue, kept⟩, looped, result⟩ := bind_ok_iff.mp ok
  cases result
  refine ⟨quorum, liftAccessor_ok.mp quorumOk, rfl, ?_⟩
  obtain ⟨old, oldDef⟩ : ∃ old, old = (pre.builderPendingPayments (by decide)).elements := ⟨_, rfl⟩
  let cancel (payment : BuilderPendingPayment) : BuilderPendingPayment :=
    if clearedAtIzar pre payment then .empty else payment
  let add (payment : BuilderPendingPayment) : Option BuilderPendingWithdrawal :=
    if clearedAtIzar pre payment && decide (quorum ≤ payment.weight) then
      some payment.withdrawal else none
  -- Before position `k` the loop has cleared and queued the payments below `k`.
  let I (k : Nat) (at' : Array BuilderPendingWithdrawal ×
      Vector BuilderPendingPayment (2 * preset.SLOTS_PER_EPOCH.toNat)) : Prop :=
    at'.1.toList = (pre.builderPendingWithdrawals (by decide)).data.toList ++
        (old.toList.take k).filterMap add ∧
      ∀ j (inside : j < 2 * preset.SLOTS_PER_EPOCH.toNat),
        at'.2[j] = if j < k then cancel old[j] else old[j]
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range'] at looped
  have done : I (0 + Std.Legacy.Range.size [:2 * preset.SLOTS_PER_EPOCH.toNat])
      (queue, kept) := by
    refine loop_invariant I (by simp [I, oldDef]) ?_ looped
    rintro i member ⟨ws, ps⟩ step ⟨queued, same⟩ stepOk
    have inside : i < 2 * preset.SLOTS_PER_EPOCH.toNat := by
      simpa [Std.Legacy.Range.size] using member
    have here : ps[i] = old[i] := by rw [same i inside]; simp
    have taken : old.toList.take (i + 1) = old.toList.take i ++ [old[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using inside)]
      simp
    -- What a step must reach, from what it writes at its own position.
    have reach : ∀ (ws' : Array BuilderPendingWithdrawal)
        (ps' : Vector BuilderPendingPayment (2 * preset.SLOTS_PER_EPOCH.toNat)),
        ws'.toList = ws.toList ++ (add old[i]).toList →
        (∀ j (h : j < 2 * preset.SLOTS_PER_EPOCH.toNat), ps'[j] =
          if j = i then cancel old[i] else ps[j]) → I (i + 1) (ws', ps') := by
      intro ws' ps' grown written
      refine ⟨?_, fun j h => ?_⟩
      · rw [grown, queued, taken, List.filterMap_append, List.append_assoc]
        congr 2
      · rw [written j h]
        by_cases eq : j = i
        · subst eq
          simp
        · rw [ite_eq_right eq, same j h]
          by_cases lt : j < i
          · rw [ite_eq_left lt, ite_eq_left (by omega)]
          · rw [ite_eq_right lt, ite_eq_right (by omega)]
    have stay : cancel old[i] = old[i] → add old[i] = none → I (i + 1) (ws, ps) := by
      intro unchanged nothing
      refine reach ws ps (by simp [nothing]) fun j h => ?_
      split
      · subst j; rw [here, unchanged]
      · rfl
    dsimp only at stepOk
    rw [here] at stepOk
    split at stepOk
    case isFalse zero =>
      have cleared : clearedAtIzar pre old[i] = false := by
        simp only [clearedAtIzar, Bool.not_eq_true _ ▸ zero, Bool.false_and]
      simp only [pure, Except.pure, Except.ok.injEq] at stepOk
      exact ⟨_, stepOk.symm, stay (by simp [cancel, cleared]) (by simp [add, cleared])⟩
    case isTrue nonzero =>
      obtain ⟨builder, builderOk, stepOk⟩ := bind_ok_iff.mp stepOk
      have found : (pre.builders (by decide)).data[old[i].withdrawal.builderIndex.toNat]? =
          some builder := by
        unfold paymentBuilder at builderOk
        dsimp only at builderOk
        split at builderOk
        · rename_i read
          cases builderOk
          exact read
        · cases builderOk
      have clears : clearedAtIzar pre old[i] =
          !(IzarUpgrade.builderKeys pre).contains builder.pubkey := by
        simp only [clearedAtIzar, found, nonzero, Bool.true_and]
      have set : ∀ j (h : j < 2 * preset.SLOTS_PER_EPOCH.toNat),
          (ps.set i BuilderPendingPayment.empty inside)[j] =
            if j = i then .empty else ps[j] := by
        intro j h
        rw [Vector.getElem_set]
        simp only [eq_comm]
      split at stepOk
      case isTrue unregistered =>
        have cleared := clears.trans unregistered
        have emptied : cancel old[i] = .empty := by simp [cancel, cleared]
        split at stepOk <;> simp only [pure, Except.pure, Except.ok.injEq] at stepOk
        · rename_i heavy
          exact ⟨_, stepOk.symm, reach _ _ (by simp [add, cleared, heavy])
            (fun j h => by rw [emptied]; exact set j h)⟩
        · rename_i light
          exact ⟨_, stepOk.symm, reach _ _ (by simp [add, cleared, light])
            (fun j h => by rw [emptied]; exact set j h)⟩
      case isFalse registered =>
        have cleared : clearedAtIzar pre old[i] = false := by
          rw [clears]
          simpa using registered
        simp only [pure, Except.pure, Except.ok.injEq] at stepOk
        exact ⟨_, stepOk.symm, stay (by simp [cancel, cleared]) (by simp [add, cleared])⟩
  obtain ⟨queued, each⟩ := done
  have count : 0 + Std.Legacy.Range.size [:2 * preset.SLOTS_PER_EPOCH.toNat] =
      2 * preset.SLOTS_PER_EPOCH.toNat := by simp [Std.Legacy.Range.size]
  rw [count] at queued each
  rw [← oldDef]
  constructor
  · rw [Serialization.Ssz.RootedVector.elements_ofVector, ← Vector.toList_map]
    congr 1
    apply Vector.ext
    intro j h
    rw [Vector.getElem_map]
    exact (each j h).trans (ite_eq_left h)
  · rw [List.take_of_length_le (by simp)] at queued
    exact queued

/-- The fields that the payments and the withdrawals read, after the direct upgrade to Izar. -/
private theorem upgradeToIzar1880_payloadFields {pre : BeaconState preset .hegota}
    -- The direct upgrade to Izar takes `pre` to `post`.
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    -- The upgrade keeps the slot.
    (post.slot = pre.slot ∧
      -- It keeps the latest block header.
      post.latestBlockHeader = pre.latestBlockHeader ∧
      -- The builders, their pending payments and withdrawals are those that the upgrade computes.
      IzarUpgrade.buildersAndPayments pre = .ok (post.builders (by decide),
        post.builderPendingPayments (by decide), post.builderPendingWithdrawals (by decide)) ∧
      -- The latest execution payload bid is that of `pre`, recast to PQ.
      post.latestExecutionPayloadBid (by decide) =
        recastBid .pq (pre.latestExecutionPayloadBid (by decide))) ∧
      -- The upgrade keeps the next withdrawal index.
      post.nextWithdrawalIndex (by decide) = pre.nextWithdrawalIndex (by decide) ∧
      -- It keeps the expected withdrawals of the payload.
      (post.payloadExpectedWithdrawals (by decide)).data =
        (pre.payloadExpectedWithdrawals (by decide)).data := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, -, _, -, ⟨builders, payments, withdrawals⟩, paid, first, firstOk, moved, movedOk,
    _, -, _, -, _, leftoversOk, updated, updatedOk, sets, setsOk, _, -, _, -, rfl⟩ := ok
  -- The consolidations of the upgrade move only balances.
  have movedEq : moved = { first with balances := moved.balances } := by
    simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at movedOk
    obtain ⟨_, -, folded⟩ := movedOk
    refine foldlM_ok_invariant (fun s => s = { first with balances := s.balances }) ?_ rfl folded
    rintro s ⟨source, target⟩ t held step
    simp only [bind_ok_iff] at step
    obtain ⟨_, -, _, -, step⟩ := step
    split at step
    · simp only [applyConsolidation, bind_ok_iff] at step
      obtain ⟨_, -, _, -, _, -, _, -, _, lowered, raised⟩ := step
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      have swap : ∀ balances, { s with balances } = { first with balances } := fun _ => by rw [held]
      exact swap _
    · cases step
      exact held
  rw [upgradeAttestingSets_frame setsOk, processEffectiveBalanceUpdates_frame updatedOk,
    (IzarUpgrade.processLegacyDeposits_frame leftoversOk).rest, movedEq]
  unfold IzarUpgrade.initial at firstOk
  dsimp only at firstOk
  split at firstOk
  · cases firstOk
    exact ⟨⟨rfl, rfl, paid, rfl⟩, rfl, rfl⟩
  · cases firstOk

/-- The fields that the builder debt reads, after the direct upgrade to Izar. -/
theorem upgradeToIzar1880_builderFields {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    post.slot = pre.slot ∧ post.latestBlockHeader = pre.latestBlockHeader ∧
      IzarUpgrade.buildersAndPayments pre = .ok (post.builders (by decide),
        post.builderPendingPayments (by decide), post.builderPendingWithdrawals (by decide)) ∧
      post.latestExecutionPayloadBid (by decide) =
        recastBid .pq (pre.latestExecutionPayloadBid (by decide)) :=
  (upgradeToIzar1880_payloadFields ok).1

/-- The upgrade to Izar keeps the next withdrawal index and the recorded withdrawals. -/
theorem upgradeToIzar1880_withdrawalFields {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    post.nextWithdrawalIndex (by decide) = pre.nextWithdrawalIndex (by decide) ∧
      (post.payloadExpectedWithdrawals (by decide)).data =
        (pre.payloadExpectedWithdrawals (by decide)).data :=
  (upgradeToIzar1880_payloadFields ok).2

/-- The upgrade to Izar keeps each pending payment, or empties it. -/
theorem upgradeToIzar1880_paymentAt {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (computed : upgradeToIzar1880 config pre = .ok post)
    (k : Nat) :
    paymentAt post (by decide) k = paymentAt pre (by decide) k ∨
      paymentAt post (by decide) k = .empty := by
  obtain ⟨-, -, paid, -⟩ := upgradeToIzar1880_builderFields computed
  obtain ⟨_, -, -, paymentsAfter, -⟩ := buildersAndPayments_ok paid
  simp only [paymentAt, ← Vector.getElem?_toList, paymentsAfter, List.getElem?_map]
  cases (pre.builderPendingPayments (by decide)).elements.toList[k]? with
  | none => exact .inl rfl
  | some payment =>
    simp only [Option.map_some, Option.getD_some]
    split
    · exact .inr rfl
    · exact .inl rfl

/-- The upgrade to Izar keeps each builder's debt covered.

A builder that did not register becomes withdrawable at the upgrade epoch.

Its nonzero pending payments are cleared, and those that reached the quorum are queued.

So it owes nothing in pending payments.

Its queued withdrawals stay, which `exitedClear` allows.

A cleared parent payment opens the reserve of its latest bid.

That payment had no weight, so with a positive quorum it is not queued.

The reserve takes the place of the debt.

The balances are unchanged. -/
theorem BuilderDebtCovered.upgradeToIzar1880 (positive : preset.PaymentQuorumPositive)
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (holds : BuilderDebtCovered pre (by decide))
    (computed : upgradeToIzar1880 config pre = .ok post) :
    BuilderDebtCovered post (by decide) := by
  obtain ⟨slot, header, paid, bid⟩ := upgradeToIzar1880_builderFields computed
  obtain ⟨q, quorumOk, builders, paymentsAfter, queueAfter⟩ := buildersAndPayments_ok paid
  have quorumPos : 0 < q := getBuilderPaymentQuorumThreshold_pos positive quorumOk
  let cleared := clearedAtIzar pre
  let cancel (payment : BuilderPendingPayment) : BuilderPendingPayment :=
    if cleared payment then .empty else payment
  let addf (payment : BuilderPendingPayment) : Option BuilderPendingWithdrawal :=
    if cleared payment && decide (q ≤ payment.weight) then some payment.withdrawal else none
  obtain ⟨P, PDef⟩ : ∃ P, P = (pre.builderPendingPayments (by decide)).elements.toList := ⟨_, rfl⟩
  rw [← PDef] at paymentsAfter queueAfter
  change _ = P.map cancel at paymentsAfter
  change _ = _ ++ P.filterMap addf at queueAfter
  have cancelEmpty : cancel .empty = .empty := by simp [cancel, cleared, clearedAtIzar,
    BuilderPendingPayment.empty]
  have paymentAtAfter : ∀ k,
      paymentAt post (by decide) k = cancel (paymentAt pre (by decide) k) := by
    intro k
    have lists : (post.builderPendingPayments (by decide)).elements.toList[k]? =
        ((pre.builderPendingPayments (by decide)).elements.toList[k]?).map cancel := by
      rw [paymentsAfter, PDef, List.getElem?_map]
    simp only [paymentAt, ← Vector.getElem?_toList, lists]
    cases (pre.builderPendingPayments (by decide)).elements.toList[k]? with
    | none => exact cancelEmpty.symm
    | some payment => rfl
  have kept : ∀ k, paymentAt post (by decide) k = paymentAt pre (by decide) k ∨
      paymentAt post (by decide) k = .empty := by
    intro k
    rw [paymentAtAfter]
    simp only [cancel]
    split
    · exact .inr rfl
    · exact .inl rfl
  have position : parentPaymentPosition post = parentPaymentPosition pre := by
    simp only [parentPaymentPosition, slotPaymentPosition, getCurrentEpoch, getPreviousEpoch,
      slot, header]
    rfl
  have bidSame : (post.latestExecutionPayloadBid (by decide)).builderIndex =
        (pre.latestExecutionPayloadBid (by decide)).builderIndex ∧
      (post.latestExecutionPayloadBid (by decide)).value =
        (pre.latestExecutionPayloadBid (by decide)).value := by
    rw [bid]; exact ⟨rfl, rfl⟩
  have withdrawal : latestBidWithdrawal post (by decide) = latestBidWithdrawal pre (by decide) := by
    simp only [latestBidWithdrawal, bid]
    rfl
  -- The builders keep their balances and take their XMSS keys.
  --
  -- A builder that did not register becomes withdrawable.
  have builderAt : ∀ index : BuilderIndex,
      (post.builders (by decide)).data[index.toNat]? =
        ((pre.builders (by decide)).data[index.toNat]?).map fun builder =>
          let data := (IzarUpgrade.builderKeys pre)[builder.pubkey]?
          let key := data.getD (LegacyKeccak.computeLegacyXmssPubkey builder.pubkey.bytes)
          { builder with
            pubkey := requestPubkey key
            xmssPubkey := key
            withdrawableEpoch := if data.isSome then builder.withdrawableEpoch
              else min builder.withdrawableEpoch (getCurrentEpoch pre) } := by
    intro index
    rw [builders, Array.getElem?_map]
  have balance : ∀ index, builderBalance post (by decide) index =
      builderBalance pre (by decide) index := fun index => by
    simp only [builderBalance, builderAt]
    cases (pre.builders (by decide)).data[index.toNat]? with
    | none => rfl
    | some builder => rfl
  -- Each payment the upgrade clears leaves the payments, and enters the queue at most once.
  have each : ∀ index k (inP : k < P.length),
      owedBy index (addf P[k]).toList + owedBy index [(cancel P[k]).withdrawal] ≤
        owedBy index [P[k].withdrawal] := by
    intro index k inP
    simp only [addf, cancel]
    by_cases c : cleared P[k] = true
    · simp only [c, Bool.true_and, ↓reduceIte]
      split <;> simp [owedBy, BuilderPendingPayment.empty]
    · simp [c, owedBy]
  have lists : ∀ index, owedBy index (P.filterMap addf) +
      owedBy index ((P.map cancel).map (·.withdrawal)) ≤ owedBy index (P.map (·.withdrawal)) :=
    fun index => owedBy_filterMap_add_le (by simp) fun k inXs _ => by
      simpa [List.getElem_map] using each index k inXs
  have totalAfter : ∀ index, pendingBuilderTotal post (by decide) index =
      owedBy index (pre.builderPendingWithdrawals (by decide)).data.toList +
        owedBy index (P.filterMap addf) + owedBy index ((P.map cancel).map (·.withdrawal)) := by
    intro index
    unfold pendingBuilderTotal
    rw [queueAfter, paymentsAfter, owedBy_append]
  have totalBefore : ∀ index, pendingBuilderTotal pre (by decide) index =
      owedBy index (pre.builderPendingWithdrawals (by decide)).data.toList +
        owedBy index (P.map (·.withdrawal)) := by
    intro index
    unfold pendingBuilderTotal
    rw [PDef]
  refine ⟨fun index => ?_, fun index builder found exited => ?_, fun p found => ?_,
    fun k later => ?_, fun early => absurd early (by decide)⟩
  · -- Covered: the debt and the reserve do not grow, and no balance changes.
    rw [balance]
    refine Nat.le_trans ?_ (holds.covered index)
    rw [totalAfter, totalBefore]
    have base := lists index
    by_cases opened : latePaymentOpen post (by decide) = latePaymentOpen pre (by decide)
    · have late : lateBidValue post (by decide) index = lateBidValue pre (by decide) index := by
        simp only [lateBidValue, opened, bidSame.1, bidSame.2]
      omega
    -- The reserve opens only when the upgrade clears the parent payment.
    unfold latePaymentOpen at opened
    rw [position] at opened
    rcases parentAt : parentPaymentPosition pre with _ | parent
    · simp [parentAt] at opened
    rw [parentAt] at opened
    dsimp only at opened
    rw [paymentAtAfter] at opened
    by_cases c : cleared (paymentAt pre (by decide) parent.toNat) = true
    case neg => simp [cancel, c] at opened
    have amount : (paymentAt pre (by decide) parent.toNat).withdrawal.amount ≠ 0 := by
      simp only [cleared, clearedAtIzar, Bool.and_eq_true, bne_iff_ne, ne_eq] at c
      exact c.1
    have closed : lateBidValue pre (by decide) index = 0 := by
      simp [lateBidValue, latePaymentOpen, parentAt, amount]
    have reserved : lateBidValue post (by decide) index =
        owedBy index [latestBidWithdrawal pre (by decide)] := by
      have open' : latePaymentOpen post (by decide) = true := by
        simp [latePaymentOpen, position, parentAt, paymentAtAfter, cancel, c,
          BuilderPendingPayment.empty]
      simp only [lateBidValue, open', and_true, bidSame.1, bidSame.2]
      simp [owedBy, latestBidWithdrawal, bidPayment]
    obtain ⟨weightless, pays⟩ := holds.parentFresh parent parentAt
    have pays := pays.resolve_left amount
    have length : P.length = 2 * preset.SLOTS_PER_EPOCH.toNat := by simp [PDef]
    have inside : parent.toNat < P.length := by
      rw [length]
      refine Nat.lt_of_not_le fun outside => amount ?_
      simp [paymentAt, outside, BuilderPendingPayment.empty]
    have read : paymentAt pre (by decide) parent.toNat = P[parent.toNat] := by
      rw [paymentAt_of_lt (length ▸ inside)]
      simp only [PDef, Vector.getElem_toList]
      rfl
    rw [read] at c weightless pays
    -- Put the parent payment back in the cleared list, then compare position by position.
    have moved := owedBy_set (index := index)
      (withdrawals := (P.map cancel).map (·.withdrawal)) (k := parent.toNat)
      (by simpa using inside) P[parent.toNat].withdrawal
    have gone : ((P.map cancel).map (·.withdrawal))[parent.toNat]'(by simpa using inside) =
        BuilderPendingPayment.empty.withdrawal := by
      simp [cancel, c]
    rw [gone] at moved
    have back : owedBy index (P.filterMap addf) + owedBy index
        (((P.map cancel).map (·.withdrawal)).set parent.toNat P[parent.toNat].withdrawal) ≤
        owedBy index (P.map (·.withdrawal)) := by
      refine owedBy_filterMap_add_le (by simp) fun k inXs inYs => ?_
      simp only [List.getElem_set]
      split
      · rename_i same
        subst same
        -- The parent payment had no weight, so it is not queued.
        have below : ¬ q ≤ P[parent.toNat].weight := by
          rw [weightless]
          exact UInt64.not_le.mpr quorumPos
        have none : addf P[parent.toNat] = none := by
          simp [addf, c, below]
        simp [none, owedBy]
      · simpa [List.getElem_map] using each index k inXs
    rw [closed, reserved, ← pays]
    have empty : owedBy index [BuilderPendingPayment.empty.withdrawal] = 0 := by
      simp [owedBy, BuilderPendingPayment.empty]
    omega
  · -- A withdrawable builder owes nothing in pending payments.
    rw [builderAt] at found
    cases old : (pre.builders (by decide)).data[index.toNat]? with
    | none => simp [old] at found
    | some b =>
      rw [old, Option.map_some, Option.some.injEq] at found
      have contained := (Std.TreeMap.contains_eq_isSome_getElem?
        (t := IzarUpgrade.builderKeys pre) (a := b.pubkey)).symm
      cases reg : (IzarUpgrade.builderKeys pre).contains b.pubkey
      · -- It did not register: each of its payments with an amount is cleared.
        unfold paymentsOwed
        rw [paymentsAfter]
        refine owedBy_eq_zero_of_forall fun w member named => ?_
        obtain ⟨payment', listed, rfl⟩ := List.mem_map.mp member
        obtain ⟨payment, _, rfl⟩ := List.mem_map.mp listed
        by_cases zero : payment.withdrawal.amount = 0
        · simp [cancel]; split <;> simp_all [BuilderPendingPayment.empty]
        · have c : cleared payment = true := by
            simp only [cancel] at named
            split at named
            · assumption
            · rename_i notCleared
              exfalso
              apply notCleared
              simp only [cleared, clearedAtIzar, named, old, reg]
              simp [zero]
          simp [cancel, c, BuilderPendingPayment.empty]
      · simp only [contained, reg, ↓reduceIte] at found
        subst found
        have before := holds.exitedClear index b old exited
        have base := lists index
        unfold paymentsOwed at before ⊢
        rw [paymentsAfter]
        rw [← PDef] at before
        omega
  · -- The parent payment keeps its weight and pays the latest bid, or is cleared.
    rw [position] at found
    rw [paymentAtAfter, withdrawal]
    have fresh := holds.parentFresh p found
    simp only [cancel]
    split
    · exact ⟨rfl, .inl rfl⟩
    · exact fresh
  · rw [paymentAtAfter, holds.laterEmpty k fun parent found => later parent (position ▸ found),
      cancelEmpty]

/-! ## Blocks -/

/-- Take the payment and the requests of a full parent up to the builder exits.

They keep or grow the registry of builders.

They add at most one builder for each builder deposit request that a payload may carry. -/
private theorem builders_size_parentSteps {requests : ExecutionRequests preset fork}
    {settled deposited withdrawn consolidated builderDeposited exited : BeaconState preset fork}
    -- The settlement of the parent payment takes `state` to `settled`.
    (settledOk : settleParentPayment state gloas = .ok settled)
    -- The deposit requests take `settled` to `deposited`.
    (depositsOk : requests.appliedDeposits.toList.foldlM
      (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited)
    -- The withdrawal requests take `deposited` to `withdrawn`.
    (withdrawalsOk : requests.withdrawals.data.toList.foldlM
      (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
      .ok withdrawn)
    -- The consolidation requests take `withdrawn` to `consolidated`.
    (consolidationsOk : requests.consolidations.data.toList.foldlM
      (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
      .ok consolidated)
    -- The builder deposit requests take `consolidated` to `builderDeposited`.
    (buildersOk : (requests.appliedBuilderDeposits gloas).toList.foldlM
      (processBuilderDepositRequest config checks · gloas ·) consolidated = .ok builderDeposited)
    -- The builder exit requests take `builderDeposited` to `exited`.
    (exitsOk : (requests.builderExits gloas).data.toList.foldlM
      (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited) :
    -- The registry of builders does not shrink.
    (state.builders gloas).data.size ≤ (exited.builders gloas).data.size ∧
      -- It grows by at most the limit of builder deposit requests per payload.
      (exited.builders gloas).data.size ≤ (state.builders gloas).data.size +
        preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
  have paid := settleParentPayment_builders settledOk
  -- The requests of validators keep the builder fields.
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  -- Each builder deposit adds at most one builder, and each exit none.
  have grown := foldlM_ok_invariant
    (fun s => (state.builders gloas).data.size ≤ (s.builders gloas).data.size)
    (fun _ _ _ before ok => Nat.le_trans before (processBuilderDepositRequest_buildersGrow ok))
    (Nat.le_of_eq (by rw [frame.builders, paid])) buildersOk
  have deposited := foldlM_ok_le_add_sum (fun s => (s.builders gloas).data.size) (fun _ => 1)
    (fun _ _ _ ok => processBuilderDepositRequest_builders_le ok) buildersOk
  have exited := foldlM_ok_le_add_sum (fun s => (s.builders gloas).data.size) (fun _ => 0)
    (fun _ _ _ ok => Nat.le_of_eq (processBuilderExitRequest_builders_size ok)) exitsOk
  have kept := foldlM_ok_invariant
    (fun s => (state.builders gloas).data.size ≤ (s.builders gloas).data.size)
    (fun _ _ _ before ok => Nat.le_trans before (processBuilderExitRequest_buildersGrow ok))
    grown exitsOk
  -- A payload holds at most its limit of builder deposit requests.
  have few : (requests.appliedBuilderDeposits gloas).size ≤
      preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
    unfold ExecutionRequests.appliedBuilderDeposits
    split
    · exact Nat.zero_le _
    · exact (requests.builderDeposits gloas).bound
  simp only [List.map_const', List.sum_replicate_nat, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
    Array.length_toList] at deposited exited
  rw [frame.builders, paid] at deposited
  exact ⟨kept, Nat.le_trans exited (by omega)⟩

/-- The parent payload keeps or grows the registry of builders.

It adds at most one builder for each builder deposit request that a payload may carry. -/
private theorem builders_size_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size ∧
      (after.builders gloas).data.size ≤ (state.builders gloas).data.size +
        preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, registeredOk, -, rfl⟩
  · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  · have grows := builders_size_parentSteps settledOk depositsOk withdrawalsOk consolidationsOk
      buildersOk exitsOk
    rw [← (builderFrame_parentPqRegistrations registeredOk).builders] at grows
    exact grows

/-- The sync aggregate keeps the builder fields, the slot and the slot of the latest block. -/
theorem builderFrame_processSyncAggregate {during : .altair ≤ fork ∧ fork < .izar}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state during aggregate = .ok after) :
    BuilderFrame state after := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  refine BuilderFrame.foldlM (fun _ member _ ok => ?_) folded
  cases signed : member.2
  · exact builderFrame_decreaseBalance ((applySyncReward_ok_iff_of_unsigned signed).mp ok)
  · obtain ⟨step, rfl⟩ := applySyncReward_ok_of_signed signed ok
    exact (builderFrame_increaseBalance step.raisedOk).trans
      (builderFrame_increaseBalance step.paidOk)

/-- From Gloas, a block runs its parent, header, withdrawal and bid steps, then the rest. -/
theorem processBlock_gloas_steps
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    -- Some states between the steps, and a payload for the withdrawals, describe the block.
    ∃ parented headed withdrawn bidded voted operated, ∃ payload,
      -- The parent payload takes `state` to `parented`.
      Consensus.processParentExecutionPayload config checks state gloas block.body =
        .ok parented ∧
      -- The header takes `parented` to `headed`.
      processBlockHeader parented block = .ok headed ∧
      -- The withdrawals take `headed` to `withdrawn`.
      processWithdrawals headed (Nat.le_trans (by decide) gloas) payload = .ok withdrawn ∧
      -- The bid of the block takes `withdrawn` to `bidded`.
      processExecutionPayloadBid config checks withdrawn gloas
        (block.body.signedExecutionPayloadBid gloas) = .ok bidded ∧
      -- The steps between the bid and the operations keep the builder fields and the two slots.
      BuilderFrame bidded voted ∧
      -- The operations take `voted` to `operated`, with the slot of the parent block.
      processOperations config checks voted block.body state.latestBlockHeader.slot =
        .ok operated ∧
      -- So do the steps after the operations.
      BuilderFrame operated after ∧
      -- The validators after the header are at most those after the block.
      headed.validators.data.size ≤ after.validators.data.size ∧
      -- The number of builders after the header is that after the block.
      (headed.builders gloas).data.size = (after.builders gloas).data.size := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- The execution part runs the withdrawals, then the bid step, which gives its result.
  obtain ⟨execution, -, revealedOk⟩ := run.exists_execution bellatrix
  have withdrawnOk := execution.withdrawnOk (Nat.le_trans (by decide) gloas)
  have biddedOk := execution.bidOk gloas
  have revealedFrame : BuilderFrame execution.result run.input.revealed := by
    obtain ⟨_, revealed⟩ := processRandao_eq revealedOk
    rw [revealed]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Heze drops the vote on the deposit contract.
  have votedFrame : BuilderFrame run.input.revealed run.input.voted ∧
      BlockFrame run.input.revealed run.input.voted := by
    by_cases before : fork < .hegota
    · refine ⟨?_, frame_processEth1Data (run.input.votedOk before)⟩
      obtain ⟨_, _, rest⟩ := processEth1Data_eq (run.input.votedOk before)
      rw [← rest]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [run.input.votedSkipped (Nat.le_of_not_lt before)]
      exact ⟨BuilderFrame.refl _, BlockFrame.refl _⟩
  -- Before Izar the sync aggregate follows the operations; from Izar nothing does.
  have tail : BuilderFrame run.operated run.result ∧ BlockFrame run.operated run.result :=
    run.syncedStep_of (fun s t => BuilderFrame s t ∧ BlockFrame s t)
      (fun s => ⟨BuilderFrame.refl s, BlockFrame.refl s⟩)
      fun _ ok => ⟨builderFrame_processSyncAggregate ok, frame_processSyncAggregate ok⟩
  have syncedFrame := tail.1
  have grows := Nat.le_trans (frame_processWithdrawals withdrawnOk).registryGrows <|
    Nat.le_trans (frame_processExecutionPayloadBid biddedOk).registryGrows <|
    Nat.le_trans (frame_processRandao revealedOk).registryGrows <|
    Nat.le_trans votedFrame.2.registryGrows <|
    Nat.le_trans (frame_processOperations run.operatedOk).registryGrows
      tail.2.registryGrows
  refine ⟨run.input.parented, run.input.headed, execution.withdrawn, execution.result,
    run.input.voted, run.operated, _, run.input.parentedOk gloas, run.input.headedOk,
    withdrawnOk, biddedOk, revealedFrame.trans votedFrame.1, run.operatedOk, syncedFrame, grows,
    ?_⟩
  rw [← processWithdrawals_builders_size (gloas := gloas) withdrawnOk, syncedFrame.builders,
    processOperations_builders gloas run.operatedOk, votedFrame.1.builders, revealedFrame.builders,
    processExecutionPayloadBid_builders gloas biddedOk]

/-- From Gloas, a block keeps or grows the registry of builders.

It adds at most one builder for each builder deposit request that a payload may carry. -/
private theorem builders_size_processBlock (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size ∧
      (after.builders gloas).data.size ≤ (state.builders gloas).data.size +
        preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
  obtain ⟨parented, headed, _, _, _, _, _, parentOk, headedOk, -, -, -, -, -, -, size⟩ :=
    processBlock_gloas_steps gloas computed
  have kept : headed.builders = parented.builders := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    rfl
  rw [← size, kept]
  exact builders_size_processParentExecutionPayload parentOk

/-- From Gloas, a block never shrinks the registry of builders. -/
theorem processBlock_buildersGrow (gloas : .glamsterdam ≤ fork) {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size :=
  (builders_size_processBlock gloas computed).1

/-- The parent payload adds at most one builder per builder deposit request it may carry. -/
theorem processParentExecutionPayload_builders_le {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    (after.builders gloas).data.size ≤
      (state.builders gloas).data.size + preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat :=
  (builders_size_processParentExecutionPayload computed).2

/-- From Gloas, a block adds at most one builder per builder deposit request a payload may carry. -/
theorem processBlock_builders_le (gloas : .glamsterdam ≤ fork) {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    (after.builders gloas).data.size ≤
      (state.builders gloas).data.size + preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat :=
  (builders_size_processBlock gloas computed).2

/-- Before a block, the latest block is older than the slot of the state.

The header of the block requires it, and the payload of the parent keeps both slots. -/
theorem latestBlockHeader_slot_lt_of_processBlockHeader {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork} {parented headed : BeaconState preset fork}
    (parentOk : Consensus.processParentExecutionPayload config checks state gloas block.body =
      .ok parented)
    (headedOk : processBlockHeader parented block = .ok headed) :
    state.latestBlockHeader.slot < state.slot := by
  have inputs := payloadInputs_processParentExecutionPayload parentOk
  obtain ⟨same, newer, -⟩ := processBlockHeader_checks headedOk
  rw [← inputs.slot, ← inputs.latestBlockHeader, ← same]
  exact newer

/-- From Gloas, after the parent payload and the header, the builder debt is settled. -/
theorem BuilderDebtCovered.headed
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The block, the state `parented` after its parent payload and `headed` after its header.
    {block : BeaconBlock preset fork} {parented headed : BeaconState preset fork}
    -- The invariant holds at `state`.
    (holds : BuilderDebtCovered state gloas)
    -- The parent payload of the block takes `state` to `parented`.
    (parentOk : Consensus.processParentExecutionPayload config checks state gloas block.body =
      .ok parented)
    -- The header of the block takes `parented` to `headed`.
    (headedOk : processBlockHeader parented block = .ok headed) :
    -- The form inside a block holds at `headed`.
    BuilderDebtSettled headed gloas ∧
      -- The latest block header of `headed` is at its slot.
      headed.latestBlockHeader.slot = headed.slot ∧
      -- That slot is not the first slot.
      headed.slot ≠ 0 := by
  have older := latestBlockHeader_slot_lt_of_processBlockHeader parentOk headedOk
  obtain ⟨settled, placed⟩ :=
    (holds.processParentExecutionPayload older parentOk).processBlockHeader headedOk
  refine ⟨settled, placed, ?_⟩
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
  show parented.slot ≠ 0
  rw [(payloadInputs_processParentExecutionPayload parentOk).slot]
  intro zero
  rw [zero] at older
  exact absurd older (by simp)

/-- From Gloas, a block as a whole keeps each builder's debt covered. -/
theorem BuilderDebtCovered.processBlock
    -- The payment quorum of the preset is positive.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The block is `block`, and each builder's debt is covered at `state`.
    {block : BeaconBlock preset fork} (holds : BuilderDebtCovered state gloas)
    -- The registry of validators of `after` holds at most 2^40 entries.
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders of `after` holds at most 2^40 entries.
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    -- The block takes `state` to `after`.
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    -- Each builder's debt is covered at `after`.
    BuilderDebtCovered after gloas := by
  -- The transition does not bound the registries, so both bounds of 2^40 entries are assumed.
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, _, parentOk, headedOk,
    withdrawnOk, biddedOk, votedFrame, operatedOk, syncedFrame, grows, size⟩ :=
    processBlock_gloas_steps gloas computed
  -- The parent payload settles the parent payment and weakens the invariant.
  obtain ⟨settled, placed, started⟩ := holds.headed parentOk headedOk
  -- The withdrawals keep the form inside a block, and the bid restores the invariant.
  have withdrawnInputs := payloadInputs_processWithdrawals withdrawnOk
  -- No step shrinks a registry, and 2^40 entries make a withdrawal index name one builder.
  --
  -- The flag `2^40`: Gloas beacon chain specification, §Constants, Index flags.
  have paid := settled.processWithdrawals (Nat.le_trans grows validatorsFit)
    -- With two slots in an epoch, the current epoch is never the far future one.
    (by rw [size]; exact buildersFit) (getCurrentEpoch_ne_farFuture twoSlots headed) withdrawnOk
  have bidInputs := payloadInputs_processExecutionPayloadBid biddedOk
  have bidSlot : bidded.slot = headed.slot := bidInputs.slot.trans withdrawnInputs.slot
  have bidHeader : bidded.latestBlockHeader = headed.latestBlockHeader :=
    bidInputs.latestBlockHeader.trans withdrawnInputs.latestBlockHeader
  have bidHolds := paid.processExecutionPayloadBid positive
    (by rw [withdrawnInputs.latestBlockHeader, withdrawnInputs.slot]; exact placed) biddedOk
  -- The operations then keep it, and so do the steps around them.
  have operatedHolds := (bidHolds.of_frame votedFrame).processOperations positive
    (by rw [votedFrame.headerSlot, votedFrame.slot, bidHeader, bidSlot]; exact placed)
    (by rw [votedFrame.slot, bidSlot]; exact started) operatedOk
  -- The sync aggregate keeps it too.
  exact operatedHolds.of_frame syncedFrame

/-- From Gloas, after a full parent, a block's withdrawals lower each builder's balance. -/
theorem BuilderDebtCovered.processBlock_builderBalance
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork}
    -- The invariant holds at `state`.
    (holds : BuilderDebtCovered state gloas)
    -- The registry of validators holds at most 2^40 entries after the block.
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries after the block.
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    -- The block takes `state` to `after`.
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    -- The withdrawals run on the state after the parent payload and the header of the block.
    ∃ paid headed,
      -- The parent payload takes `state` to `paid`.
      Consensus.processParentExecutionPayload config checks state gloas block.body = .ok paid ∧
      -- The header takes `paid` to `headed`.
      processBlockHeader paid block = .ok headed ∧
      -- From Capella, it holds for each payload, state `withdrawn` and expected withdrawals.
      ∀ (capella : .shapella ≤ fork)
        (payload : Until .glamsterdam fork (ExecutionPayload preset fork))
        (withdrawn : BeaconState preset fork) (expected : ExpectedWithdrawals),
        -- The parent block of `headed` has its payload.
        isParentBlockFull headed gloas = true →
        -- The withdrawals that `headed` expects are `expected`.
        getExpectedWithdrawals headed capella = .ok expected →
        -- The withdrawals take `headed` to `withdrawn`.
        Consensus.processWithdrawals headed capella payload = .ok withdrawn →
        -- It holds for each builder of the registry of `headed`.
        ∀ index : BuilderIndex, index.toNat < (headed.builders gloas).data.size →
          -- The withdrawals lower its balance by what they take, so none falls short.
          builderBalance withdrawn gloas index +
              withdrawnFrom expected.withdrawals (convertBuilderIndexToValidatorIndex index) =
            builderBalance headed gloas index := by
  obtain ⟨parented, headed, _, _, _, _, _, parentOk, headedOk, -, -, -, -, -, grows, size⟩ :=
    processBlock_gloas_steps gloas computed
  obtain ⟨settled, -, -⟩ := holds.headed parentOk headedOk
  refine ⟨parented, headed, parentOk, headedOk,
    fun _ _ _ _ full expectedOk withdrawnOk _ member => ?_⟩
  exact settled.processWithdrawals_builderBalance (Nat.le_trans grows validatorsFit)
    (by rw [size]; exact buildersFit) full expectedOk withdrawnOk member

/-! ## Slots and the state transition

The slots keep the invariant too, under a payment quorum of at least one gwei.
-/

/-- A run of slots never shrinks the registry of validators. -/
theorem processSlots_registryGrows {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) :
    state.validators.data.size ≤ after.validators.data.size := by
  obtain ⟨-, advanced⟩ := processSlots_ok_iff.mp computed
  exact advanceSlots_registryGrows advanced

/-- From Gloas, each valid block keeps each builder's debt covered, with the slots before it. -/
theorem BuilderDebtCovered.stateTransition
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    -- The preset has at least two slots in an epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    -- The invariant holds at `state`.
    (holds : BuilderDebtCovered state gloas)
    -- The registry of validators holds at most 2^40 entries after the block.
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries after the block.
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    -- The slots and the block take `state` to `after`.
    (computed : Consensus.stateTransition config checks engine state signed validateResult =
      .ok after) :
    -- The invariant holds at `after`.
    BuilderDebtCovered after gloas := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact (holds.processSlots positive run.advancedOk).processBlock positive twoSlots validatorsFit
    buildersFit run.block.processedOk

/-- A chain of valid blocks never shrinks the registry of validators. -/
private theorem stateTransitions_registryGrows {validateResult : Bool} :
    ∀ {blocks : List (SignedBeaconBlock preset fork)} {state after : BeaconState preset fork},
      blocks.foldlM (fun state signed =>
        Consensus.stateTransition config checks engine state signed validateResult) state =
          .ok after →
      state.validators.data.size ≤ after.validators.data.size
  | [], _, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact Nat.le_refl _
  | _ :: _, _, _, computed => by
    rw [List.foldlM_cons] at computed
    obtain ⟨_, stepOk, restOk⟩ := bind_ok_iff.mp computed
    obtain ⟨run, rfl⟩ := stateTransition_steps stepOk
    exact Nat.le_trans (Nat.le_trans (processSlots_registryGrows run.advancedOk)
      (frame_processBlock run.block.processedOk).registryGrows)
      (stateTransitions_registryGrows restOk)

/-- From Gloas, a chain of valid blocks never shrinks the registry of builders. -/
theorem stateTransitions_buildersGrow (gloas : .glamsterdam ≤ fork) {validateResult : Bool} :
    ∀ {blocks : List (SignedBeaconBlock preset fork)} {state after : BeaconState preset fork},
      blocks.foldlM (fun state signed =>
        Consensus.stateTransition config checks engine state signed validateResult) state =
          .ok after →
      (state.builders gloas).data.size ≤ (after.builders gloas).data.size
  | [], _, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact Nat.le_refl _
  | _ :: _, _, _, computed => by
    rw [List.foldlM_cons] at computed
    obtain ⟨_, stepOk, restOk⟩ := bind_ok_iff.mp computed
    obtain ⟨run, rfl⟩ := stateTransition_steps stepOk
    have builders := processSlots_builders gloas run.advancedOk
    exact Nat.le_trans
      (by rw [← builders]; exact processBlock_buildersGrow gloas run.block.processedOk)
      (stateTransitions_buildersGrow gloas restOk)

/-- From Gloas, a chain of valid blocks keeps each builder's debt covered. -/
theorem BuilderDebtCovered.stateTransitions
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    -- The preset has at least two slots in an epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {validateResult : Bool} :
    -- The statement holds for each list of blocks and the states before and after the chain.
    ∀ {blocks : List (SignedBeaconBlock preset fork)} {state after : BeaconState preset fork},
      -- The invariant holds at `state`.
      BuilderDebtCovered state gloas →
      -- The registry of validators holds at most 2^40 entries at the end of the chain.
      after.validators.data.size ≤ 2 ^ 40 →
      -- The registry of builders holds at most 2^40 entries at the end of the chain.
      (after.builders gloas).data.size ≤ 2 ^ 40 →
      -- The blocks, each with the slots before it, take `state` to `after`.
      blocks.foldlM (fun state signed =>
        Consensus.stateTransition config checks engine state signed validateResult) state =
          .ok after →
      -- The invariant holds at `after`.
      BuilderDebtCovered after gloas
  | [], _, _, holds, _, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ holds
  | _ :: _, _, _, holds, validatorsFit, buildersFit, computed => by
    rw [List.foldlM_cons] at computed
    obtain ⟨_, stepOk, restOk⟩ := bind_ok_iff.mp computed
    -- The registries after the step bound those of the end of the chain.
    have stepped := holds.stateTransition positive twoSlots
      (Nat.le_trans (stateTransitions_registryGrows restOk) validatorsFit)
      (Nat.le_trans (stateTransitions_buildersGrow gloas restOk) buildersFit) stepOk
    exact BuilderDebtCovered.stateTransitions positive twoSlots stepped validatorsFit buildersFit
      restOk

/-! ## Across the fork upgrades -/

/-- From Gloas, the balance of each builder covers its debt; before Gloas there is nothing to cover.
-/
def ForkedBuilderDebtCovered (forked : ForkedBeaconState preset) : Prop :=
  ∀ gloas : .glamsterdam ≤ forked.fork, BuilderDebtCovered forked.state gloas

/-- The upgrades due at a slot keep each builder's debt covered. -/
theorem ForkedBuilderDebtCovered.processUpgrades (positive : preset.PaymentQuorumPositive)
    {forked after : ForkedBeaconState preset} (holds : ForkedBuilderDebtCovered forked)
    (computed : Consensus.processUpgrades config checks forked = .ok after) :
    ForkedBuilderDebtCovered after :=
  processUpgrades_fromGloas (property := fun _ state gloas => BuilderDebtCovered state gloas)
    builderDebtCovered_upgradeToGloas (fun held upgraded => held.upgradeToHeze upgraded)
    (fun held upgraded => held.upgradeToIzar1880 positive upgraded) holds computed

/-- One upgrade keeps each builder's debt covered. -/
theorem ForkedBuilderDebtCovered.upgradeNext (positive : preset.PaymentQuorumPositive)
    {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : ForkedBuilderDebtCovered pre)
    (computed : Consensus.upgradeNext config checks pre = .ok next) :
    ForkedBuilderDebtCovered next.val :=
  upgradeNext_fromGloas (property := fun _ state gloas => BuilderDebtCovered state gloas)
    builderDebtCovered_upgradeToGloas (fun held upgraded => held.upgradeToHeze upgraded)
    (fun held upgraded => held.upgradeToIzar1880 positive upgraded) holds computed

/-- With a positive quorum, one slot keeps each builder's debt covered, with its upgrades. -/
theorem ForkedBuilderDebtCovered.advanceSlotAcross
    (positive : preset.PaymentQuorumPositive) {forked after : ForkedBeaconState preset}
    (holds : ForkedBuilderDebtCovered forked)
    (computed : Consensus.advanceSlotAcross config checks forked = .ok after) :
    ForkedBuilderDebtCovered after := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  exact ForkedBuilderDebtCovered.processUpgrades positive (forked := ⟨forked.fork, advanced⟩)
    (fun gloas => (holds gloas).advanceSlot positive advancedOk) upgraded

/-- With a positive quorum, slots keep each builder's debt covered, with the upgrades on the way.
-/
theorem ForkedBuilderDebtCovered.advanceSlotsAcross
    (positive : preset.PaymentQuorumPositive) :
    ∀ {count : Nat} {forked after : ForkedBeaconState preset}, ForkedBuilderDebtCovered forked →
      Consensus.advanceSlotsAcross config checks count forked = .ok after →
      ForkedBuilderDebtCovered after := fun holds computed =>
  invariant_of_advanceSlotsAcross ForkedBuilderDebtCovered
    (fun holds ok => holds.advanceSlotAcross positive ok) holds computed

/-- With a positive quorum, a run of slots keeps each builder's debt covered, across forks.

The upgrades on the way keep it too.

So the state before any block of a chain across forks is covered. -/
theorem ForkedBuilderDebtCovered.processSlotsAcross (positive : preset.PaymentQuorumPositive)
    {forked after : ForkedBeaconState preset} {slot : Slot}
    (holds : ForkedBuilderDebtCovered forked)
    (computed : Consensus.processSlotsAcross config checks forked slot = .ok after) :
    ForkedBuilderDebtCovered after :=
  ForkedBuilderDebtCovered.advanceSlotsAcross positive holds
    (processSlotsAcross_ok_iff.mp computed).2

/-- From Gloas, each valid block keeps each builder's debt covered, from a state of any fork. -/
theorem ForkedBuilderDebtCovered.stateTransitionAcross
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    -- The preset has at least two slots in an epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {fork : Base.Fork}
    {engine : ExecutionEngine preset fork} {forked : ForkedBeaconState preset}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    {after : BeaconState preset fork}
    -- The invariant holds at `forked` if its fork is Gloas or later.
    (holds : ForkedBuilderDebtCovered forked)
    -- From Gloas, the registry of validators holds at most 2^40 entries after the block.
    (validatorsFit : .glamsterdam ≤ fork → after.validators.data.size ≤ 2 ^ 40)
    -- From Gloas, the registry of builders holds at most 2^40 entries after the block.
    (buildersFit : ∀ gloas : .glamsterdam ≤ fork, (after.builders gloas).data.size ≤ 2 ^ 40)
    -- The slots, with the upgrades on the way, and the block take `forked` to `after`.
    (computed :
      Consensus.stateTransitionAcross config checks engine forked signed validateResult =
        .ok after) :
    -- The invariant holds at `after` if its fork is Gloas or later.
    ForkedBuilderDebtCovered ⟨fork, after⟩ := by
  obtain ⟨advanced, slotsOk, applied⟩ := stateTransitionAcross_ok computed
  have advancedHolds := holds.processSlotsAcross positive slotsOk
  obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
  have blockOk := run.processedOk
  exact fun gloas => (advancedHolds gloas).processBlock positive twoSlots (validatorsFit gloas)
    (buildersFit gloas) blockOk

end EthLib.Consensus
