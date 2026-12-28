module

public import EthLib.Consensus.Proofs.Transition.EffectiveRise
-- The proof reads private lemmas on the statuses, balances and amounts of the pending deposits.
import all EthLib.Consensus.Proofs.Transition.EffectiveRise
import EthLib.Consensus.Proofs.Transition.EpochPending

/-!
# The credits of the pending deposits that an epoch processes

`rise_pendingDeposits_processed` bounds the credits by the deposits processed.

`balancesFrom` sums the balances that the pass appends.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The balances of a state from position `n` on, summed. -/
def balancesFrom {f : Fork} (n : ℕ) (u : BeaconState preset f) : ℕ :=
  ((u.balances.data.toList.drop n).map (·.toNat)).sum

/-- A first match of an array stays the first match of every array that extends it. -/
private theorem findIdx?_of_extension {α : Type} {u s : Array α} {p : α → Bool} {k : Nat}
    (grows : s.size ≤ u.size) (same : ∀ j < s.size, u[j]? = s[j]?)
    (found : s.findIdx? p = some k) : u.findIdx? p = some k := by
  obtain ⟨lt, hit, earlier⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  have get : ∀ j (lj : j < s.size), u[j]'(Nat.lt_of_lt_of_le lj grows) = s[j] := by
    intro j lj
    have := same j lj
    rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le lj grows), Array.getElem?_eq_getElem lj]
      at this
    exact Option.some.inj this
  refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨Nat.lt_of_lt_of_le lt grows, ?_, fun j lt' => ?_⟩
  · rw [get k lt]; exact hit
  · rw [get j (Nat.lt_trans lt' lt)]; exact earlier j lt'

/-- What the pending deposits keep from the pass's start `s` up to a state `u` of the pass.

`u` keeps the registry of `s`, one balance for each validator and the slot.

A validator that `u` adds is withdrawable only at the far future or after the delay. -/
private def CreatedFrom {f : Fork} (config : Config) (s u : BeaconState preset f) : Prop :=
  BalancesMatch u ∧ s.validators.data.size ≤ u.validators.data.size ∧
    (∀ j < s.validators.data.size, u.validators.data[j]? = s.validators.data[j]?) ∧
    u.slot = s.slot ∧
    ∀ k v, s.validators.data.size ≤ k → u.validators.data[k]? = some v →
      v.withdrawableEpoch = FAR_FUTURE_EPOCH ∨
        v.withdrawableEpoch.toNat =
          (getCurrentEpoch s).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- A deposit whose key the pass's start does not hold reaches no position of the start. -/
private theorem createdFrom_target {f : Fork} {s u : BeaconState preset f}
    (inv : CreatedFrom config s u) {d : PendingDeposit} {k : ℕ}
    (fresh : depositTargetPosition s d.pubkey d.withdrawalCredentials = none)
    (known : depositTargetPosition u d.pubkey d.withdrawalCredentials = some k) :
    s.validators.data.size ≤ k := by
  refine Nat.le_of_not_lt fun inside => ?_
  have first := Array.findIdx?_of_prefix inside inv.2.2.1 known
  unfold depositTargetPosition at fresh
  rw [first] at fresh
  cases fresh

/-- A deposit whose key the pass's start holds reaches it at every state of the pass. -/
private theorem createdFrom_found {f : Fork} {s u : BeaconState preset f}
    (inv : CreatedFrom config s u) {d : PendingDeposit} {j : ℕ}
    (first : depositTargetPosition s d.pubkey d.withdrawalCredentials = some j) :
    depositTargetPosition u d.pubkey d.withdrawalCredentials = some j :=
  findIdx?_of_extension inv.2.1 inv.2.2.1 first

/-- A raise of one balance from position `n` on raises their sum by as much. -/
private theorem balancesFrom_raise {f : Fork} {u w : BeaconState preset f} {n k : ℕ}
    (le : n ≤ k) {balance raised : Gwei} (before : u.balances.data[k]? = some balance)
    (after : w.balances.data[k]? = some raised)
    (others : ∀ i, i ≠ k → w.balances.data[i]? = u.balances.data[i]?) :
    balancesFrom n w + balance.toNat = balancesFrom n u + raised.toNat := by
  unfold balancesFrom
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  have length : k - n < ((u.balances.data.toList.drop n).map (·.toNat)).length := by
    simp only [List.length_map, List.length_drop, Array.length_toList]
    omega
  have eq : (w.balances.data.toList.drop n).map (·.toNat) =
      ((u.balances.data.toList.drop n).map (·.toNat)).set (k - n) raised.toNat := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, List.getElem?_drop, Array.getElem?_toList, List.getElem?_set,
      List.length_map, List.length_drop, Array.length_toList]
    by_cases here : k - n = i
    · subst here
      rw [show n + (k - n) = k by omega, after, before]
      simp only [↓reduceIte, Option.map_some]
      rw [ite_eq_left (by omega)]
    · rw [ite_eq_right here, others _ (by omega)]
  have value : ((u.balances.data.toList.drop n).map (·.toNat))[k - n] = balance.toNat := by
    simp only [List.getElem_map, List.getElem_drop, Array.getElem_toList]
    obtain ⟨_, value⟩ := Array.getElem?_eq_some_iff.mp before
    simp [Nat.add_sub_cancel' le, value]
  have := sum_set_add length raised.toNat
  rw [eq]
  omega

/-- A change of balances before position `n` keeps their sum from `n` on. -/
private theorem balancesFrom_keep {f : Fork} {u w : BeaconState preset f} {n : ℕ}
    (others : ∀ i, n ≤ i → w.balances.data[i]? = u.balances.data[i]?) :
    balancesFrom n w = balancesFrom n u := by
  unfold balancesFrom
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_drop, Array.getElem?_toList]
  rw [others _ (by omega)]

/-- A balance pushed after position `n` adds its amount to their sum from `n` on. -/
private theorem balancesFrom_push {f : Fork} {u w : BeaconState preset f} {n : ℕ}
    (le : n ≤ u.balances.data.size) {amount : Gwei}
    (pushed : w.balances.data = u.balances.data.push amount) :
    balancesFrom n w = balancesFrom n u + amount.toNat := by
  unfold balancesFrom
  rw [pushed, Array.toList_push, List.drop_append_of_le_length (by simpa using le)]
  simp

/-- **The pending deposits credit added positions at most the deposits to keys new at the start.**

Along the pass the registry of the start stays.

Each added validator is withdrawable only at the far future or after the delay. -/
private theorem appliedDeposits_created {f : Fork} {s : BeaconState preset f} :
    ∀ (A : List PendingDeposit) (u w : BeaconState preset f), CreatedFrom config s u →
      A.foldlM (applyPendingDeposit config checks) u = .ok w →
      CreatedFrom config s w ∧
        balancesFrom s.validators.data.size w ≤ balancesFrom s.validators.data.size u +
          pendingAmount (A.filter fun d =>
            depositTargetPosition s d.pubkey d.withdrawalCredentials == none)
  | [], u, w, inv, ok => by
    cases ok
    exact ⟨inv, by simp [pendingAmount]⟩
  | d :: rest, u, w, inv, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨u1, step, ok⟩ := ok
    obtain ⟨matched, grows, same, slot, created⟩ := inv
    have slot1 : u1.slot = s.slot := (frame_applyPendingDeposit step).slot.trans slot
    have matched1 := (applyPendingDeposit_kept step).1 matched
    have one : CreatedFrom config s u1 ∧
        balancesFrom s.validators.data.size u1 ≤ balancesFrom s.validators.data.size u +
          (if (depositTargetPosition s d.pubkey d.withdrawalCredentials == none) = true then
            d.amount.toNat else 0) := by
      cases known : depositTargetPosition u d.pubkey d.withdrawalCredentials with
      | some k =>
        obtain ⟨⟨balance, raised, before, after, value⟩, others⟩ :=
          applyPendingDeposit_known_balances known step
        have validators : u1.validators = u.validators := (applyPendingDeposit_known known step).2
        refine ⟨⟨matched1, by rw [validators]; exact grows,
          fun j lt => by rw [validators]; exact same j lt, slot1,
          fun k v le read => created k v le (by rw [← validators]; exact read)⟩, ?_⟩
        by_cases old : k < s.validators.data.size
        · have kept := balancesFrom_keep (n := s.validators.data.size) (u := u) (w := u1)
            fun i le => others i (by omega)
          omega
        · cases first : depositTargetPosition s d.pubkey d.withdrawalCredentials with
          | some j =>
            have := createdFrom_found ⟨matched, grows, same, slot, created⟩ first
            rw [known, Option.some.injEq] at this
            subst this
            unfold depositTargetPosition at first
            exact absurd (Array.findIdx?_eq_some_iff_getElem.mp first).1 old
          | none =>
            have raise := balancesFrom_raise (n := s.validators.data.size) (Nat.le_of_not_lt old)
              before after others
            simp only [beq_self_eq_true, ↓reduceIte]
            omega
      | none =>
        have fresh : depositTargetPosition s d.pubkey d.withdrawalCredentials = none := by
          cases first : depositTargetPosition s d.pubkey d.withdrawalCredentials with
          | none => rfl
          | some j =>
            have := createdFrom_found ⟨matched, grows, same, slot, created⟩ first
            rw [known] at this
            cases this
        simp only [fresh, beq_self_eq_true, ↓reduceIte]
        rcases applyPendingDeposit_new_arms known step with ⟨rfl, -⟩ |
          ⟨-, -, added, addedOk, arms⟩
        · exact ⟨⟨matched, grows, same, slot, created⟩, Nat.le_add_right _ _⟩
        obtain ⟨x, validators, balances, xWithdrawable⟩ : ∃ x : Validator,
            u1.validators.data = u.validators.data.push x ∧
              u1.balances.data = u.balances.data.push d.amount ∧
              (x.withdrawableEpoch = FAR_FUTURE_EPOCH ∨ x.withdrawableEpoch.toNat =
                (getCurrentEpoch s).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
          have pushed := addValidatorToRegistry_push addedOk matched
          rcases arms with eq | ⟨_, _, _, -, position, read, delayOk, written⟩
          · subst eq
            exact ⟨_, pushed.1, pushed.2, .inl rfl⟩
          · obtain ⟨v, b, -, -⟩ := exitAtOnce_spec addedOk position read written
            refine ⟨_, v, by rw [b]; exact pushed.2, .inr ?_⟩
            have slotAdded : added.slot = s.slot :=
              (addValidatorToRegistry_slot addedOk).trans slot
            have epoch : getCurrentEpoch added = getCurrentEpoch s := by
              simp only [getCurrentEpoch, slotAdded]
            rw [← epoch]
            exact (addChecked_ok_iff.mp delayOk).2
        have small : s.validators.data.size ≤ u.balances.data.size := by
          unfold BalancesMatch at matched; omega
        refine ⟨⟨matched1, ?_, fun j lt => ?_, slot1, fun k v le read => ?_⟩, ?_⟩
        · rw [validators, Array.size_push]; omega
        · rw [validators, Array.getElem?_push, ite_eq_right_iff.mpr (by omega)]
          exact same j lt
        · rw [validators, Array.getElem?_push] at read
          split at read
          · cases read
            exact xWithdrawable
          · exact created k v le read
        · rw [balancesFrom_push small balances]
    obtain ⟨inv1, le1⟩ := one
    obtain ⟨invW, leW⟩ := appliedDeposits_created rest u1 w inv1 ok
    refine ⟨invW, ?_⟩
    simp only [List.filter_cons]
    split
    · rename_i hit
      simp only [hit, ↓reduceIte] at le1
      simp only [pendingAmount, List.map_cons, List.sum_cons] at leW ⊢
      omega
    · rename_i miss
      simp only [miss, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at le1
      omega

/-- Given the delay, the pass charges churn for each deposit it applies to a key new at its start.
-/
private theorem createdFrom_status {f : Fork} {s mid : BeaconState preset f}
    (inv : CreatedFrom config s mid)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {next : Epoch}
    (nextNat : next.toNat = (getCurrentEpoch s).toNat + 1) {d : PendingDeposit}
    (fresh : depositTargetPosition s d.pubkey d.withdrawalCredentials = none)
    {status : Bool × Bool}
    (ok : depositTargetStatus mid next d.pubkey d.withdrawalCredentials = .ok status)
    (applies : (status != (true, false)) = true) : status = (false, false) := by
  cases found : depositTargetPosition mid d.pubkey d.withdrawalCredentials with
  | none =>
    unfold depositTargetStatus at ok
    rw [found] at ok
    cases ok
    rfl
  | some k =>
    obtain ⟨v, read, rfl⟩ := depositTargetStatus_of_found found ok
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have notWithdrawn : decide (v.withdrawableEpoch < next) = false := by
      rw [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, nextNat]
      have := next.toNat_lt
      rcases inv.2.2.2.2 k v (createdFrom_target inv fresh found) read with w | w
      · rw [w, far]; omega
      · omega
    rw [notWithdrawn] at applies ⊢
    cases exiting : decide (v.exitEpoch < FAR_FUTURE_EPOCH)
    · rfl
    · rw [exiting] at applies
      exact absurd applies (by decide)

/-- From Electra, the pending deposits credit at most the limit of validators per epoch.

They credit the validators that do not withdraw at most the churn available. -/
theorem rise_pendingDeposits_processed {f : Fork} {s t : BeaconState preset f}
    -- The pending deposits take `s` to `t`, at a fork from Electra.
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t)
    -- The state `s` has one balance for each validator.
    (matched : BalancesMatch s) :
    -- There are a credit for each position and a set of positions.
    ∃ (credit : ℕ → ℕ) (keys : Finset ℕ),
      -- The set has at most the limit of pending deposits per epoch.
      keys.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
      -- Each position outside the set has a credit of zero.
      (∀ i ∉ keys, credit i = 0) ∧
      -- The balance of each validator of `s` rises by at most its credit.
      (∀ i < s.validators.data.size,
        actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i + credit i) ∧
      -- Some amount `processed` plus the balance left at `t` is at most that at `s` plus the churn.
      ∃ processed : ℕ, (∀ churn : Gwei, depositChurnLimitAtFork config s = .ok churn →
        processed + (t.depositBalanceToConsume electra).toNat ≤
          (s.depositBalanceToConsume electra).toNat + churn.toNat) ∧
      -- The credits of keys withdrawable from the next epoch or later sum to at most `processed`.
      (∀ (U : Finset ℕ), (∀ i ∈ U, ∃ v, s.validators.data[i]? = some v ∧
          ¬ v.withdrawableEpoch < getCurrentEpoch s + 1) →
        ∑ i ∈ U, credit i ≤ processed) ∧
      -- With a positive delay, that sum plus the appended balances is at most `processed`.
      (1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
        ∀ (U : Finset ℕ), (∀ i ∈ U, ∃ v, s.validators.data[i]? = some v ∧
          ¬ v.withdrawableEpoch < getCurrentEpoch s + 1) →
        ∑ i ∈ U, credit i + balancesFrom s.validators.data.size t ≤ processed) := by
  obtain ⟨_, churn, available, _, passPair, added, churned, avail, -, passed, -, balances, -,
    carried⟩ := processPendingDeposits_pass ok
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added avail
  -- The next epoch that the pass reads is the current epoch plus one, with no overflow.
  obtain rfl := UInt64.toNat_inj.mp (added.2.trans (toNat_add_of_lt added.1).symm)
  obtain ⟨read, applied, moved, statuses, facts⟩ := passPendingDeposits_applied passed
  have within := passPendingDeposits_processed_le passed UInt64.zero_le
  have availNat := avail.2
  let tgt (d : PendingDeposit) := depositTargetPosition s d.pubkey d.withdrawalCredentials
  refine ⟨fun i => pendingAmount (applied.filter fun d => tgt d == some i),
    (applied.filterMap tgt).toFinset, ?_, ?_, ?_, ?_⟩
  · refine (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans
      (facts.appliedSublist.length_le.trans ?_))
    have := facts.bounded
    omega
  · intro i absent
    show pendingAmount _ = 0
    have empty : (applied.filter fun d => tgt d == some i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro d member hit
      apply absent
      rw [List.mem_toFinset, List.mem_filterMap]
      exact ⟨d, member, by simpa using hit⟩
    rw [empty]
    rfl
  · intro i inside
    have bound := appliedDeposits_balances applied s passPair.1.state matched (Nat.le_refl _)
      (fun _ _ => rfl) facts.applies i inside
    simpa only [actualBalanceAt, balances] using bound
  · -- The credits to the validators of `U` come from the deposits whose key first sits in `U`.
    let inU (U : Finset ℕ) (d : PendingDeposit) : Bool := match tgt d with
      | some i => decide (i ∈ U)
      | none => false
    have split (U : Finset ℕ) (A : List PendingDeposit) :
        ∑ i ∈ U, pendingAmount (A.filter fun d => tgt d == some i) =
          pendingAmount (A.filter (inU U)) := by
      induction A with
      | nil => simp [pendingAmount]
      | cons d rest ih =>
        have each : ∀ i, pendingAmount ((d :: rest).filter fun d => tgt d == some i) =
            (if tgt d = some i then d.amount.toNat else 0) +
              pendingAmount (rest.filter fun d => tgt d == some i) := by
          intro i
          simp only [List.filter_cons]
          split
          · rename_i hit
            simp only [beq_iff_eq] at hit
            simp [hit, pendingAmount]
          · rename_i miss
            simp only [beq_iff_eq] at miss
            simp [miss]
        rw [Finset.sum_congr rfl (fun i _ => each i), Finset.sum_add_distrib, ih]
        simp only [List.filter_cons]
        cases hd : tgt d with
        | none => simp [inU, hd]
        | some j =>
          simp only [Option.some.injEq, Finset.sum_ite_eq, inU, hd]
          by_cases member : j ∈ U
          · simp [member, pendingAmount]
          · simp [member]
    -- A deposit applied to a validator of `U` reads it as neither exiting nor withdrawn.
    --
    -- So it takes churn.
    have inUStatus (U : Finset ℕ) (hU : ∀ i ∈ U, ∃ v, s.validators.data[i]? = some v ∧
        ¬ v.withdrawableEpoch < getCurrentEpoch s + 1) :
        ∀ p ∈ read.zip statuses, (p.2 != (true, false)) = true → inU U p.1 = true →
          (p.2 == (false, false)) = true := by
      rintro ⟨d, st⟩ member applies inside
      cases hd : tgt d with
      | none => simp [inU, hd] at inside
      | some j =>
        simp only [inU, hd, decide_eq_true_eq] at inside
        obtain ⟨v, readV, notWithdrawn⟩ := hU j inside
        rcases facts.statusStart _ member with start | ⟨-, absent⟩
        · obtain ⟨v', read', rfl⟩ := depositTargetStatus_of_found hd start
          rw [readV, Option.some.injEq] at read'
          subst v'
          simp only [bne_iff_ne, ne_eq] at applies
          simp only [beq_iff_eq]
          simp only [notWithdrawn, decide_false] at applies ⊢
          cases h : decide (v.exitEpoch < FAR_FUTURE_EPOCH)
          · rfl
          · rw [h] at applies
            exact absurd rfl applies
        · rw [show tgt d = depositTargetPosition s d.pubkey d.withdrawalCredentials from rfl,
            absent] at hd
          cases hd
    have used := facts.used
    simp only [UInt64.toNat_zero, Nat.zero_add] at used
    refine ⟨passPair.1.processed.toNat, fun churn' churnedOk => ?_, fun U hU => ?_,
      fun delay U hU => ?_⟩
    · rw [churnedOk] at churned
      cases churned
      have availLe := UInt64.le_iff_toNat_le.mp within
      rw [carried]
      split <;> omega
    · show ∑ i ∈ U, pendingAmount (applied.filter fun d => tgt d == some i) ≤ _
      rw [split, facts.appliedFilter]
      have le := pendingAmount_select_filter_le (t := (· != (true, false)))
        (u := (· == (false, false))) (g := inU U) (read := read) (statuses := statuses)
        (inUStatus U hU)
      omega
    · -- The deposits to keys new at the start credit the added positions, and take churn.
      let fresh (d : PendingDeposit) : Bool := tgt d == none
      have start : CreatedFrom config s s :=
        ⟨matched, Nat.le_refl _, fun _ _ => rfl, rfl, fun k v le read =>
          absurd (Array.getElem?_eq_some_iff.mp read).1 (Nat.not_lt.mpr le)⟩
      obtain ⟨-, createdLe⟩ := appliedDeposits_created applied s passPair.1.state start
        facts.applies
      have empty : balancesFrom s.validators.data.size s = 0 := by
        unfold balancesFrom
        rw [List.drop_eq_nil_of_le (by unfold BalancesMatch at matched; simp [matched])]
        rfl
      have createdT :
          balancesFrom s.validators.data.size t ≤ pendingAmount (applied.filter fresh) := by
        have same : pendingAmount (applied.filter fresh) = pendingAmount (applied.filter fun d =>
            depositTargetPosition s d.pubkey d.withdrawalCredentials == none) := rfl
        unfold balancesFrom at createdLe empty ⊢
        rw [balances]
        omega
      -- The two kinds of deposit are apart, so their amounts add.
      have apart : ∀ A : List PendingDeposit, pendingAmount (A.filter (inU U)) +
          pendingAmount (A.filter fresh) =
            pendingAmount (A.filter fun d => inU U d || fresh d) := by
        intro A
        induction A with
        | nil => rfl
        | cons d rest ih =>
          simp only [List.filter_cons]
          cases hd : tgt d <;> by_cases member : (∃ j, tgt d = some j ∧ j ∈ U) <;>
            simp_all [inU, fresh, pendingAmount] <;> omega
      -- A deposit to a key new at the start that the pass applies takes churn.
      have freshStatus : ∀ p ∈ read.zip statuses, (p.2 != (true, false)) = true →
          fresh p.1 = true → (p.2 == (false, false)) = true := by
        intro p member applies isFresh
        obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem member
        simp only [List.length_zip] at lt
        obtain ⟨mid, midOk, midStatus⟩ := facts.statusesAt i (by omega) (by omega)
        have prefixApplied := appliedDeposits_created (config := config) (checks := checks)
          (s := s) _ s mid start midOk
        simp only [List.getElem_zip] at applies isFresh ⊢
        have st := createdFrom_status prefixApplied.1 delay
          (by rw [toNat_add_of_lt added.1]; rfl) (by simpa [fresh] using isFresh)
          midStatus applies
        rw [st]
        rfl
      have le := pendingAmount_select_filter_le (t := (· != (true, false)))
        (u := (· == (false, false))) (g := fun d => inU U d || fresh d) (read := read)
        (statuses := statuses) (by
          intro p member applies either
          rcases Bool.or_eq_true_iff.mp either with one | two
          · exact inUStatus U hU p member applies one
          · exact freshStatus p member applies two)
      have creditSum : ∑ i ∈ U, pendingAmount (applied.filter fun d => tgt d == some i) =
          pendingAmount (applied.filter (inU U)) := split U applied
      have sum := apart applied
      rw [facts.appliedFilter] at creditSum sum createdT
      show ∑ i ∈ U, pendingAmount (applied.filter fun d => tgt d == some i) + _ ≤ _
      rw [facts.appliedFilter]
      omega

end EthLib.Consensus
