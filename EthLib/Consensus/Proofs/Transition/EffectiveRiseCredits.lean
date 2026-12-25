module

public import EthLib.Consensus.Proofs.Transition.EffectiveRise
-- The private helpers of `effectiveRise_le_pq`, which the variant here reuses unchanged.
--
-- They are its pass of pending deposits, its consolidation gains and the sums of its rises.
import all EthLib.Consensus.Proofs.Transition.EffectiveRise
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.RegistryKept

/-!
# The rise of effective balances over an epoch end, by the credits actually applied

A sibling of `effectiveRise_le_pq`.

It charges the pending deposits that the epoch processes, in place of the churn available.

It charges the consolidations that land on each key, in place of the due stake.

The headline does not read it today; pq-orbit-swarm task 333 is its intended consumer.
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

/-- `rise_pendingDeposits_processed` for the pending deposits stage, at every fork from Electra.

It leaves out the appended balances: at Izar no churn bounds them.

At Izar each deposit adds a validator, so no position of `s` gains anything. -/
theorem rise_pendingDepositsAtFork_processed {f : Fork} {s t : BeaconState preset f}
    -- The pending deposits take `s` to `t`, at a fork from Electra.
    {electra : .pectra ≤ f} (ok : processPendingDepositsAtFork config checks s electra = .ok t)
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
      ∃ processed : ℕ, processed + (t.depositBalanceToConsume electra).toNat ≤
          (s.depositBalanceToConsume electra).toNat +
            ((depositChurnLimitAtFork config s).toOption.getD 0).toNat ∧
      -- The credits of keys withdrawable from the next epoch or later sum to at most `processed`.
      ∀ U : Finset ℕ, (∀ i ∈ U, ∃ v, s.validators.data[i]? = some v ∧
          ¬ v.withdrawableEpoch < getCurrentEpoch s + 1) → ∑ i ∈ U, credit i ≤ processed := by
  unfold processPendingDepositsAtFork at ok
  split at ok
  · have frame := processPendingDepositsIzar_frame ok
    have carry : t.depositBalanceToConsume = s.depositBalanceToConsume := by rw [frame.rest]
    refine ⟨fun _ => 0, ∅, by simp, fun _ _ => rfl, fun i inside => ?_, 0, ?_, fun _ _ => by simp⟩
    · exact Nat.le_of_eq (by simp only [actualBalanceAt, frame.balances i inside, Nat.add_zero])
    · rw [carry]
      omega
  · obtain ⟨churn, -, -, -, -, -, -, churned, -⟩ := pendingDeposits_pass ok
    obtain ⟨credit, keys, card, off, bound, processed, carry, sums, -⟩ :=
      rise_pendingDeposits_processed ok matched
    refine ⟨credit, keys, card, off, bound, processed, ?_, sums⟩
    simpa only [churned, Except.toOption, Option.getD_some] using carry churn churned

/-- From Altair, the steps of an epoch transition up to the pending balances.

Up to the pending balances the steps keep the slot, the queue, the churn left and activity.

They also keep effective balances, credentials and slashes.

They keep assigned exits.

The total active balance reads without error after them, since the slashings read it. -/
private theorem rise_epoch_carry {f : Fork} {c t : BeaconState preset f} (altair : .altair ≤ f)
    (ok : processEpoch config checks c = .ok t) :
    ∃ justified scored rewarded reset before after : BeaconState preset f,
      processJustificationAndFinalization c = .ok justified ∧
      processInactivityUpdates config justified altair = .ok scored ∧
      -- The rewards read the state after the inactivity update, which follows justification.
      processRewardsAndPenalties config scored = .ok rewarded ∧
      -- The registry updates, the slashings and the reset after the rewards only lower balances.
      (∀ i, actualBalanceAt ⟨f, reset⟩ i ≤ actualBalanceAt ⟨f, rewarded⟩ i) ∧
      processPendingBalances config checks reset = .ok before ∧
      -- The pending balances lead to the effective-balance update.
      --
      -- From Gloas, the builder payments also lead to it.
      --
      -- That update gives the registry.
      (∃ paid, EpochStage.Edge config checks .payments before paid ∧
        processEffectiveBalanceUpdates paid = .ok after) ∧ t.validators = after.validators ∧
      reset.slot = c.slot ∧ c.validators.data.size ≤ reset.validators.data.size ∧
      (∀ epoch ≤ activityFixedEpoch c, ∀ i, isActiveAt reset epoch i = isActiveAt c epoch i) ∧
      EffectiveKept c reset ∧ RegistryLifecycle c reset ∧
      WithdrawableKept c reset ∧
      (∃ total, getTotalActiveBalance reset = .ok total) ∧
      (∀ (i : ℕ) (v w : Validator), c.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.slashed = true → w.slashed = true) ∧
      (∀ (i : ℕ) (v : Validator), c.validators.data[i]? = some v → ∃ w,
        reset.validators.data[i]? = some w ∧
          w.withdrawalCredentials = v.withdrawalCredentials ∧
          (.pectra ≤ f → w.maxEffectiveBalance = v.maxEffectiveBalance)) ∧
      (ExitsOrdered c → ExitsOrdered reset) ∧ (BalancesMatch c → BalancesMatch reset) ∧
      (PendingConsolidationInvariant config c → PendingConsolidationInvariant config reset) ∧
      reset.pendingConsolidations = c.pendingConsolidations ∧
      reset.depositBalanceToConsume = c.depositBalanceToConsume ∧
      -- From PQ the attesting sets stay up to the pending balances.
      SetsKept c reset ∧
      -- After the pending balances, no stage writes the deposit balance to consume.
      t.depositBalanceToConsume = before.depositBalanceToConsume := by
  obtain ⟨run⟩ := (processEpoch_trace ok).through_payments
  match run with
  | { justified, justifiedOk := jA, scored, scoredOk := sA, rewarded, rewardedOk := rA,
      registered, registeredOk := gA, slashed, slashedOk := lA, reset, resetOk := eA, deposited,
      depositedOk := dA, consolidated := before, consolidatedOk := cA, paid, paidOk := pA,
      settled := ready, settledOk := between, updated := after, updatedOk := uA,
      laterOk := rest, .. } => ?_
  -- The update of the effective balances follows the payments, as the statement says.
  change EpochTrace _ [] _ _ at between
  cases between
  have jE := EpochStage.action_cases.mp jA
  have sE := EpochStage.action_cases.mp sA
  have rE := EpochStage.action_cases.mp rA
  have gE := EpochStage.action_cases.mp gA
  have lE := EpochStage.action_cases.mp lA
  have eE := EpochStage.action_cases.mp eA
  have dE := EpochStage.action_cases.mp dA
  have cE := EpochStage.action_cases.mp cA
  have pE := EpochStage.action_cases.mp pA
  have uE := EpochStage.action_cases.mp uA
  have jOk : processJustificationAndFinalization c = .ok justified := jE
  have sOk : processInactivityUpdates config justified altair = .ok scored := by
    simpa only [EpochStage.Edge, altair, ↓reduceDIte] using sE
  have rOk : processRewardsAndPenalties config scored = .ok rewarded := rE
  have gOk : processRegistryUpdates config rewarded = .ok registered := gE
  have lOk : processSlashings registered = .ok slashed := lE
  have uOk : processEffectiveBalanceUpdates paid = .ok after := uE
  have paidV : paid.validators = before.validators :=
    pE.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩
  -- The steps after the update keep the registry.
  have last : t.validators = after.validators := (EpochTrace.records (by decide) rest).1
  -- The pending balances.
  have pendingOk : processPendingBalances config checks reset = .ok before := by
    unfold processPendingBalances
    by_cases electra : .pectra ≤ f
    · simp only [electra, ↓reduceDIte]
      have dOk : processPendingDepositsAtFork config checks reset electra = .ok deposited := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
      have cOk : processPendingConsolidations deposited electra = .ok before := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
      exact bind_ok_iff.mpr ⟨_, dOk, cOk⟩
    · simp only [electra, ↓reduceDIte]
      have one : reset = deposited := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
      have two : deposited = before := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
      rw [one, two]
      rfl
  -- What each step before the pending balances keeps.
  have jRec := jE.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have sRec := sE.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have eRec := eE.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have rSame := rE.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩
  have lSame := lE.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩
  have laws := mutatorEpochFrameLaws.toEpochStepLaws (preset := preset) (fork := f)
  have frame : MutatorFrame justified reset :=
    (laws.epochEdge (stage := .inactivity) ⟨nofun, nofun, nofun, nofun⟩ sA).trans <|
    (laws.epochEdge (stage := .rewards) ⟨nofun, nofun, nofun, nofun⟩ rA).trans <|
    (laws.epochEdge (stage := .registry) ⟨nofun, nofun, nofun, nofun⟩ gA).trans <|
    (laws.epochEdge (stage := .slashings) ⟨nofun, nofun, nofun, nofun⟩ lA).trans
      (laws.epochEdge (stage := .eth1Reset) ⟨nofun, nofun, nofun, nofun⟩ eA)
  have growsG : rewarded.validators.data.size ≤ registered.validators.data.size :=
    (frame_processRegistryUpdates gOk).registryGrows
  have sizeR : registered.validators.data.size = reset.validators.data.size := by
    rw [eRec.1, lSame]
  have rewardedV : rewarded.validators = c.validators := by
    rw [rSame, sRec.1, jRec.1]
  have growsReset : c.validators.data.size ≤ reset.validators.data.size := by
    rw [← sizeR, ← rewardedV]; exact growsG
  have keptReset : EffectiveKept c reset :=
    EffectiveKept.trans (effectiveKept_data (by rw [rewardedV]))
      (EffectiveKept.trans (effectiveKept_registry gOk)
        (effectiveKept_data (by rw [eRec.1, lSame])) growsG) (by rw [rewardedV])
  have lifeReset : RegistryLifecycle c reset :=
    (RegistryLifecycle.of_data (by rw [rewardedV])).trans
      (gE.registryLifecycle_atFork.trans
        (RegistryLifecycle.of_data (by rw [eRec.1, lSame])))
  -- A's registry lemma, read across the steps around it, which keep the registry.
  have wdReset : WithdrawableKept c reset := fun i v w found read =>
    withdrawableKept_processRegistryUpdates gOk i v w (by rw [rewardedV]; exact found)
      (by rw [eRec.1, lSame] at read; exact read)
  have slashedReset : ∀ (i : ℕ) (v w : Validator), c.validators.data[i]? = some v →
      reset.validators.data[i]? = some w → v.slashed = true → w.slashed = true :=
    fun i v w found read flag => frame.slashed i v w (by rw [jRec.1]; exact found) read flag
  -- The registry frame keeps the credentials; the other steps keep the registry.
  --
  -- The registry updates keep each stored maximum too.
  have credReset : ∀ (i : ℕ) (v : Validator), c.validators.data[i]? = some v → ∃ w,
      reset.validators.data[i]? = some w ∧ w.withdrawalCredentials = v.withdrawalCredentials ∧
        (.pectra ≤ f → w.maxEffectiveBalance = v.maxEffectiveBalance) := by
    intro i v found
    obtain ⟨w, read, same⟩ :=
      (processRegistryUpdates_kept gOk).1 i v (by rw [rewardedV]; exact found)
    refine ⟨w, by rw [eRec.1, lSame]; exact read, same.2.2.1, fun electra => ?_⟩
    have stored := stored_registryUpdates electra gOk i
    rw [read, rewardedV, found] at stored
    exact Option.some.inj stored
  -- Activity at the reset reads the registry after the epoch, which keeps it.
  have activeReset : ∀ epoch ≤ activityFixedEpoch c, ∀ i,
      isActiveAt reset epoch i = isActiveAt c epoch i := by
    intro epoch le i
    by_cases inside : i < reset.validators.data.size
    · have others : (t.validators.data[i]?).map withoutEffective =
          (reset.validators.data[i]?).map withoutEffective := by
        rw [last, effectiveUpdates_others uOk i, paidV]
        by_cases electra : .pectra ≤ f
        · have dOk : processPendingDepositsAtFork config checks reset electra = .ok deposited := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
          have cOk : processPendingConsolidations deposited electra = .ok before := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
          rw [pendingConsolidations_validators cOk, pendingDeposits_validators dOk i inside]
        · have one : reset = deposited := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
          have two : deposited = before := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
          rw [one, two]
      rw [← isActiveAt_eq_of_others epoch others]
      exact activeKept_processEpoch ok epoch le i
    · have absent : reset.validators.data[i]? = Option.none := Array.getElem?_eq_none (by omega)
      have absent' : c.validators.data[i]? = Option.none := Array.getElem?_eq_none (by omega)
      simp only [isActiveAt, absent, absent', Option.map_none]
  -- The slashings read the total active balance, which the reset reads the same.
  have totalReset : ∃ total, getTotalActiveBalance reset = .ok total := by
    have slotSame : reset.slot = registered.slot :=
      ((laws.epochEdge (stage := .slashings) ⟨nofun, nofun, nofun, nofun⟩ lA).trans
        (laws.epochEdge (stage := .eth1Reset) ⟨nofun, nofun, nofun, nofun⟩ eA)).slot
    -- From PQ the total reads the attesting sets, which the slashings and the reset keep.
    have sets : SetsKept registered reset :=
      (setsKept_epochStage (stage := .slashings) nofun lA).trans
        (setsKept_epochStage (stage := .eth1Reset) nofun eA)
    have same : getTotalActiveBalance reset = getTotalActiveBalance registered := by
      unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance
      rw [show getCurrentEpoch reset = getCurrentEpoch registered by
        simp only [getCurrentEpoch, slotSame]]
      simp only [eRec.1, lSame, sets.getAttestingSet_eq]
    rw [same]
    unfold processSlashings at lOk
    cases h : getTotalActiveBalance registered with
    | error err => simp [h, bind, Except.bind, liftAccessor, Except.mapError] at lOk
    | ok total => exact ⟨total, rfl⟩
  refine ⟨justified, scored, rewarded, reset, before, after, jOk, sOk, rOk, fun i => ?_,
    pendingOk, ⟨paid, pE, uOk⟩, last, ?_, growsReset, activeReset, keptReset, lifeReset, wdReset,
    totalReset, slashedReset,
    credReset, fun h => ?_,
    fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_⟩
  · have one : actualBalanceAt ⟨f, reset⟩ i = actualBalanceAt ⟨f, slashed⟩ i := by
      simp only [actualBalanceAt, eRec.2.1]
    have two := slashings_lower lOk i
    have three : actualBalanceAt ⟨f, registered⟩ i = actualBalanceAt ⟨f, rewarded⟩ i := by
      simp only [actualBalanceAt, processRegistryUpdates_balances gOk]
    omega
  · rw [frame.slot, jRec.2.2.2.2]
  · apply frame.exitsOrdered
    unfold ExitsOrdered at h ⊢
    rw [jRec.1]
    exact h
  · apply frame.balancesMatch
    unfold BalancesMatch at h ⊢
    rw [jRec.1, jRec.2.1]
    exact h
  · exact eE.pendingConsolidationInvariant <| lE.pendingConsolidationInvariant <|
      gE.pendingConsolidationInvariant <| rE.pendingConsolidationInvariant <|
      sE.pendingConsolidationInvariant <| jE.pendingConsolidationInvariant h
  · rw [eE.samePendingQueue nofun, lE.samePendingQueue nofun, gE.samePendingQueue nofun,
      rE.samePendingQueue nofun, sE.samePendingQueue nofun, jE.samePendingQueue nofun]
  · rw [eE.depositCarry nofun, lE.depositCarry nofun, gE.depositCarry nofun,
      rE.depositCarry nofun, sE.depositCarry nofun, jE.depositCarry nofun]
  · exact (setsKept_epochStage (stage := .justification) nofun jA).trans <|
      (setsKept_epochStage (stage := .inactivity) nofun sA).trans <|
      (setsKept_epochStage (stage := .rewards) nofun rA).trans <|
      (setsKept_epochStage (stage := .registry) nofun gA).trans <|
      (setsKept_epochStage (stage := .slashings) nofun lA).trans
        (setsKept_epochStage (stage := .eth1Reset) nofun eA)
  · -- The payments, the update and the stages after it keep the carry.
    have later := rest.transport (fun (first second : BeaconState preset f) =>
        second.depositBalanceToConsume = first.depositBalanceToConsume)
      (fun _ => rfl) (fun one two => Eq.trans two one) fun stage member _ _ ok =>
      (EpochStage.action_cases.mp ok).depositCarry (ne_of_mem_of_not_mem member (by decide))
    rw [later, uE.depositCarry nofun, pE.depositCarry nofun]

/-- From Altair, the slot that ends an epoch, read from its last state. -/
private theorem rise_edge_carry {z z' : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok z')
    (altair : .altair ≤ z.fork)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (pq : .pq ≤ z.fork) :
    ∃ cached justified scored rewarded reset before : BeaconState preset z.fork,
      processSlot z.state = .ok cached ∧
      processJustificationAndFinalization cached = .ok justified ∧
      processInactivityUpdates config justified altair = .ok scored ∧
      -- The rewards read the state after the inactivity update, which follows justification.
      processRewardsAndPenalties config scored = .ok rewarded ∧
      -- The steps after them up to the pending balances only lower balances, and keep the reads.
      (∀ i, actualBalanceAt ⟨z.fork, reset⟩ i ≤ actualBalanceAt ⟨z.fork, rewarded⟩ i) ∧
      processPendingBalances config checks reset = .ok before ∧
      reset.slot = z.state.slot ∧ z.state.validators.data.size ≤ reset.validators.data.size ∧
      (∀ epoch ≤ activityFixedEpoch z.state, ∀ i,
        isActiveAt reset epoch i = isActiveAt z.state epoch i) ∧
      EffectiveKept z.state reset ∧ RegistryLifecycle z.state reset ∧
      WithdrawableKept z.state reset ∧
      (∃ total, getTotalActiveBalance reset = .ok total) ∧
      (∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.slashed = true → w.slashed = true) ∧
      (ExitsOrdered z.state → ExitsOrdered reset) ∧
      (BalancesMatch z.state → BalancesMatch reset) ∧
      (PendingConsolidationInvariant config z.state →
        PendingConsolidationInvariant config reset) ∧
      reset.pendingConsolidations = z.state.pendingConsolidations ∧
      reset.depositBalanceToConsume = z.state.depositBalanceToConsume ∧
      SetsKept z.state reset ∧
      -- The slot leaves the deposit balance to consume of the pending balances.
      (∀ (electra : .pectra ≤ z.fork) (electra' : .pectra ≤ z'.fork),
        (z'.state.depositBalanceToConsume electra').toNat =
          (before.depositBalanceToConsume electra).toNat) ∧
      -- An effective balance after the slot rises only past the upward band.
      --
      -- It rises to at most the balance after the pending balances and the largest value before.
      --
      -- The slot's upgrade gain (`mergeGain`) is added on top.
      ∀ (i : ℕ) (v : Validator), z.state.validators.data[i]? = some v →
        effectiveAt z' i - (Step.slot ok : Step config checks z z').mergeGain i ≤
            v.effectiveBalance.toNat ∨
          (v.effectiveBalance.toNat + preset.upwardBand < actualBalanceAt ⟨z.fork, before⟩ i ∧
            effectiveAt z' i - (Step.slot ok : Step config checks z z').mergeGain i ≤
              actualBalanceAt ⟨z.fork, before⟩ i ∧
            effectiveAt z' i - (Step.slot ok : Step config checks z z').mergeGain i ≤
              (maxEffectiveBalanceAtFork preset z.fork v).toNat) := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  have slotAfter : z'.state.slot = run.next := processUpgrades_slot upgraded
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedOk := run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at cachedOk epochedOk
  obtain ⟨_, epochedOk⟩ | ⟨inside, _⟩ := processEpochIfLastSlot_cases epochedOk
  swap
  · have same := nextSlot_epoch_of_inside run.next_toNat inside
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slotAfter] at next
    omega
  obtain ⟨justified, scored, rewarded, reset, before, after, justifiedOk, scoredOk, rewardedOk,
    lower, pendingOk, ⟨paid, paidEdge, updated⟩, validators, slot, size, active, kept, life, wd,
    total, persist, cred, exits, matched, holds, queue, carry, sets, carryT⟩ :=
    rise_epoch_carry altair epochedOk
  refine ⟨_, justified, scored, rewarded, reset, before, cachedOk, justifiedOk, scoredOk,
    rewardedOk, lower, pendingOk, slot, size, active, kept,
    RegistryLifecycle.trans (RegistryLifecycle.of_data (by rfl)) life,
    wd, total, persist, exits,
    matched, holds, queue,
    carry, SetsKept.trans SetsKept.of_eq sets, fun electra electra' => ?_, fun i v found => ?_⟩
  · obtain rfl := processUpgrades_eq_of_pq (forked := ⟨z.fork, run.result⟩) pq upgraded
    show (run.epoched.depositBalanceToConsume electra').toNat = _
    rw [carryT]
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨w, read, sameKeys, sameMax⟩ := cred i v found
  have insideReset := (Array.getElem?_eq_some_iff.mp read).1
  have readPaid : paid.validators.data[i]? = some w := by
    rw [paidEdge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩,
      pendingBalances_validators pendingOk i insideReset]
    exact read
  have paidBalance : actualBalanceAt ⟨z.fork, paid⟩ i = actualBalanceAt ⟨z.fork, before⟩ i := by
    simp only [actualBalanceAt,
      paidEdge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩]
  have effective : w.effectiveBalance.toNat = v.effectiveBalance.toNat := by
    have one := kept i inside
    simp only [effectiveAt, read, found, Option.map_some, Option.getD_some] at one
    exact one
  -- Off the crossing the upgrades raise no effective balance; at it the gain is charged.
  have upgradedLe : effectiveAt z' i - (Step.slot ok : Step config checks z z').mergeGain i ≤
      effectiveAt ⟨z.fork, run.result⟩ i := by
    by_cases early : z.fork < .izar
    swap
    · -- From Izar no upgrade raises an effective balance.
      exact (Nat.sub_le _ _).trans (processUpgrades_effectiveAt_le upgraded
        (.of_izar_le (Nat.le_of_not_lt early)) i)
    by_cases crossed : Fork.izar ≤ z'.fork
    · simp only [Step.mergeGain, early, crossed, and_self, ↓reduceIte, advancedOk]
      omega
    · exact (Nat.sub_le _ _).trans (balanceDrift_upgrades_upper_of_lt_pq upgraded
        (Nat.lt_trans (Nat.lt_of_not_le crossed) (by decide)) i)
  have endSame : effectiveAt ⟨z.fork, run.result⟩ i =
      effectiveAt ⟨z.fork, after⟩ i := by
    simp only [effectiveAt, validators]
  have capSame : maxEffectiveBalanceAtFork preset z.fork w =
      maxEffectiveBalanceAtFork preset z.fork v := by
    unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance hasCompoundingWithdrawalCredential
    rw [sameKeys]
    split
    · rename_i izar
      exact sameMax (Nat.le_trans (by decide) izar)
    · rfl
  rw [← effective, ← capSame]
  rcases rise_update updated readPaid with low | ⟨crossed, belowBalance, belowCap⟩
  · exact .inl (by omega)
  · rw [paidBalance] at crossed belowBalance
    exact .inr ⟨crossed, by omega, by omega⟩

/-- From PQ, the effective balances of validators in `keys` rise by at most the gain.

The deposits that the epoch processes and the consolidations that land on each key are charged.

It is `effectiveRise_le_pq` with two transfers read differently.

The pending deposits count what the epoch processes, `processed`.

With the churn carried to the next epoch, that is at most the carry and the churn of `P`.

The churn available is not counted.

Each key's rise is taken less `landedFrom`, the effective balance that can land on it.

Those sources are queued at `R`, unslashed there, and withdrawable by the next epoch.

A source slashed or queued later is not counted: the proof shows it lands nothing there.
-/
theorem effectiveRise_le_pq_credits
  -- The epoch starts at `R`, right after its epoch transition.
  --
  -- One branch leads from `R` to the call's state `P`, inside the epoch.
  --
  -- Another leads from `R` to `y` in the next epoch.
  {g R P y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (tailP : Run config checks R P) (tailS : Run config checks R y) (caps : CapOrder preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (bands : preset.IncrementWithinUpwardBand)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The hysteresis holds at `R`.
    --
    -- The registry at `y` is within its limit.
    (hysteresis : Hysteresis R.state) (within : y.state.RegistryWithinLimit)
    -- The fork at `P` is Altair or later.
    (altair : .altair ≤ P.fork)
    -- From PQ the attesting sets stay well formed, and the upgrade delays fit.
    (lookahead : .pq ≤ R.fork →
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delays : .izar ≤ R.fork → config.UpgradeDelayFits) (pq : .pq ≤ R.fork)
    -- The largest cap of Electra is at most that of Izar.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    -- The branch of `y` leaves the epoch at one slot, from its last state `z` in the epoch.
    {z z' : ForkedBeaconState preset} (toZ : Run config checks R z)
    (edge : advanceSlotAcross config checks z = .ok z') (fromZ' : Run config checks z' y)
    (split : tailS = (toZ.snoc (Step.slot edge)).append fromZ')
    (zEpochN : (getCurrentEpoch z.state).toNat = (getCurrentEpoch R.state).toNat)
    (z'EpochN : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    -- The premises read a block count `n` through the debited set and the sync amounts.
    {n : ℕ} (debitedKeys : Finset ValidatorIndex)
    -- The rises of the validators in `keys` are summed.
    --
    -- From PQ `scale` bounds their orbit factors, and `attesterScale` those of every attester.
    (keys : Finset ℕ) {scale attesterScale : ℕ → ℕ}
    -- The epoch end scales the flag deltas of the previous epoch's orbit by `C / K`.
    --
    -- `C` is the orbit's candidate count and `K` its size.
    (orbit : ∀ (pq : .pq ≤ P.fork) set,
      getAttestingSet P.state pq (getPreviousEpoch P.state) = .ok set →
      ∀ i ∈ keys, UInt64.ofNat i ∈ set.orbit.data →
        set.orbitCandidateCount.toNat ≤ scale i * set.orbit.data.size)
    -- A block scales an orbit attester's base reward by `C / K` of the attestation's target epoch.
    (attesters : ∀ (pq : .pq ≤ P.fork) e set,
      (e = getPreviousEpoch P.state ∨ e = getCurrentEpoch P.state) →
      getAttestingSet P.state pq e = .ok set → ∀ i, UInt64.ofNat i ∈ set.orbit.data →
        set.orbitCandidateCount.toNat ≤ attesterScale i * set.orbit.data.size) :
    -- Every read is at `P`.
    let state := P.state
    let epoch := getCurrentEpoch state
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let slots := preset.SLOTS_PER_EPOCH.toNat
    let p := parameters preset P.fork
    let positions := Finset.range state.validators.data.size
    let validator (i : ℕ) := state.validators.data[i]?
    let effective (i : ℕ) := balanceAt state i
    let actual (i : ℕ) := ((state.balances.data[i]?).map (·.toNat)).getD 0
    let cap (i : ℕ) :=
      ((validator i).map fun v => (maxEffectiveBalanceAtFork preset P.fork v).toNat).getD 0
    -- The fork's largest cap: from Izar, `MAX_EFFECTIVE_BALANCE_IZAR`.
    let capMax := (capMaxAt preset P.fork).toNat
    let current (i : ℕ) := isActiveAt state epoch i
    let upcoming (i : ℕ) := isActiveAt state (epoch + 1) i
    let before (i : ℕ) := isActiveAt state (getPreviousEpoch state) i
    let recent (i : ℕ) := before i || current i
    let slashed (i : ℕ) := ((validator i).map (·.slashed)).getD false
    let totalGwei := (getTotalActiveBalance state).toOption.getD 0
    let total := totalGwei.toNat
    -- The base reward reads the total of the base reward curve: from PQ, all active stake.
    let baseTotal := (getBaseRewardTotal config state).toOption.getD 0
    let base (i : ℕ) := ((getBaseReward state baseTotal (UInt64.ofNat i)).toOption.getD 0).toNat
    let num := max 1 ((∑ i ∈ positions with before i, effective i) / inc)
    let den := max 1 (total / inc)
    -- The weights of the fork's flags: from PQ they sum to 56, not 54.
    let flagWeight := if .pq ≤ P.fork then
        ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flag =>
          (participationFlagWeight P.fork flag).toNat).sum
      else (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum
    -- From PQ the orbit factors, at least one.
    let flagFactor (i : ℕ) := if .pq ≤ P.fork then max 1 (scale i) else 1
    let attesterFactor (i : ℕ) := if .pq ≤ P.fork then max 1 (attesterScale i) else 1
    let seatReward := if .altair ≤ P.fork then ((syncParticipantReward state).toOption.getD 0).toNat
      else 0
    let seats (i : ℕ) := if altair : .altair ≤ P.fork ∧ P.fork < .izar then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    let sync (i : ℕ) := seats i * seatReward
    let depositChurn := ((depositChurnLimitAtFork config state).toOption.getD 0).toNat
    -- From PQ a flag pays `b * w * P / (N * 64)`, with `N` the previous attesting set's balance.
    --
    -- That set holds every participant, so `P / N` is at most one.
    --
    -- The orbit scales the flag deltas of its members.
    let credit (i : ℕ) :=
      (if .altair ≤ P.fork then
         (if .pq ≤ P.fork then base i * flagFactor i * flagWeight / WEIGHT_DENOMINATOR.toNat
          else base i * flagWeight * num / (WEIGHT_DENOMINATOR.toNat * den))
       else 3 * (base i * max num den / den) + base i) + slots * sync i
    let syncProposer := if .altair ≤ P.fork then
        slots * preset.SYNC_COMMITTEE_SIZE.toNat *
          ((syncProposerReward (UInt64.ofNat seatReward)).toOption.getD 0).toNat
      else 0
    -- From PQ a proposer's reward reads each orbit attester's scaled base reward.
    let proposerCredit := (∑ i ∈ positions with recent i, base i * attesterFactor i) + syncProposer
    let whistleblower := (∑ i ∈ positions with (validator i).any (fun v =>
        v.activationEpoch ≤ epoch && epoch < v.withdrawableEpoch), effective i) /
      p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
    let due := if electra : .pectra ≤ P.fork then
        (state.pendingConsolidations electra).data.toList.filter fun c =>
          ((validator c.sourceIndex.toNat).map fun v =>
            v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
      else []
    -- The consolidations queued at `R` that can land on a key, at the effective balances of `P`.
    let landedFrom (i : ℕ) := if electraR : .pectra ≤ R.fork then
        (((R.state.pendingConsolidations electraR).data.toList.filter fun c =>
          decide (c.targetIndex.toNat = i) &&
            (R.state.validators.data[c.sourceIndex.toNat]?).any fun v =>
              !v.slashed && decide (v.withdrawableEpoch ≤ getCurrentEpoch R.state + 1)).map
          fun c => effective c.sourceIndex.toNat).sum
      else 0
    let proposers := if .altair ≤ P.fork then slots else 2 * slots
    let depositRecipients := if .pectra ≤ P.fork then preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
      else slots * preset.MAX_DEPOSITS.toNat
    let recipients := (if .pectra ≤ P.fork then depositRecipients else 0) + due.length + proposers
    let debited := ((if .shapella ≤ P.fork then preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat else 0) +
      (if .pectra ≤ P.fork then preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat else 0)) * n
    -- The epoch also transfers balance to other validators, to a bounded number of recipients.
    --
    -- From Electra they are churn-limited deposits and due consolidations.
    --
    -- They are also proposer credits and whistleblower rewards.
    --
    -- Each recipient adds at most the upward band.
    --
    -- From Electra a block deposit only queues, so it credits no balance inside the epoch.
    --
    -- Before Electra a block deposit credits a balance, so its recipient may rise to the cap.
    let depositGain := if .pectra ≤ P.fork then 0 else depositRecipients * capMax
    let slashBack (i : ℕ) :=
      if slashed i then effective i / p.MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0
    let syncP (i : ℕ) := n * sync i
    let creditMax := positions.sup fun i => if upcoming i then credit i else 0
    -- A validator below its cap rises only past the upward band, and by at most its balance.
    --
    -- The branch and the epoch transition bound that balance.
    let crossing := ∑ i ∈ positions with upcoming i,
      if effective i < cap i then
        (let top := actual i + slashBack i + syncP i + credit i
         if effective i + preset.upwardBand < top then top - effective i else 0)
      -- A validator at its cap rises only after a conversion, and then by at most its credits.
      --
      -- A conversion is a change of credentials.
      else (if preset.upwardBand < credit i then credit i else 0)
    let headroom := ∑ i ∈ positions with upcoming i, (capMax - effective i)
    -- Take a set of debited validators, at most the payload limits per block.
    debitedKeys.card ≤ debited →
    -- Off that set, a riser's balance at `R` exceeds that at `P` by at most two amounts.
    --
    -- They are its slashing and sync amounts.
    (∀ v, v ∉ debitedKeys → upcoming v.toNat → actualBalanceAt R v.toNat ≤
      actualBalanceAt P v.toNat + slashBack v.toNat + syncP v.toNat) →
    ∃ processed : ℕ,
      (∀ (electra : .pectra ≤ P.fork) (electraY : .pectra ≤ y.fork),
        processed + (y.state.depositBalanceToConsume electraY).toNat ≤
          (state.depositBalanceToConsume electra).toNat + depositChurn) ∧
      ∑ i ∈ positions with upcoming i ∧ i ∈ keys,
          ((effectiveAt y i - effective i) - landedFrom i) ≤
        min headroom (crossing + (recipients + debited) * preset.upwardBand +
          debited * creditMax + (processed + proposerCredit + whistleblower) + depositGain)
  := by
  have hPR : P.fork = R.fork := Run.fork_eq_of_same_epoch tailP callEpoch
  obtain ⟨fR, r⟩ := R
  obtain ⟨F, q⟩ := P
  dsimp only at hPR
  subst fR
  intro state epoch inc slots p positions validator effective actual cap capMax current upcoming
    before recent slashed totalGwei total baseTotal base num den flagWeight flagFactor
    attesterFactor seatReward seats sync depositChurn credit syncProposer proposerCredit
    whistleblower due landedFrom
    proposers depositRecipients recipients debited depositGain slashBack syncP creditMax
    crossing headroom debitedCard offDebited
  have zEpoch := UInt64.toNat_inj.mp zEpochN
  have z'Epoch := UInt64.toNat_inj.mp (z'EpochN.trans next.symm)
  -- The slot that leaves the epoch is one step of the branch, so its upgrade gain is charged.
  have edgeGain : ∀ i, (Step.slot edge : Step config checks z z').mergeGain i ≤
      tailS.mergeGain i := fun i => by
    rw [split, Run.mergeGain_append, Run.mergeGain]
    omega
  have zFork : z.fork = F := Run.fork_eq_of_same_epoch toZ zEpoch
  obtain ⟨fZ, zs⟩ := z
  dsimp only at zFork
  subst fZ
  -- The registries of `R` and of `z` are within the limit, since the registry of `y` is.
  have withinR : r.RegistryWithinLimit :=
    Nat.le_trans (registryGrows_of_chainSteps tailS.chainSteps) within
  have withinZ : zs.RegistryWithinLimit :=
    Nat.le_trans
      (registryGrows_of_chainSteps ((Run.nil.snoc (.slot edge)).append fromZ').chainSteps) within
  -- The epoch `e` of the branches, and the next one.
  obtain ⟨e, he⟩ : ∃ e, getCurrentEpoch r = e := ⟨_, rfl⟩
  have epochP : getCurrentEpoch q = e := callEpoch.trans he
  have epochZ : getCurrentEpoch zs = e := zEpoch.trans he
  have nextR : (getCurrentEpoch y.state).toNat = e.toNat + 1 := by rw [← he]; exact next
  have small := (getCurrentEpoch y.state).toNat_lt
  have nextNat : (e + 1).toNat = e.toNat + 1 := by
    rw [UInt64.toNat_add]
    simp only [UInt64.toNat_one]
    omega
  have fixedNext : e + 1 ≤ activityFixedEpoch r := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, nextNat, he]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have fixedNow : e ≤ activityFixedEpoch r := he ▸ getCurrentEpoch_le_activityFixedEpoch r
  have fixedBefore : getPreviousEpoch r ≤ activityFixedEpoch r :=
    UInt64.le_trans (getPreviousEpoch_le r) (getCurrentEpoch_le_activityFixedEpoch r)
  -- What the states of the epoch keep from `R`.
  --
  -- Each is elaborated without an expected type, so that the runs fix the states.
  have activeP : ActiveKept (activityFixedEpoch r) r q := by
    by_cases early : F < .izar
    · have kept := activeKept_of_chainSteps_of_beforePq tailP.chainSteps early
      exact kept
    · have kept := activeKept_of_chainSteps_of_pq tailP.chainSteps (Nat.le_of_not_lt early)
      exact kept
  have activeZ : ActiveKept (activityFixedEpoch r) r zs := by
    by_cases early : F < .izar
    · have kept := activeKept_of_chainSteps_of_beforePq toZ.chainSteps early
      exact kept
    · have kept := activeKept_of_chainSteps_of_pq toZ.chainSteps (Nat.le_of_not_lt early)
      exact kept
  have lifeP : RegistryLifecycle r q := by
    by_cases early : F < .izar
    · have life := tailP.registryLifecycle early
      exact life
    · have life := tailP.registryLifecycle_of_pq (Nat.le_of_not_lt early)
      exact life
  have keptP : EffectiveKept r q := tailP.effectiveKept_of_same_epoch callEpoch
  have keptZ : EffectiveKept r zs := toZ.effectiveKept_of_same_epoch zEpoch
  have growsP := registryGrows_of_chainSteps tailP.chainSteps
  have growsZ := registryGrows_of_chainSteps toZ.chainSteps
  have keysP := (validatorKeys_prefix_and_distinct_of_chainSteps tailP.chainSteps (.refl _)).1
  have keysZ := (validatorKeys_prefix_and_distinct_of_chainSteps toZ.chainSteps (.refl _)).1
  have committeeP := Run.currentSyncCommittee_eq_of_same_epoch tailP callEpoch
  have committeeZ := Run.currentSyncCommittee_eq_of_same_epoch toZ zEpoch
  -- The reachable invariants.
  have histZ := history.append toZ
  have histP := history.append tailP
  have invG : Invariant g.state := genesis.invariant
  have invR := Run.invariant invG history
  have invZ := Run.invariant invG histZ
  have invP := Run.invariant invG histP
  -- From PQ the invariant needs the upgrade delays to fit.
  have holdsZ : PendingConsolidationInvariant config zs := fun electra =>
    histZ.pendingConsolidation_invariant genesis electra withdrawDelay delays
  have holdsP : PendingConsolidationInvariant config q := fun electra =>
    histP.pendingConsolidation_invariant genesis electra withdrawDelay delays
  have holdsR : PendingConsolidationInvariant config r := fun electra =>
    history.pendingConsolidation_invariant genesis electra withdrawDelay delays
  -- The slashes, exits, withdrawal epochs and queues inside the epoch.
  have reachable : ∀ {w : ForkedBeaconState preset}, Run config checks ⟨F, r⟩ w →
      w.fork = F → PendingConsolidationInvariant config w.state :=
    fun pre same electra =>
      (history.append pre).pendingConsolidation_invariant genesis electra withdrawDelay
        (fun izar => delays (show Fork.izar ≤ F by rw [← same]; exact izar))
  have queueP := run_queueFrom tailP altair callEpoch withdrawDelay reachable
  have queueZ := run_queueFrom toZ altair zEpoch withdrawDelay reachable
  -- The attesting sets of every state of the run are well formed.
  have wellFormedOf : ∀ {w : ForkedBeaconState preset}, Run config checks g w → w.fork = F →
      AttestingSetsWellFormed w.state := fun run same => by
    by_cases early : F < .pq
    · exact .of_lt (by rw [same]; exact early) _
    · exact run.attestingSetsWellFormed (lookahead (Nat.le_of_not_lt early))
        (.of_lt (by rw [genesis.phase0]; decide) _)
  have wfR : AttestingSetsWellFormed r := wellFormedOf history rfl
  have wfZ : AttestingSetsWellFormed zs := wellFormedOf histZ rfl
  -- Before PQ no attesting set is read.
  have wdP := Run.withdrawableKept_of_same_epoch tailP callEpoch invR.balancesMatch
  have wdZ := Run.withdrawableKept_of_same_epoch toZ zEpoch invR.balancesMatch
  -- The slot that ends the epoch.
  have nextZ : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch zs).toNat + 1 := by
    rw [z'Epoch, epochZ]; exact nextR
  obtain ⟨cached, justified, scored, rewarded, reset, beforeState, cachedOk, justifiedOk,
    scoredOk, rewardedOk, lower, pendingOk, resetSlot, resetSize, resetActive, resetKept,
    resetLife, resetWd, resetTotal, resetSlashed, resetExits, resetMatch, resetHolds, resetQueue,
    resetCarry, resetSets, carryZ', updateBound⟩ :=
    rise_edge_carry edge altair nextZ pq
  -- The sums of effective balances active in an epoch up to the fixed one read the same.
  have sumPR : ∀ ep ≤ activityFixedEpoch r,
      ∑ i ∈ (Finset.range q.validators.data.size).filter (fun i => isActiveAt q ep i = true),
        ((q.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ∑ i ∈ (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true),
        ((r.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 :=
    fun ep le => activeSum_eq (fun i => activeP ep le i) keptP growsP
  have sumZR : ∀ ep ≤ activityFixedEpoch r,
      ∑ i ∈ (Finset.range zs.validators.data.size).filter (fun i => isActiveAt zs ep i = true),
        ((zs.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ∑ i ∈ (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true),
        ((r.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 :=
    fun ep le => activeSum_eq (fun i => activeZ ep le i) keptZ growsZ
  have prevP : getPreviousEpoch q = getPreviousEpoch r := by
    unfold getPreviousEpoch; rw [epochP, he]
  have prevZ : getPreviousEpoch zs = getPreviousEpoch r := by
    unfold getPreviousEpoch; rw [epochZ, he]
  -- The states of the epoch read the total of `R`, errors included.
  have totalPR : getTotalActiveBalance q = getTotalActiveBalance r :=
    tailP.totalActive_of_same_epoch callEpoch wfR.inRange
  have totalZR : getTotalActiveBalance zs = getTotalActiveBalance r :=
    toZ.totalActive_of_same_epoch zEpoch wfR.inRange
  have resetEpoch : getCurrentEpoch reset = e := by
    rw [← epochZ]; simp only [getCurrentEpoch, resetSlot]
  -- Up to the reset, the epoch transition keeps activity, effective balances and attesting sets.
  have totalResetZ : getTotalActiveBalance reset = getTotalActiveBalance zs :=
    DirectSafety.total_active_congr_atFork
      (fun ep le i => by
        have same :=
          resetActive ep (UInt64.le_trans le (getCurrentEpoch_le_activityFixedEpoch zs)) i
        simp only [isActiveAt] at same
        simpa only [isActiveAtFork, isActiveValidatorAtFork] using same)
      (resetEpoch.trans epochZ.symm) resetKept (fun _ pq' => resetSets.getAttestingSet_eq pq' _)
      wfZ.inRange (AttestingSetsInRange.of_kept resetSets resetSize wfZ.inRange)
  -- The slashings at the epoch end read the total, so the total read succeeds.
  obtain ⟨sum, totalOk⟩ : ∃ sum, getTotalActiveBalance q = .ok sum := by
    rw [totalPR, ← totalZR, ← totalResetZ]
    exact resetTotal
  have totalGweiEq : totalGwei = sum := by simp only [totalGwei, state, totalOk]; rfl
  -- The states of the epoch read the base reward total of `P`, errors included.
  have baseTotalZP : getBaseRewardTotal config zs = getBaseRewardTotal config q :=
    (toZ.baseRewardTotal_of_same_epoch zEpoch).trans
      (tailP.baseRewardTotal_of_same_epoch callEpoch).symm
  have numR : num = max 1
      ((∑ i ∈ (Finset.range r.validators.data.size).filter
        (fun i => isActiveAt r (getPreviousEpoch r) i = true),
        ((r.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) / inc) := by
    rw [← sumPR _ fixedBefore]
    simp only [num, positions, before, effective, balanceAt, state, prevP]
  -- The positions active in an epoch up to the fixed one are the same at `R`, `P` and `z`.
  have filterP : ∀ ep ≤ activityFixedEpoch r,
      (Finset.range q.validators.data.size).filter (fun i => isActiveAt q ep i = true) =
        (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true) :=
    fun ep le => activeFilter_eq (fun i => activeP ep le i) growsP
  have filterZ : ∀ ep ≤ activityFixedEpoch r,
      (Finset.range zs.validators.data.size).filter (fun i => isActiveAt zs ep i = true) =
        (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true) :=
    fun ep le => activeFilter_eq (fun i => activeZ ep le i) growsZ
  -- The effective balances of the old positions read the same at `R`, `P` and `z`.
  have effPR : ∀ i < r.validators.data.size, effective i = effectiveAt ⟨F, r⟩ i :=
    fun i inside => keptP i inside
  have effZR : ∀ i < r.validators.data.size, effectiveAt ⟨F, zs⟩ i = effectiveAt ⟨F, r⟩ i :=
    fun i inside => keptZ i inside
  -- The state that the rewards read is the last state of the epoch, after justification.
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  have justifiedSame :=
    (show EpochStage.Edge config checks .justification cached justified from justifiedOk).records
      ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have Jvalidators : justified.validators = zs.validators := by rw [justifiedSame.1, cachedEq]
  have withinJ : justified.RegistryWithinLimit :=
    (congrArg (·.data.size) Jvalidators).trans_le withinZ
  have Jbalances : justified.balances = zs.balances := by rw [justifiedSame.2.1, cachedEq]
  have JEpoch : getCurrentEpoch justified = e := by
    rw [← epochZ]; simp only [getCurrentEpoch, justifiedSame.2.2.2.2, cachedEq]
  have JPrev : getPreviousEpoch justified = getPreviousEpoch r := by
    unfold getPreviousEpoch; rw [JEpoch, he]
  have sumJ : ∀ ep,
      ∑ i ∈ (Finset.range justified.validators.data.size).filter
          (fun i => isActiveAt justified ep i = true),
        ((justified.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ∑ i ∈ (Finset.range zs.validators.data.size).filter (fun i => isActiveAt zs ep i = true),
        ((zs.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 := by
    intro ep
    have same : ∀ i, isActiveAt justified ep i = isActiveAt zs ep i := fun i => by
      simp only [isActiveAt, Jvalidators]
    simp only [same, Jvalidators]
  have numJ : max 1 ((∑ i ∈ (Finset.range justified.validators.data.size).filter
      (fun i => isActiveAt justified (getPreviousEpoch justified) i = true),
      ((justified.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) / inc) = num := by
    rw [sumJ, JPrev, sumZR _ fixedBefore, numR]
  -- The rewards credit each old position at most its flag credit.
  obtain ⟨flagP, flagEq⟩ : ∃ fl : ℕ → ℕ, ∀ i, fl i = (if .altair ≤ F then
      (if .pq ≤ F then base i * flagFactor i * flagWeight / WEIGHT_DENOMINATOR.toNat
       else base i * flagWeight * num / (WEIGHT_DENOMINATOR.toNat * den))
      else 3 * (base i * max num den / den) + base i) := ⟨_, fun _ => rfl⟩
  have creditEq : ∀ i, credit i = flagP i + slots * sync i := by
    intro i; rw [flagEq]
  have effJ : ∀ i < r.validators.data.size,
      ((justified.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 = effective i := by
    intro i inside
    rw [effPR i inside, ← effZR i inside]
    simp only [effectiveAt, Jvalidators]
  have balJ : ∀ i, ((justified.balances.data[i]?).map (·.toNat)).getD 0 =
      actualBalanceAt ⟨F, zs⟩ i := by
    intro i
    simp only [actualBalanceAt, Jbalances]
  -- Justification keeps the attesting sets of the slot's cache, which keeps those of `z`.
  have setsJ : SetsKept zs justified := by
    have cachedSets : SetsKept zs cached := by rw [cachedEq]; exact SetsKept.of_eq
    exact cachedSets.trans (setsKept_processJustificationAndFinalization justifiedOk)
  -- A base reward read at the epoch end is the one read at `P`.
  have totalJZ : getTotalActiveBalance justified = getTotalActiveBalance zs := by
    unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance
    rw [show getCurrentEpoch justified = getCurrentEpoch zs by rw [JEpoch, epochZ]]
    simp only [Jvalidators, setsJ.getAttestingSet_eq]
  have baseTotalJ : getBaseRewardTotal config justified = getBaseRewardTotal config q :=
    (getBaseRewardTotal_congr_of_kept (JEpoch.trans epochZ.symm)
      (fun _ _ i => by simp only [isActiveAt, Jvalidators])
      (effectiveKept_data (by rw [Jvalidators])) (by rw [Jvalidators])).trans baseTotalZP
  -- The states of the epoch hold the effective balances of `R`.
  have mapZP : ∀ i < r.validators.data.size, (q.validators.data[i]?).map (·.effectiveBalance) =
      (zs.validators.data[i]?).map (·.effectiveBalance) := by
    intro i inside
    have insideZ := Nat.lt_of_lt_of_le inside growsZ
    have insideP := Nat.lt_of_lt_of_le inside growsP
    have one := effPR i inside
    have two := effZR i inside
    simp only [effective, balanceAt, state, effectiveAt] at one two
    rw [Array.getElem?_eq_getElem insideZ, Array.getElem?_eq_getElem insideP]
    rw [Array.getElem?_eq_getElem insideZ] at two
    rw [Array.getElem?_eq_getElem insideP] at one
    simp only [Option.map_some, Option.getD_some] at one two ⊢
    exact congrArg some (UInt64.toNat_inj.mp (one.trans two.symm))
  have baseRead : ∀ i < r.validators.data.size, ∀ t reward,
      getBaseRewardTotal config justified = .ok t →
      getBaseReward justified t i.toUInt64 = .ok reward → reward.toNat ≤ base i := by
    intro i inside t reward tOk read
    rw [baseTotalJ] at tOk
    have small := toNat_toUInt64_of_lt withinJ
      (show i < justified.validators.data.size by
        rw [Jvalidators]; exact Nat.lt_of_lt_of_le inside growsZ)
    have mapEq : (q.validators.data[i.toUInt64.toNat]?).map (·.effectiveBalance) =
        (justified.validators.data[i.toUInt64.toNat]?).map (·.effectiveBalance) := by
      rw [small, Jvalidators]
      exact mapZP i inside
    have insideP : i.toUInt64.toNat < q.validators.data.size := by
      rw [small]; exact Nat.lt_of_lt_of_le inside growsP
    rw [← getBaseReward_congr insideP mapEq] at read
    simp only [base, baseTotal, state, tOk, ← Nat.toUInt64_eq, read, Except.toOption,
      Option.getD_some, le_refl]
  -- The rewards read the total of `P`, from the state after justification.
  have totalJ : activeBalanceTotal justified = total := by
    have read : getTotalActiveBalance justified = .ok sum := by
      rw [totalJZ, totalZR, ← totalPR, totalOk]
    rw [← getTotalActiveBalance_toNat read, show total = sum.toNat by
      simp only [total, totalGweiEq]]
  -- From PQ the rewards read the previous set of `P`, whose orbit names each validator once.
  have fitJ : ∀ (pq : .pq ≤ F), ∀ i ∈ keys, ∀ set,
      getAttestingSet justified pq (getPreviousEpoch justified) = .ok set →
      set.orbit.data.toList.Nodup ∧ (UInt64.ofNat i ∈ set.orbit.data →
        set.orbitCandidateCount.toNat ≤ max 1 (scale i) * set.orbit.data.size) := by
    intro pq i key set read
    rw [setsJ.getAttestingSet_eq, JPrev] at read
    have readZ : getAttestingSet zs pq (getPreviousEpoch zs) = .ok set := by rw [prevZ]; exact read
    have readP : getAttestingSet q pq (getPreviousEpoch q) = .ok set := by
      rw [prevP, tailP.setsKept_of_same_epoch callEpoch pq pq,
        ← toZ.setsKept_of_same_epoch zEpoch pq pq]
      exact read
    refine ⟨(wfZ.orbit pq readZ).1, fun member => ?_⟩
    exact (orbit pq set readP i key member).trans
      (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
  have rewardBound : ∀ i < r.validators.data.size, i ∈ keys → actualBalanceAt ⟨F, rewarded⟩ i ≤
      actualBalanceAt ⟨F, zs⟩ i + flagP i := by
    intro i inside key
    have insideJ : i < justified.validators.data.size := by
      rw [Jvalidators]; exact Nat.lt_of_lt_of_le inside growsZ
    by_cases early : F < .pq
    · have notPq : ¬ Fork.pq ≤ F := Nat.not_le_of_lt early
      have bound := (processRewardsAndPenalties_balance_le_of_inactivityUpdates_of_lt_pq altair
        early withinJ scoredOk rewardedOk i insideJ (base := base i)
        (baseRead i inside)).1
      dsimp only at bound
      rw [totalJ, numJ, balJ] at bound
      simp only [flagEq, altair, notPq, ↓reduceIte, den, flagWeight]
      exact bound
    · have pq : Fork.pq ≤ F := Nat.le_of_not_lt early
      -- From PQ the participants weigh at most the denominator, and the orbit scales.
      have bound := rewards_le_of_pq pq altair withinJ scoredOk rewardedOk i insideJ
        (fitJ pq i key) (baseRead i inside)
      have balance : actualBalanceAt ⟨F, justified⟩ i = actualBalanceAt ⟨F, zs⟩ i := by
        simp only [actualBalanceAt, Jbalances]
      rw [balance] at bound
      simp only [flagEq, altair, pq, ↓reduceIte, flagWeight, flagFactor]
      exact bound
  -- The validators of `P` active in the next epoch are old, and active then at `R`, `z` and later.
  have fixedZ : activityFixedEpoch zs = activityFixedEpoch r := by
    simp only [activityFixedEpoch, epochZ, he]
  have upcomingR : ∀ i, upcoming i = isActiveAt r (e + 1) i := by
    intro i
    show isActiveAt q (getCurrentEpoch q + 1) i = _
    rw [epochP]
    exact activeP _ fixedNext i
  have upcomingZ : ∀ i, isActiveAt zs (e + 1) i = isActiveAt r (e + 1) i :=
    fun i => activeZ _ fixedNext i
  have upcomingReset : ∀ i, isActiveAt reset (e + 1) i = isActiveAt r (e + 1) i :=
    fun i => (resetActive _ (fixedZ ▸ fixedNext) i).trans (upcomingZ i)
  have insideU : ∀ i, upcoming i = true → i < r.validators.data.size := by
    intro i up
    rw [upcomingR] at up
    obtain ⟨v, found, -⟩ := isActiveAt_eq_true_iff.mp up
    exact (Array.getElem?_eq_some_iff.mp found).1
  -- The pending balances credit at most the churn and the due consolidations.
  obtain ⟨pd, cs, pdKeys, csKeys, pendingBound, pdCard, pdOff, csCard, csOff,
      ⟨processed, carryFact, pdSum⟩, csLe⟩ :
      ∃ (pd cs : ℕ → ℕ) (pdKeys csKeys : Finset ℕ),
        (∀ i < r.validators.data.size, actualBalanceAt ⟨F, beforeState⟩ i ≤
          actualBalanceAt ⟨F, reset⟩ i + pd i + cs i) ∧
        pdKeys.card ≤ (if .pectra ≤ F then depositRecipients else 0) ∧
        (∀ i ∉ pdKeys, pd i = 0) ∧ csKeys.card ≤ due.length ∧ (∀ i ∉ csKeys, cs i = 0) ∧
        (∃ processed : ℕ, (∀ (electra : .pectra ≤ F) (electraY : .pectra ≤ y.fork),
          processed + (y.state.depositBalanceToConsume electraY).toNat ≤
            (q.depositBalanceToConsume electra).toNat + depositChurn) ∧
          ∑ i ∈ positions with upcoming i, pd i ≤ processed) ∧
        ∀ i, cs i ≤ landedFrom i := by
    unfold processPendingBalances at pendingOk
    by_cases electra : .pectra ≤ F
    swap
    · -- Before Electra the pending balances do nothing.
      simp only [electra, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at pendingOk
      subst pendingOk
      refine ⟨fun _ => 0, fun _ => 0, ∅, ∅, fun i _ => by simp, by simp, fun _ _ => rfl,
        by simp, fun _ _ => rfl, ⟨0, fun witness => absurd witness electra, by simp⟩,
        fun _ => Nat.zero_le _⟩
    simp only [electra, ↓reduceDIte] at pendingOk
    obtain ⟨deposited, depositedOk, consolidatedOk⟩ := bind_ok_iff.mp pendingOk
    have depositedEdge : EpochStage.Edge config checks .pendingDeposits reset deposited := by
      simpa only [EpochStage.Edge, electra, ↓reduceDIte] using depositedOk
    have matchedReset := resetMatch invZ.balancesMatch
    obtain ⟨pd, pdKeys, pdCard, pdOff, pdBound, processed, carryLe, pdSumFn⟩ :=
      rise_pendingDepositsAtFork_processed depositedOk matchedReset
    obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass consolidatedOk
    obtain ⟨-, csBound⟩ := passConsolidations_gain passed
    have depositedSlot : deposited.slot = reset.slot :=
      (mutatorEpochFrameLaws.processPendingDepositsAtFork depositedOk).slot
    have depositedEpoch : getCurrentEpoch deposited = e := by
      rw [← resetEpoch]; simp only [getCurrentEpoch, depositedSlot]
    have depositedQueue : deposited.pendingConsolidations electra =
        zs.pendingConsolidations electra := by
      rw [show deposited.pendingConsolidations = reset.pendingConsolidations from
        depositedEdge.samePendingQueue nofun, resetQueue]
    have depositedRead := pendingDeposits_validators depositedOk
    -- Every entry of the queue at `z` that can pay is in the due list of `P`, with its value.
    have into : ∀ c ∈ (deposited.pendingConsolidations electra).data.toList,
        0 < consolidationGain deposited (getCurrentEpoch deposited + 1) c →
        c ∈ due ∧ consolidationGain deposited (getCurrentEpoch deposited + 1) c =
          effective c.sourceIndex.toNat ∧
        c ∈ (r.pendingConsolidations electra).data.toList ∧
        (r.validators.data[c.sourceIndex.toNat]?).any (fun v =>
          !v.slashed && decide (v.withdrawableEpoch ≤ e + 1)) = true := by
      intro c member positive
      have memberZ : c ∈ (zs.pendingConsolidations electra).data.toList := by
        rw [← depositedQueue]; exact member
      obtain ⟨vReset, readReset, -, ordered, -⟩ :=
        ((resetHolds holdsZ) electra).2 c (by rw [resetQueue]; exact memberZ)
      have insideReset := (Array.getElem?_eq_some_iff.mp readReset).1
      have readDep : deposited.validators.data[c.sourceIndex.toNat]? = some vReset := by
        rw [depositedRead _ insideReset]; exact readReset
      have gainEq : consolidationGain deposited (getCurrentEpoch deposited + 1) c =
          if vReset.slashed = false ∧ vReset.withdrawableEpoch ≤ getCurrentEpoch deposited + 1
          then vReset.effectiveBalance.toNat else 0 := by
        simp only [consolidationGain, readDep]
      rw [gainEq] at positive ⊢
      split at positive
      swap
      · exact absurd positive (Nat.lt_irrefl 0)
      rename_i cond
      obtain ⟨clear, dueReset⟩ := cond
      rw [depositedEpoch] at dueReset
      have dueNat := UInt64.le_iff_toNat_le.mp dueReset
      rw [nextNat] at dueNat
      have exitLe : vReset.exitEpoch.toNat ≤ e.toNat := by omega
      obtain ⟨vZ, readZ, -, -, assignedZ⟩ := (holdsZ electra).2 c memberZ
      -- The entry was already queued at `R`.
      have inR : c ∈ (r.pendingConsolidations electra).data.toList := by
        have queued := (queueZ (r.pendingConsolidations electra).data.toList
          (fun _ => ⟨fun _ h => h, fun _ h => .inl h⟩)) electra
        rcases queued.2 c memberZ with listed | ⟨w, readW, later⟩
        · exact listed
        · rw [readZ, Option.some.injEq] at readW
          subst readW
          obtain ⟨later', readLater, kept⟩ := resetLife.validators _ _ readZ
          rw [readReset, Option.some.injEq] at readLater
          subst later'
          have exitSame := kept.exitEpoch assignedZ
          rw [he] at later
          have := UInt64.lt_iff_toNat_lt.mp later
          rw [← exitSame] at this
          omega
      obtain ⟨vR, readR, -, -, assignedR⟩ := (holdsR electra).2 c inR
      -- The withdrawal epoch at `R` is due by the next epoch.
      obtain ⟨-, movedZ⟩ := wdZ _ vR vZ readR readZ assignedR
      have wdLe' := (resetWd _ vZ vReset readZ readReset assignedZ).1
      have clearZ : vZ.slashed = false := by
        cases flag : vZ.slashed
        · rfl
        · have := resetSlashed _ vZ vReset readZ readReset flag
          rw [this] at clear
          cases clear
      have wdR : vR.withdrawableEpoch ≤ e + 1 := by
        rcases movedZ with slashedZ | same
        · rw [slashedZ] at clearZ; cases clearZ
        · rw [← same]; exact UInt64.le_trans wdLe' dueReset
      -- At `P` the source is slashed or due.
      obtain ⟨wQ, readQ, -⟩ := lifeP.validators _ vR readR
      obtain ⟨-, movedQ⟩ := wdP _ vR wQ readR readQ assignedR
      have inQ := ((queueP (r.pendingConsolidations electra).data.toList
        (fun _ => ⟨fun _ h => h, fun _ h => .inl h⟩)) electra).1 c inR
      have insideR := (Array.getElem?_eq_some_iff.mp readR).1
      -- A source slashed at `R` stays slashed at `z`, where it is not.
      have clearR : vR.slashed = false := by
        cases flag : vR.slashed
        · rfl
        · obtain ⟨w', read', marked⟩ :=
            (Run.registryKept invR toZ (.inr (Nat.le_trans (by decide) pq))).slashed _ vR readR
              flag
          rw [readZ, Option.some.injEq] at read'
          subst read'
          rw [marked] at clearZ
          cases clearZ
      refine ⟨?_, ?_, inR, ?_⟩
      rotate_left 2
      · simp only [readR, Option.any_some, clearR, Bool.not_false, Bool.true_and,
          decide_eq_true_eq]
        exact wdR
      · simp only [due, electra, dite_true, List.mem_filter]
        refine ⟨inQ, ?_⟩
        simp only [validator, state, readQ, Option.map_some, Option.getD_some, Bool.or_eq_true,
          decide_eq_true_eq]
        rcases movedQ with slashedQ | same
        · exact .inl slashedQ
        · right
          rw [same]
          show vR.withdrawableEpoch ≤ getCurrentEpoch q + 1
          rw [epochP]
          exact wdR
      · rw [ite_eq_left ⟨clear, by rw [depositedEpoch]; exact dueReset⟩]
        have one := resetKept _ (Nat.lt_of_lt_of_le insideR growsZ)
        simp only [effectiveAt, readReset, readZ, Option.map_some, Option.getD_some] at one
        rw [one, effPR _ insideR, ← effZR _ insideR]
        simp [effectiveAt, readZ]
    have nodupZ : (zs.pendingConsolidations electra).data.toList.Nodup :=
      List.Nodup.of_map _ (holdsZ electra).1
    have nodupList : (deposited.pendingConsolidations electra).data.toList.Nodup := by
      rw [depositedQueue]; exact nodupZ
    have nodupDue : due.Nodup := by
      simp only [due, electra, dite_true]
      exact (List.Nodup.of_map _ (holdsP electra).1).filter _
    obtain ⟨gainSum, keysCard⟩ := gain_sum_le (·.targetIndex.toNat) nodupList nodupDue
      fun c member positive => ⟨(into c member positive).1, (into c member positive).2.1⟩
    -- The deposit churn reads only the total active balance, which `P` reads too.
    have churnValue : ((depositChurnLimitAtFork config reset).toOption.getD 0).toNat =
        depositChurn := by
      have same : depositChurnLimitAtFork config q = depositChurnLimitAtFork config reset := by
        unfold depositChurnLimitAtFork getActivationChurnLimit getExitChurnLimit
          getActivationExitChurnLimit getBalanceChurnLimit
        rw [totalPR, ← totalZR, ← totalResetZ]
      simp only [depositChurn, state, same]
    have carry : (reset.depositBalanceToConsume electra).toNat =
        (q.depositBalanceToConsume electra).toNat := by
      rw [resetCarry, run_depositCarry toZ zEpoch electra electra,
        ← run_depositCarry tailP callEpoch electra electra]
    refine ⟨pd, fun i => ((deposited.pendingConsolidations electra).data.toList.map fun c =>
        if c.targetIndex.toNat = i then
          consolidationGain deposited (getCurrentEpoch deposited + 1) c else 0).sum, pdKeys,
      (((deposited.pendingConsolidations electra).data.toList.filter fun c =>
        0 < consolidationGain deposited (getCurrentEpoch deposited + 1) c).map
          (·.targetIndex.toNat)).toFinset, fun i inside => ?_,
      by simpa only [depositRecipients, electra, ↓reduceIte] using pdCard,
      pdOff, keysCard, fun i absent => ?_,
      ⟨processed, fun electra' electraY => ?_, ?_⟩, fun i => ?_⟩
    · have one := csBound i
      have two := pdBound i (Nat.lt_of_lt_of_le inside (Nat.le_trans growsZ resetSize))
      have same : actualBalanceAt ⟨F, beforeState⟩ i = actualBalanceAt ⟨F, result.1⟩ i := by
        simp only [actualBalanceAt, balances]
      dsimp only at one two same ⊢
      omega
    · apply List.sum_eq_zero
      intro x member
      obtain ⟨c, cMem, rfl⟩ := List.mem_map.mp member
      split
      · rename_i hit
        by_contra nonzero
        apply absent
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨c, List.mem_filter.mpr ⟨cMem, decide_eq_true (Nat.pos_of_ne_zero nonzero)⟩, hit⟩
      · rfl
    · -- The epoch carries what its deposits leave, to `y`.
      have one := carryLe
      have two : (beforeState.depositBalanceToConsume electra).toNat =
          (deposited.depositBalanceToConsume electra).toNat := by
        have edge : EpochStage.Edge config checks .pendingConsolidations deposited beforeState := by
          simpa only [EpochStage.Edge, electra, ↓reduceDIte] using consolidatedOk
        rw [edge.depositCarry nofun]
      have electraZ' : .pectra ≤ z'.fork := Nat.le_trans electra
        (fork_le_of_chainSteps (Run.nil.snoc (.slot edge)).chainSteps)
      have three := carryZ' electra electraZ'
      have four := run_depositCarry fromZ' z'Epoch.symm electraY electraZ'
      have five : (q.depositBalanceToConsume electra').toNat =
          (q.depositBalanceToConsume electra).toNat := rfl
      rw [four, five]
      omega
    · have bound := pdSumFn (positions.filter fun i => upcoming i = true)
        (fun i member => by
          have up := (Finset.mem_filter.mp member).2
          rw [upcomingR, ← upcomingReset] at up
          obtain ⟨v, found, active⟩ := isActiveAt_eq_true_iff.mp up
          refine ⟨v, found, ?_⟩
          have ordered := resetExits invZ.exitsOrdered v (Array.mem_of_getElem? found)
          simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
          rw [resetEpoch]
          exact UInt64.not_lt.mpr (UInt64.le_of_lt (UInt64.lt_of_lt_of_le active.2 ordered)))
      exact bound
    · -- Each key's consolidation credits are among the entries of `R` that can land on it.
      have byTarget : ∀ (g : PendingConsolidation → ℕ) (l : List PendingConsolidation),
          (l.map fun c => if c.targetIndex.toNat = i then g c else 0).sum =
            ((l.filter fun c => decide (c.targetIndex.toNat = i)).map g).sum := by
        intro g l
        induction l with
        | nil => rfl
        | cons c rest ih =>
          by_cases hit : c.targetIndex.toNat = i <;> simp [hit, ih]
      have nodupR : (r.pendingConsolidations electra).data.toList.Nodup :=
        List.Nodup.of_map _ (holdsR electra).1
      simp only [landedFrom, electra, dite_true]
      rw [byTarget]
      refine (gain_sum_le (·.targetIndex.toNat) (nodupList.filter _) (nodupR.filter _)
        fun c member positive => ?_).1
      obtain ⟨cMem, hit⟩ := List.mem_filter.mp member
      obtain ⟨-, value, inR', landsR⟩ := into c cMem positive
      refine ⟨List.mem_filter.mpr ⟨inR', ?_⟩, value⟩
      simp only [Bool.and_eq_true]
      refine ⟨hit, ?_⟩
      rw [he]
      exact landsR
  -- The corrections of the branch of `y` inside the epoch.
  have bc := Run.balanceCorrections_of_same_epoch toZ zEpoch invR.balancesMatch
    invR.exitsOrdered lookahead wfR
  extract_lets stateZ pZ positionsZ validatorZ effectiveZ currentZ beforeZ recentZ
    slashedZ totalZ baseZ seatRewardZ seatsZ syncZ syncProposerZ
    proposerCreditZ whistleblowerZ slashBackZ blocksZ debitedZ blockDepositsZ creditedZ at bc
  obtain ⟨debS, creditedKeys, pc, dep, -, -, -, upS, -, -, -,
    ⟨slashedNow, slashedFacts, pcSlashed⟩, -,
    ⟨proposerKeys, depositKeys, credSplit, propCard, depCard, pcOff, depOff⟩, -⟩ := bc
  -- The reads of the branch of `y` are those of `P`.
  have totalZeq : totalZ = baseTotal := by
    simp only [totalZ, stateZ, baseTotal, state, baseTotalZP]
  have rewardZP : syncParticipantReward zs = syncParticipantReward q := by
    unfold syncParticipantReward
    rw [totalZR, totalPR]
  -- From Izar the branch has no sync committee, so it credits no sync reward.
  have syncProposerZle : syncProposerZ ≤ syncProposer := by
    by_cases early : F < .izar
    · have seatRewardZeq : seatRewardZ = seatReward := by
        simp only [seatRewardZ, seatReward, stateZ, state, rewardZP, early, and_true]
      simp only [syncProposerZ, syncProposer, seatRewardZeq, early, and_true, le_refl]
    · simp only [syncProposerZ, early, and_false, ↓reduceIte, Nat.zero_le]
  have pubkeyZP : ∀ i < r.validators.data.size,
      (zs.validators.data[i]?).map (·.pubkey) = (q.validators.data[i]?).map (·.pubkey) := by
    intro i inside
    obtain ⟨vR, readR⟩ : ∃ v, r.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    obtain ⟨wZ, readZ, keyZ⟩ := validators_getElem?_of_validatorKeys_prefix keysZ readR
    obtain ⟨wP, readP, keyP⟩ := validators_getElem?_of_validatorKeys_prefix keysP readR
    simp only [readZ, readP, Option.map_some, keyZ, keyP]
  have syncZeq : ∀ i < r.validators.data.size, syncZ i = sync i := by
    intro i inside
    by_cases early : F < .izar
    swap
    · simp only [syncZ, seatRewardZ, sync, seats, early, and_false, ↓reduceIte, ↓reduceDIte,
        Nat.mul_zero, Nat.zero_mul]
    have seatRewardZeq : seatRewardZ = seatReward := by
      simp only [seatRewardZ, seatReward, stateZ, state, rewardZP, early, and_true]
    simp only [syncZ, sync, seatRewardZeq]
    congr 1
    have during : .altair ≤ F ∧ F < .izar := ⟨altair, early⟩
    simp only [seatsZ, altair, ↓reduceDIte]
    refine (seats_eq (b := q) during during ?_ (pubkeyZP i inside)).trans ?_
    · rw [committeeZ during during, committeeP during during]
    · -- Before PQ the seats of `P` are those that `seats` counts.
      simp only [seats, during, syncSeats, ↓reduceDIte]
      rfl
  -- The branch's base reward of an attester is at most its base reward at `P`, times its factor.
  have baseZle : ∀ i < r.validators.data.size, baseZ i ≤ base i * attesterFactor i := by
    intro i inside
    have small : (UInt64.ofNat i).toNat = i := by
      rw [← Nat.toUInt64_eq]
      exact toNat_toUInt64_of_lt withinR inside
    have same : (q.validators.data[(UInt64.ofNat i).toNat]?).map (·.effectiveBalance) =
        (zs.validators.data[(UInt64.ofNat i).toNat]?).map (·.effectiveBalance) := by
      rw [small]; exact mapZP i inside
    have insideP : (UInt64.ofNat i).toNat < q.validators.data.size := by
      rw [small]; exact Nat.lt_of_lt_of_le inside growsP
    have baseEq : ((getBaseReward zs baseTotal (UInt64.ofNat i)).toOption.getD 0).toNat =
        base i := by
      simp only [base, state]
      rw [getBaseReward_congr insideP same]
    by_cases early : F < .pq
    · -- Before PQ an attester's reward is its base reward, at either epoch.
      have notPq : ¬ Fork.pq ≤ F := Nat.not_le_of_lt early
      simp only [baseZ, stateZ, totalZeq, attesterRewardAt_of_lt_pq early, max_self,
        attesterFactor, notPq, ↓reduceIte, Nat.mul_one]
      exact baseEq.le
    have pq : Fork.pq ≤ F := Nat.le_of_not_lt early
    have factorEq : attesterFactor i = max 1 (attesterScale i) := by
      simp only [attesterFactor, pq, ↓reduceIte]
    rw [factorEq]
    -- At each target epoch the reward is the base reward, scaled by `C / K` in the orbit.
    have each : ∀ ep, (ep = getPreviousEpoch q ∨ ep = getCurrentEpoch q) →
        ((attesterRewardAt zs baseTotal (UInt64.ofNat i) ep).toOption.getD 0).toNat ≤
          base i * max 1 (attesterScale i) := by
      intro ep which
      unfold attesterRewardAt
      rw [dite_eq_left pq]
      cases read : getAttesterBaseReward zs pq baseTotal (UInt64.ofNat i) ep with
      | error => exact Nat.zero_le _
      | ok reward =>
        simp only [Except.toOption, Option.getD_some]
        unfold getAttesterBaseReward at read
        obtain ⟨b, bOk, rest⟩ := bind_ok_iff.mp read
        obtain ⟨set, setOk, rest⟩ := bind_ok_iff.mp rest
        have bLe : b.toNat ≤ base i := by
          rw [← baseEq, bOk]
          rfl
        have floor : base i ≤ base i * max 1 (attesterScale i) :=
          Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _))
        split at rest
        · cases rest
          exact bLe.trans floor
        rename_i named
        have member : UInt64.ofNat i ∈ set.orbit.data := by
          simpa using named
        -- The set of the branch is that of `P`.
        have readP : getAttestingSet q pq ep = .ok set := by
          rw [tailP.setsKept_of_same_epoch callEpoch pq pq,
            ← toZ.setsKept_of_same_epoch zEpoch pq pq]
          exact setOk
        have fit := attesters pq ep set which readP i member
        simp only [liftArith, mapError_ok_iff, bind_ok_iff] at rest
        obtain ⟨product, productOk, size, sizeOk, quotientOk⟩ := rest
        obtain ⟨-, productValue⟩ := mulChecked_ok_iff.mp productOk
        obtain ⟨-, sizeValue⟩ := ofNatChecked_ok_iff.mp sizeOk
        obtain ⟨-, quotientValue⟩ := divChecked_ok_iff.mp quotientOk
        rw [quotientValue, productValue, sizeValue]
        rcases Nat.eq_zero_or_pos set.orbit.data.size with empty | nonempty
        · rw [empty, Nat.div_zero]
          exact Nat.zero_le _
        -- `C ≤ s * K` gives `b * C / K ≤ b * s`.
        refine (Nat.div_le_of_le_mul ?_).trans (Nat.mul_le_mul bLe (Nat.le_max_right _ _))
        calc b.toNat * set.orbitCandidateCount.toNat ≤
            b.toNat * (attesterScale i * set.orbit.data.size) := Nat.mul_le_mul_left _ fit
          _ = set.orbit.data.size * (b.toNat * attesterScale i) := by ac_rfl
    simp only [baseZ, stateZ, totalZeq]
    exact Nat.max_le.mpr ⟨each (getPreviousEpoch zs) (.inl (by rw [prevZ, prevP])),
      each (getCurrentEpoch zs) (.inr (by rw [epochZ, epochP]))⟩
  have setP : positions.filter (fun i => recent i = true) =
      (Finset.range r.validators.data.size).filter
        (fun i => isActiveAt r (getPreviousEpoch r) i = true) ∪
      (Finset.range r.validators.data.size).filter (fun i => isActiveAt r e i = true) := by
    simp only [positions, recent, before, current, state, epoch, Bool.or_eq_true,
      Finset.filter_or]
    rw [prevP, epochP, filterP _ fixedBefore, filterP _ fixedNow]
  have recentZle : ∑ i ∈ positionsZ with recentZ i, baseZ i ≤
      ∑ i ∈ positions with recent i, base i * attesterFactor i := by
    have setZ : positionsZ.filter (fun i => recentZ i = true) =
        (Finset.range r.validators.data.size).filter
          (fun i => isActiveAt r (getPreviousEpoch r) i = true) ∪
        (Finset.range r.validators.data.size).filter (fun i => isActiveAt r e i = true) := by
      simp only [positionsZ, recentZ, beforeZ, currentZ, stateZ, Bool.or_eq_true,
        Finset.filter_or]
      rw [prevZ, epochZ, filterZ _ fixedBefore, filterZ _ fixedNow]
    rw [setZ, setP]
    refine Finset.sum_le_sum fun i member => baseZle i ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at member
    rcases member with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  -- The positions below the registry size are indices.
  have toIdx : ∀ i < r.validators.data.size, (UInt64.ofNat i).toNat = i := by
    intro i inside
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le inside
      (Nat.le_trans withinR (Nat.le_of_lt preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt)))
  have slotsPos : 0 < slots := by
    by_contra zero
    have zero : slots = 0 := by omega
    have epochY := getCurrentEpoch_toNat y.state
    have epochR := getCurrentEpoch_toNat r
    simp only [slots] at zero
    rw [zero, Nat.div_zero] at epochY epochR
    rw [he] at epochR
    omega
  -- The blocks of the epoch fit its slots.
  have blocksLe : toZ.blockCount ≤ slots := by
    simpa only [epochZ, ← he, Nat.add_sub_cancel_left, Nat.one_mul] using
      toZ.blockCount_le_epochs slotsPos
  have izar : .izar ≤ F := Nat.le_trans (by decide) pq
  -- The largest effective balances at `z` are at most the largest of the fork.
  --
  -- From Izar the run keeps every stored maximum within that of Izar.
  have capLe : ∀ v ∈ zs.validators.data,
      (maxEffectiveBalanceAtFork preset F v).toNat ≤ capMax := by
    intro v member
    refine UInt64.le_iff_toNat_le.mp (UInt64.le_trans
      (maxEffectiveBalanceAtFork_le_capBoundAt fun izar => ?_)
      (capBoundAt_le_capMaxAt caps F v))
    exact (Internal.CapStep.run histZ caps fun _ _ => order).1.stored
      (fun _ v member => UInt64.le_trans (genesis.effectiveBalance_capped v member)
        (maxEffectiveBalanceAtFork_le_capBoundAt fun late =>
          absurd (genesis.phase0 ▸ late) (by decide)))
      (fun late => absurd (genesis.phase0 ▸ late) (by decide)) izar v member
  -- The crossing of each validator.
  obtain ⟨cross, crossEq⟩ : ∃ f : ℕ → ℕ, ∀ i, f i = (if effective i < cap i then
      (if effective i + preset.upwardBand < actual i + slashBack i + syncP i + credit i then
        actual i + slashBack i + syncP i + credit i - effective i else 0)
      else (if preset.upwardBand < credit i then credit i else 0)) := ⟨_, fun _ => rfl⟩
  have crossingEq : crossing = ∑ i ∈ positions with upcoming i, cross i := by
    simp only [crossEq, crossing]
  -- The rise of each validator active in the next epoch.
  have each : ∀ i ∈ positions, upcoming i = true → i ∈ keys →
      (effectiveAt y i - tailS.mergeGain i) - effective i ≤ capMax - effective i ∧
      -- The bounds below hold off the recipients of block deposits.
      (dep (UInt64.ofNat i) = 0 → UInt64.ofNat i ∉ debitedKeys →
        (effectiveAt y i - tailS.mergeGain i) - effective i ≤ cross i +
        (if pc (UInt64.ofNat i) + (pd i + cs i) = 0 then 0
          else preset.upwardBand) + (pc (UInt64.ofNat i) + (pd i + cs i))) ∧
      (dep (UInt64.ofNat i) = 0 → UInt64.ofNat i ∈ debitedKeys →
        (effectiveAt y i - tailS.mergeGain i) - effective i ≤ preset.upwardBand +
        credit i + (pc (UInt64.ofNat i) + (pd i + cs i)) + cross i) := by
    intro i member up key
    have inside := insideU i up
    have idx := toIdx i inside
    obtain ⟨vR, readR⟩ : ∃ v, r.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    obtain ⟨vZ, readZ⟩ : ∃ v, zs.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside growsZ)⟩
    have effR : effective i = vR.effectiveBalance.toNat := by
      rw [effPR i inside]; simp [effectiveAt, readR]
    have effZ : vZ.effectiveBalance.toNat = vR.effectiveBalance.toNat := by
      have := effZR i inside
      simpa [effectiveAt, readZ, readR] using this
    have insideZ' : i < z'.state.validators.data.size :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le inside growsZ)
        (registryGrows_of_chainSteps (Run.nil.snoc (.slot edge)).chainSteps)
    have yEff : effectiveAt y i = effectiveAt z' i :=
      fromZ'.effectiveKept_of_same_epoch z'Epoch.symm i insideZ'
    have upd := updateBound i vZ readZ
    rw [effZ, ← effR] at upd
    -- Read the update with the gain of the whole branch, at least that of its last slot.
    have gainI := edgeGain i
    replace upd : effectiveAt y i - tailS.mergeGain i ≤ effective i ∨
        (effective i + preset.upwardBand < actualBalanceAt ⟨F, beforeState⟩ i ∧
          effectiveAt y i - tailS.mergeGain i ≤ actualBalanceAt ⟨F, beforeState⟩ i ∧
          effectiveAt y i - tailS.mergeGain i ≤
            (maxEffectiveBalanceAtFork preset F vZ).toNat) := by
      rw [yEff]
      have mono : effectiveAt z' i - tailS.mergeGain i ≤
          effectiveAt z' i - (Step.slot edge).mergeGain i :=
        Nat.sub_le_sub_left gainI _
      rcases upd with low | ⟨crossed, below, cap⟩
      · exact .inl (mono.trans low)
      · exact .inr ⟨crossed, mono.trans below, mono.trans cap⟩
    -- The balance at the update.
    have balChain : actualBalanceAt ⟨F, beforeState⟩ i ≤
        actualBalanceAt ⟨F, zs⟩ i + flagP i + (0 + pd i + cs i) := by
      have a := pendingBound i inside
      have b := lower i
      have c := rewardBound i inside key
      dsimp only at a b c ⊢
      omega
    -- The branch of `y` inside the epoch.
    have upI := upS (UInt64.ofNat i)
    rw [idx, syncZeq i inside] at upI
    have blocksI : blocksZ * sync i ≤ slots * sync i := Nat.mul_le_mul_right _ blocksLe
    -- The hysteresis at `R` bounds the balance of a validator below its maximum.
    have debitedI : effective i < (maxEffectiveBalanceAtFork preset F vR).toNat →
        actualBalanceAt ⟨F, r⟩ i ≤ effective i + preset.upwardBand := by
      intro below
      obtain ⟨balance, readBal⟩ : ∃ b, r.balances.data[i]? = some b :=
        ⟨_, Array.getElem?_eq_getElem (by rw [invR.balancesMatch]; exact inside)⟩
      have hys := hysteresis.up i vR balance readR readBal
        (UInt64.lt_iff_toNat_lt.mpr (by rw [← effR]; exact below))
      simp only [actualBalanceAt, readBal, Option.map_some, Option.getD_some]
      rw [effR]
      exact hys
    have headroomI : effectiveAt y i - tailS.mergeGain i - effective i ≤ capMax - effective i := by
      have := capLe vZ (Array.mem_of_getElem? readZ)
      rcases upd with low | ⟨-, -, high⟩ <;> omega
    -- From Izar the runs to `z` and to `P` keep the maximum of a validator present at `R`.
    have capZ : (maxEffectiveBalanceAtFork preset F vZ).toNat = capAt ⟨F, r⟩ i := by
      rw [← toZ.capAt_eq_of_izar izar inside]
      simp [capAt, readZ]
    have capR : (maxEffectiveBalanceAtFork preset F vR).toNat = capAt ⟨F, r⟩ i := by
      simp [capAt, readR]
    have capP : cap i = capAt ⟨F, r⟩ i := tailP.capAt_eq_of_izar izar inside
    rw [capZ] at upd
    rw [capR] at debitedI
    -- From Electra a block credits no deposit.
    have one : dep (UInt64.ofNat i) = 0 → _ := fun noDep =>
      rise_one_izar (EB := effective i) (effY := effectiveAt y i - tailS.mergeGain i)
        (band := preset.upwardBand) (bal := actualBalanceAt ⟨F, beforeState⟩ i)
        (aR := actualBalanceAt ⟨F, r⟩ i) (aP := actual i) (credit := credit i)
        (transfer := pc (UInt64.ofNat i) + (pd i + cs i)) (slash := slashBack i + syncP i)
        (cap := capAt ⟨F, r⟩ i) (debited := UInt64.ofNat i ∈ debitedKeys) upd debitedI
        (by rw [creditEq]; omega)
        (fun off => by
          have := offDebited (UInt64.ofNat i) off (by rw [idx]; exact up)
          rw [idx] at this
          exact this.trans (Nat.le_of_eq (Nat.add_assoc _ _ _)))
    refine ⟨headroomI, fun noDep absent => ?_, fun noDep present => ?_⟩
    · have bound := (one noDep).1 absent
      rw [crossEq, capP]
      simpa only [Nat.add_assoc] using bound
    · have bound := (one noDep).2 present
      rw [crossEq, capP]
      simpa only [Nat.add_assoc] using bound
  -- The recipients of the proposer credits fit the proposers.
  have inKeys : ∀ i, 0 < pc (UInt64.ofNat i) → UInt64.ofNat i ∈ proposerKeys := by
    intro i positive
    by_contra absent
    rw [pcOff _ absent] at positive
    exact Nat.lt_irrefl 0 positive
  have recipsCard : (proposerKeys.image UInt64.toNat).card ≤ proposers := by
    have card := Finset.card_image_le (s := proposerKeys) (f := UInt64.toNat)
    have blocksBound : proposerKeys.card ≤ blocksZ := propCard.trans (by split <;> omega)
    simp only [proposers, altair, ↓reduceIte]
    simp only [blocksZ] at blocksBound
    omega
  -- The validators slashed on the branch of `y` are among those that `P` can slash.
  have farE : e.toNat < FAR_FUTURE_EPOCH.toNat := by
    have farNat : FAR_FUTURE_EPOCH.toNat = 18446744073709551615 := rfl
    omega
  have wbLe : (∑ v ∈ slashedNow, effectiveZ v.toNat) / pZ.WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤
      whistleblower := by
    apply Nat.div_le_div_right
    have inR : ∀ v ∈ slashedNow, v.toNat < r.validators.data.size := by
      intro v member
      obtain ⟨-, -, vR, readR, -⟩ := slashedFacts v member
      exact (Array.getElem?_eq_some_iff.mp readR).1
    calc ∑ v ∈ slashedNow, effectiveZ v.toNat = ∑ v ∈ slashedNow, effective v.toNat := by
          refine Finset.sum_congr rfl fun v member => ?_
          simp only [effectiveZ, stateZ]
          rw [show balanceAt zs v.toNat = effectiveAt ⟨F, zs⟩ v.toNat from rfl,
            effZR _ (inR v member), ← effPR _ (inR v member)]
      _ = ∑ i ∈ slashedNow.image UInt64.toNat, effective i :=
          (Finset.sum_image fun a _ b _ same => UInt64.toNat_inj.mp same).symm
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset
          intro i member
          obtain ⟨v, vMem, rfl⟩ := Finset.mem_image.mp member
          obtain ⟨-, -, vR, readR, activated, live⟩ := slashedFacts v vMem
          have insideR := (Array.getElem?_eq_some_iff.mp readR).1
          obtain ⟨wq, readQ, life⟩ := lifeP.validators _ vR readR
          have activatedNat := UInt64.le_iff_toNat_le.mp activated
          rw [he] at activatedNat
          have activationSame : wq.activationEpoch = vR.activationEpoch :=
            life.activationEpoch (fun far => by
              rw [far] at activatedNat
              omega)
          have wdLater : e < wq.withdrawableEpoch := by
            rw [he] at live
            by_cases exited : vR.exitEpoch = FAR_FUTURE_EPOCH
            · have activeR : isActiveAt r e v.toNat = true := by
                apply isActiveAt_eq_true_iff.mpr
                refine ⟨vR, readR, ?_⟩
                simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨by rw [← he]; exact activated, ?_⟩
                rw [exited]
                exact UInt64.lt_iff_toNat_lt.mpr farE
              rw [← activeP e fixedNow] at activeR
              obtain ⟨w', read', active'⟩ := isActiveAt_eq_true_iff.mp activeR
              rw [readQ, Option.some.injEq] at read'
              subst w'
              simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active'
              exact UInt64.lt_of_lt_of_le active'.2
                (invP.exitsOrdered wq (Array.mem_of_getElem? readQ))
            · exact UInt64.lt_of_lt_of_le live (wdP _ vR wq readR readQ exited).1
          simp only [Finset.mem_filter, positions, Finset.mem_range, validator, state, readQ,
            Option.any_some, Bool.and_eq_true, decide_eq_true_eq, epoch, epochP]
          refine ⟨Nat.lt_of_lt_of_le insideR growsP, ?_, wdLater⟩
          rw [activationSame, ← he]
          exact activated
  -- The proposer credits of the upcoming validators are among those of the credited keys.
  have pcSum : ∑ i ∈ positions with upcoming i, pc (UInt64.ofNat i) ≤
      ∑ v ∈ creditedKeys, pc v := by
    rw [← Finset.sum_image (f := pc) (fun a member b member' same => by
      have ia := toIdx a (insideU a (Finset.mem_filter.mp member).2)
      have ib := toIdx b (insideU b (Finset.mem_filter.mp member').2)
      rw [← ia, ← ib, same])]
    apply Finset.sum_le_sum_of_ne_zero
    intro v _ nonzero
    rw [credSplit]
    apply Finset.mem_union_left
    by_contra absent
    exact nonzero (pcOff v absent)
  -- The transfers of the upcoming validators.
  have transferLe : ∑ i ∈ positions with upcoming i, (pc (UInt64.ofNat i) + pd i) ≤
      processed + proposerCredit + whistleblower := by
    simp only [Finset.sum_add_distrib]
    have pcBound := pcSum.trans pcSlashed
    have := recentZle
    have := syncProposerZle
    have := wbLe
    simp only [proposerCredit]
    omega
  -- Put the rises of the validators in `keys` together.
  set U := positions.filter (fun i => upcoming i = true ∧ i ∈ keys) with hU
  have subU : U ⊆ positions.filter (fun i => upcoming i = true) := fun i member => by
    rw [hU, Finset.mem_filter] at member
    exact Finset.mem_filter.mpr ⟨member.1, member.2.1⟩
  have eachSum : ∀ i ∈ U,
      i ∉ depositKeys.image UInt64.toNat →
      (effectiveAt y i - tailS.mergeGain i) - effective i ≤ cross i +
        (if i ∈ U.filter (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i))
          then preset.upwardBand else 0) +
        (if i ∈ debitedKeys.image UInt64.toNat then preset.upwardBand + creditMax else 0) +
        (pc (UInt64.ofNat i) + (pd i + cs i)) := by
    intro i memberU notDeposited
    obtain ⟨member, up, key⟩ := Finset.mem_filter.mp memberU
    have idx := toIdx i (insideU i up)
    have noDep : dep (UInt64.ofNat i) = 0 :=
      depOff _ fun inKeys => notDeposited (Finset.mem_image.mpr ⟨_, inKeys, idx⟩)
    obtain ⟨-, offBound', onBound'⟩ := each i member up key
    have offBound := offBound' noDep
    have onBound := onBound' noDep
    by_cases debitedI : UInt64.ofNat i ∈ debitedKeys
    · have inD : i ∈ debitedKeys.image UInt64.toNat := Finset.mem_image.mpr ⟨_, debitedI, idx⟩
      have creditLe : credit i ≤ creditMax := by
        have := Finset.le_sup (f := fun i => if upcoming i = true then credit i else 0) member
        simp only [up, ↓reduceIte] at this
        exact this
      have := onBound debitedI
      simp only [inD, ↓reduceIte]
      split <;> omega
    · have := offBound debitedI
      by_cases zero : pc (UInt64.ofNat i) + (pd i + cs i) = 0
      · simp only [zero, Nat.add_zero, ↓reduceIte] at this
        split <;> split <;> omega
      · have inA : i ∈ U.filter (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i)) :=
          Finset.mem_filter.mpr ⟨memberU, Nat.pos_of_ne_zero zero⟩
        simp only [zero, ↓reduceIte, inA] at this ⊢
        split <;> omega
  -- Each key's rise, less what can land on it, takes no consolidation credit.
  have eachLanded : ∀ i ∈ U,
      i ∉ depositKeys.image UInt64.toNat →
      ((effectiveAt y i - tailS.mergeGain i) - effective i) - landedFrom i ≤ cross i +
        (if i ∈ U.filter (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i))
          then preset.upwardBand else 0) +
        (if i ∈ debitedKeys.image UInt64.toNat then preset.upwardBand + creditMax else 0) +
        (pc (UInt64.ofNat i) + pd i) := by
    intro i memberU notDeposited
    have bound := eachSum i memberU notDeposited
    have landed := csLe i
    omega
  have sumBound := rise_sum (capMax := capMax) eachLanded fun i memberU _ =>
    (Nat.sub_le _ _).trans (((each i (Finset.mem_filter.mp memberU).1
      (Finset.mem_filter.mp memberU).2.1 (Finset.mem_filter.mp memberU).2.2).1).trans
        (Nat.sub_le _ _))
  -- The recipients of transfers and the debited validators.
  have cardA : (U ∩ U.filter
        (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i))).card ≤ recipients := by
    have sub : U ∩ U.filter (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i)) ⊆
        proposerKeys.image UInt64.toNat ∪ pdKeys ∪ csKeys := by
      intro i member
      obtain ⟨memberU, memberA⟩ := Finset.mem_inter.mp member
      obtain ⟨member', up, -⟩ := Finset.mem_filter.mp memberU
      have positive := (Finset.mem_filter.mp memberA).2
      simp only [Finset.mem_union]
      by_cases first : 0 < pc (UInt64.ofNat i)
      · exact .inl (.inl (Finset.mem_image.mpr ⟨_, inKeys i first, toIdx i (insideU i up)⟩))
      · by_cases second : 0 < pd i
        · left; right
          by_contra absent
          rw [pdOff i absent] at second
          exact Nat.lt_irrefl 0 second
        · right
          by_contra absent
          rw [csOff i absent] at positive
          omega
    refine (Finset.card_le_card sub).trans ?_
    have union := Finset.card_union_le (proposerKeys.image UInt64.toNat ∪ pdKeys) csKeys
    have union' := Finset.card_union_le (proposerKeys.image UInt64.toNat) pdKeys
    simp only [recipients]
    omega
  have cardD : (U ∩ debitedKeys.image UInt64.toNat).card ≤ debited :=
    (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_image_le.trans debitedCard)
  -- The recipients of block deposits fit the deposits of the blocks, none from Electra.
  have cardB : (U ∩ depositKeys.image UInt64.toNat).card * capMax ≤ depositGain := by
    have card : (U ∩ depositKeys.image UInt64.toNat).card ≤ depositKeys.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    by_cases electra : .pectra ≤ F
    · have zero : blockDepositsZ = 0 := by
        simp only [blockDepositsZ, electra, ↓reduceIte]
        split <;> rfl
      have : depositKeys.card = 0 := by omega
      simp only [depositGain, electra, ↓reduceIte]
      rw [Nat.le_zero, Nat.mul_eq_zero]
      exact .inl (by omega)
    · have few : blockDepositsZ ≤ slots * preset.MAX_DEPOSITS.toNat := by
        simp only [blockDepositsZ, electra, ↓reduceIte]
        split
        · refine (Nat.min_le_left _ _).trans ?_
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right _ blocksLe
        · exact Nat.zero_le _
      simp only [depositGain, depositRecipients, electra, ↓reduceIte]
      exact Nat.mul_le_mul_right _ (by omega)
  -- Each rise is its rise less the upgrade gain, plus that gain.
  refine ⟨processed, carryFact, ?_⟩
  have withGain : ∑ i ∈ U, ((effectiveAt y i - effective i) - landedFrom i) ≤
      ∑ i ∈ U, (((effectiveAt y i - tailS.mergeGain i) - effective i) - landedFrom i) +
      ∑ i ∈ positions with upcoming i, tailS.mergeGain i := by
    refine (Finset.sum_le_sum fun i _ => (by omega :
      (effectiveAt y i - effective i) - landedFrom i ≤
        (((effectiveAt y i - tailS.mergeGain i) - effective i) - landedFrom i) +
          tailS.mergeGain i)).trans ?_
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset subU) _
  -- The validators outside `keys` only add to the terms over the upcoming validators.
  have crossU : ∑ i ∈ U, cross i ≤ ∑ i ∈ positions with upcoming i, cross i :=
    Finset.sum_le_sum_of_subset subU
  have transferU : ∑ i ∈ U, (pc (UInt64.ofNat i) + pd i) ≤
      ∑ i ∈ positions with upcoming i, (pc (UInt64.ofNat i) + pd i) :=
    Finset.sum_le_sum_of_subset subU
  -- The branch starts at PQ, so its upgrade gains are 0.
  rw [show (∑ i ∈ positions with upcoming i, tailS.mergeGain i) = 0 by
    simp [tailS.mergeGain_eq_zero_of_pq pq], Nat.add_zero] at withGain
  refine withGain.trans (le_min ?_ ?_)
  · refine (Finset.sum_le_sum fun i memberU => (Nat.sub_le _ _).trans
      (each i (Finset.mem_filter.mp memberU).1 (Finset.mem_filter.mp memberU).2.1
        (Finset.mem_filter.mp memberU).2.2).1).trans ?_
    exact Finset.sum_le_sum_of_subset subU
  · refine sumBound.trans ?_
    have charged := crossingEq
    have one := Nat.mul_le_mul_right preset.upwardBand cardA
    have two := Nat.mul_le_mul_right preset.upwardBand cardD
    have three := Nat.mul_le_mul_right creditMax cardD
    rw [Nat.mul_add, Nat.add_mul]
    omega

end EthLib.Consensus
