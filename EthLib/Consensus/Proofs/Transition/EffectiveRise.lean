module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.DepositCarry
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.DepositsAppended
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.SetsKeptEpoch
import EthLib.Consensus.Proofs.Transition.InactivityLeak
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.Withdrawals
import Batteries.Data.UInt

/-!
# The rise of the effective balances over the end of an epoch

The effective balances of the validators active in the next epoch rise by at most a gain.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The rise of an effective balance over the end of an epoch -/

open ConsolidationQueueRise in
/-- Inside one epoch from Altair, the queue keeps its property. -/
private theorem run_queueFrom {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (altair : .altair ≤ y.fork)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (holds : ∀ {w : ForkedBeaconState preset}, Run config checks x w → w.fork = x.fork →
      PendingConsolidationInvariant config w.state) :
    ∀ L, QueueFrom L (getCurrentEpoch x.state) x.state →
      QueueFrom L (getCurrentEpoch x.state) y.state := by
  have forkEq := Run.fork_eq_of_same_epoch tail same
  revert altair forkEq
  refine Run.induction_of_same_epoch
    (fun w _ => .altair ≤ w.fork → w.fork = x.fork →
      ∀ L, QueueFrom L (getCurrentEpoch x.state) x.state →
        QueueFrom L (getCurrentEpoch x.state) w.state)
    (fun _ _ _ h => h)
    (fun _ _ _ ok pre prior altair forkEq => ?_)
    (fun _ _ lastEq cachedOk _ prior altair forkEq => ?_) tail same
  · obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have step := riseStep_processBlock altair delay run.processedOk
    have le := currentEpoch_le_of_chainSteps pre.chainSteps
    intro L start electra
    -- An entry queued before the block keeps its source exit, which the invariant assigns.
    obtain ⟨old, new⟩ := prior altair forkEq L start electra
    obtain ⟨grows, added⟩ := step.2.2.2 electra
    refine ⟨fun c member => grows c (old c member), fun c member => ?_⟩
    rcases added c member with before | ⟨w, read, later, -⟩
    · rcases new c before with listed | ⟨w, read, later⟩
      · exact .inl listed
      · obtain ⟨v, found, -, -, assigned⟩ := (holds pre forkEq electra).2 c before
        rw [read, Option.some.injEq] at found
        subst found
        -- A block keeps the assigned epochs at every fork.
        obtain ⟨w', read', kept⟩ :=
          (registryLifecycle_processBlock_atFork run.processedOk).validators _ w read
        exact .inr ⟨w', read', by rw [kept.exitEpoch assigned]; exact later⟩
    · exact .inr ⟨w, read, UInt64.lt_of_le_of_lt le later⟩
  · subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior altair forkEq

/-! ### What the epoch keeps up to the update of the effective balances -/

private theorem pendingDeposits_validators {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t)
    (i : ℕ) (inside : i < s.validators.data.size) :
    t.validators.data[i]? = s.validators.data[i]? := by
  rw [Array.getElem?_eq_getElem inside]
  exact processPendingDeposits_getElem? ok i _ (Array.getElem?_eq_getElem inside)

/-- From Electra, the pending deposits run one pass with the churn available. -/
private theorem pendingDeposits_pass {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t) :
    ∃ (churn available : Gwei) (stop : PendingDeposit → Bool)
      (pass : PendingDepositsPass preset f) (read applied moved : List PendingDeposit),
      depositChurnLimit config s = .ok churn ∧
      available.toNat = (s.depositBalanceToConsume electra).toNat + churn.toNat ∧
      ∃ statuses, PassPendingDepositsFacts config checks stop (getCurrentEpoch s + 1) available s
        0 0 #[] (s.pendingDeposits electra).data.toList pass read applied moved statuses ∧
      pass.processed ≤ available ∧ t.balances = pass.state.balances ∧
      (t.depositBalanceToConsume electra).toNat + pass.processed.toNat ≤ available.toNat := by
  obtain ⟨_, _, _, _, _, added, churned, avail, -, passed, -, balances, -, carry⟩ :=
    processPendingDeposits_pass ok
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added avail
  -- The next epoch that the pass reads is the current epoch plus one, with no overflow.
  obtain rfl := UInt64.toNat_inj.mp (added.2.trans (toNat_add_of_lt added.1).symm)
  obtain ⟨read, applied, moved, statuses, facts⟩ := passPendingDeposits_applied passed
  have within := passPendingDeposits_processed_le passed UInt64.zero_le
  refine ⟨_, _, _, _, read, applied, moved, churned, avail.2, statuses, facts, within, balances, ?_⟩
  have le := UInt64.le_iff_toNat_le.mp within
  rw [carry]
  split <;> omega

/-- The status that the pending deposits read of a target is that of its first validator. -/
private theorem depositTargetStatus_of_found {f : Fork} {s : BeaconState preset f} {next : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32} {i : ℕ}
    {status : Bool × Bool}
    (found : depositTargetPosition s pubkey withdrawalCredentials = some i)
    (ok : depositTargetStatus s next pubkey withdrawalCredentials = .ok status) :
    ∃ v, s.validators.data[i]? = some v ∧
      status = (decide (v.exitEpoch < FAR_FUTURE_EPOCH), decide (v.withdrawableEpoch < next)) := by
  unfold depositTargetStatus at ok
  rw [found] at ok
  simp only [bind, Except.bind, liftArith, Except.mapError] at ok
  split at ok
  · cases ok
  rename_i index converted
  have conv : ofNatChecked i = .ok index := by
    split at converted
    · cases converted
    · rename_i v h
      cases converted
      exact h
  obtain ⟨_, same⟩ := ofNatChecked_ok_iff.mp conv
  split at ok
  · cases ok
  · rename_i v read
    cases ok
    exact ⟨v, same ▸ getValidator_eq_ok_iff.mp read, rfl⟩

/-- Applied deposits credit an old position only with deposits whose key first sits there. -/
private theorem appliedDeposits_balances {f : Fork} {s : BeaconState preset f} :
    ∀ (A : List PendingDeposit) (u w : BeaconState preset f), BalancesMatch u →
      s.validators.data.size ≤ u.validators.data.size →
      (∀ j < s.validators.data.size, u.validators.data[j]? = s.validators.data[j]?) →
      A.foldlM (applyPendingDeposit config checks) u = .ok w →
      ∀ i < s.validators.data.size, actualBalanceAt ⟨f, w⟩ i ≤ actualBalanceAt ⟨f, u⟩ i +
        pendingAmount (A.filter fun d =>
          depositTargetPosition s d.pubkey d.withdrawalCredentials == some i)
  | [], u, w, _, _, _, ok, i, _ => by
    cases ok
    simp [pendingAmount]
  | d :: rest, u, w, matched, grows, same, ok, i, inside => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨u1, step, ok⟩ := ok
    have matched1 := (applyPendingDeposit_kept step).1 matched
    have one : (s.validators.data.size ≤ u1.validators.data.size ∧
        ∀ j < s.validators.data.size, u1.validators.data[j]? = s.validators.data[j]?) ∧
        actualBalanceAt ⟨f, u1⟩ i ≤ actualBalanceAt ⟨f, u⟩ i +
          (if (depositTargetPosition s d.pubkey d.withdrawalCredentials == some i) = true then
            d.amount.toNat else 0) := by
      cases known : depositTargetPosition u d.pubkey d.withdrawalCredentials with
      | some k =>
        obtain ⟨⟨balance, raised, before, after, value⟩, others⟩ :=
          applyPendingDeposit_known_balances known step
        have validators : u1.validators = u.validators := (applyPendingDeposit_known known step).2
        refine ⟨⟨by rw [validators]; exact grows, fun j lt => by rw [validators]; exact same j lt⟩,
          ?_⟩
        by_cases here : k = i
        · subst here
          have first : depositTargetPosition s d.pubkey d.withdrawalCredentials = some k := by
            unfold depositTargetPosition at known ⊢
            exact Array.findIdx?_of_prefix inside same known
          simp only [first, beq_self_eq_true, ↓reduceIte]
          simp [actualBalanceAt, before, after, value]
        · have kept : actualBalanceAt ⟨f, u1⟩ i = actualBalanceAt ⟨f, u⟩ i := by
            simp [actualBalanceAt, others i (Ne.symm here)]
          omega
      | none =>
        rcases applyPendingDeposit_new_arms known step with ⟨rfl, -⟩ |
          ⟨-, -, added, addedOk, arms⟩
        · exact ⟨⟨grows, same⟩, Nat.le_add_right _ _⟩
        -- From PQ, an exit at once keeps the validators pushed and the balances.
        obtain ⟨_, validators, balances⟩ : ∃ x : Validator,
            u1.validators.data = u.validators.data.push x ∧
              u1.balances.data = u.balances.data.push d.amount := by
          have pushed := addValidatorToRegistry_push addedOk matched
          rcases arms with eq | ⟨_, _, _, -, position, read, -, written⟩
          · rw [eq]; exact ⟨_, pushed⟩
          · obtain ⟨v, b, -, -⟩ := exitAtOnce_spec addedOk position read written
            exact ⟨_, v, by rw [b]; exact pushed.2⟩
        have small : i < u.balances.data.size := by
          have := matched; unfold BalancesMatch at this; omega
        refine ⟨⟨by rw [validators, Array.size_push]; omega, fun j lt => ?_⟩, ?_⟩
        · rw [validators, Array.getElem?_push]
          split
          · omega
          · exact same j lt
        · simp only [actualBalanceAt, balances, Array.getElem?_push, Nat.ne_of_lt small,
            ↓reduceIte]
          exact Nat.le_add_right _ _
    have later := appliedDeposits_balances rest u1 w matched1 one.1.1 one.1.2 ok i inside
    have two := one.2
    simp only [List.filter_cons]
    split
    · rename_i hit
      simp only [hit, ↓reduceIte] at two
      simp only [pendingAmount, List.map_cons, List.sum_cons] at later ⊢
      omega
    · rename_i miss
      simp only [miss, Bool.false_eq_true, ↓reduceIte] at two
      omega

/-- A deposit raises one balance by at most its amount, and keeps every other balance.

That balance is at the position its key first sits, or a new one at the end. -/
private theorem applyPendingDeposit_single_balance {f : Fork} {u u1 : BeaconState preset f}
    {d : PendingDeposit} (step : applyPendingDeposit config checks u d = .ok u1)
    (matched : BalancesMatch u) :
    ∃ p, (∀ i, i ≠ p → actualBalanceAt ⟨f, u1⟩ i = actualBalanceAt ⟨f, u⟩ i) ∧
      actualBalanceAt ⟨f, u1⟩ p ≤ actualBalanceAt ⟨f, u⟩ p + d.amount.toNat ∧
      (depositTargetPosition u d.pubkey d.withdrawalCredentials = some p ∨
        depositTargetPosition u d.pubkey d.withdrawalCredentials = none ∧
          u.validators.data.size ≤ p) := by
  cases known : depositTargetPosition u d.pubkey d.withdrawalCredentials with
  | some k =>
    obtain ⟨⟨balance, raised, before, after, value⟩, others⟩ :=
      applyPendingDeposit_known_balances known step
    refine ⟨k, fun i ne => by simp [actualBalanceAt, others i ne], ?_, .inl rfl⟩
    simp [actualBalanceAt, before, after, value]
  | none =>
    refine ⟨u.validators.data.size, ?_⟩
    have small : u.validators.data.size = u.balances.data.size := by
      have := matched; unfold BalancesMatch at this; omega
    rcases applyPendingDeposit_new_balances known step matched with
      same | pushed
    · refine ⟨fun i _ => by simp [actualBalanceAt, same], ?_, .inr ⟨rfl, le_rfl⟩⟩
      simp [actualBalanceAt, same]
    · refine ⟨fun i ne => ?_, ?_, .inr ⟨rfl, le_rfl⟩⟩
      · have other : i ≠ u.balances.data.size := by omega
        simp only [actualBalanceAt, pushed, Array.getElem?_push, other, ↓reduceIte]
      · simp [actualBalanceAt, pushed, small]

/-- A sum moves by at most what one term gains, and only when that term is in the sum. -/
private theorem sum_le_add_single (I : Finset ℕ) {g h : ℕ → ℕ} {p a : ℕ}
    (others : ∀ i, i ≠ p → g i = h i) (atP : g p ≤ h p + a) :
    ∑ i ∈ I, g i ≤ ∑ i ∈ I, h i + (if p ∈ I then a else 0) := by
  calc ∑ i ∈ I, g i ≤ ∑ i ∈ I, (h i + if p = i then a else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases e : p = i
        · subst e
          simpa using atP
        · simp [e, others i (Ne.symm e)]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq]

/-- A key that first sits at `j` at the start still first sits there while that prefix stays. -/
private theorem depositTarget_of_prefix {f : Fork} {s u : BeaconState preset f}
    (same : ∀ j < s.validators.data.size, u.validators.data[j]? = s.validators.data[j]?)
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32} {j : ℕ}
    (atS : depositTargetPosition s pubkey withdrawalCredentials = some j) :
    depositTargetPosition u pubkey withdrawalCredentials = some j := by
  unfold depositTargetPosition at atS ⊢
  obtain ⟨inside, hit, before⟩ := Array.findIdx?_eq_some_iff_getElem.mp atS
  have atU := same j inside
  rw [Array.getElem?_eq_getElem inside, Array.getElem?_eq_some_iff] at atU
  obtain ⟨insideU, eq⟩ := atU
  refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨insideU, by rw [eq]; exact hit, fun k lt => ?_⟩
  have atK := same k (Nat.lt_trans lt inside)
  rw [Array.getElem?_eq_getElem (Nat.lt_trans lt inside), Array.getElem?_eq_some_iff] at atK
  obtain ⟨_, eqK⟩ := atK
  rw [eqK]
  exact before k lt

/-- Applied deposits raise the balances from position `n` on by at most the deposits to new keys.

A new key is one that no validator had at the start. -/
private theorem appliedDeposits_appended_sum {f : Fork} {s : BeaconState preset f} (N : ℕ) :
    ∀ (A : List PendingDeposit) (u w : BeaconState preset f), BalancesMatch u →
      (∀ j < s.validators.data.size, u.validators.data[j]? = s.validators.data[j]?) →
      A.foldlM (applyPendingDeposit config checks) u = .ok w →
      ∑ i ∈ (Finset.range N).filter (s.validators.data.size ≤ ·), actualBalanceAt ⟨f, w⟩ i ≤
        ∑ i ∈ (Finset.range N).filter (s.validators.data.size ≤ ·), actualBalanceAt ⟨f, u⟩ i +
          pendingAmount (A.filter fun d =>
            depositTargetPosition s d.pubkey d.withdrawalCredentials == none)
  | [], u, w, _, _, ok => by
    cases ok
    simp [pendingAmount]
  | d :: rest, u, w, matched, same, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨u1, step, ok⟩ := ok
    have matched1 := (applyPendingDeposit_kept step).1 matched
    have same1 : ∀ j < s.validators.data.size,
        u1.validators.data[j]? = s.validators.data[j]? := fun j lt => by
      have atU := same j lt
      rw [Array.getElem?_eq_getElem lt] at atU ⊢
      exact applyPendingDeposit_getElem? step atU
    obtain ⟨p, others, atP, place⟩ := applyPendingDeposit_single_balance step matched
    have one := sum_le_add_single ((Finset.range N).filter (s.validators.data.size ≤ ·)) others atP
    have later := appliedDeposits_appended_sum N rest u1 w matched1 same1 ok
    -- A deposit to a key that some validator had at the start raises a balance before its size.
    have charged : (if p ∈ (Finset.range N).filter (s.validators.data.size ≤ ·) then
          d.amount.toNat else 0) ≤
        (if (depositTargetPosition s d.pubkey d.withdrawalCredentials == none) = true then
          d.amount.toNat else 0) := by
      cases atS : depositTargetPosition s d.pubkey d.withdrawalCredentials with
      | none => simp only [beq_self_eq_true, ↓reduceIte]; split <;> omega
      | some j =>
        have atU := depositTarget_of_prefix same atS
        have inside : j < s.validators.data.size := by
          unfold depositTargetPosition at atS
          exact (Array.findIdx?_eq_some_iff_getElem.mp atS).1
        have pj : p = j := by
          rcases place with known | ⟨none_u, -⟩
          · rw [atU, Option.some.injEq] at known
            exact known.symm
          · rw [atU] at none_u
            cases none_u
        subst pj
        simp only [Finset.mem_filter, Finset.mem_range, reduceCtorEq, beq_iff_eq, ↓reduceIte]
        split <;> omega
    simp only [List.filter_cons]
    split
    · rename_i hit
      simp only [hit, ↓reduceIte] at charged
      simp only [pendingAmount, List.map_cons, List.sum_cons] at later ⊢
      omega
    · rename_i miss
      simp only [miss, Bool.false_eq_true, ↓reduceIte] at charged
      omega

/-- Pending amounts grow with the filter. -/
private theorem pendingAmount_filter_le (l : List PendingDeposit) {p q : PendingDeposit → Bool}
    (le : ∀ d ∈ l, p d = true → q d = true) :
    pendingAmount (l.filter p) ≤ pendingAmount (l.filter q) := by
  -- The deposits that pass `p` are those of the `q` deposits that pass `p`.
  have kept : l.filter p = (l.filter q).filter p := by
    rw [List.filter_filter]
    exact List.filter_congr fun d member => by cases hp : p d <;> simp [hp, le d member]
  unfold pendingAmount
  rw [kept]
  exact Base.sum_map_filter_le

/-- A selection by status, filtered, weighs at most a selection by a weaker test.

Every entry that the filter keeps must pass the weaker test. -/
private theorem pendingAmount_select_filter_le {t u : Bool × Bool → Bool}
    {g : PendingDeposit → Bool} :
    ∀ {read : List PendingDeposit} {statuses : List (Bool × Bool)},
      (∀ p ∈ read.zip statuses, t p.2 = true → g p.1 = true → u p.2 = true) →
      pendingAmount ((selectByStatus t read statuses).filter g) ≤
        pendingAmount (selectByStatus u read statuses)
  | [], _, _ => by simp [pendingAmount]
  | _ :: _, [], _ => by simp [selectByStatus, pendingAmount]
  | d :: read, st :: statuses, each => by
    have rest := pendingAmount_select_filter_le (t := t) (u := u) (g := g) (read := read)
      (statuses := statuses) (fun p member => each p (List.mem_cons_of_mem _ member))
    have head := each (d, st) (by simp)
    simp only [selectByStatus_cons]
    unfold pendingAmount at rest ⊢
    by_cases ht : t st = true <;> by_cases hg : g d = true <;> by_cases hu : u st = true <;>
      simp only [ht, hg, hu, ↓reduceIte, List.filter_cons, List.map_cons, List.sum_cons,
        Bool.false_eq_true, forall_const, imp_false] at rest head ⊢ <;>
      omega

/-- From Electra, the pending deposits credit at most the limit of validators per epoch.

They credit the validators that do not withdraw at most the churn available. -/
theorem rise_pendingDeposits {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t)
    (matched : BalancesMatch s) :
    ∃ (credit : ℕ → ℕ) (keys : Finset ℕ),
      keys.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧ (∀ i ∉ keys, credit i = 0) ∧
      (∀ i < s.validators.data.size,
        actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i + credit i) ∧
      ∀ (U : Finset ℕ) (churn : Gwei), depositChurnLimit config s = .ok churn →
        (∀ i ∈ U, ∃ v, s.validators.data[i]? = some v ∧
          ¬ v.withdrawableEpoch < getCurrentEpoch s + 1) →
        ∑ i ∈ U, credit i ≤ (s.depositBalanceToConsume electra).toNat + churn.toNat := by
  obtain ⟨churn, available, stop, pass, read, applied, moved, churned, avail, statuses, facts,
    within, balances, -⟩ := pendingDeposits_pass ok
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
    have bound := appliedDeposits_balances applied s pass.state matched (Nat.le_refl _)
      (fun _ _ => rfl) facts.applies i inside
    simpa only [actualBalanceAt, balances] using bound
  · intro U churn' churnedOk hU
    rw [churnedOk] at churned
    cases churned
    -- The credits to the validators of `U` come from the deposits whose key first sits in `U`.
    let inU (d : PendingDeposit) : Bool := match tgt d with
      | some i => decide (i ∈ U)
      | none => false
    have split (A : List PendingDeposit) :
        ∑ i ∈ U, pendingAmount (A.filter fun d => tgt d == some i) =
          pendingAmount (A.filter inU) := by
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
    show ∑ i ∈ U, pendingAmount (applied.filter fun d => tgt d == some i) ≤ _
    rw [split, facts.appliedFilter]
    -- A deposit applied to a validator of `U` reads it as neither exiting nor withdrawn.
    --
    -- So it takes churn.
    have le := pendingAmount_select_filter_le (t := (· != (true, false)))
      (u := (· == (false, false))) (g := inU) (read := read) (statuses := statuses) (by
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
            cases hd)
    have used := facts.used
    have availLe := UInt64.le_iff_toNat_le.mp within
    simp only [UInt64.toNat_zero, Nat.zero_add] at used
    omega

/-- From Electra, pending deposits credit old keys and new validators at most what they process.

The processed amount and the next carry are at most the carry and the churn. -/
private theorem rise_pendingDeposits_appended_processed {f : Fork} {s t : BeaconState preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t)
    (matched : BalancesMatch s) :
    ∃ (credit : ℕ → ℕ) (processed : ℕ) (churn : Gwei),
      depositChurnLimit config s = .ok churn ∧
      -- At most `MAX_PENDING_DEPOSITS_PER_EPOCH` positions take a credit.
      (∃ K : Finset ℕ, K.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        ∀ i, 0 < credit i → i ∈ K) ∧
      processed + (t.depositBalanceToConsume electra).toNat ≤
        (s.depositBalanceToConsume electra).toNat + churn.toNat ∧
      (∀ i < s.validators.data.size,
        actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i + credit i) ∧
      ∀ (U : Finset ℕ) (N : ℕ),
        (∀ i ∈ U, ∃ v, s.validators.data[i]? = some v ∧
          ¬ v.withdrawableEpoch < getCurrentEpoch s + 1) →
        ∑ i ∈ U, credit i +
            ∑ i ∈ (Finset.range N).filter (s.validators.data.size ≤ ·), actualBalanceAt ⟨f, t⟩ i ≤
          processed := by
  obtain ⟨churn, available, stop, pass, read, applied, moved, churned, avail, statuses, facts,
    within, balances, carry⟩ := pendingDeposits_pass ok
  let tgt (d : PendingDeposit) := depositTargetPosition s d.pubkey d.withdrawalCredentials
  refine ⟨fun i => pendingAmount (applied.filter fun d => tgt d == some i), pass.processed.toNat,
    churn, churned, ⟨(applied.filterMap tgt).toFinset, ?_, ?_⟩, by omega, ?_, ?_⟩
  · -- The pass reads at most the limit, and applies some of what it reads.
    have read_le := facts.bounded
    have sub := facts.appliedSublist.length_le
    have card := List.toFinset_card_le (applied.filterMap tgt)
    have mapLe := List.length_filterMap_le tgt applied
    omega
  · intro i pos
    obtain ⟨d, member, hit⟩ : ∃ d ∈ applied, tgt d = some i := by
      by_contra none
      push Not at none
      have empty : applied.filter (fun d => tgt d == some i) = [] :=
        List.filter_eq_nil_iff.mpr fun d member => by simpa using none d member
      simp [empty, pendingAmount] at pos
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨d, member, hit⟩)
  · intro i inside
    have bound := appliedDeposits_balances applied s pass.state matched (Nat.le_refl _)
      (fun _ _ => rfl) facts.applies i inside
    simpa only [actualBalanceAt, balances] using bound
  intro U N hU
  -- The validators appended hold at most the deposits to new keys.
  have appended := appliedDeposits_appended_sum (config := config) (checks := checks) (s := s) N
    applied s pass.state matched (fun _ _ => rfl) facts.applies
  have zero : ∑ i ∈ (Finset.range N).filter (s.validators.data.size ≤ ·),
      actualBalanceAt ⟨f, s⟩ i = 0 := by
    refine Finset.sum_eq_zero fun i member => ?_
    have far := (Finset.mem_filter.mp member).2
    have := matched; unfold BalancesMatch at this
    simp [actualBalanceAt, Array.getElem?_eq_none (by omega : s.balances.data.size ≤ i)]
  rw [zero, Nat.zero_add] at appended
  have tBal : ∀ i, actualBalanceAt ⟨f, t⟩ i = actualBalanceAt ⟨f, pass.state⟩ i := fun i => by
    simp only [actualBalanceAt, balances]
  simp only [tBal]
  -- The credits come from the deposits whose key first sits in `U`, or no validator had.
  let inU (d : PendingDeposit) : Bool := match tgt d with
    | some i => decide (i ∈ U)
    | none => true
  have split (A : List PendingDeposit) :
      ∑ i ∈ U, pendingAmount (A.filter fun d => tgt d == some i) +
          pendingAmount (A.filter fun d => tgt d == none) =
        pendingAmount (A.filter inU) := by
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
      rw [Finset.sum_congr rfl (fun i _ => each i), Finset.sum_add_distrib]
      cases hd : tgt d with
      | none =>
        have key : inU d = true := by simp [inU, hd]
        simp only [List.filter_cons, key, hd, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
          Nat.zero_add, beq_self_eq_true]
        simp only [pendingAmount, List.map_cons, List.sum_cons] at ih ⊢
        omega
      | some j =>
        have key : inU d = decide (j ∈ U) := by simp [inU, hd]
        simp only [List.filter_cons, key, hd, Option.some.injEq, Finset.sum_ite_eq, reduceCtorEq,
          beq_iff_eq, ↓reduceIte]
        by_cases member : j ∈ U
        · simp only [member, ↓reduceIte, decide_true]
          simp only [pendingAmount, List.map_cons, List.sum_cons] at ih ⊢
          omega
        · simp only [member, ↓reduceIte, decide_false, Bool.false_eq_true]
          omega
  have total := split applied
  have appendedTgt : ∑ i ∈ (Finset.range N).filter (s.validators.data.size ≤ ·),
      actualBalanceAt ⟨f, pass.state⟩ i ≤ pendingAmount (applied.filter fun d => tgt d == none) :=
    appended
  -- A deposit applied to a validator of `U` or to a new key reads neither an exit nor a withdrawal.
  --
  -- So it takes churn.
  have le := pendingAmount_select_filter_le (t := (· != (true, false)))
    (u := (· == (false, false))) (g := inU) (read := read) (statuses := statuses) (by
      rintro ⟨d, st⟩ member applies inside
      cases hd : tgt d with
      | none =>
        obtain ⟨k, hk, at_k⟩ := List.getElem_of_mem member
        rw [List.getElem_zip] at at_k
        rw [List.length_zip] at hk
        have hr : k < read.length := by omega
        have hs : k < statuses.length := by omega
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp at_k
        have notWithdrawn := passStatus_not_withdrawn_of_absent delay facts hr hs hd
        simp only [bne_iff_ne, ne_eq] at applies
        simp only [beq_iff_eq]
        revert notWithdrawn applies
        cases statuses[k] with
        | mk a b =>
          intro notWithdrawn applies
          simp only at notWithdrawn
          subst notWithdrawn
          cases a
          · rfl
          · exact absurd rfl applies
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
          cases hd)
  have used := facts.used
  have availLe := UInt64.le_iff_toNat_le.mp within
  simp only [UInt64.toNat_zero, Nat.zero_add] at used
  rw [← facts.appliedFilter] at le
  omega

/-- **From Electra, pending deposits credit old keys and new validators at most the churn.**

The credits to validators that do not withdraw and the appended balances sum to at most the churn.

A deposit to a key that no validator had reads it as not withdrawn, so it takes churn. -/
theorem rise_pendingDeposits_appended {f : Fork} {s t : BeaconState preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t)
    (matched : BalancesMatch s) :
    ∃ credit : ℕ → ℕ,
      (∀ i < s.validators.data.size,
        actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i + credit i) ∧
      ∀ (U : Finset ℕ) (N : ℕ) (churn : Gwei), depositChurnLimit config s = .ok churn →
        (∀ i ∈ U, ∃ v, s.validators.data[i]? = some v ∧
          ¬ v.withdrawableEpoch < getCurrentEpoch s + 1) →
        ∑ i ∈ U, credit i +
            ∑ i ∈ (Finset.range N).filter (s.validators.data.size ≤ ·), actualBalanceAt ⟨f, t⟩ i ≤
          (s.depositBalanceToConsume electra).toNat + churn.toNat := by
  obtain ⟨credit, processed, churn, churned, -, carry, bound, sum⟩ :=
    rise_pendingDeposits_appended_processed delay ok matched
  refine ⟨credit, bound, fun U N churn' churnedOk hU => ?_⟩
  rw [churned, Except.ok.injEq] at churnedOk
  subst churnedOk
  have := sum U N hU
  omega

/-- **From Electra, pending deposits credit old keys and new validators what the carry lost.**

At most `MAX_PENDING_DEPOSITS_PER_EPOCH` positions take a credit.

The credits to unwithdrawn keys, the appended balances and the next carry fit the carry and churn.

So the credits along a run telescope through the carry. -/
theorem rise_pendingDeposits_appended_carry {f : Fork} {s t : BeaconState preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t)
    (matched : BalancesMatch s) :
    ∃ credit : ℕ → ℕ,
      (∃ K : Finset ℕ, K.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        ∀ i, 0 < credit i → i ∈ K) ∧
      (∀ i < s.validators.data.size,
        actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i + credit i) ∧
      ∀ (U : Finset ℕ) (N : ℕ) (churn : Gwei), depositChurnLimit config s = .ok churn →
        (∀ i ∈ U, ∃ v, s.validators.data[i]? = some v ∧
          ¬ v.withdrawableEpoch < getCurrentEpoch s + 1) →
        ∑ i ∈ U, credit i +
            ∑ i ∈ (Finset.range N).filter (s.validators.data.size ≤ ·), actualBalanceAt ⟨f, t⟩ i +
            (t.depositBalanceToConsume electra).toNat ≤
          (s.depositBalanceToConsume electra).toNat + churn.toNat := by
  obtain ⟨credit, processed, churn, churned, count, carry, bound, sum⟩ :=
    rise_pendingDeposits_appended_processed delay ok matched
  refine ⟨credit, count, bound, fun U N churn' churnedOk hU => ?_⟩
  rw [churned, Except.ok.injEq] at churnedOk
  subst churnedOk
  have := sum U N hU
  omega

/-- A consolidation moves at most the effective balance of a due source that is not slashed. -/
def consolidationGain {f : Fork} (s : BeaconState preset f) (next : Epoch)
    (c : PendingConsolidation) : ℕ :=
  match s.validators.data[c.sourceIndex.toNat]? with
  | some w => if w.slashed = false ∧ w.withdrawableEpoch ≤ next then w.effectiveBalance.toNat
    else 0
  | none => 0

/-- A pass of the consolidations keeps the registry and credits each target at most its gains. -/
theorem passConsolidations_gain {f : Fork} {next : Epoch} :
    ∀ {list : List PendingConsolidation} {s : BeaconState preset f} {result},
      passPendingConsolidations next s list = .ok result →
      result.1.validators = s.validators ∧
      ∀ i, actualBalanceAt ⟨f, result.1⟩ i ≤ actualBalanceAt ⟨f, s⟩ i +
        (list.map fun c => if c.targetIndex.toNat = i then consolidationGain s next c else 0).sum
  | [], _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, fun _ => Nat.le_add_right _ _⟩
  | consolidation :: rest, s, result, computed => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source sourceOk
    have sourceRead := getValidator_eq_ok_iff.mp (liftAccessor_ok.mp sourceOk)
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      obtain ⟨same, bound⟩ := passConsolidations_gain recur
      refine ⟨same, fun i => (bound i).trans ?_⟩
      simp only [List.map_cons, List.sum_cons]
      omega
    split at computed
    · cases computed
      exact ⟨rfl, fun _ => Nat.le_add_right _ _⟩
    rename_i notSlashed waiting
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i loweredState loweredOk
    split at computed
    · cases computed
    rename_i raisedState raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    have lowered := liftAccessor_ok.mp loweredOk
    have raised := liftAccessor_ok.mp raisedOk
    have validators : raisedState.validators = s.validators :=
      (increaseBalance_validators raised).trans (decreaseBalance_validators lowered)
    obtain ⟨same, bound⟩ := passConsolidations_gain recur
    have gains : ∀ c, consolidationGain raisedState next c = consolidationGain s next c := by
      intro c
      simp only [consolidationGain, validators]
    simp only [gains] at bound
    refine ⟨same.trans validators, fun i => ?_⟩
    have down := actualBalanceAt_decreaseBalance lowered i
    have up := actualBalanceAt_increaseBalance raised i
    have head : (if consolidation.targetIndex.toNat = i then
        consolidationGain s next consolidation else 0) =
        if consolidation.targetIndex.toNat = i then source.effectiveBalance.toNat else 0 := by
      have clear : source.slashed = false := by simpa using notSlashed
      have due : source.withdrawableEpoch ≤ next := UInt64.not_lt.mp waiting
      simp [consolidationGain, sourceRead, clear, due]
    have moved := UInt64.toNat_min ‹Gwei› source.effectiveBalance
    have movedLe : (min ‹Gwei› source.effectiveBalance).toNat ≤ source.effectiveBalance.toNat := by
      rw [moved]; exact Nat.min_le_right _ _
    have later := bound i
    simp only [List.map_cons, List.sum_cons, head]
    split at up <;> split <;> omega

/-- **A consolidation pass lowers no balance at a position that is no source of the list.** -/
theorem passConsolidations_ge {f : Fork} {next : Epoch} :
    ∀ {list : List PendingConsolidation} {s : BeaconState preset f} {result},
      passPendingConsolidations next s list = .ok result →
      ∀ i, (∀ c ∈ list, c.sourceIndex.toNat ≠ i) →
        actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, result.1⟩ i
  | [], _, _, computed, _, _ => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact Nat.le_refl _
  | consolidation :: rest, s, result, computed, i, apart => by
    have restApart : ∀ c ∈ rest, c.sourceIndex.toNat ≠ i :=
      fun c member => apart c (List.mem_cons_of_mem _ member)
    have headApart := apart consolidation List.mem_cons_self
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      exact passConsolidations_ge recur i restApart
    split at computed
    · cases computed
      exact Nat.le_refl _
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i loweredState loweredOk
    split at computed
    · cases computed
    rename_i raisedState raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    have down := actualBalanceAt_decreaseBalance (liftAccessor_ok.mp loweredOk) i
    have up := actualBalanceAt_increaseBalance (liftAccessor_ok.mp raisedOk) i
    have later := passConsolidations_ge recur i restApart
    simp only [headApart, ↓reduceIte, Nat.sub_zero] at down
    dsimp only at later ⊢
    split at up <;> omega

/-- The builder payments of an epoch keep the balances and the registry. -/
theorem paymentsEdge_balances_validators {f : Fork} {s t : BeaconState preset f}
    (edge : EpochStage.Edge config checks .payments s t) :
    t.balances = s.balances ∧ t.validators = s.validators := by
  simp only [EpochStage.Edge] at edge
  split at edge
  · rw [processBuilderPendingPayments_eq edge]
    exact ⟨rfl, rfl⟩
  · subst edge
    exact ⟨rfl, rfl⟩

/-- The slashings of an epoch never raise a balance. -/
private theorem slashings_lower {f : Fork} {s t : BeaconState preset f}
    (ok : processSlashings s = .ok t) (i : ℕ) :
    actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i := by
  rcases later : t.balances.data[i]? with _ | balance
  · simp [actualBalanceAt, later]
  · obtain ⟨earlier, found, le⟩ := balanceNotRaised_processSlashings ok i balance later
    simpa [actualBalanceAt, later, found] using UInt64.le_iff_toNat_le.mp le

/-! ### The end of an epoch -/

/-- The update of one effective balance changes only the validator at its position.

It keeps the other fields of that validator and every balance. -/
private theorem updateEffectiveBalance_read {f : Fork} {s t : BeaconState preset f} {j : ℕ}
    (ok : updateEffectiveBalance s j = .ok t) :
    t.balances = s.balances ∧ ∃ validator balance cap next,
      s.validators.data[j]? = some validator ∧ s.balances.data[j]? = some balance ∧
      updatedEffectiveBalance preset cap balance validator.effectiveBalance = .ok next ∧
      ∀ i, t.validators.data[i]? =
        if i = j then some { validator with effectiveBalance := next }
        else s.validators.data[i]? := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, balance, read, next, updated, set⟩ := ok
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, validator, balance, _, next, getValidatorAt_eq_ok_iff.mp found,
    getBalanceAt_eq_ok_iff.mp read, updated, fun i => ?_⟩
  by_cases same : i = j
  · subst i
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  · simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Ne.symm same, same]

/-- The update of the effective balances keeps every other field of each validator. -/
private theorem effectiveUpdates_others {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : ℕ) :
    (t.validators.data[i]?).map withoutEffective =
      (s.validators.data[i]?).map withoutEffective := by
  refine processEffectiveBalanceUpdates_induction
    (fun w : BeaconState preset f =>
      (w.validators.data[i]?).map withoutEffective = (s.validators.data[i]?).map withoutEffective)
    (fun a j b prior step => ?_) rfl ok
  obtain ⟨_, validator, _, _, next, found, _, _, reads⟩ := updateEffectiveBalance_read step
  rw [reads i]
  split
  · rename_i here
    subst here
    rw [← prior, found]
    rfl
  · exact prior

private theorem rise_update {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) {i : ℕ} {v : Validator}
    (found : s.validators.data[i]? = some v) :
    effectiveAt ⟨f, t⟩ i ≤ v.effectiveBalance.toNat ∨
      (v.effectiveBalance.toNat + preset.upwardBand < actualBalanceAt ⟨f, s⟩ i ∧
        effectiveAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i ∧
        effectiveAt ⟨f, t⟩ i ≤ (withdrawalMaxEffectiveBalance preset f v).toNat) := by
  obtain ⟨balance, balanceRead⟩ := processEffectiveBalanceUpdates_owned ok found
  obtain ⟨next, read, updated⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq ok found balanceRead
  have balanceValue : balance.toNat = actualBalanceAt ⟨f, s⟩ i := by
    simp [actualBalanceAt, balanceRead]
  have eff : effectiveAt ⟨f, t⟩ i = next.toNat := by
    simp [effectiveAt, read]
  rw [eff, ← balanceValue]
  rcases updatedEffectiveBalance_split updated with ⟨rfl, -, -⟩ | ⟨rfl, crossed⟩
  · exact .inl (Nat.le_refl _)
  · have value : (min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
        (withdrawalMaxEffectiveBalance preset f v)).toNat =
        min (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
          (withdrawalMaxEffectiveBalance preset f v).toNat := by
      rw [UInt64.toNat_min, Base.Uint64.toNat_sub_mod]
    rw [value]
    have := Nat.mod_le balance.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    have low := Nat.min_le_left (balance.toNat - balance.toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat) (withdrawalMaxEffectiveBalance preset f v).toNat
    rcases crossed with down | up
    · exact .inl (by omega)
    · exact .inr ⟨up, by omega, Nat.min_le_right _ _⟩

/-- The pending consolidations move balances only, so they keep the registry. -/
private theorem pendingConsolidations_validators {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingConsolidations s electra = .ok t) :
    t.validators = s.validators := by
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i passed
  cases ok
  exact (passConsolidations_gain passed).1

/-- **From Electra, the pending consolidations lower no balance at a position no queued source.** -/
theorem processPendingConsolidations_ge {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingConsolidations s electra = .ok t) (i : ℕ)
    (apart : ∀ c ∈ (s.pendingConsolidations electra).data.toList, c.sourceIndex.toNat ≠ i) :
    actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i := by
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i passed
  cases ok
  exact passConsolidations_ge passed i apart

/-- The pending balances keep every existing validator. -/
private theorem pendingBalances_validators {f : Fork} {s t : BeaconState preset f}
    (ok : processPendingBalances config checks s = .ok t) (i : ℕ)
    (inside : i < s.validators.data.size) :
    t.validators.data[i]? = s.validators.data[i]? := by
  unfold processPendingBalances at ok
  split at ok
  · rename_i electra
    obtain ⟨deposited, depositedOk, consolidatedOk⟩ := bind_ok_iff.mp ok
    rw [pendingConsolidations_validators consolidatedOk]
    exact pendingDeposits_validators depositedOk i inside
  · cases ok; rfl

/-- The activity test of a fork is the ordinary one. -/
private theorem isActiveAtFork_of_early {f : Fork} {s : BeaconState preset f} (_early : f < .pq)
    (epoch : Epoch) (i : ℕ) : isActiveAtFork s epoch i = isActiveAt s epoch i := by
  simp only [isActiveAtFork, isActiveAt, isActiveValidatorAtFork]

/-- Two registries that agree on a position, up to its effective balance, agree on its activity. -/
private theorem isActiveAt_eq_of_others {f g : Fork} {a : BeaconState preset f}
    {b : BeaconState preset g} {i : ℕ} (epoch : Epoch)
    (same : (b.validators.data[i]?).map withoutEffective =
      (a.validators.data[i]?).map withoutEffective) :
    isActiveAt b epoch i = isActiveAt a epoch i := by
  unfold isActiveAt
  cases hb : b.validators.data[i]? <;> cases ha : a.validators.data[i]? <;>
    simp only [hb, ha, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at same ⊢
  rename_i w v
  have activation := congrArg Validator.activationEpoch same
  have exit := congrArg Validator.exitEpoch same
  simp only at activation exit
  simp only [Option.getD_some, isActiveValidator, activation, exit]

/-- **`rise_epoch_full`, with the deposit carry the stages after the pending balances keep.** -/
theorem rise_epoch_full_carry {f : Fork} {c t : BeaconState preset f} (altair : .altair ≤ f)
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
          w.withdrawalCredentials = v.withdrawalCredentials) ∧
      (ExitsOrdered c → ExitsOrdered reset) ∧ (BalancesMatch c → BalancesMatch reset) ∧
      (PendingConsolidationInvariant config c → PendingConsolidationInvariant config reset) ∧
      reset.pendingConsolidations = c.pendingConsolidations ∧
      reset.depositBalanceToConsume = c.depositBalanceToConsume ∧
      -- From PQ the attesting sets stay up to the pending balances.
      SetsKept c reset ∧
      -- From Electra the steps up to the pending balances exit only activated validators.
      (.pectra ≤ f → ∀ (i : ℕ) (v w : Validator), c.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch c) ∧
      -- The stages after the pending balances keep the deposit carry.
      t.depositBalanceToConsume = before.depositBalanceToConsume ∧
      -- The steps up to the pending balances append no validator.
      reset.validators.data.size = c.validators.data.size := by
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
  have credReset : ∀ (i : ℕ) (v : Validator), c.validators.data[i]? = some v → ∃ w,
      reset.validators.data[i]? = some w ∧ w.withdrawalCredentials = v.withdrawalCredentials := by
    intro i v found
    obtain ⟨w, read, same⟩ :=
      (processRegistryUpdates_kept gOk).1 i v (by rw [rewardedV]; exact found)
    exact ⟨w, by rw [eRec.1, lSame]; exact read, same.2.2.1⟩
  -- Activity at the reset reads the registry after the epoch, which keeps it.
  have activeReset : ∀ epoch ≤ activityFixedEpoch c, ∀ i,
      isActiveAt reset epoch i = isActiveAt c epoch i := by
    intro epoch le i
    by_cases inside : i < reset.validators.data.size
    · have others : (t.validators.data[i]?).map withoutEffective =
          (reset.validators.data[i]?).map withoutEffective := by
        rw [last, effectiveUpdates_others uOk i, paidV]
        by_cases electra : .pectra ≤ f
        · have dOk : processPendingDeposits config checks reset electra = .ok deposited := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte, processPendingDepositsAtFork]
              using dE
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
    fun h => ?_, fun h => ?_, ?_, ?_, ?_,
    fun electra _ _ _ found read unset set => epochTrace_exit_activated altair electra
      (.cons jA (.cons sA (.cons rA (.cons gA (.cons lA (.cons eA .nil)))))) found read unset
      set, ?_, ?_⟩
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
  · rw [(EpochTrace.records (by decide) rest).2.2.2.1, uE.depositCarry nofun,
      pE.depositCarry nofun]
  · have same := (sameSizes_processRegistryUpdates gOk).1
    rw [← sizeR, same, rewardedV]

/-- `rise_epoch`, and the steps up to the pending balances append no validator. -/
theorem rise_epoch_full {f : Fork} {c t : BeaconState preset f} (altair : .altair ≤ f)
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
          w.withdrawalCredentials = v.withdrawalCredentials) ∧
      (ExitsOrdered c → ExitsOrdered reset) ∧ (BalancesMatch c → BalancesMatch reset) ∧
      (PendingConsolidationInvariant config c → PendingConsolidationInvariant config reset) ∧
      reset.pendingConsolidations = c.pendingConsolidations ∧
      reset.depositBalanceToConsume = c.depositBalanceToConsume ∧
      -- From PQ the attesting sets stay up to the pending balances.
      SetsKept c reset ∧
      -- From Electra the steps up to the pending balances exit only activated validators.
      (.pectra ≤ f → ∀ (i : ℕ) (v w : Validator), c.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch c) ∧
      -- The steps up to the pending balances append no validator.
      reset.validators.data.size = c.validators.data.size := by
  obtain ⟨justified, scored, rewarded, reset, before, after, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, -, last⟩ :=
    rise_epoch_full_carry altair ok
  exact ⟨justified, scored, rewarded, reset, before, after, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, last⟩

/-- From Altair, the steps of an epoch transition up to the pending balances.

Up to the pending balances the steps keep the slot, the queue, the churn left and activity.

They also keep effective balances, credentials and slashes.

They keep assigned exits.

The total active balance reads without error after them, since the slashings read it. -/
theorem rise_epoch {f : Fork} {c t : BeaconState preset f} (altair : .altair ≤ f)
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
          w.withdrawalCredentials = v.withdrawalCredentials) ∧
      (ExitsOrdered c → ExitsOrdered reset) ∧ (BalancesMatch c → BalancesMatch reset) ∧
      (PendingConsolidationInvariant config c → PendingConsolidationInvariant config reset) ∧
      reset.pendingConsolidations = c.pendingConsolidations ∧
      reset.depositBalanceToConsume = c.depositBalanceToConsume ∧
      -- From PQ the attesting sets stay up to the pending balances.
      SetsKept c reset ∧
      -- From Electra the steps up to the pending balances exit only activated validators.
      (.pectra ≤ f → ∀ (i : ℕ) (v w : Validator), c.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch c) := by
  obtain ⟨justified, scored, rewarded, reset, before, after, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, -⟩ :=
    rise_epoch_full altair ok
  exact ⟨justified, scored, rewarded, reset, before, after, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩

/-- The effective balance that position `i` gains at a slot whose upgrades cross into PQ.

It is the read after the upgrades, less the read after the slot's own transition.

It reads the slot's actual `advanceSlot` output, and is 0 at every other step.

It is always 0 (`Run.mergeGain_eq_zero_always`): no upgrade raises an effective balance. -/
noncomputable def Step.mergeGain {u w : ForkedBeaconState preset}
    (step : Step config checks u w) (i : ℕ) : ℕ :=
  match step with
  | .slot _ =>
    if u.fork < .pq ∧ .pq ≤ w.fork then
      match advanceSlot config checks u.state with
      | .ok a => effectiveAt w i - effectiveAt ⟨u.fork, a⟩ i
      | .error _ => 0
    else 0
  | .block _ _ _ _ => 0

/-- The upgrade gains of position `i` over the steps of a run. -/
noncomputable def Run.mergeGain {x y : ForkedBeaconState preset} :
    Run config checks x y → ℕ → ℕ
  | .nil, _ => 0
  | .snoc pre step, i => pre.mergeGain i + step.mergeGain i

theorem Run.mergeGain_append {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (tail : Run config checks m y) (i : ℕ) :
    (pre.append tail).mergeGain i = pre.mergeGain i + tail.mergeGain i := by
  induction tail with
  | nil => rfl
  | snoc _ step ih =>
    change (_ : Run config checks _ _).mergeGain i + step.mergeGain i = _
    rw [ih, Run.mergeGain, Nat.add_assoc]

/-- A run that ends before PQ has no upgrade gain. -/
theorem Run.mergeGain_eq_zero {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (early : y.fork < .pq) (i : ℕ) : run.mergeGain i = 0 := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    have zero := ih (Nat.lt_of_le_of_lt step.chainStep.fork_le early)
    cases step with
    | slot ok =>
      simp only [Run.mergeGain, Step.mergeGain, zero, Nat.zero_add]
      rw [ite_eq_right_iff]
      exact fun crossed => absurd crossed.2 (Nat.not_le_of_lt early)
    | block engine signed due ok => simp [Run.mergeGain, Step.mergeGain, zero]

/-- A run that starts at PQ has no upgrade gain. -/
theorem Run.mergeGain_eq_zero_of_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (late : .pq ≤ x.fork) (i : ℕ) : run.mergeGain i = 0 := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    have zero := ih
    have middle := Nat.le_trans late (fork_le_of_chainSteps pre.chainSteps)
    cases step with
    | slot ok =>
      simp only [Run.mergeGain, Step.mergeGain, zero, Nat.zero_add]
      rw [ite_eq_right_iff]
      exact fun crossed => absurd middle (Nat.not_le_of_lt crossed.1)
    | block engine signed due ok => simp [Run.mergeGain, Step.mergeGain, zero]

/-- A run that keeps its fork has no upgrade gain. -/
theorem Run.mergeGain_eq_zero_of_fork_eq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (same : x.fork = y.fork) (i : ℕ) : run.mergeGain i = 0 := by
  by_cases early : y.fork < .pq
  · exact run.mergeGain_eq_zero early i
  · exact run.mergeGain_eq_zero_of_pq (same ▸ Nat.le_of_not_lt early) i

/-- No step gains effective balance at its upgrades, since no upgrade raises one. -/
theorem Step.mergeGain_eq_zero {u w : ForkedBeaconState preset} (step : Step config checks u w)
    (i : ℕ) : step.mergeGain i = 0 := by
  cases step with
  | block engine signed due ok => rfl
  | slot ok =>
    simp only [Step.mergeGain]
    split
    · split
      · rename_i advanced advancedOk
        obtain ⟨next, nextAdvanced, upgraded⟩ := bind_ok_iff.mp ok
        rw [advancedOk] at nextAdvanced
        cases nextAdvanced
        exact Nat.sub_eq_zero_of_le (processUpgrades_effectiveAt_le upgraded i)
      · rfl
    · rfl

/-- No run gains effective balance at its upgrades. -/
theorem Run.mergeGain_eq_zero_always {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (i : ℕ) : run.mergeGain i = 0 := by
  induction run with
  | nil => rfl
  | snoc pre step ih => simp only [Run.mergeGain, ih, step.mergeGain_eq_zero, Nat.add_zero]

/-- **`rise_edge_full`, with the deposit carry after the slot.**

The slot's upgrades and the stages after the pending balances keep it. -/
theorem rise_edge_full_carry {z z' : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok z')
    (altair : .altair ≤ z.fork)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1) :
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
      -- From Electra the steps up to the pending balances exit only activated validators.
      (.pectra ≤ z.fork → ∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch z.state) ∧
      -- An effective balance after the slot rises only past the upward band.
      --
      -- It rises to at most the balance after the pending balances and the largest value before.
      --
      (∀ (i : ℕ) (v : Validator), z.state.validators.data[i]? = some v →
        effectiveAt z' i ≤
            v.effectiveBalance.toNat ∨
          (v.effectiveBalance.toNat + preset.upwardBand < actualBalanceAt ⟨z.fork, before⟩ i ∧
            effectiveAt z' i ≤
              actualBalanceAt ⟨z.fork, before⟩ i ∧
            effectiveAt z' i ≤
              (withdrawalMaxEffectiveBalance preset z.fork v).toNat)) ∧
      -- A key appended after the reset, which no consolidation drains, rises to its balance.
      (BalancesMatch z.state →
        (∀ (electra : .pectra ≤ z.fork), ∀ c ∈ (z.state.pendingConsolidations electra).data.toList,
          c.sourceIndex.toNat < z.state.validators.data.size) →
        ∀ i, reset.validators.data.size ≤ i →
          effectiveAt z' i ≤ actualBalanceAt ⟨z.fork, before⟩ i) ∧
      -- The slot's upgrades and the stages after the pending balances keep the deposit carry.
      (if h : .pectra ≤ z'.fork then (z'.state.depositBalanceToConsume h).toNat else 0) =
        (if h : .pectra ≤ z.fork then (before.depositBalanceToConsume h).toNat else 0) ∧
      -- The steps up to the pending balances append no validator.
      reset.validators.data.size = z.state.validators.data.size := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  have slotAfter : z'.state.slot = run.next := processUpgrades_slot upgraded
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedOk := run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at cachedOk epochedOk
  obtain ⟨_, epochedOk⟩ | ⟨inside, _⟩ := epochIfLast_cases epochedOk
  swap
  · have same := nextSlot_epoch_of_inside run.next_toNat inside
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slotAfter] at next
    omega
  obtain ⟨justified, scored, rewarded, reset, before, after, justifiedOk, scoredOk, rewardedOk,
    lower, pendingOk, ⟨paid, paidEdge, updated⟩, validators, slot, size, active, kept, life, wd,
    total, persist, cred, exits, matched, holds, queue, carry, sets, exitAct, carryT, sizeEq⟩ :=
    rise_epoch_full_carry altair epochedOk
  refine ⟨_, justified, scored, rewarded, reset, before, cachedOk, justifiedOk, scoredOk,
    rewardedOk, lower, pendingOk, slot, size, active, kept,
    RegistryLifecycle.trans (RegistryLifecycle.of_data (by rfl)) life,
    wd, total, persist, exits,
    matched, holds, queue,
    carry, SetsKept.trans SetsKept.of_eq sets,
    fun electra i v w found read unset set => by
      simpa [getCurrentEpoch, cachedEq] using
        exitAct electra i v w (by simpa [cachedEq] using found) read unset set,
    fun i v found => ?_, fun holdsZ sourcesZ i far => ?_,
    (depositCarry_processUpgrades upgraded).trans
      (by dsimp only [AdvanceSlotRun.result]; rw [carryT]),
    by rw [sizeEq]⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨w, read, sameKeys⟩ := cred i v found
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
    by_cases early : z.fork < .pq
    swap
    · -- From PQ no upgrade is due, so the slot ends at its own transition.
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨z.fork, run.result⟩)
        (Nat.le_of_not_lt early) upgraded
      exact Nat.sub_le _ _
    by_cases crossed : Fork.pq ≤ z'.fork
    · simp only [Step.mergeGain, early, crossed, and_self, ↓reduceIte, advancedOk]
      omega
    · exact (Nat.sub_le _ _).trans
        (balanceDrift_upgrades_upper_of_lt_pq upgraded (Nat.lt_of_not_le crossed) i)
  rw [Step.mergeGain_eq_zero, Nat.sub_zero] at upgradedLe
  have endSame : effectiveAt ⟨z.fork, run.result⟩ i =
      effectiveAt ⟨z.fork, after⟩ i := by
    simp only [effectiveAt, validators]
  have capSame : withdrawalMaxEffectiveBalance preset z.fork w =
      withdrawalMaxEffectiveBalance preset z.fork v := by
    unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance hasCompoundingWithdrawalCredential
    rw [sameKeys]
  rw [← effective, ← capSame]
  rcases rise_update updated readPaid with low | ⟨crossed, belowBalance, belowCap⟩
  · exact .inl (by omega)
  · rw [paidBalance] at crossed belowBalance
    exact .inr ⟨crossed, by omega, by omega⟩
  -- A key appended after the reset.
  --
  -- Off the crossing the upgrades raise no effective balance; at it the gain is charged.
  have upgradedLe : effectiveAt z' i - (Step.slot ok : Step config checks z z').mergeGain i ≤
      effectiveAt ⟨z.fork, run.result⟩ i := by
    by_cases early : z.fork < .pq
    swap
    · -- From PQ no upgrade is due, so the slot ends at its own transition.
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨z.fork, run.result⟩)
        (Nat.le_of_not_lt early) upgraded
      exact Nat.sub_le _ _
    by_cases crossed : Fork.pq ≤ z'.fork
    · simp only [Step.mergeGain, early, crossed, and_self, ↓reduceIte, advancedOk]
      omega
    · exact (Nat.sub_le _ _).trans
        (balanceDrift_upgrades_upper_of_lt_pq upgraded (Nat.lt_of_not_le crossed) i)
  rw [Step.mergeGain_eq_zero, Nat.sub_zero] at upgradedLe
  have endSame : effectiveAt ⟨z.fork, run.result⟩ i = effectiveAt ⟨z.fork, after⟩ i := by
    simp only [effectiveAt, validators]
  have paidV : paid.validators = before.validators :=
    paidEdge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩
  have paidBalance : actualBalanceAt ⟨z.fork, paid⟩ i = actualBalanceAt ⟨z.fork, before⟩ i := by
    simp only [actualBalanceAt,
      paidEdge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩]
  have sz : z.state.validators.data.size ≤ reset.validators.data.size := size
  cases readPaid : paid.validators.data[i]? with
  | none =>
    have others := effectiveUpdates_others updated i
    rw [readPaid, Option.map_none] at others
    have absent : after.validators.data[i]? = none := by
      cases h : after.validators.data[i]? with
      | none => rfl
      | some _ => rw [h] at others; cases others
    have zero : effectiveAt ⟨z.fork, after⟩ i = 0 := by simp [effectiveAt, absent]
    omega
  | some w =>
    -- Its effective balance is at most its balance after the pending balances.
    have wLe : w.effectiveBalance.toNat ≤ actualBalanceAt ⟨z.fork, before⟩ i := by
      rw [paidV] at readPaid
      unfold processPendingBalances at pendingOk
      split at pendingOk
      · rename_i electra
        obtain ⟨deposited, depositedOk, consolidatedOk⟩ := bind_ok_iff.mp pendingOk
        change processPendingDeposits config checks reset electra = .ok deposited at depositedOk
        rw [pendingConsolidations_validators consolidatedOk] at readPaid
        obtain ⟨b, readB, le⟩ :=
          processPendingDeposits_appended_effective_le depositedOk (matched holdsZ) far readPaid
        have ge := processPendingConsolidations_ge consolidatedOk i (fun c member => by
          rw [show deposited.pendingConsolidations = reset.pendingConsolidations from
            processPendingDeposits_pendingConsolidations depositedOk] at member
          have queued : c ∈ (z.state.pendingConsolidations electra).data.toList := by
            have q : reset.pendingConsolidations = z.state.pendingConsolidations := queue
            rw [q] at member
            exact member
          have := sourcesZ electra c queued
          omega)
        have bd : actualBalanceAt ⟨z.fork, deposited⟩ i = b.toNat := by
          simp [actualBalanceAt, readB]
        omega
      · simp only [pure, Except.pure, Except.ok.injEq] at pendingOk
        subst pendingOk
        rw [Array.getElem?_eq_none far] at readPaid
        cases readPaid
    rcases rise_update updated readPaid with low | ⟨-, belowBalance, -⟩
    · omega
    · rw [paidBalance] at belowBalance
      omega

/-- From Altair, the slot that ends an epoch, read from its last state, with its appended keys.

A key appended after the reset, which no queued consolidation drains, rises to its balance at most.

That balance is read after the pending balances. -/
theorem rise_edge_full {z z' : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok z')
    (altair : .altair ≤ z.fork)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1) :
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
      -- From Electra the steps up to the pending balances exit only activated validators.
      (.pectra ≤ z.fork → ∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch z.state) ∧
      -- An effective balance after the slot rises only past the upward band.
      --
      -- It rises to at most the balance after the pending balances and the largest value before.
      --
      (∀ (i : ℕ) (v : Validator), z.state.validators.data[i]? = some v →
        effectiveAt z' i ≤
            v.effectiveBalance.toNat ∨
          (v.effectiveBalance.toNat + preset.upwardBand < actualBalanceAt ⟨z.fork, before⟩ i ∧
            effectiveAt z' i ≤
              actualBalanceAt ⟨z.fork, before⟩ i ∧
            effectiveAt z' i ≤
              (withdrawalMaxEffectiveBalance preset z.fork v).toNat)) ∧
      -- A key appended after the reset, which no consolidation drains, rises to its balance.
      (BalancesMatch z.state →
        (∀ (electra : .pectra ≤ z.fork), ∀ c ∈ (z.state.pendingConsolidations electra).data.toList,
          c.sourceIndex.toNat < z.state.validators.data.size) →
        ∀ i, reset.validators.data.size ≤ i →
          effectiveAt z' i ≤ actualBalanceAt ⟨z.fork, before⟩ i) ∧
      -- The steps up to the pending balances append no validator.
      reset.validators.data.size = z.state.validators.data.size := by
  obtain ⟨cached, justified, scored, rewarded, reset, before, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, -, last⟩ :=
    rise_edge_full_carry ok altair next
  exact ⟨cached, justified, scored, rewarded, reset, before, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, last⟩

/-- From Altair, the slot that ends an epoch, read from its last state. -/
theorem rise_edge {z z' : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok z')
    (altair : .altair ≤ z.fork)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1) :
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
      -- From Electra the steps up to the pending balances exit only activated validators.
      (.pectra ≤ z.fork → ∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch z.state) ∧
      -- An effective balance after the slot rises only past the upward band.
      --
      -- It rises to at most the balance after the pending balances and the largest value before.
      --
      ∀ (i : ℕ) (v : Validator), z.state.validators.data[i]? = some v →
        effectiveAt z' i ≤
            v.effectiveBalance.toNat ∨
          (v.effectiveBalance.toNat + preset.upwardBand < actualBalanceAt ⟨z.fork, before⟩ i ∧
            effectiveAt z' i ≤
              actualBalanceAt ⟨z.fork, before⟩ i ∧
            effectiveAt z' i ≤
              (withdrawalMaxEffectiveBalance preset z.fork v).toNat) := by
  obtain ⟨cached, justified, scored, rewarded, reset, before, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, -, -⟩ :=
    rise_edge_full ok altair next
  exact ⟨cached, justified, scored, rewarded, reset, before, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩

/-! ### The rise of one validator, in natural numbers -/

/-- The rise of one effective balance over the end of an epoch, from bounds on its balance.

Off the debited validators it is at most its crossing, plus the band and transfers if any.

On them it is at most the upward band, its credit and its transfers. -/
private theorem rise_one {EB effY band bal aZ aR aP flag extra blocksSync slotsSync pc dep
      slashBack nSync capR capZ capP minAct : ℕ}
    (update : effY ≤ EB ∨ (EB + band < bal ∧ effY ≤ bal ∧ effY ≤ capZ))
    (balance : bal ≤ aZ + flag + extra)
    (branch : aZ ≤ aR + blocksSync + pc + dep) (blocks : blocksSync ≤ slotsSync)
    (converted : capZ ≠ capR → aZ ≤ minAct + blocksSync + pc + dep)
    (activation : capR ≤ EB → capZ ≠ capR → minAct ≤ EB) :
    ((aR ≤ aP + slashBack + nSync → capR = capP →
      effY - EB ≤ (if EB < capP then
          (if EB + band < aP + slashBack + nSync + (flag + slotsSync) then
            aP + slashBack + nSync + (flag + slotsSync) - EB else 0)
        else (if band < flag + slotsSync then flag + slotsSync else 0)) +
        (if pc + extra + dep = 0 then 0 else band) + (pc + extra) + dep) ∧
    ((EB < capR → aR ≤ EB + band) →
      effY - EB ≤ band + (flag + slotsSync) + (pc + extra) + dep)) := by
  constructor
  · intro nondebited caps
    rcases update with low | ⟨crossed, belowBalance, belowCap⟩
    · have : effY - EB = 0 := by omega
      omega
    by_cases below : EB < capP
    · simp only [below, ↓reduceIte]
      split <;> split <;> omega
    · simp only [below, ↓reduceIte]
      by_cases same : capZ = capR
      · omega
      · have conv := converted same
        have act := activation (by omega) same
        split <;> split <;> omega
  · intro debited
    rcases update with low | ⟨crossed, belowBalance, belowCap⟩
    · omega
    by_cases below : EB < capR
    · have := debited below
      omega
    · by_cases same : capZ = capR
      · omega
      · have conv := converted same
        have act := activation (by omega) same
        omega

/-- The rises add up to the crossings, bands, largest credits, transfers and deposit caps. -/
private theorem rise_sum {U A D B : Finset ℕ} {rise crossing transfer : ℕ → ℕ}
    {band creditMax capMax : ℕ}
    (each : ∀ i ∈ U, i ∉ B → rise i ≤ crossing i + (if i ∈ A then band else 0) +
      (if i ∈ D then band + creditMax else 0) + transfer i)
    (deposited : ∀ i ∈ U, i ∈ B → rise i ≤ capMax) :
    ∑ i ∈ U, rise i ≤ ∑ i ∈ U, crossing i + (U ∩ A).card * band +
      (U ∩ D).card * (band + creditMax) + ∑ i ∈ U, transfer i + (U ∩ B).card * capMax := by
  have pointwise : ∀ i ∈ U, rise i ≤ crossing i + (if i ∈ A then band else 0) +
      (if i ∈ D then band + creditMax else 0) + transfer i + (if i ∈ B then capMax else 0) := by
    intro i member
    by_cases inB : i ∈ B
    · have := deposited i member inB
      simp only [inB, ↓reduceIte]
      omega
    · have := each i member inB
      simp only [inB, ↓reduceIte]
      omega
  refine (Finset.sum_le_sum pointwise).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const,
    Nat.mul_add]
  rfl

/-- Within one epoch, the churn left of the pending deposits stays. -/
private theorem run_depositCarry {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    ∀ (one : .pectra ≤ y.fork) (two : .pectra ≤ x.fork),
      y.state.depositBalanceToConsume one = x.state.depositBalanceToConsume two :=
  Run.induction_of_same_epoch
    (fun w _ => ∀ (one : .pectra ≤ w.fork) (two : .pectra ≤ x.fork),
      w.state.depositBalanceToConsume one = x.state.depositBalanceToConsume two)
    (fun _ _ => rfl)
    (fun _ _ _ ok _ prior one two => by
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      rw [show _ = _ from congrFun (depositCarry_processBlock run.processedOk) one]
      exact prior one two)
    (fun _ _ lastEq cachedOk _ prior => by
      subst lastEq
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      exact prior)
    tail same

/-- Gains of distinct entries, each on a distinct list with a value, sum to at most the values.

Their keys number at most that list. -/
private theorem gain_sum_le {list due : List PendingConsolidation}
    {gain value : PendingConsolidation → ℕ} (key : PendingConsolidation → ℕ)
    (nodupList : list.Nodup) (nodupDue : due.Nodup)
    (into : ∀ c ∈ list, 0 < gain c → c ∈ due ∧ gain c = value c) :
    (list.map gain).sum ≤ (due.map value).sum ∧
      (((list.filter fun c => 0 < gain c).map key).toFinset).card ≤ due.length := by
  set S := list.filter fun c => 0 < gain c with hS
  have dropZero : (list.map gain).sum = (S.map gain).sum := by
    simpa only [hS, Nat.pos_iff_ne_zero] using (Base.sum_map_filter_ne_zero gain list).symm
  have nodupS : S.Nodup := nodupList.filter _
  have sub : S.toFinset ⊆ due.toFinset := by
    intro c member
    rw [List.mem_toFinset, hS, List.mem_filter, decide_eq_true_eq] at member
    exact List.mem_toFinset.mpr (into c member.1 member.2).1
  have values : (S.map gain).sum = (S.map value).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c member
    rw [hS, List.mem_filter, decide_eq_true_eq] at member
    exact (into c member.1 member.2).2
  refine ⟨?_, ?_⟩
  · rw [dropZero, values, ← List.sum_toFinset _ nodupS, ← List.sum_toFinset _ nodupDue]
    exact Finset.sum_le_sum_of_subset sub
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, ← List.toFinset_card_of_nodup nodupS,
      ← List.toFinset_card_of_nodup nodupDue]
    exact Finset.card_le_card sub


/-! ### The rewards of an epoch from PQ -/

/-- From Electra, every largest effective balance is at least the activation balance. -/
private theorem minActivation_le_withdrawalMax (caps : CapOrder preset) {f : Fork}
    (electra : .pectra ≤ f) (v : Validator) :
    preset.MIN_ACTIVATION_BALANCE.toNat ≤ (withdrawalMaxEffectiveBalance preset f v).toNat := by
  have low := UInt64.le_iff_toNat_le.mp caps.compounding
  unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
  simp only [electra, ↓reduceIte]
  split
  · exact low
  · exact Nat.le_refl _

/-- Deltas applied in turn to one balance move it up by at most their rewards. -/
private theorem foldlM_deltas_up {j : Nat} :
    ∀ {deltas : List (Array Gwei × Array Gwei)} {balance result : Gwei},
      deltas.foldlM (fun balance delta => (addChecked balance (delta.1.getD j 0)).map
          fun raised => saturatingSub raised (delta.2.getD j 0)) balance = .ok result →
        result.toNat ≤ balance.toNat + (deltas.map fun delta => (delta.1.getD j 0).toNat).sum
  | [], balance, result, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | delta :: rest, balance, result, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨next, stepped, folded⟩ := computed
    have up := foldlM_deltas_up folded
    cases added : addChecked balance (delta.1.getD j 0) with
    | error failure =>
      rw [added] at stepped
      cases stepped
    | ok raised =>
      rw [added] at stepped
      simp only [Except.map, Except.ok.injEq] at stepped
      subst stepped
      have sum := (addChecked_ok_iff.mp added).2
      simp only [List.map_cons, List.sum_cons, toNat_saturatingSub] at up ⊢
      omega

/-- From PQ, the rewards pass after the score update raises one balance by a bounded amount.

The bound is its base reward times its orbit factor and the flag weights, over 64.

A flag's participants are members of the previous attesting set, whose balance is its denominator.

An orbit that names the validator names it once, with `C ≤ max 1 scale * K`. -/
private theorem rewards_le_of_pq {f : Fork} {state scored after : BeaconState preset f}
    (pq : .pq ≤ f) (altair : .altair ≤ f) (within : state.RegistryWithinLimit)
    (updated : processInactivityUpdates config state altair = .ok scored)
    (computed : processRewardsAndPenalties config scored = .ok after)
    (j : ℕ) (inside : j < state.validators.data.size) {scale : ℕ}
    (fit : ∀ set, getAttestingSet state pq (getPreviousEpoch state) = .ok set →
      set.orbit.data.toList.Nodup ∧ (UInt64.ofNat j ∈ set.orbit.data →
        set.orbitCandidateCount.toNat ≤ max 1 scale * set.orbit.data.size))
    {base : ℕ} (based : ∀ total reward, getBaseRewardTotal config state = .ok total →
      getBaseReward state total j.toUInt64 = .ok reward → reward.toNat ≤ base) :
    actualBalanceAt ⟨f, after⟩ j ≤ actualBalanceAt ⟨f, state⟩ j +
      base * max 1 scale * ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flag =>
        (participationFlagWeight f flag).toNat).sum / WEIGHT_DENOMINATOR.toNat := by
  -- The update keeps the registry, the balances, the slot and the attesting sets.
  have frame := processInactivityUpdates_frame updated
  have validators : scored.validators = state.validators := by rw [frame]
  have balances : scored.balances = state.balances := by rw [frame]
  have previous : getPreviousEpoch scored = getPreviousEpoch state := by
    unfold getPreviousEpoch getCurrentEpoch
    rw [show scored.slot = state.slot by rw [frame]]
  have sets : ∀ epoch, getAttestingSet scored pq epoch = getAttestingSet state pq epoch := by
    intro epoch
    rw [frame]
    rfl
  have within' : scored.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [validators]
    exact within
  have inside' : j < scored.validators.data.size := by rw [validators]; exact inside
  have totalSame : getBaseRewardTotal config scored = getBaseRewardTotal config state := by
    rw [frame]
    rfl
  have baseSame (t : Gwei) :
      getBaseReward scored t j.toUInt64 = getBaseReward state t j.toUInt64 := by
    unfold getBaseReward getValidator
    simp only [validators]
  have stateBalance : actualBalanceAt ⟨f, scored⟩ j = actualBalanceAt ⟨f, state⟩ j := by
    simp only [actualBalanceAt, balances]
  rw [← stateBalance]
  have s1 : 0 < max 1 scale := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  -- The genesis epoch pays nothing.
  by_cases genesis : getCurrentEpoch scored = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact Nat.le_add_right _ _
  obtain ⟨raw, flagDeltas, inactivityDeltas, flagged, scaledOk, -, penalized, applied⟩ :=
    processRewardsAndPenalties_balances_of_altair altair genesis computed
  have finRange : List.finRange PARTICIPATION_FLAG_WEIGHTS.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
  rw [finRange] at flagged
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at flagged
  obtain ⟨⟨sourceRewards, sourcePenalties⟩, sourceOk, _, ⟨⟨targetRewards, targetPenalties⟩,
    targetOk, _, ⟨⟨headRewards, headPenalties⟩, headOk, _, rfl, rfl⟩, rfl⟩, rfl⟩ := flagged
  have mapped := scaledOk pq
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at mapped
  obtain ⟨sourceScaled, sourceScaledOk, _, ⟨targetScaled, targetScaledOk, _,
    ⟨headScaled, headScaledOk, _, rfl, rfl⟩, rfl⟩, rfl⟩ := mapped
  -- The orbit scales a delta at `j` at most once, by at most `max 1 scale`.
  have orbitLe (x : ℕ) : orbitScaleAt scored j x ≤ x * max 1 scale := by
    have floor : x ≤ x * max 1 scale := Nat.le_mul_of_pos_right x s1
    unfold orbitScaleAt
    rw [dite_eq_left pq]
    cases read : getAttestingSet scored pq (getPreviousEpoch scored) with
    | error => exact floor
    | ok set =>
      dsimp only
      rw [sets, previous] at read
      obtain ⟨nodup, scaled⟩ := fit set read
      rcases Nat.eq_zero_or_pos (set.orbit.data.toList.countP (·.toNat == j)) with zero | hit
      · rw [zero]
        exact floor
      -- No repeats: one orbit entry names `j`.
      have once : set.orbit.data.toList.countP (·.toNat == j) ≤ 1 := by
        refine Nat.le_trans ?_ (List.nodup_iff_count_le_one.mp nodup j.toUInt64)
        refine List.countP_mono_left fun index _ named => ?_
        rw [beq_iff_eq] at named
        subst named
        simp
      obtain ⟨index, listed, named⟩ := List.countP_pos_iff.mp hit
      rw [beq_iff_eq] at named
      have member : UInt64.ofNat j ∈ set.orbit.data := by
        rw [← named, UInt64.ofNat_toNat]
        exact Array.mem_toList_iff.mp listed
      rw [show set.orbit.data.toList.countP (·.toNat == j) = 1 by omega]
      show x * set.orbitCandidateCount.toNat / set.orbit.data.size ≤ x * max 1 scale
      rcases Nat.eq_zero_or_pos set.orbit.data.size with empty | nonempty
      · rw [empty, Nat.div_zero]
        exact Nat.zero_le _
      · refine Nat.div_le_of_le_mul ?_
        calc x * set.orbitCandidateCount.toNat ≤
            x * (max 1 scale * set.orbit.data.size) := Nat.mul_le_mul_left _ (scaled member)
          _ = set.orbit.data.size * (x * max 1 scale) := by ac_rfl
  -- A missing balance stays missing.
  rcases found : scored.balances.data[j]? with _ | balance
  · simp [actualBalanceAt, (applied j).1 inside', found]
  have fits := (applied j).2.1 inside' balance found
  have up := foldlM_deltas_up fits
  -- The reads of the deltas: the participants, the denominator and the base reward.
  obtain ⟨source, sourceBalance, total, baseTotal, sourceListed, sourceWeighed, totalOk, baseOk,
    sourceFacts⟩ := getFlagIndexDeltas_getD within'.indexable sourceOk
  obtain ⟨target, targetBalance, total', baseTotal', targetListed, targetWeighed, totalOk',
    baseOk', targetFacts⟩ := getFlagIndexDeltas_getD within'.indexable targetOk
  obtain ⟨head, headBalance, total'', baseTotal'', headListed, headWeighed, totalOk'', baseOk'',
    headFacts⟩ := getFlagIndexDeltas_getD within'.indexable headOk
  obtain rfl : total = total' := Except.ok.inj (totalOk.symm.trans totalOk')
  obtain rfl : total = total'' := Except.ok.inj (totalOk.symm.trans totalOk'')
  obtain rfl : baseTotal = baseTotal' := Except.ok.inj (baseOk.symm.trans baseOk')
  obtain rfl : baseTotal = baseTotal'' := Except.ok.inj (baseOk.symm.trans baseOk'')
  have baseBound {b : Gwei} (read : getBaseReward scored baseTotal j.toUInt64 = .ok b) :
      b.toNat ≤ base :=
    based baseTotal b (totalSame ▸ baseOk) (baseSame baseTotal ▸ read)
  -- From PQ the denominator is the balance of the previous set, which holds every participant.
  obtain ⟨members, membersOk, membersWeighed⟩ : ∃ members,
      getActiveValidatorIndicesChecked scored (getPreviousEpoch scored) = .ok members ∧
        getTotalBalance scored members = .ok total := by
    simp only [flagRewardBalance, pq, ↓reduceIte] at totalOk
    exact bind_ok_iff.mp totalOk
  have share {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length} {participants : List ValidatorIndex}
      {weight : Gwei}
      (listed : getUnslashedParticipatingIndices scored altair flag.val.toUInt64
        (getPreviousEpoch scored) = .ok participants)
      (weighed : getTotalBalance scored participants = .ok weight) :
      weight.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
        total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    refine Nat.div_le_div_right ?_
    rw [(getTotalBalance_ok_iff_stake.mp weighed).2.2,
      (getTotalBalance_ok_iff_stake.mp membersWeighed).2.2]
    refine max_le_max_left _ (Models.stake_mono fun v member => ?_)
    rw [List.mem_toFinset] at member ⊢
    rw [getActiveValidatorIndicesChecked_ok membersOk]
    exact (mem_getUnslashedParticipatingIndices listed v member).1
  -- One flag pays at most its weight of the base reward, over the weight denominator.
  have flagUp {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
      {participants : List ValidatorIndex} {weight : Gwei}
      (listed : getUnslashedParticipatingIndices scored altair flag.val.toUInt64
        (getPreviousEpoch scored) = .ok participants)
      (weighed : getTotalBalance scored participants = .ok weight)
      (facts : ∀ j (inside : j < scored.validators.data.size), ∃ eligible,
        eligibleAtPosition scored scored.validators.data[j] j = eligible ∧
        (eligible = false → rewards.getD j 0 = 0 ∧ penalties.getD j 0 = 0) ∧
        (eligible = true → ∃ base, getBaseReward scored baseTotal j.toUInt64 = .ok base ∧
          (j.toUInt64 ∈ participants → ∃ leak, isInInactivityLeak scored = .ok leak ∧
            (rewards.getD j 0).toNat = (if leak then 0 else
              base.toNat * (participationFlagWeight f flag).toNat *
                (weight.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
                (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
                  WEIGHT_DENOMINATOR.toNat)) ∧
            penalties.getD j 0 = 0) ∧
          (j.toUInt64 ∉ participants → rewards.getD j 0 = 0 ∧
            (penalties.getD j 0).toNat = (if flag.val.toUInt64 = TIMELY_HEAD_FLAG_INDEX then 0
              else base.toNat * (participationFlagWeight f flag).toNat /
                WEIGHT_DENOMINATOR.toNat)))) :
      (rewards.getD j 0).toNat * WEIGHT_DENOMINATOR.toNat ≤
        (participationFlagWeight f flag).toNat * base := by
    obtain ⟨eligible, -, no, yes⟩ := facts j inside'
    cases eligible with
    | false => simp [(no rfl).1]
    | true =>
      obtain ⟨b, read, present, absent⟩ := yes rfl
      by_cases member : j.toUInt64 ∈ participants
      · obtain ⟨leak, -, reward, -⟩ := present member
        rw [reward]
        split
        · simp
        -- The participants' increments are at most the denominator's, so the share is at most one.
        have shareLe := share listed weighed
        rcases Nat.eq_zero_or_pos (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) with
          zero | positive
        · simp [zero]
        calc b.toNat * (participationFlagWeight f flag).toNat *
              (weight.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) /
              (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) *
              WEIGHT_DENOMINATOR.toNat
            ≤ b.toNat * (participationFlagWeight f flag).toNat := by
              rw [← Nat.div_div_eq_div_mul]
              refine (Nat.div_mul_le_self _ _).trans (Nat.div_le_of_le_mul ?_)
              exact Nat.mul_le_mul_left _ shareLe |>.trans (by rw [Nat.mul_comm])
          _ ≤ (participationFlagWeight f flag).toNat * base := by
              rw [Nat.mul_comm]
              exact Nat.mul_le_mul_left _ (baseBound read)
      · simp [(absent member).1]
  have sourceUp := flagUp sourceListed sourceWeighed sourceFacts
  have targetUp := flagUp targetListed targetWeighed targetFacts
  have headUp := flagUp headListed headWeighed headFacts
  -- Each scaled flag reward is at most its raw reward times `max 1 scale`.
  have scaledUp {raw scaled : Array Gwei × Array Gwei}
      (ok : scaleOrbitDeltas scored pq raw = .ok scaled) :
      (scaled.1.getD j 0).toNat ≤ (raw.1.getD j 0).toNat * max 1 scale :=
    ((scaleOrbitDeltas_getD ok j).1).trans_le (orbitLe _)
  have sourceScaledUp := scaledUp sourceScaledOk
  have targetScaledUp := scaledUp targetScaledOk
  have headScaledUp := scaledUp headScaledOk
  have weights : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flag =>
      (participationFlagWeight f flag).toNat).sum =
      (participationFlagWeight f ⟨0, by decide⟩).toNat +
        ((participationFlagWeight f ⟨1, by decide⟩).toNat +
          (participationFlagWeight f ⟨2, by decide⟩).toNat) := by
    rw [finRange]
    simp
  rw [weights]
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [denominator] at sourceUp targetUp headUp ⊢
  -- The three scaled rewards, in units of 64, add up to the weights times `base * max 1 scale`.
  have each {x y : ℕ} (w : ℕ) (scaled : x ≤ y * max 1 scale) (raw : y * 64 ≤ w * base) :
      x * 64 ≤ base * max 1 scale * w :=
    calc x * 64 ≤ y * max 1 scale * 64 := Nat.mul_le_mul_right _ scaled
      _ = y * 64 * max 1 scale := Nat.mul_right_comm _ _ _
      _ ≤ w * base * max 1 scale := Nat.mul_le_mul_right _ raw
      _ = base * max 1 scale * w := by ac_rfl
  have sum : ((sourceScaled.1.getD j 0).toNat + ((targetScaled.1.getD j 0).toNat +
      ((headScaled.1.getD j 0).toNat + 0))) * 64 ≤
      base * max 1 scale * ((participationFlagWeight f ⟨0, by decide⟩).toNat +
        ((participationFlagWeight f ⟨1, by decide⟩).toNat +
          (participationFlagWeight f ⟨2, by decide⟩).toNat)) := by
    have one := each _ sourceScaledUp sourceUp
    have two := each _ targetScaledUp targetUp
    have three := each _ headScaledUp headUp
    rw [Nat.add_zero, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add one (Nat.add_le_add two three)
  have bound := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr sum
  -- The balance rises by the scaled flag rewards; inactivity pays no reward.
  simp only [actualBalanceAt, (applied j).1 inside', found, Option.map_some, Option.getD_some]
  refine up.trans ?_
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, getInactivityPenaltyDeltas_rewards penalized, UInt64.toNat_zero]
  omega

/-- The effective balances of a set of risers rise by at most the gain, given the epoch's last slot.

That slot is on the branch of `y`, from its last state `z` in the epoch.

Less what `z` reads into them from the consolidations, they fit the gain without the due stake. -/
theorem effectiveRise_le_pq_risers_split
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
    -- The hysteresis holds at `R`.
    --
    -- Each state of the epoch from `R` that runs on to `y` has its registry within the limit.
    (hysteresis : Hysteresis R.state)
    (within : ∀ {w : ForkedBeaconState preset}, Run config checks R w →
      getCurrentEpoch w.state = getCurrentEpoch R.state → Run config checks w y →
        w.state.RegistryWithinLimit)
    -- The fork at `P` is Altair or later.
    (altair : .altair ≤ P.fork)
    -- From PQ the attesting sets stay well formed, and the upgrade delays fit.
    (lookahead : .pq ≤ R.fork →
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delays : .pq ≤ R.fork → config.UpgradeDelayFits)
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
        set.orbitCandidateCount.toNat ≤ attesterScale i * set.orbit.data.size)
    -- The risers: each is active at `P` at some epoch from `P`'s on, up to the fixed epoch.
    --
    -- The validators active in the next epoch are risers, and so are pending ones.
    (riser : ℕ → Bool)
    (risers : ∀ i, riser i = true → ∃ ep, getCurrentEpoch P.state ≤ ep ∧
      ep ≤ activityFixedEpoch R.state ∧ isActiveAt P.state ep i = true) :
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
      ((validator i).map fun v => (withdrawalMaxEffectiveBalance preset P.fork v).toNat).getD 0
    -- The fork's largest cap: from PQ, `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    let capMax := (capMaxAt preset P.fork).toNat
    let current (i : ℕ) := isActiveAt state epoch i
    let upcoming (i : ℕ) := riser i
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
    let seats (i : ℕ) := if altair : .altair ≤ P.fork ∧ P.fork < .pq then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    let sync (i : ℕ) := seats i * seatReward
    let depositChurn := ((depositChurnLimit config state).toOption.getD 0).toNat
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
    let depositCredit := if electra : .pectra ≤ P.fork then
        (state.depositBalanceToConsume electra).toNat + depositChurn else 0
    let due := if electra : .pectra ≤ P.fork then
        (state.pendingConsolidations electra).data.toList.filter fun c =>
          ((validator c.sourceIndex.toNat).map fun v =>
            v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
      else []
    let dueStake := (due.map fun c => effective c.sourceIndex.toNat).sum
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
    let transfers := depositCredit + dueStake + proposerCredit + whistleblower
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
    -- From Electra, what the edge's pass of the consolidations reads into each key at `z`.
    let inflowZ (i : ℕ) := if electra : .pectra ≤ z.fork then
        ((z.state.pendingConsolidations electra).data.toList.map fun c =>
          if c.targetIndex.toNat = i then
            consolidationGain z.state (getCurrentEpoch z.state + 1) c else 0).sum
      else 0
    -- Take a set of debited validators, at most the payload limits per block.
    debitedKeys.card ≤ debited →
    -- Off that set, a balance at `R` exceeds that at `P` by at most the slashing and sync amounts.
    (∀ v, v ∉ debitedKeys → actualBalanceAt R v.toNat ≤
      actualBalanceAt P v.toNat + slashBack v.toNat + syncP v.toNat) →
    -- Off that set, the largest effective balance stays.
    (∀ v validator, v ∉ debitedKeys → R.state.validators.data[v.toNat]? = some validator →
      ∃ later, P.state.validators.data[v.toNat]? = some later ∧
        withdrawalMaxEffectiveBalance preset P.fork later =
          withdrawalMaxEffectiveBalance preset R.fork validator) →
    (∑ i ∈ positions with upcoming i ∧ i ∈ keys, (effectiveAt y i - effective i) ≤
      min headroom (crossing + (recipients + debited) * preset.upwardBand +
        debited * creditMax + transfers + depositGain)) ∧
    -- Less the consolidations read at `z`, the rises fit without the due stake.
    ∑ i ∈ positions with upcoming i ∧ i ∈ keys, (effectiveAt y i - effective i - inflowZ i) ≤
      min headroom (crossing + (recipients + debited) * preset.upwardBand +
        debited * creditMax + (depositCredit + proposerCredit + whistleblower) + depositGain)
  := by
  have hPR : P.fork = R.fork := Run.fork_eq_of_same_epoch tailP callEpoch
  obtain ⟨fR, r⟩ := R
  obtain ⟨F, q⟩ := P
  dsimp only at hPR
  subst fR
  have zEpoch := UInt64.toNat_inj.mp zEpochN
  have z'Epoch := UInt64.toNat_inj.mp (z'EpochN.trans next.symm)
  have zFork : z.fork = F := Run.fork_eq_of_same_epoch toZ zEpoch
  obtain ⟨fZ, zs⟩ := z
  dsimp only at zFork
  subst fZ
  intro state epoch inc slots p positions validator effective actual cap capMax current upcoming
    before recent slashed totalGwei total baseTotal base num den flagWeight flagFactor
    attesterFactor seatReward seats sync depositChurn credit syncProposer proposerCredit
    whistleblower depositCredit due dueStake
    proposers depositRecipients recipients debited transfers depositGain slashBack syncP creditMax
    crossing headroom inflowZ debitedCard offDebited capsKept
  -- The slot that leaves the epoch is one step of the branch, so its upgrade gain is charged.
  have edgeGain : ∀ i, (Step.slot edge : Step config checks ⟨F, zs⟩ z').mergeGain i ≤
      tailS.mergeGain i := fun i => by
    rw [split, Run.mergeGain_append, Run.mergeGain]
    omega
  -- The registries of `R` and of `z` are within the limit: both are in the epoch and run to `y`.
  have withinR : r.RegistryWithinLimit := within .nil rfl tailS
  have withinZ : zs.RegistryWithinLimit :=
    within toZ zEpoch ((Run.nil.snoc (.slot edge)).append fromZ')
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
  have fixedNow : e ≤ activityFixedEpoch r := he ▸ getCurrentEpoch_le_activityFixedEpoch r
  have fixedBefore : getPreviousEpoch r ≤ activityFixedEpoch r :=
    UInt64.le_trans (getPreviousEpoch_le r) (getCurrentEpoch_le_activityFixedEpoch r)
  -- What the states of the epoch keep from `R`.
  --
  -- Each is elaborated without an expected type, so that the runs fix the states.
  have activeP : ActiveKept (activityFixedEpoch r) r q := by
    by_cases early : F < .pq
    · have kept := activeKept_of_chainSteps_of_beforePq tailP.chainSteps early
      exact kept
    · have kept := activeKept_of_chainSteps_of_pq tailP.chainSteps (Nat.le_of_not_lt early)
      exact kept
  have activeZ : ActiveKept (activityFixedEpoch r) r zs := by
    by_cases early : F < .pq
    · have kept := activeKept_of_chainSteps_of_beforePq toZ.chainSteps early
      exact kept
    · have kept := activeKept_of_chainSteps_of_pq toZ.chainSteps (Nat.le_of_not_lt early)
      exact kept
  have lifeP : RegistryLifecycle r q := by
    by_cases early : F < .pq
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
        (fun pq => delays (show Fork.pq ≤ F by rw [← same]; exact pq))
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
    resetCarry, resetSets, -, updateBound⟩ :=
    rise_edge edge altair nextZ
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
  obtain ⟨T, totalOk⟩ : ∃ T, getTotalActiveBalance q = .ok T := by
    rw [totalPR, ← totalZR, ← totalResetZ]
    exact resetTotal
  have totalGweiEq : totalGwei = T := by simp only [totalGwei, state, totalOk]; rfl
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
    have read : getTotalActiveBalance justified = .ok T := by
      rw [totalJZ, totalZR, ← totalPR, totalOk]
    rw [← getTotalActiveBalance_toNat read, show total = T.toNat by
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
  -- A riser is active at `R` at its epoch, so it is a position of `R`.
  have insideU : ∀ i, upcoming i = true → i < r.validators.data.size := by
    intro i up
    obtain ⟨ep, -, high, active⟩ := risers i up
    rw [activeP ep high i] at active
    obtain ⟨v, found, -⟩ := isActiveAt_eq_true_iff.mp active
    exact (Array.getElem?_eq_some_iff.mp found).1
  -- The pending balances credit at most the churn and the due consolidations.
  obtain ⟨pd, cs, pdKeys, csKeys, pendingBound, pdCard, pdOff, csCard, csOff, pdSum, csSum,
      csZ⟩ :
      ∃ (pd cs : ℕ → ℕ) (pdKeys csKeys : Finset ℕ),
        (∀ i < r.validators.data.size, actualBalanceAt ⟨F, beforeState⟩ i ≤
          actualBalanceAt ⟨F, reset⟩ i + pd i + cs i) ∧
        pdKeys.card ≤ (if .pectra ≤ F then depositRecipients else 0) ∧
        (∀ i ∉ pdKeys, pd i = 0) ∧ csKeys.card ≤ due.length ∧ (∀ i ∉ csKeys, cs i = 0) ∧
        ∑ i ∈ positions with upcoming i, pd i ≤ depositCredit ∧
        ∑ i ∈ positions with upcoming i, cs i ≤ dueStake ∧ (∀ i, cs i ≤ inflowZ i) := by
    unfold processPendingBalances at pendingOk
    by_cases electra : .pectra ≤ F
    swap
    · -- Before Electra the pending balances do nothing.
      simp only [electra, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at pendingOk
      subst pendingOk
      refine ⟨fun _ => 0, fun _ => 0, ∅, ∅, fun i _ => by simp, by simp, fun _ _ => rfl,
        by simp, fun _ _ => rfl, by simp, by simp, fun _ => Nat.zero_le _⟩
    simp only [electra, ↓reduceDIte] at pendingOk
    obtain ⟨deposited, depositedOk, consolidatedOk⟩ := bind_ok_iff.mp pendingOk
    change processPendingDeposits config checks reset electra = .ok deposited at depositedOk
    have matchedReset := resetMatch invZ.balancesMatch
    obtain ⟨pd, pdKeys, pdCard, pdOff, pdBound, pdSumFn⟩ :=
      rise_pendingDeposits depositedOk matchedReset
    obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass consolidatedOk
    obtain ⟨-, csBound⟩ := passConsolidations_gain passed
    have depositedSlot : deposited.slot = reset.slot :=
      (frame_processPendingDeposits depositedOk).slot
    have depositedEpoch : getCurrentEpoch deposited = e := by
      rw [← resetEpoch]; simp only [getCurrentEpoch, depositedSlot]
    have depositedQueue : deposited.pendingConsolidations electra =
        zs.pendingConsolidations electra := by
      rw [show deposited.pendingConsolidations = reset.pendingConsolidations from
        processPendingDeposits_pendingConsolidations depositedOk, resetQueue]
    have depositedRead := pendingDeposits_validators depositedOk
    -- Every entry of the queue at `z` that can pay is in the due list of `P`, with its value.
    have into : ∀ c ∈ (deposited.pendingConsolidations electra).data.toList,
        0 < consolidationGain deposited (getCurrentEpoch deposited + 1) c →
        c ∈ due ∧ consolidationGain deposited (getCurrentEpoch deposited + 1) c =
          effective c.sourceIndex.toNat := by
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
      refine ⟨?_, ?_⟩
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
    obtain ⟨gainSum, keysCard⟩ := gain_sum_le (·.targetIndex.toNat) nodupList nodupDue into
    -- The churn of the pending deposits reads the total active balance of `P`.
    obtain ⟨churn, -, -, -, -, -, -, churned, -⟩ := pendingDeposits_pass depositedOk
    -- The churn reads only the total, which `P` reads too.
    have churnValue : churn.toNat = depositChurn := by
      have same : depositChurnLimit config q = depositChurnLimit config reset := by
        unfold depositChurnLimit getActivationChurnLimit getExitChurnLimit
          getActivationExitChurnLimit getBalanceChurnLimit
        rw [totalPR, ← totalZR, ← totalResetZ]
      simp only [depositChurn, state, same, churned, Except.toOption, Option.getD_some]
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
      pdOff, keysCard, fun i absent => ?_, ?_, ?_, fun i => ?_⟩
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
    · have bound := pdSumFn (positions.filter fun i => upcoming i = true) churn churned
        (fun i member => by
          -- A riser is active at the reset at its epoch, so it exits after the current one.
          obtain ⟨ep, low, high, up⟩ := risers i (Finset.mem_filter.mp member).2
          rw [activeP ep high i, ← activeZ ep high i, ← resetActive ep (fixedZ ▸ high) i] at up
          obtain ⟨v, found, active⟩ := isActiveAt_eq_true_iff.mp up
          refine ⟨v, found, ?_⟩
          have ordered := resetExits invZ.exitsOrdered v (Array.mem_of_getElem? found)
          simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
          rw [resetEpoch]
          rw [epochP] at low
          have after := UInt64.lt_iff_toNat_lt.mp
            (UInt64.lt_of_lt_of_le (UInt64.lt_of_le_of_lt low active.2) ordered)
          rw [UInt64.not_lt, UInt64.le_iff_toNat_le, nextNat]
          omega)
      simp only [depositCredit, electra, dite_true]
      rw [← carry, ← churnValue]
      exact bound
    · have swap : ∀ l : List PendingConsolidation,
          ∑ i ∈ positions with upcoming i, (l.map fun c => if c.targetIndex.toNat = i then
            consolidationGain deposited (getCurrentEpoch deposited + 1) c else 0).sum ≤
          (l.map (consolidationGain deposited (getCurrentEpoch deposited + 1))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons c rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, Finset.sum_ite_eq]
          split <;> omega
      refine (swap _).trans (gainSum.trans (le_of_eq ?_))
      rfl
    · -- Each entry pays at most what `z` reads for it: the source keeps its fields to the pass.
      have each : ∀ c ∈ (zs.pendingConsolidations electra).data.toList,
          consolidationGain deposited (getCurrentEpoch deposited + 1) c ≤
            consolidationGain zs (getCurrentEpoch zs + 1) c := by
        intro c memberZ
        obtain ⟨vZ, readZ, -, -, assignedZ⟩ := (holdsZ electra).2 c memberZ
        have insideZ := (Array.getElem?_eq_some_iff.mp readZ).1
        have insideReset := Nat.lt_of_lt_of_le insideZ resetSize
        obtain ⟨vReset, readReset⟩ : ∃ v, reset.validators.data[c.sourceIndex.toNat]? = some v :=
          ⟨_, Array.getElem?_eq_getElem insideReset⟩
        have readDep : deposited.validators.data[c.sourceIndex.toNat]? = some vReset := by
          rw [depositedRead _ insideReset]; exact readReset
        simp only [consolidationGain, readDep, readZ]
        split
        · rename_i cond
          obtain ⟨clear, dueDep⟩ := cond
          have clearZ : vZ.slashed = false := by
            cases flag : vZ.slashed
            · rfl
            · have := resetSlashed _ vZ vReset readZ readReset flag
              rw [this] at clear
              cases clear
          have wdLe := (resetWd _ vZ vReset readZ readReset assignedZ).1
          have dueZ : vZ.withdrawableEpoch ≤ getCurrentEpoch zs + 1 := by
            rw [depositedEpoch] at dueDep
            rw [epochZ]
            exact UInt64.le_trans wdLe dueDep
          have effEq := resetKept _ insideZ
          simp only [effectiveAt, readReset, readZ, Option.map_some, Option.getD_some] at effEq
          rw [ite_eq_left ⟨clearZ, dueZ⟩, effEq]
        · exact Nat.zero_le _
      have mono : ∀ l : List PendingConsolidation, (∀ c ∈ l,
          consolidationGain deposited (getCurrentEpoch deposited + 1) c ≤
            consolidationGain zs (getCurrentEpoch zs + 1) c) →
          (l.map fun c => if c.targetIndex.toNat = i then
            consolidationGain deposited (getCurrentEpoch deposited + 1) c else 0).sum ≤
          (l.map fun c => if c.targetIndex.toNat = i then
            consolidationGain zs (getCurrentEpoch zs + 1) c else 0).sum := by
        intro l le
        induction l with
        | nil => simp
        | cons c rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have head := le c List.mem_cons_self
          have tail := ih fun c member => le c (List.mem_cons_of_mem _ member)
          split <;> omega
      simp only [inflowZ, electra, dite_true]
      rw [depositedQueue]
      exact mono _ each
  -- The corrections of the branch of `y` inside the epoch.
  have bc := Run.balanceCorrections_of_same_epoch toZ zEpoch invR.balancesMatch
    invR.exitsOrdered lookahead wfR
  extract_lets stateZ pZ positionsZ validatorZ effectiveZ currentZ beforeZ recentZ
    slashedZ totalZ baseZ seatRewardZ seatsZ syncZ syncProposerZ
    proposerCreditZ whistleblowerZ slashBackZ blocksZ debitedZ blockDepositsZ creditedZ at bc
  obtain ⟨debS, creditedKeys, pc, dep, -, -, -, upS, -, -, -,
    ⟨slashedNow, slashedFacts, pcSlashed⟩, converted,
    ⟨proposerKeys, depositKeys, credSplit, propCard, depCard, pcOff, depOff⟩, -, -, -⟩ := bc
  -- The reads of the branch of `y` are those of `P`.
  have totalZeq : totalZ = baseTotal := by
    simp only [totalZ, stateZ, baseTotal, state, baseTotalZP]
  have rewardZP : syncParticipantReward zs = syncParticipantReward q := by
    unfold syncParticipantReward
    rw [totalZR, totalPR]
  -- From PQ the branch has no sync committee, so it credits no sync reward.
  have syncProposerZle : syncProposerZ ≤ syncProposer := by
    by_cases early : F < .pq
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
    by_cases early : F < .pq
    swap
    · simp only [syncZ, seatRewardZ, sync, seats, early, and_false, ↓reduceIte, ↓reduceDIte,
        Nat.mul_zero, Nat.zero_mul]
    have seatRewardZeq : seatRewardZ = seatReward := by
      simp only [seatRewardZ, seatReward, stateZ, state, rewardZP, early, and_true]
    simp only [syncZ, sync, seatRewardZeq]
    congr 1
    have during : .altair ≤ F ∧ F < .pq := ⟨altair, early⟩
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
  -- The largest effective balances are at most the largest of the fork.
  have capLe : ∀ v : Validator, (withdrawalMaxEffectiveBalance preset F v).toNat ≤ capMax :=
    fun v => UInt64.le_iff_toNat_le.mp (UInt64.le_trans
      (withdrawalMaxEffectiveBalance_le_capBoundAt v) (capBoundAt_le_capMaxAt caps F v))
  -- Each effective balance at `R` is at most its bound, so at most the largest of the fork.
  have boundR := history.effectiveBalance_le_capBoundAt genesis caps
  -- The crossing of each validator.
  obtain ⟨cross, crossEq⟩ : ∃ f : ℕ → ℕ, ∀ i, f i = (if effective i < cap i then
      (if effective i + preset.upwardBand < actual i + slashBack i + syncP i + credit i then
        actual i + slashBack i + syncP i + credit i - effective i else 0)
      else (if preset.upwardBand < credit i then credit i else 0)) := ⟨_, fun _ => rfl⟩
  have crossingEq : crossing = ∑ i ∈ positions with upcoming i, cross i := by
    simp only [crossing, crossEq]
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
        credit i + (pc (UInt64.ofNat i) + (pd i + cs i))) := by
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
            (withdrawalMaxEffectiveBalance preset F vZ).toNat) := by
      rw [yEff]
      have mono : effectiveAt z' i - tailS.mergeGain i ≤ effectiveAt z' i := Nat.sub_le _ _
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
    have convI : (withdrawalMaxEffectiveBalance preset F vZ).toNat ≠
        (withdrawalMaxEffectiveBalance preset F vR).toNat →
        actualBalanceAt ⟨F, zs⟩ i ≤ preset.MIN_ACTIVATION_BALANCE.toNat + blocksZ * sync i +
          pc (UInt64.ofNat i) + dep (UInt64.ofNat i) := by
      intro differ
      have := converted (UInt64.ofNat i) vR vZ (by rw [idx]; exact readR)
        (by rw [idx]; exact readZ) (fun same => differ (by rw [same]))
      rw [idx, syncZeq i inside] at this
      exact this
    have actI : (withdrawalMaxEffectiveBalance preset F vR).toNat ≤ effective i →
        (withdrawalMaxEffectiveBalance preset F vZ).toNat ≠
          (withdrawalMaxEffectiveBalance preset F vR).toNat →
        preset.MIN_ACTIVATION_BALANCE.toNat ≤ effective i := by
      intro le differ
      -- Before Electra the largest effective balance is the same for every validator.
      by_cases electra : .pectra ≤ F
      swap
      · have notPq : ¬ Fork.pq ≤ F := fun pq => electra (Nat.le_trans (by decide) pq)
        simp only [withdrawalMaxEffectiveBalance, electra,
          ↓reduceIte, ne_eq, not_true_eq_false] at differ
      have low := minActivation_le_withdrawalMax caps electra vR
      omega
    have one := rise_one (EB := effective i) (effY := effectiveAt y i - tailS.mergeGain i)
      (band := preset.upwardBand) (bal := actualBalanceAt ⟨F, beforeState⟩ i)
      (aZ := actualBalanceAt ⟨F, zs⟩ i) (aR := actualBalanceAt ⟨F, r⟩ i) (aP := actual i)
      (flag := flagP i) (extra := 0 + pd i + cs i) (blocksSync := blocksZ * sync i)
      (slotsSync := slots * sync i) (pc := pc (UInt64.ofNat i)) (dep := dep (UInt64.ofNat i))
      (slashBack := slashBack i) (nSync := syncP i)
      (capR := (withdrawalMaxEffectiveBalance preset F vR).toNat)
      (capZ := (withdrawalMaxEffectiveBalance preset F vZ).toNat) (capP := cap i)
      (minAct := preset.MIN_ACTIVATION_BALANCE.toNat) upd balChain upI blocksI convI actI
    have capRle : vR.effectiveBalance.toNat ≤ capMax :=
      UInt64.le_iff_toNat_le.mp (UInt64.le_trans (boundR vR (Array.mem_of_getElem? readR))
        (capBoundAt_le_capMaxAt caps F vR))
    refine ⟨?_, ?_, ?_⟩
    · have := capLe vZ
      have := capLe vR
      rw [effR] at upd
      apply Nat.sub_le_sub_right
      rcases upd with low | ⟨-, -, high⟩ <;> omega
    · intro noDep absent
      rw [noDep] at one
      have nondebited := offDebited (UInt64.ofNat i) absent
      rw [idx] at nondebited
      obtain ⟨later, readP, sameCap⟩ :=
        capsKept (UInt64.ofNat i) vR absent (by rw [idx]; exact readR)
      rw [idx] at readP
      have capEq : (withdrawalMaxEffectiveBalance preset F vR).toNat = cap i := by
        simp only [cap, validator, state, readP, Option.map_some, Option.getD_some]
        rw [sameCap]
      have bound := one.1 nondebited capEq
      rw [crossEq, creditEq]
      simp only [Nat.zero_add, Nat.add_zero] at bound ⊢
      exact bound
    · intro noDep present
      rw [noDep] at one
      have debitedI : effective i < (withdrawalMaxEffectiveBalance preset F vR).toNat →
          actualBalanceAt ⟨F, r⟩ i ≤ effective i + preset.upwardBand := by
        intro below
        obtain ⟨balance, readBal⟩ : ∃ b, r.balances.data[i]? = some b :=
          ⟨_, Array.getElem?_eq_getElem (by rw [invR.balancesMatch]; exact inside)⟩
        have hys := hysteresis.up i vR balance readR readBal
          (UInt64.lt_iff_toNat_lt.mpr (by rw [← effR]; exact below))
        simp only [actualBalanceAt, readBal, Option.map_some, Option.getD_some]
        rw [effR]
        exact hys
      have bound := one.2 debitedI
      rw [creditEq]
      simp only [Nat.zero_add, Nat.add_zero] at bound ⊢
      exact bound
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
  have transferLe : ∑ i ∈ positions with upcoming i,
      (pc (UInt64.ofNat i) + (pd i + cs i)) ≤ transfers := by
    simp only [Finset.sum_add_distrib]
    have pcBound := pcSum.trans pcSlashed
    have := recentZle
    have := syncProposerZle
    have := wbLe
    simp only [transfers, proposerCredit]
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
  have sumBound := rise_sum (capMax := capMax) eachSum fun i memberU _ =>
    ((each i (Finset.mem_filter.mp memberU).1 (Finset.mem_filter.mp memberU).2.1
      (Finset.mem_filter.mp memberU).2.2).1).trans (Nat.sub_le _ _)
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
  have withGain : ∑ i ∈ U, (effectiveAt y i - effective i) ≤
      ∑ i ∈ U, ((effectiveAt y i - tailS.mergeGain i) - effective i) +
      ∑ i ∈ positions with upcoming i, tailS.mergeGain i := by
    refine (Finset.sum_le_sum fun i _ => (by omega : effectiveAt y i - effective i ≤
      ((effectiveAt y i - tailS.mergeGain i) - effective i) + tailS.mergeGain i)).trans ?_
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset subU) _
  -- The validators outside `keys` only add to the terms over the upcoming validators.
  have crossU : ∑ i ∈ U, cross i ≤ ∑ i ∈ positions with upcoming i, cross i :=
    Finset.sum_le_sum_of_subset subU
  have transferU : ∑ i ∈ U, (pc (UInt64.ofNat i) + (pd i + cs i)) ≤
      ∑ i ∈ positions with upcoming i, (pc (UInt64.ofNat i) + (pd i + cs i)) :=
    Finset.sum_le_sum_of_subset subU
  -- The upgrade gains are 0 (`Run.mergeGain_eq_zero_always`).
  rw [show (∑ i ∈ positions with upcoming i, tailS.mergeGain i) = 0 by
    simp [tailS.mergeGain_eq_zero_always], Nat.add_zero] at withGain
  refine ⟨withGain.trans (le_min ?_ ?_), ?_⟩
  · refine (Finset.sum_le_sum fun i memberU =>
      (each i (Finset.mem_filter.mp memberU).1 (Finset.mem_filter.mp memberU).2.1
        (Finset.mem_filter.mp memberU).2.2).1).trans ?_
    exact Finset.sum_le_sum_of_subset subU
  · refine sumBound.trans ?_
    rw [crossingEq]
    have one := Nat.mul_le_mul_right preset.upwardBand cardA
    have two := Nat.mul_le_mul_right preset.upwardBand cardD
    have three := Nat.mul_le_mul_right creditMax cardD
    rw [Nat.mul_add, Nat.add_mul]
    omega
  · -- Less the reads at `z`, each rise drops its consolidation credit.
    have eachFree : ∀ i ∈ U, i ∉ depositKeys.image UInt64.toNat →
        ((effectiveAt y i - tailS.mergeGain i) - effective i) - inflowZ i ≤ cross i +
          (if i ∈ U.filter (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i))
            then preset.upwardBand else 0) +
          (if i ∈ debitedKeys.image UInt64.toNat then preset.upwardBand + creditMax else 0) +
          (pc (UInt64.ofNat i) + pd i) := fun i memberU notDeposited => by
      have := eachSum i memberU notDeposited
      have := csZ i
      omega
    have freeBound := rise_sum (capMax := capMax) eachFree fun i memberU _ =>
      (Nat.sub_le _ _).trans (((each i (Finset.mem_filter.mp memberU).1
        (Finset.mem_filter.mp memberU).2.1 (Finset.mem_filter.mp memberU).2.2).1).trans
          (Nat.sub_le _ _))
    have freeGain : ∑ i ∈ U, ((effectiveAt y i - effective i) - inflowZ i) ≤
        ∑ i ∈ U, (((effectiveAt y i - tailS.mergeGain i) - effective i) - inflowZ i) +
        ∑ i ∈ positions with upcoming i, tailS.mergeGain i := by
      refine (Finset.sum_le_sum fun i _ => (by omega :
        (effectiveAt y i - effective i) - inflowZ i ≤
          (((effectiveAt y i - tailS.mergeGain i) - effective i) - inflowZ i) +
            tailS.mergeGain i)).trans ?_
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset subU) _
    -- The transfers without the consolidations.
    have freeTransfer : ∑ i ∈ U, (pc (UInt64.ofNat i) + pd i) ≤
        depositCredit + proposerCredit + whistleblower := by
      refine (Finset.sum_le_sum_of_subset subU).trans ?_
      simp only [Finset.sum_add_distrib]
      have pcBound := pcSum.trans pcSlashed
      have := recentZle
      have := syncProposerZle
      have := wbLe
      simp only [proposerCredit]
      omega
    rw [show (∑ i ∈ positions with upcoming i, tailS.mergeGain i) = 0 by
      simp [tailS.mergeGain_eq_zero_always], Nat.add_zero] at freeGain
    refine freeGain.trans (le_min ?_ ?_)
    · refine (Finset.sum_le_sum fun i memberU => (Nat.sub_le _ _).trans
        (each i (Finset.mem_filter.mp memberU).1 (Finset.mem_filter.mp memberU).2.1
          (Finset.mem_filter.mp memberU).2.2).1).trans ?_
      exact Finset.sum_le_sum_of_subset subU
    · refine freeBound.trans ?_
      rw [crossingEq]
      have one := Nat.mul_le_mul_right preset.upwardBand cardA
      have two := Nat.mul_le_mul_right preset.upwardBand cardD
      have three := Nat.mul_le_mul_right creditMax cardD
      have crossU' : ∑ i ∈ U, cross i ≤ ∑ i ∈ positions with upcoming i, cross i :=
        Finset.sum_le_sum_of_subset subU
      rw [Nat.mul_add, Nat.add_mul]
      omega


/-- The effective balances of a set of risers rise by at most the gain, from PQ or before.

It is `effectiveRise_le_pq_risers` with the registry limit read inside the epoch, not at `y`.

So `y` may be past the epoch whose registry a premise bounds. -/
theorem effectiveRise_le_pq_risers_inside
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
    -- The hysteresis holds at `R`.
    --
    -- Each state of the epoch from `R` that runs on to `y` has its registry within the limit.
    (hysteresis : Hysteresis R.state)
    (within : ∀ {w : ForkedBeaconState preset}, Run config checks R w →
      getCurrentEpoch w.state = getCurrentEpoch R.state → Run config checks w y →
        w.state.RegistryWithinLimit)
    -- The fork at `P` is Altair or later.
    (altair : .altair ≤ P.fork)
    -- From PQ the attesting sets stay well formed, and the upgrade delays fit.
    (lookahead : .pq ≤ R.fork →
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delays : .pq ≤ R.fork → config.UpgradeDelayFits)
    (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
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
        set.orbitCandidateCount.toNat ≤ attesterScale i * set.orbit.data.size)
    -- The risers: each is active at `P` at some epoch from `P`'s on, up to the fixed epoch.
    --
    -- The validators active in the next epoch are risers, and so are pending ones.
    (riser : ℕ → Bool)
    (risers : ∀ i, riser i = true → ∃ ep, getCurrentEpoch P.state ≤ ep ∧
      ep ≤ activityFixedEpoch R.state ∧ isActiveAt P.state ep i = true) :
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
      ((validator i).map fun v => (withdrawalMaxEffectiveBalance preset P.fork v).toNat).getD 0
    -- The fork's largest cap: from PQ, `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    let capMax := (capMaxAt preset P.fork).toNat
    let current (i : ℕ) := isActiveAt state epoch i
    let upcoming (i : ℕ) := riser i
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
    let seats (i : ℕ) := if altair : .altair ≤ P.fork ∧ P.fork < .pq then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    let sync (i : ℕ) := seats i * seatReward
    let depositChurn := ((depositChurnLimit config state).toOption.getD 0).toNat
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
    let depositCredit := if electra : .pectra ≤ P.fork then
        (state.depositBalanceToConsume electra).toNat + depositChurn else 0
    let due := if electra : .pectra ≤ P.fork then
        (state.pendingConsolidations electra).data.toList.filter fun c =>
          ((validator c.sourceIndex.toNat).map fun v =>
            v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
      else []
    let dueStake := (due.map fun c => effective c.sourceIndex.toNat).sum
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
    let transfers := depositCredit + dueStake + proposerCredit + whistleblower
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
    -- Off that set, a balance at `R` exceeds that at `P` by at most the slashing and sync amounts.
    (∀ v, v ∉ debitedKeys → actualBalanceAt R v.toNat ≤
      actualBalanceAt P v.toNat + slashBack v.toNat + syncP v.toNat) →
    -- Off that set, the largest effective balance stays.
    (∀ v validator, v ∉ debitedKeys → R.state.validators.data[v.toNat]? = some validator →
      ∃ later, P.state.validators.data[v.toNat]? = some later ∧
        withdrawalMaxEffectiveBalance preset P.fork later =
          withdrawalMaxEffectiveBalance preset R.fork validator) →
    ∑ i ∈ positions with upcoming i ∧ i ∈ keys, (effectiveAt y i - effective i) ≤
      min headroom (crossing + (recipients + debited) * preset.upwardBand +
        debited * creditMax + transfers + depositGain)
  := by
  intro state epoch inc slots p positions validator effective actual cap capMax current upcoming
    before recent slashed totalGwei total baseTotal base num den flagWeight flagFactor
    attesterFactor seatReward seats sync depositChurn credit syncProposer proposerCredit
    whistleblower depositCredit due dueStake
    proposers depositRecipients recipients debited transfers depositGain slashBack syncP creditMax
    crossing headroom debitedCard offDebited capsKept
  -- The branch of `y` leaves the epoch at one slot, from its last state `z` in the epoch.
  obtain ⟨z, z', toZ, edge, fromZ', split, zEpochN, z'EpochN⟩ :=
    tailS.cross_split _ (Nat.le_refl _) (by omega)
  exact (effectiveRise_le_pq_risers_split genesis history tailP tailS caps withdrawDelay bands
    hysteresis within altair lookahead delays callEpoch next toZ edge fromZ' split zEpochN
    z'EpochN debitedKeys keys orbit attesters riser risers debitedCard offDebited capsKept).1

/-- The effective balances of a set of risers rise by at most the gain, from PQ or before.

It is `effectiveRise_le_pq`'s bound over risers that need not be active in the next epoch.

A riser is active at some epoch from `P`'s on that `R` already fixes. -/
theorem effectiveRise_le_pq_risers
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
    -- The hysteresis holds at `R`.
    --
    -- The registry at `y` is within its limit.
    (hysteresis : Hysteresis R.state) (within : y.state.RegistryWithinLimit)
    -- The fork at `P` is Altair or later.
    (altair : .altair ≤ P.fork)
    -- From PQ the attesting sets stay well formed, and the upgrade delays fit.
    (lookahead : .pq ≤ R.fork →
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delays : .pq ≤ R.fork → config.UpgradeDelayFits)
    (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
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
        set.orbitCandidateCount.toNat ≤ attesterScale i * set.orbit.data.size)
    -- The risers: each is active at `P` at some epoch from `P`'s on, up to the fixed epoch.
    --
    -- The validators active in the next epoch are risers, and so are pending ones.
    (riser : ℕ → Bool)
    (risers : ∀ i, riser i = true → ∃ ep, getCurrentEpoch P.state ≤ ep ∧
      ep ≤ activityFixedEpoch R.state ∧ isActiveAt P.state ep i = true) :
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
      ((validator i).map fun v => (withdrawalMaxEffectiveBalance preset P.fork v).toNat).getD 0
    -- The fork's largest cap: from PQ, `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    let capMax := (capMaxAt preset P.fork).toNat
    let current (i : ℕ) := isActiveAt state epoch i
    let upcoming (i : ℕ) := riser i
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
    let seats (i : ℕ) := if altair : .altair ≤ P.fork ∧ P.fork < .pq then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    let sync (i : ℕ) := seats i * seatReward
    let depositChurn := ((depositChurnLimit config state).toOption.getD 0).toNat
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
    let depositCredit := if electra : .pectra ≤ P.fork then
        (state.depositBalanceToConsume electra).toNat + depositChurn else 0
    let due := if electra : .pectra ≤ P.fork then
        (state.pendingConsolidations electra).data.toList.filter fun c =>
          ((validator c.sourceIndex.toNat).map fun v =>
            v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
      else []
    let dueStake := (due.map fun c => effective c.sourceIndex.toNat).sum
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
    let transfers := depositCredit + dueStake + proposerCredit + whistleblower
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
    -- Off that set, a balance at `R` exceeds that at `P` by at most the slashing and sync amounts.
    (∀ v, v ∉ debitedKeys → actualBalanceAt R v.toNat ≤
      actualBalanceAt P v.toNat + slashBack v.toNat + syncP v.toNat) →
    -- Off that set, the largest effective balance stays.
    (∀ v validator, v ∉ debitedKeys → R.state.validators.data[v.toNat]? = some validator →
      ∃ later, P.state.validators.data[v.toNat]? = some later ∧
        withdrawalMaxEffectiveBalance preset P.fork later =
          withdrawalMaxEffectiveBalance preset R.fork validator) →
    ∑ i ∈ positions with upcoming i ∧ i ∈ keys, (effectiveAt y i - effective i) ≤
      min headroom (crossing + (recipients + debited) * preset.upwardBand +
        debited * creditMax + transfers + depositGain)
  :=
  effectiveRise_le_pq_risers_inside genesis history tailP tailS caps withdrawDelay bands hysteresis
    (fun _ _ rest => Nat.le_trans (registryGrows_of_chainSteps rest.chainSteps) within) altair
    lookahead delays callEpoch next debitedKeys keys orbit attesters riser risers

/-- From Altair, the effective balances of validators in `keys` rise by at most the gain.

The sum runs over the validators of `keys` active in the next epoch.

From PQ the cap is `MAX_EFFECTIVE_BALANCE_ELECTRA`, and the orbit factors scale the credits. -/
theorem effectiveRise_le_pq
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
    (delays : .pq ≤ R.fork → config.UpgradeDelayFits)
    (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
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
      ((validator i).map fun v => (withdrawalMaxEffectiveBalance preset P.fork v).toNat).getD 0
    -- The fork's largest cap: from PQ, `MAX_EFFECTIVE_BALANCE_ELECTRA`.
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
    let seats (i : ℕ) := if altair : .altair ≤ P.fork ∧ P.fork < .pq then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    let sync (i : ℕ) := seats i * seatReward
    let depositChurn := ((depositChurnLimit config state).toOption.getD 0).toNat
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
    let depositCredit := if electra : .pectra ≤ P.fork then
        (state.depositBalanceToConsume electra).toNat + depositChurn else 0
    let due := if electra : .pectra ≤ P.fork then
        (state.pendingConsolidations electra).data.toList.filter fun c =>
          ((validator c.sourceIndex.toNat).map fun v =>
            v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
      else []
    let dueStake := (due.map fun c => effective c.sourceIndex.toNat).sum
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
    let transfers := depositCredit + dueStake + proposerCredit + whistleblower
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
    -- Off that set, a balance at `R` exceeds that at `P` by at most the slashing and sync amounts.
    (∀ v, v ∉ debitedKeys → actualBalanceAt R v.toNat ≤
      actualBalanceAt P v.toNat + slashBack v.toNat + syncP v.toNat) →
    -- Off that set, the largest effective balance stays.
    (∀ v validator, v ∉ debitedKeys → R.state.validators.data[v.toNat]? = some validator →
      ∃ later, P.state.validators.data[v.toNat]? = some later ∧
        withdrawalMaxEffectiveBalance preset P.fork later =
          withdrawalMaxEffectiveBalance preset R.fork validator) →
    ∑ i ∈ positions with upcoming i ∧ i ∈ keys, (effectiveAt y i - effective i) ≤
      min headroom (crossing + (recipients + debited) * preset.upwardBand +
        debited * creditMax + transfers + depositGain)
  := by
  -- Every validator active in the next epoch is a riser, at that epoch.
  have small := (getCurrentEpoch y.state).toNat_lt
  have nextNat : (getCurrentEpoch R.state + 1).toNat = (getCurrentEpoch R.state).toNat + 1 := by
    rw [UInt64.toNat_add]
    simp only [UInt64.toNat_one]
    omega
  have fixed : getCurrentEpoch P.state + 1 ≤ activityFixedEpoch R.state := by
    rw [callEpoch, UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, nextNat]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have low : getCurrentEpoch P.state ≤ getCurrentEpoch P.state + 1 := by
    rw [callEpoch, UInt64.le_iff_toNat_le, nextNat]
    omega
  exact effectiveRise_le_pq_risers genesis history tailP tailS caps withdrawDelay bands
    hysteresis within altair lookahead delays callEpoch next debitedKeys keys orbit
    attesters (fun i => isActiveAt P.state (getCurrentEpoch P.state + 1) i)
    fun i up => ⟨_, low, fixed, up⟩

/-- Before PQ, the effective balances active in the next epoch rise by at most the gain.

The cap is Electra's, and the credits are unscaled.

It is `effectiveRise_le_pq` with every validator in `keys` and both orbit factors at one. -/
theorem effectiveRise_le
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
    -- The epoch starts before PQ.
    (early : R.fork < .pq)
    (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    -- The premises read a block count `n` through the debited set and the sync amounts.
    {n : ℕ} (debitedKeys : Finset ValidatorIndex) :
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
      ((validator i).map fun v => (withdrawalMaxEffectiveBalance preset P.fork v).toNat).getD 0
    let capMax := if .pectra ≤ P.fork then preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
      else preset.MAX_EFFECTIVE_BALANCE.toNat
    let current (i : ℕ) := isActiveAt state epoch i
    let upcoming (i : ℕ) := isActiveAt state (epoch + 1) i
    let before (i : ℕ) := isActiveAt state (getPreviousEpoch state) i
    let recent (i : ℕ) := before i || current i
    let slashed (i : ℕ) := ((validator i).map (·.slashed)).getD false
    let totalGwei := (getTotalActiveBalance state).toOption.getD 0
    let total := totalGwei.toNat
    let base (i : ℕ) := ((getBaseReward state totalGwei (UInt64.ofNat i)).toOption.getD 0).toNat
    let num := max 1 ((∑ i ∈ positions with before i, effective i) / inc)
    let den := max 1 (total / inc)
    let flagWeight := (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum
    let seatReward := if .altair ≤ P.fork then ((syncParticipantReward state).toOption.getD 0).toNat
      else 0
    let seats (i : ℕ) := if altair : .altair ≤ P.fork ∧ P.fork < .pq then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    let sync (i : ℕ) := seats i * seatReward
    let depositChurn := ((depositChurnLimit config state).toOption.getD 0).toNat
    let credit (i : ℕ) :=
      (if .altair ≤ P.fork then base i * flagWeight * num / (WEIGHT_DENOMINATOR.toNat * den)
       else 3 * (base i * max num den / den) + base i) + slots * sync i
    let syncProposer := if .altair ≤ P.fork then
        slots * preset.SYNC_COMMITTEE_SIZE.toNat *
          ((syncProposerReward (UInt64.ofNat seatReward)).toOption.getD 0).toNat
      else 0
    let proposerCredit := (∑ i ∈ positions with recent i, base i) + syncProposer
    let whistleblower := (∑ i ∈ positions with (validator i).any (fun v =>
        v.activationEpoch ≤ epoch && epoch < v.withdrawableEpoch), effective i) /
      p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
    let depositCredit := if electra : .pectra ≤ P.fork then
        (state.depositBalanceToConsume electra).toNat + depositChurn else 0
    let due := if electra : .pectra ≤ P.fork then
        (state.pendingConsolidations electra).data.toList.filter fun c =>
          ((validator c.sourceIndex.toNat).map fun v =>
            v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
      else []
    let dueStake := (due.map fun c => effective c.sourceIndex.toNat).sum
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
    let transfers := depositCredit + dueStake + proposerCredit + whistleblower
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
    -- Off that set, a balance at `R` exceeds that at `P` by at most the slashing and sync amounts.
    (∀ v, v ∉ debitedKeys → actualBalanceAt R v.toNat ≤
      actualBalanceAt P v.toNat + slashBack v.toNat + syncP v.toNat) →
    -- Off that set, the largest effective balance stays.
    (∀ v validator, v ∉ debitedKeys → R.state.validators.data[v.toNat]? = some validator →
      ∃ later, P.state.validators.data[v.toNat]? = some later ∧
        withdrawalMaxEffectiveBalance preset P.fork later =
          withdrawalMaxEffectiveBalance preset R.fork validator) →
    ∑ i ∈ positions with upcoming i, (effectiveAt y i - effective i) ≤
      min headroom (crossing + (recipients + debited) * preset.upwardBand +
        debited * creditMax + transfers + depositGain)
  := by
  have earlyP : P.fork < .pq := (Run.fork_eq_of_same_epoch tailP callEpoch).symm ▸ early
  have notPq : ¬ Fork.pq ≤ P.fork := Nat.not_le_of_lt earlyP
  have bound := effectiveRise_le_pq genesis history tailP tailS caps withdrawDelay bands
    maxLookahead hysteresis within altair (fun pq => absurd pq (Nat.not_le_of_lt early))
    (fun pq => absurd pq (Nat.not_le_of_lt early)) callEpoch next (n := n) debitedKeys
    (Finset.range P.state.validators.data.size) (scale := fun _ => 1)
    (attesterScale := fun _ => 1) (fun pq => absurd pq notPq) (fun pq => absurd pq notPq)
  -- Every position is in `keys`, so the sum runs over the validators active in the next epoch.
  have all : ∀ p : ℕ → Bool, (Finset.range P.state.validators.data.size).filter
      (fun i => p i = true ∧ i ∈ Finset.range P.state.validators.data.size) =
      (Finset.range P.state.validators.data.size).filter (fun i => p i = true) :=
    fun p => Finset.filter_congr fun i member => by simp [member]
  -- Before PQ the base reward curve reads the total active balance, and the cap is Electra's.
  simp only [notPq, ↓reduceIte, Nat.mul_one, getBaseRewardTotal_of_lt_pq earlyP, capMaxAt,
    apply_ite UInt64.toNat, all] at bound
  exact bound

end EthLib.Consensus
