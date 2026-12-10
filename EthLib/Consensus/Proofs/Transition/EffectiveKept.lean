module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.Genesis
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Base.Proofs.Nat
public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
public import EthLib.Consensus.Proofs.Transition.RegistrationOwners
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.ActiveTotal
public import EthLib.Consensus.Proofs.Transition.Invariants
import Batteries.Data.UInt

/-!
# Effective-balance changes from the actual balance path

A block operation keeps the effective balance of every validator that existed before it.

A whole block keeps them, at every fork.

Registry updates keep them as well.

Only rewards, slashings and the two pending stages can change the balances.

An effective-balance update never raises the larger of the effective and the actual balance.

Loss uses initial slack, balance debits and rounding.

Gain uses initial excess and credits.

The effective-balance update of an epoch reads its intermediate balance, before later upgrades.

So the balance path of a slot holds that intermediate state, not just its endpoints.

A validator admitted along a run starts with an effective balance funded by its own balance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The effective balance at a registry position, or zero past the end of the registry. -/
def effectiveAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  ((s.state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0

/-- The balance at a registry position, or zero past the end of the balances. -/
def actualBalanceAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  ((s.state.balances.data[i]?).map (·.toNat)).getD 0

/-- A balance increase adds its amount at its own index and keeps every other balance. -/
theorem actualBalanceAt_increaseBalance {fork : Fork} {u w : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei} (computed : increaseBalance u index delta = .ok w)
    (j : Nat) : actualBalanceAt ⟨fork, w⟩ j =
      actualBalanceAt ⟨fork, u⟩ j + if index.toNat = j then delta.toNat else 0 := by
  cases found : u.balances.data[j]? with
  | none =>
    obtain ⟨inside, _, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
    have apart : index.toNat ≠ j := by
      rintro rfl
      rw [Array.getElem?_eq_getElem inside] at found
      cases found
    simp [actualBalanceAt, BeaconState.putBalance, found, apart]
  | some balance =>
    obtain ⟨raised, located, value⟩ := balance_increaseBalance computed found
    simp only [actualBalanceAt, found, located, Option.map_some, Option.getD_some, value]

/-- A balance decrease subtracts its amount at its own index and keeps every other balance. -/
theorem actualBalanceAt_decreaseBalance {fork : Fork} {u w : BeaconState preset fork}
    {index : ValidatorIndex} {delta : Gwei} (computed : decreaseBalance u index delta = .ok w)
    (j : Nat) : actualBalanceAt ⟨fork, w⟩ j =
      actualBalanceAt ⟨fork, u⟩ j - if index.toNat = j then delta.toNat else 0 := by
  cases found : u.balances.data[j]? with
  | none =>
    obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp computed
    have apart : index.toNat ≠ j := by
      rintro rfl
      rw [Array.getElem?_eq_getElem inside] at found
      cases found
    simp [actualBalanceAt, BeaconState.putBalance, found, apart]
  | some balance =>
    obtain ⟨lowered, located, value⟩ := balance_decreaseBalance computed found
    simp only [actualBalanceAt, found, located, Option.map_some, Option.getD_some, value]
    split <;> omega

/-- Appending a balance keeps every balance below and reads the new one at the end. -/
theorem actualBalanceAt_push {fork : Fork} {s t : BeaconState preset fork}
    {balance : Gwei}
    (pushed : t.balances.data = s.balances.data.push balance) (i : ℕ) :
    actualBalanceAt ⟨fork, t⟩ i = if i = s.balances.data.size then balance.toNat
      else actualBalanceAt ⟨fork, s⟩ i := by
  simp only [actualBalanceAt, pushed, Array.getElem?_push]
  split
  · simp
  · rfl

/-- Include the state before fork upgrades, where the effective balance was last updated. -/
def _root_.EthLib.Consensus.Step.balancePath {x y : ForkedBeaconState preset}
    (step : Step config checks x y) :
    List (ForkedBeaconState preset) :=
  match step with
  | .block _ _ _ _ => [x, y]
  | .slot _ => match (advanceSlot config checks x.state).toOption with
    | none => [x, y]
    -- The effective-balance update of an epoch reads its intermediate balance, before upgrades.
    --
    -- So the path of a slot holds that intermediate state, not just its endpoints.
    | some s => [x, ⟨x.fork, s⟩, y]

/-- The balance path of a run joins the paths of its steps. -/
def _root_.EthLib.Consensus.Run.balancePath {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → List (ForkedBeaconState preset)
  | _, .nil => [x]
  | _, .snoc pre step => pre.balancePath ++ step.balancePath

/-- A state on the balance path of a run is a state of the run, or the state inside a slot step.

The state inside a slot step comes after the slot and its epoch transition, before the upgrades. -/
theorem Run.mem_balancePath_split {z w : ForkedBeaconState preset}
    (r : Run config checks z w) {p : ForkedBeaconState preset} (member : p ∈ r.balancePath) :
    (∃ (rp : Run config checks z p) (rest : Run config checks p w), r = rp.append rest) ∨
    (∃ (q n : ForkedBeaconState preset) (rq : Run config checks z q)
      (ok : advanceSlotAcross config checks q = .ok n) (rest : Run config checks n w)
      (adv : BeaconState preset q.fork), r = (rq.snoc (Step.slot ok)).append rest ∧
        advanceSlot config checks q.state = .ok adv ∧ p = ⟨q.fork, adv⟩ ∧
        processUpgrades config checks ⟨q.fork, adv⟩ = .ok n) := by
  induction r with
  | nil =>
    simp only [Run.balancePath, List.mem_singleton] at member
    subst member
    exact .inl ⟨.nil, .nil, rfl⟩
  | @snoc q last pre step ih =>
    simp only [Run.balancePath, List.mem_append] at member
    rcases member with member | member
    · rcases ih member with ⟨rp, rest, eq⟩ | ⟨q', n, rq, ok, rest, adv, eq, advanced, hp, up⟩
      · exact .inl ⟨rp, rest.snoc step, by rw [eq]; rfl⟩
      · exact .inr ⟨q', n, rq, ok, rest.snoc step, adv, by rw [eq]; rfl, advanced, hp, up⟩
    · cases step with
      | block engine signed due ok =>
        simp only [Step.balancePath, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact .inl ⟨pre, (Run.nil.snoc (.block engine signed due ok)), rfl⟩
        · exact .inl ⟨pre.snoc (.block engine signed due ok), .nil, rfl⟩
      | slot ok =>
        obtain ⟨adv, advOk, upgrades⟩ := bind_ok_iff.mp ok
        simp only [Step.balancePath, advOk, Except.toOption, List.mem_cons, List.not_mem_nil,
          or_false] at member
        rcases member with rfl | rfl | rfl
        · exact .inl ⟨pre, (Run.nil.snoc (.slot ok)), rfl⟩
        · exact .inr ⟨_, last, pre, ok, .nil, adv, rfl, advOk, rfl, upgrades⟩
        · exact .inl ⟨pre.snoc (.slot ok), .nil, rfl⟩

/-- A step's balance path starts at its start and ends at its end. -/
theorem Step.balancePath_ends {m n : ForkedBeaconState preset}
    (step : Step config checks m n) :
    step.balancePath.head? = some m ∧ step.balancePath.getLast? = some n := by
  cases step with
  | block => simp [Step.balancePath]
  | slot ok =>
    simp only [Step.balancePath]
    split <;> simp

/-- A run's balance path starts at its start and ends at its end. -/
theorem Run.balancePath_ends {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    run.balancePath.head? = some x ∧ run.balancePath.getLast? = some y := by
  induction run with
  | nil => simp [Run.balancePath]
  | snoc pre step ih =>
    have ends := Step.balancePath_ends step
    simp only [Run.balancePath, List.head?_append, List.getLast?_append, ih.1, ends.2]
    simp

/-- The balance path of an appended run.

The second path loses its first state, which is the first path's last. -/
theorem Run.balancePath_append {x m y : ForkedBeaconState preset}
    (pre : Run config checks x m) (rest : Run config checks m y) :
    (pre.append rest).balancePath = pre.balancePath ++ rest.balancePath.tail := by
  induction rest with
  | nil => simp [Run.append, Run.balancePath]
  | snoc rest step ih =>
    simp only [Run.append, Run.balancePath, ih, List.append_assoc]
    obtain ⟨head, _⟩ := Run.balancePath_ends rest
    cases h : rest.balancePath with
    | nil => simp [h] at head
    | cons a l => simp

/-- The source of a step belongs to the balance path of its run. -/
theorem Run.source_mem_balancePath {x y z w : ForkedBeaconState preset} {r : Run config checks x y}
    {st : Step config checks z w} (member : r.Contains st) : z ∈ r.balancePath := by
  obtain ⟨pre, post, split⟩ := r.contains_split st member
  rw [split, Run.balancePath_append]
  refine List.mem_append_left _ ?_
  simp only [Run.balancePath, List.mem_append]
  exact .inr (List.mem_of_mem_head? (Step.balancePath_ends st).1)

/-- A run that extends to a run ending in a step is that whole run, or extends to its prefix. -/
theorem Run.prefix_snoc {x m k n : ForkedBeaconState preset}
    (p : Run config checks x m) (r : Run config checks m n)
    (q : Run config checks x k) (step : Step config checks k n)
    (split : p.append r = q.snoc step) :
    (m = n ∧ HEq p (q.snoc step)) ∨ ∃ r' : Run config checks m k, p.append r' = q := by
  cases r with
  | nil => exact .inl ⟨rfl, heq_of_eq split⟩
  | snoc r' last =>
    simp only [Run.append] at split
    injection split with middle _ prefixEq _
    subst middle
    exact .inr ⟨r', eq_of_heq prefixEq⟩

/-- Two runs with a common extension are ordered: one extends the other. -/
theorem Run.prefix_total_of {x m1 m2 : ForkedBeaconState preset}
    (p1 : Run config checks x m1) (p2 : Run config checks x m2) :
    ∀ {y : ForkedBeaconState preset} (r2 : Run config checks m2 y)
      (r1 : Run config checks m1 y), p1.append r1 = p2.append r2 →
    (∃ r : Run config checks m1 m2, p1.append r = p2) ∨
      ∃ r : Run config checks m2 m1, p2.append r = p1 := by
  intro y r2
  induction r2 with
  | nil => exact fun r1 same => .inl ⟨r1, same⟩
  | snoc r2 last ih =>
    intro r1 same
    simp only [Run.append] at same
    rcases Run.prefix_snoc p1 r1 (p2.append r2) last same with ⟨rfl, joined⟩ | ⟨r', earlier⟩
    · exact .inr ⟨r2.snoc last, (eq_of_heq joined).symm⟩
    · exact ih r' earlier

/-- Two splits of one run are ordered. -/
theorem Run.prefix_total {x m1 m2 y : ForkedBeaconState preset}
    {tail : Run config checks x y}
    (p1 : Run config checks x m1) (r1 : Run config checks m1 y)
    (p2 : Run config checks x m2) (r2 : Run config checks m2 y)
    (one : p1.append r1 = tail) (two : p2.append r2 = tail) :
    (∃ r : Run config checks m1 m2, p1.append r = p2) ∨
      ∃ r : Run config checks m2 m1, p2.append r = p1 :=
  Run.prefix_total_of p1 p2 r2 r1 (one.trans two.symm)

/-- A run's balance path is a list that ends at the end of the run. -/
theorem Run.balancePath_last {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : ∃ pre, run.balancePath = pre ++ [y] :=
  List.getLast?_eq_some_iff.mp (Run.balancePath_ends run).2

/-- A run's balance path is a list that starts at the start of the run. -/
theorem Run.balancePath_head {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : ∃ rest, run.balancePath = x :: rest :=
  List.head?_eq_some_iff.mp (Run.balancePath_ends run).1

/-- The balance increases at one position between consecutive states of a path. -/
def pathCredits (i : Nat) : List (ForkedBeaconState preset) → Nat
  | x :: y :: rest => (actualBalanceAt y i - actualBalanceAt x i) + pathCredits i (y :: rest)
  | _ => 0

/-- The balance decreases at one position between consecutive states of a path. -/
def pathDebits (i : Nat) : List (ForkedBeaconState preset) → Nat
  | x :: y :: rest => (actualBalanceAt x i - actualBalanceAt y i) + pathDebits i (y :: rest)
  | _ => 0

/-- The activation balance is at most the largest effective balance before Electra.

With the cap order, the two are equal, as the upgrade to Electra needs. -/
def ActivationWithinMaxEffective (preset : Preset) : Prop :=
  preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE

/-- The mainnet preset activates within the largest effective balance before Electra. -/
theorem ActivationWithinMaxEffective.mainnet : ActivationWithinMaxEffective Preset.mainnet := by
  unfold ActivationWithinMaxEffective
  decide

/-- The minimal preset activates within the largest effective balance before Electra. -/
theorem ActivationWithinMaxEffective.minimal : ActivationWithinMaxEffective Preset.minimal := by
  unfold ActivationWithinMaxEffective
  decide

/-- The cap order and an activation within the largest balance make the two balances equal. -/
theorem CapOrder.maxEffective_eq (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset) :
    preset.MAX_EFFECTIVE_BALANCE = preset.MIN_ACTIVATION_BALANCE :=
  UInt64.le_antisymm caps.activation activation

/-- Each validator of the first state keeps its effective balance in the second. -/
def EffectiveKept {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop :=
  ∀ i, i < s.validators.data.size → effectiveAt ⟨h, t⟩ i = effectiveAt ⟨f, s⟩ i

/-- Each state keeps its own effective balances. -/
theorem EffectiveKept.refl {f : Fork} (s : BeaconState preset f) : EffectiveKept s s :=
  fun _ _ => rfl

/-- Kept balances compose when the registry does not shrink in the middle. -/
theorem EffectiveKept.trans {f h k : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {u : BeaconState preset k}
    (one : EffectiveKept s t) (two : EffectiveKept t u)
    (grows : s.validators.data.size ≤ t.validators.data.size) : EffectiveKept s u :=
  fun i inside => (two i (Nat.lt_of_lt_of_le inside grows)).trans (one i inside)

namespace DirectSafety

/-- Two states with the same active indices and effective balances have the same total.

The second state is in the same epoch and keeps the active indices of that epoch, read at its fork.

It also keeps the effective balance of every validator of the first state. -/
theorem total_active_congr_atFork {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h}
    (active : ForkActiveKept (getCurrentEpoch s) s t)
    (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (effective : ∀ i, i < s.validators.data.size →
      effectiveAt ⟨h, t⟩ i = effectiveAt ⟨f, s⟩ i)
    -- From PQ the active indices read the attesting set of the epoch, which the second state keeps.
    (sets : ∀ (pq : .pq ≤ f) (pq' : .pq ≤ h),
      getAttestingSet t pq' (getCurrentEpoch s) = getAttestingSet s pq (getCurrentEpoch s))
    -- From PQ each active index of either state names one of its validators.
    (inRange : AttestingSetsInRange s) (inRangeAfter : AttestingSetsInRange t)
    (sameTest : Fork.pq ≤ h ↔ Fork.pq ≤ f := by first | exact Iff.rfl | decide) :
    getTotalActiveBalance t = getTotalActiveBalance s := by
  classical
  have checked := active.getActiveValidatorIndicesChecked_eq (UInt64.le_refl _)
    (sameTest := sameTest) (sets := sets)
  have targetIndices := active.getActiveValidatorIndices_eq (UInt64.le_refl _)
    (sameTest := sameTest) (sets := sets)
  unfold getTotalActiveBalance
  rw [epoch, checked]
  cases found : getActiveValidatorIndicesChecked s (getCurrentEpoch s) with
  | error e => rfl
  | ok indices =>
    simp only [bind, Except.bind]
    have listed := getActiveValidatorIndicesChecked_ok found
    have inside (i : ValidatorIndex) (member : i ∈ indices) :
        i.toNat < s.validators.data.size :=
      lt_size_of_mem_getActiveValidatorIndices inRange (listed ▸ member)
    have targetInside (i : ValidatorIndex) (member : i ∈ indices) :
        i.toNat < t.validators.data.size := by
      rw [listed, ← targetIndices] at member
      exact lt_size_of_mem_getActiveValidatorIndices inRangeAfter member
    have sum : Models.stake (fun i => balanceAt t i.toNat) indices.toFinset =
        Models.stake (fun i => balanceAt s i.toNat) indices.toFinset := by
      apply Finset.sum_congr rfl
      intro i member
      exact effective i.toNat (inside i (List.mem_toFinset.mp member))
    have sourceNone : indices.find? (s.validators.data.size ≤ ·.toNat) = none := by
      apply List.find?_eq_none.mpr
      intro i member
      have bound := inside i member
      simp only [decide_eq_true_eq]
      omega
    have targetNone : indices.find? (t.validators.data.size ≤ ·.toNat) = none := by
      apply List.find?_eq_none.mpr
      intro i member
      have bound := targetInside i member
      simp only [decide_eq_true_eq]
      omega
    simp only [getTotalBalance, sourceNone, targetNone, sumMarked_markIndices_eq_stake, sum]

/-- Before PQ, two states with the same activity and effective balances have the same total.

From PQ the active indices also read the replacement marks, which `ActiveKept` does not keep;
`total_active_congr_atFork` holds there. -/
theorem total_active_congr {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h}
    (active : ActiveKept (getCurrentEpoch s) s t) (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (effective : ∀ i, i < s.validators.data.size →
      effectiveAt ⟨h, t⟩ i = effectiveAt ⟨f, s⟩ i)
    (early : f < .pq := by decide) (postEarly : h < .pq := by decide) :
    getTotalActiveBalance t = getTotalActiveBalance s :=
  total_active_congr_atFork (active.toForkActiveKept early postEarly) epoch effective
    (fun pq => absurd pq (Nat.not_le_of_lt early)) (.of_lt early s) (.of_lt postEarly t)
    ⟨fun pq => absurd pq (Nat.not_le_of_lt postEarly), fun pq => absurd pq (Nat.not_le_of_lt early)⟩

end DirectSafety

/-- A state with the same registry keeps the effective balances. -/
theorem effectiveKept_data {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (same : t.validators.data = s.validators.data := by rfl) :
    EffectiveKept s t := by
  intro i _
  simp only [effectiveAt, same]

/-- A write that keeps the old validator's effective balance preserves all effective balances. -/
theorem effectiveKept_setValidatorAt {f : Fork} {s t : BeaconState preset f}
    {index : Nat} {old v : Validator} (found : getValidatorAt s index = .ok old)
    (set : s.setValidatorAt index v = .ok t)
    (same : v.effectiveBalance = old.effectiveBalance) : EffectiveKept s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read : s.validators.data[index]? = some old := by
    simpa [getValidatorAt, inside] using found
  intro i _
  by_cases eq : i = index
  · subst i
    simp [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      read, same]
  · simp [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Ne.symm eq]

theorem effectiveKept_setValidator {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {old v : Validator} (found : getValidator s index = .ok old)
    (set : s.setValidator index v = .ok t)
    (same : v.effectiveBalance = old.effectiveBalance) : EffectiveKept s t :=
  effectiveKept_setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) same

private theorem effectiveKept_increase {f : Fork} {s t : BeaconState preset f}
    {index amount : UInt64} (ok : increaseBalance s index amount = .ok t) : EffectiveKept s t :=
  effectiveKept_data (congrArg (·.data) (increaseBalance_validators ok))

theorem effectiveKept_decrease {f : Fork} {s t : BeaconState preset f}
    {index amount : UInt64} (ok : decreaseBalance s index amount = .ok t) : EffectiveKept s t :=
  effectiveKept_data (congrArg (·.data) (decreaseBalance_validators ok))

theorem effectiveKept_exit {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} (ok : initiateValidatorExit config s index = .ok t) :
    EffectiveKept s t := by
  obtain ⟨v, found, unchanged | ⟨_, queued, epoch, withdrawal, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [unchanged.2]; exact EffectiveKept.refl _
  · have same := (exitQueue_validators_removed queue).1
    exact EffectiveKept.trans (effectiveKept_data (congrArg (·.data) same))
      (effectiveKept_setValidator (old := v)
        (by rw [getValidator_of_validators_eq same]; exact found) set rfl)
      (Nat.le_of_eq (by rw [same]))

theorem effectiveKept_slash {f : Fork} {s t : BeaconState preset f}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) : EffectiveKept s t := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have first := EffectiveKept.trans (effectiveKept_exit run.exitedOk)
    (effectiveKept_setValidator run.validatorOk run.markedOk rfl)
    (frame_initiateValidatorExit run.exitedOk).registryGrows
  have second := EffectiveKept.trans (effectiveKept_decrease run.loweredOk)
    (EffectiveKept.trans (effectiveKept_increase run.raisedOk) (effectiveKept_increase run.lastOk)
      (frame_increaseBalance run.raisedOk).registryGrows)
    (frame_decreaseBalance run.loweredOk).registryGrows
  have middle := EffectiveKept.trans (effectiveKept_data (s := run.marked)
    (t := { run.marked with slashings := run.slashings })) second (Nat.le_refl _)
  have total := EffectiveKept.trans first middle
    (Nat.le_trans (frame_initiateValidatorExit run.exitedOk).registryGrows
      (Nat.le_of_eq (sameSizes_setValidator run.markedOk).1.symm))
  rw [run.result_writes]
  exact total

theorem effectiveKept_fold {f : Fork} {s t : BeaconState preset f}
    {α ε : Type} {step : BeaconState preset f → α → Except ε _} {xs : List α}
    (kept : ∀ a b c, step a b = .ok c → EffectiveKept a c)
    (grows : ∀ a b c, step a b = .ok c → a.validators.data.size ≤ c.validators.data.size)
    (ok : xs.foldlM step s = .ok t) : EffectiveKept s t := by
  exact (foldlM_ok_rel
    (fun a b => EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size)
    (fun a => ⟨EffectiveKept.refl a, Nat.le_refl _⟩)
    (fun one two => ⟨one.1.trans two.1 one.2, one.2.trans two.2⟩)
    (fun a b c ok => ⟨kept a b c ok, grows a b c ok⟩) ok).1

private theorem effectiveKept_add {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry s key credentials amount = .ok t) : EffectiveKept s t := by
  intro i inside
  simp [effectiveAt, addValidatorToRegistry_validators_eq_push ok, Array.getElem?_push,
    Nat.ne_of_lt inside]

private theorem effectiveKept_deposit {f : Fork} {s t : BeaconState preset f}
    {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks s deposit = .ok t) : EffectiveKept s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨-, added, add, rest⟩
  · exact EffectiveKept.refl _
  · exact effectiveKept_increase raised
  -- A registration of PQ data writes no validator.
  · have kept := effectiveKept_add add
    rcases rest with rfl | ⟨_, _, -, rfl⟩ | ⟨index, _, _, -, position, -, -, written⟩
    · exact kept
    · exact kept
    -- An exit at once writes only the new validator, past every old index.
    · obtain ⟨_, rfl⟩ := setValidator_ok written
      intro i inside
      rw [← kept i inside]
      simp [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        show index.toNat ≠ i by omega]

private theorem effectiveKept_applyDeposit {f : Fork} {s t : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature}
    (ok : applyDeposit config checks s key credentials amount signature = .ok t) :
    EffectiveKept s t := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
  · exact EffectiveKept.refl _
  · exact EffectiveKept.refl _
  · exact EffectiveKept.trans (effectiveKept_add added) (effectiveKept_data rfl)
      (by rw [addValidatorToRegistry_validators_eq_push added]; simp)
  · exact effectiveKept_deposit ok

theorem effectiveKept_processDeposit {f : Fork} {s t : BeaconState preset f}
    {before : f < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) : EffectiveKept s t := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact EffectiveKept.trans (effectiveKept_data (s := s)
    (t := { s with eth1DepositIndex := fun _ => next }))
    (effectiveKept_applyDeposit credited) (Nat.le_refl _)

theorem effectiveKept_registryElectra {f : Fork} {s t : BeaconState preset f}
    {epoch : Epoch} {index : Nat}
    (ok : updateRegistryEntryElectra config epoch s index = .ok t) : EffectiveKept s t := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact effectiveKept_setValidatorAt found set rfl
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact effectiveKept_exit exited
  split at ok
  · exact effectiveKept_setValidatorAt found (liftAccessor_ok.mp ok) rfl
  · cases ok; exact EffectiveKept.refl _

/-- Registry updates keep the effective balance of every validator. -/
theorem effectiveKept_registry {f : Fork} {s t : BeaconState preset f}
    (ok : processRegistryUpdates config s = .ok t) : EffectiveKept s t := by
  intro i inside
  obtain ⟨_, found, _, same, _⟩ :=
    (processRegistryUpdates_kept ok).1 i _ (Array.getElem?_eq_getElem inside)
  simp [effectiveAt, found, same, Array.getElem?_eq_getElem inside]

private theorem effectiveKept_excess {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex}
    (ok : queueExcessActiveBalance s electra index = .ok t) : EffectiveKept s t := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact EffectiveKept.refl _

private theorem effectiveKept_compounding {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex}
    (ok : switchToCompoundingValidator s electra index = .ok t) : EffectiveKept s t := by
  rcases switchToCompoundingValidator_run_or_credentials ok with
      ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
  case inr => exact effectiveKept_setValidator rRead rWrite rfl
  exact EffectiveKept.trans (effectiveKept_setValidator run.validatorOk run.switchedOk rfl)
    (effectiveKept_excess run.queuedOk)
    (Nat.le_of_eq (sameSizes_setValidator run.switchedOk).1.symm)

private theorem effectiveKept_consolidate {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (found : s.validators.data[sourceIndex.toNat]? = some source)
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    EffectiveKept s t := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have kept := EffectiveKept.trans (effectiveKept_setValidator (old := source)
    (by exact getValidator_eq_ok_iff.mpr found) run.writtenOk rfl) (effectiveKept_data rfl)
    (Nat.le_of_eq (sameSizes_setValidator run.writtenOk).1.symm)
  exact kept

theorem effectiveKept_consolidationRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) : EffectiveKept s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact EffectiveKept.refl _
  · exact effectiveKept_compounding switched
  · exact effectiveKept_consolidate accepted.sourceAt queued

private theorem effectiveKept_partial {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    EffectiveKept s t :=
  effectiveKept_data (congrArg (·.data) (requestPartialWithdrawal_kept ok).1)

theorem effectiveKept_withdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : EffectiveKept s t := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact EffectiveKept.refl _
  · exact effectiveKept_exit exited
  · exact effectiveKept_partial withdrawn

/-- From PQ, an exit request keeps every effective balance and the size of the registry. -/
theorem effectiveKept_voluntaryExitRequest {f : Fork} {s t : BeaconState preset f}
    {pq : .pq ≤ f} {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config s pq request = .ok t) :
    EffectiveKept s t ∧ t.validators.data.size = s.validators.data.size := by
  rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
  · exact ⟨EffectiveKept.refl _, rfl⟩
  · exact ⟨effectiveKept_exit exited, (sameSizes_initiateValidatorExit exited).1⟩

/-- The payload of the parent keeps the size of the registry and each effective balance in it. -/
theorem effectiveKept_parentPayload {f : Fork} {s t : BeaconState preset f}
    {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    EffectiveKept s t ∧ t.validators.data.size = s.validators.data.size :=
  processParentExecutionPayload_step_of
    (fun a b => EffectiveKept a b ∧ b.validators.data.size = a.validators.data.size)
    (fun a => ⟨EffectiveKept.refl a, rfl⟩)
    (fun one two => ⟨EffectiveKept.trans one.1 two.1 (Nat.le_of_eq one.2.symm),
      two.2.trans one.2⟩)
    (fun _ validators => ⟨effectiveKept_data (congrArg (·.data) validators), by rw [validators]⟩)
    (fun requested => ⟨effectiveKept_withdrawalRequest requested,
      (sameSizes_processWithdrawalRequest requested).1⟩)
    (fun requested => ⟨effectiveKept_consolidationRequest requested,
      (sameSizes_processConsolidationRequest requested).1⟩)
    (fun requested => effectiveKept_voluntaryExitRequest requested) ok

theorem effectiveKept_depositRequest {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} {request : DepositRequest}
    (ok : processDepositRequest s electra request = .ok t) : EffectiveKept s t := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields ok
  exact EffectiveKept.refl _

theorem effectiveKept_requests {f : Fork} {s t : BeaconState preset f}
    {body : BeaconBlockBody preset f} {electra : .pectra ≤ f ∧ f < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) : EffectiveKept s t := by
  exact (processExecutionRequests_step_of
    (fun a b => EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size)
    (fun a => ⟨EffectiveKept.refl a, Nat.le_refl _⟩)
    (fun one two => ⟨one.1.trans two.1 one.2, one.2.trans two.2⟩)
    (fun ok => ⟨effectiveKept_depositRequest ok,
      (registryLifecycle_processDepositRequest ok).size_le⟩)
    (fun ok => ⟨effectiveKept_withdrawalRequest ok,
      (activatedLifecycle_processWithdrawalRequest ok).size_le⟩)
    (fun ok => ⟨effectiveKept_consolidationRequest ok,
      (registryLifecycle_processConsolidationRequest ok).size_le⟩) ok).1

theorem effectiveKept_proposerSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : ProposerSlashing f}
    (ok : processProposerSlashing config checks s slashing = .ok t) : EffectiveKept s t := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact effectiveKept_slash slashed

theorem effectiveKept_attesterSlashing {f : Fork} {s t : BeaconState preset f}
    {slashing : AttesterSlashing preset f}
    (ok : processAttesterSlashing config checks s slashing = .ok t) : EffectiveKept s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  -- The registry only grows, which the transitivity of the kept balances needs.
  exact (foldlM_slashIfSlashable_rel
    (fun a b => EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size)
    (fun _ => ⟨EffectiveKept.refl _, Nat.le_refl _⟩)
    (fun one two => ⟨EffectiveKept.trans one.1 two.1 one.2, Nat.le_trans one.2 two.2⟩)
    (fun _ _ slashed =>
      ⟨effectiveKept_slash slashed, (frame_slashValidator slashed).registryGrows⟩)
    folded).1

theorem effectiveKept_voluntaryExit {f : Fork} {s t : BeaconState preset f}
    {signed : SignedVoluntaryExit}
    (ok : processVoluntaryExit config checks s signed = .ok t) : EffectiveKept s t :=
  effectiveKept_exit (processVoluntaryExit_initiates ok)

theorem effectiveKept_blsChange {f : Fork} {s t : BeaconState preset f}
    {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t) : EffectiveKept s t := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have found := run.validatorOk
  have set := run.nextOk
  exact effectiveKept_setValidator found set rfl

/-- A block keeps the effective balance of every existing validator, at every fork.

From Gloas the payload of the parent runs first, and its requests keep these balances too. -/
theorem effectiveKept_processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (ok : processBlock config checks engine s block = .ok t) : EffectiveKept s t := by
  -- Composing two steps needs the registry growth of the first.
  let Kept (a b : BeaconState preset f) : Prop :=
    EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size
  have refl (a : BeaconState preset f) : Kept a a := ⟨EffectiveKept.refl a, Nat.le_refl _⟩
  have trans {a b c : BeaconState preset f} (one : Kept a b) (two : Kept b c) : Kept a c :=
    ⟨EffectiveKept.trans one.1 two.1 one.2, Nat.le_trans one.2 two.2⟩
  have same {a b : BeaconState preset f} (validators : b.validators = a.validators) : Kept a b :=
    ⟨effectiveKept_data (congrArg (·.data) validators),
      Nat.le_of_eq (congrArg (·.data.size) validators).symm⟩
  let laws : BlockOperationLaws config checks Kept :=
    { refl := refl
      trans := trans
      proposerSlashing := fun ok =>
        ⟨effectiveKept_proposerSlashing ok, (frame_processProposerSlashing ok).registryGrows⟩
      attesterSlashing := fun ok =>
        ⟨effectiveKept_attesterSlashing ok, (frame_processAttesterSlashing ok).registryGrows⟩
      attestation := fun ok => same (processAttestation_registry ok).1
      deposit := fun ok =>
        ⟨effectiveKept_processDeposit ok, (frame_processDeposit ok).registryGrows⟩
      initiateValidatorExit := fun ok =>
        ⟨effectiveKept_exit ok, (frame_initiateValidatorExit ok).registryGrows⟩
      setValidatorAt := by
        intro a b index old new address found set _ credentials
        subst new
        exact ⟨effectiveKept_setValidatorAt found set rfl,
          Nat.le_of_eq (sameSizes_setValidatorAt set).1.symm⟩
      executionRequests := fun ok =>
        ⟨effectiveKept_requests ok, (registryLifecycle_processExecutionRequests ok).size_le⟩ }
  let input : BlockInputLaws config checks Kept :=
    { refl := refl
      trans := trans
      parentPayload := fun paid => by
        obtain ⟨kept, size⟩ := effectiveKept_parentPayload paid
        exact ⟨kept, Nat.le_of_eq size.symm⟩
      header := fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact same rfl
      execution := fun executed => same (processBlockExecution_validators executed)
      randao := fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact same rfl
      eth1 := fun voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        rw [← rest]
        exact same rfl }
  exact (laws.processBlock (fun started => input.walk started)
    (fun synced => by obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced; exact same rfl) ok).1

/-- The stages after the effective-balance update keep the validators and the balances. -/
theorem balanceDrift_late {f : Fork} {s t : BeaconState preset f}
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesAfter .effectiveBalances) s t) :
    t.validators = s.validators ∧ t.balances = s.balances := by
  refine EpochTrace.transport
    (R := fun a b : BeaconState preset f => b.validators = a.validators ∧ b.balances = a.balances)
    (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩) ?_ trace
  intro k member a b computed
  have edge := EpochStage.action_cases.mp computed
  cases k
  case rewards | registry | slashings | pendingDeposits | pendingConsolidations
    | effectiveBalances => exact absurd member (by decide)
  all_goals
    have kept := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    exact ⟨kept.1, kept.2.1⟩

/-! ## The bands of hysteresis at the start of an epoch -/

section Epochs

variable {fork : Fork} {state after : BeaconState preset fork}

/-- Right after the epoch transition, each effective balance lies within the bands of its balance.

The bands are those of the cap of each validator, which reads only the validator.

The update of the effective balances puts them there.

The later stages keep the validators and the balances. -/
private theorem updateHysteresisAt_of_epochTransition (bands : preset.IncrementWithinUpwardBand)
    (computed : processEpoch config checks state = .ok after) :
    ∀ i, UpdateHysteresisAt after i := by
  obtain ⟨_, next, -, updated, tail⟩ := processEpoch_cut .effectiveBalances computed
  have last := balanceDrift_late tail
  have held := processEffectiveBalanceUpdates_updateHysteresisAt bands
    (EpochStage.action_cases.mp updated)
  intro i
  have one := held i
  unfold UpdateHysteresisAt at one ⊢
  rw [last.1, last.2]
  exact one

/-- The band at the cap carries to a state with the same registry and balances. -/
private theorem updateHysteresisAt_of_validators {s t : BeaconState preset fork} {i : Nat}
    (validators : t.validators = s.validators) (balances : t.balances = s.balances)
    (holds : UpdateHysteresisAt s i) : UpdateHysteresisAt t i := by
  intro v b found read
  exact holds v b (by rw [← validators]; exact found) (by rw [← balances]; exact read)

/-- A slot step to the first slot of an epoch ends within the bands of the update cap.

On the ring no cap freezes, so the exit premise is not needed; the statement keeps it. -/
theorem updateHysteresisAt_of_advanceSlot_of_exit (bands : preset.IncrementWithinUpwardBand)
    (computed : advanceSlot config checks state = .ok after)
    (boundary : after.slot % preset.SLOTS_PER_EPOCH = 0) :
    ∀ i, (.pq ≤ fork → ∀ v, after.validators.data[i]? = some v →
        v.exitEpoch ≠ getCurrentEpoch after) →
      UpdateHysteresisAt after i := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have epochOk := run.epochedOk
  rw [epochIfLast_of_boundary (show run.next % preset.SLOTS_PER_EPOCH = 0 from boundary)] at epochOk
  have held := updateHysteresisAt_of_epochTransition bands epochOk
  intro i _
  exact updateHysteresisAt_of_validators (s := run.epoched) rfl rfl (held i)

/-- Before PQ, a slot step to the first slot of an epoch ends within the bands of the update cap.

From PQ the cap reads the epoch, and the slot step moves to the next one.

A reserve validator that exits at the next epoch has a frozen cap at the update.

After the step its cap is the largest, so its balance can lie above the upward band. -/
theorem updateHysteresisAt_of_advanceSlot (bands : preset.IncrementWithinUpwardBand)
    (computed : advanceSlot config checks state = .ok after)
    (boundary : after.slot % preset.SLOTS_PER_EPOCH = 0) (early : fork < .pq := by decide) :
    ∀ i, UpdateHysteresisAt after i :=
  fun i => updateHysteresisAt_of_advanceSlot_of_exit bands computed boundary i fun pq =>
    absurd pq (Nat.not_le_of_lt early)

/-- Before PQ, a slot step to the first slot of an epoch ends within the bands of hysteresis.

From PQ a frozen cap can keep an effective balance more than the upward band below its balance. -/
theorem hysteresis_of_advanceSlot (bands : preset.IncrementWithinUpwardBand)
    (computed : advanceSlot config checks state = .ok after)
    (boundary : after.slot % preset.SLOTS_PER_EPOCH = 0) (early : fork < .pq := by decide) :
    Hysteresis after :=
  hysteresis_of_updateHysteresisAt
    (updateHysteresisAt_of_advanceSlot bands computed boundary early)

/-- A slot step of a run from genesis to an epoch's first slot ends within the bands of hysteresis.

The epoch transition of the step sets the bands.

The upgrades of the slot keep them.

Every effective balance is at most its cap before the upgrades.

From PQ the upward band skips a validator whose cap has risen (`HysteresisUnraised`). -/
theorem hysteresisUnraised_of_run_slot {g middle last : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (run : Run config checks g middle) (ok : advanceSlotAcross config checks middle = .ok last)
    (first : last.state.slot % preset.SLOTS_PER_EPOCH = 0) (early : middle.fork < .pq) :
    HysteresisUnraised last.state := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  have kept : last.state.slot = advanced.slot := processUpgrades_slot upgraded
  exact Hysteresis.upgrade (forked := ⟨middle.fork, advanced⟩)
    (hysteresis_of_advanceSlot bands advancedOk (kept ▸ first) early)
    (caps.maxEffective_eq activation)
    caps.compounding caps.pq bands
    -- Each validator holds at most one registration at Heze (r668).
    (fun heze => advanceSlot_ownersDistinct early advancedOk
      (run.validatorPqOwnersDistinct genesis heze early))
    (fun v member => capBoundAt_of_lt_pq early v ▸
      advanceSlot_capped advancedOk (run.effectiveBalance_le_capBoundAt genesis caps) v member)
    upgraded

/-- A slot step of a run from genesis to an epoch's first slot ends within the bands of hysteresis.

From PQ this needs that no validator has had its cap raised.

At the PQ upgrade a stored cap above `MAX_EFFECTIVE_BALANCE_ELECTRA` rises.

There the upward band can fail. -/
theorem hysteresis_of_run_slot {g middle last : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (run : Run config checks g middle) (ok : advanceSlotAcross config checks middle = .ok last)
    (first : last.state.slot % preset.SLOTS_PER_EPOCH = 0) (early : middle.fork < .pq)
    (unraised : .pq ≤ last.fork →
      ∀ validator ∈ last.state.validators.data, ¬ capRaised preset validator) :
    Hysteresis last.state :=
  (hysteresisUnraised_of_run_slot genesis bands caps activation run ok first early).hysteresis
    unraised

/-- Before PQ, the bands of hysteresis give the band at the update cap at every position. -/
theorem Hysteresis.updateHysteresisAt {state : BeaconState preset fork} (_early : fork < .pq)
    (holds : Hysteresis state) : ∀ i, UpdateHysteresisAt state i := by
  intro i v b found read
  exact ⟨holds.up i v b found read, holds.down i v b found read⟩

/-- From PQ, a slot step across forks to the first slot of an epoch stays at its fork.

It ends within the bands of the update cap, except at a validator that exits at the new epoch. -/
theorem updateHysteresisAt_of_advanceSlotAcross_of_pq {middle last : ForkedBeaconState preset}
    (bands : preset.IncrementWithinUpwardBand)
    (ok : advanceSlotAcross config checks middle = .ok last)
    (first : last.state.slot % preset.SLOTS_PER_EPOCH = 0) (pq : .pq ≤ middle.fork) :
    last.fork = middle.fork ∧ ∀ i, (∀ v, last.state.validators.data[i]? = some v →
        v.exitEpoch ≠ getCurrentEpoch last.state) → UpdateHysteresisAt last.state i := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  -- No upgrade follows PQ.
  obtain rfl := processUpgrades_eq_of_pq (forked := ⟨middle.fork, advanced⟩) pq upgraded
  exact ⟨rfl, fun i exit =>
    updateHysteresisAt_of_advanceSlot_of_exit bands advancedOk first i fun _ => exit⟩

/-- Slot steps to the first slot of an epoch end within the bands of the update cap.

From PQ a validator whose exit epoch is the new epoch is left out. -/
theorem updateHysteresisAt_of_processSlots_of_exit (bands : preset.IncrementWithinUpwardBand)
    {slot : Slot} (computed : processSlots config checks state slot = .ok after)
    (boundary : slot % preset.SLOTS_PER_EPOCH = 0) :
    ∀ i, (.pq ≤ fork → ∀ v, after.validators.data[i]? = some v →
        v.exitEpoch ≠ getCurrentEpoch after) →
      UpdateHysteresisAt after i := by
  obtain ⟨later, reached⟩ := processSlots_slot computed
  simp only [Consensus.processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  have gap := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨count, counted⟩ : ∃ count, slot.toNat - state.slot.toNat = count + 1 :=
    ⟨slot.toNat - state.slot.toNat - 1, by omega⟩
  rw [counted] at advanced
  -- The last of the slot steps reaches the slot.
  clear counted gap later
  induction count generalizing state with
  | zero =>
    obtain ⟨_, first, rest⟩ := bind_ok_iff.mp advanced
    cases rest
    exact updateHysteresisAt_of_advanceSlot_of_exit bands first (by rw [reached]; exact boundary)
  | succ count ih =>
    obtain ⟨_, first, rest⟩ := bind_ok_iff.mp advanced
    exact ih rest

/-- Before PQ, slot steps to the first slot of an epoch end within the bands of the update cap. -/
theorem updateHysteresisAt_of_processSlots (bands : preset.IncrementWithinUpwardBand)
    {slot : Slot} (computed : processSlots config checks state slot = .ok after)
    (boundary : slot % preset.SLOTS_PER_EPOCH = 0) (early : fork < .pq := by decide) :
    ∀ i, UpdateHysteresisAt after i :=
  fun i => updateHysteresisAt_of_processSlots_of_exit bands computed boundary i fun pq =>
    absurd pq (Nat.not_le_of_lt early)

/-- Before PQ, the state at the first slot of an epoch, reached by slot steps, is within the bands.
-/
theorem hysteresis_of_processSlots (bands : preset.IncrementWithinUpwardBand)
    {slot : Slot} (computed : processSlots config checks state slot = .ok after)
    (boundary : slot % preset.SLOTS_PER_EPOCH = 0) (early : fork < .pq := by decide) :
    Hysteresis after :=
  hysteresis_of_updateHysteresisAt
    (updateHysteresisAt_of_processSlots bands computed boundary early)

end Epochs

/-- An effective-balance update cannot increase the funding held at any registry position. -/
private theorem updateEffectiveBalance_funding {fork : Fork} {s t : BeaconState preset fork}
    {index : Nat} (ok : updateEffectiveBalance s index = .ok t) (i : Nat) :
    max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, balance, read, effective, updated, set⟩ := ok
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have old : s.validators.data[index]? = some validator := by
    simpa [getValidatorAt, inside] using found
  by_cases same : i = index
  · subst i
    have actual : actualBalanceAt ⟨fork, s⟩ index = balance.toNat := by
      simp [actualBalanceAt, getBalanceAt_eq_ok_iff.mp read]
    have bound := updatedEffectiveBalance_le_max updated
    simpa [effectiveAt, actualBalanceAt, BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set, old, ← actual] using
      (Nat.max_le.mpr ⟨bound, Nat.le_max_right validator.effectiveBalance.toNat balance.toNat⟩)
  · simp [effectiveAt, actualBalanceAt, BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set, Ne.symm same]

/-- The full effective-balance pass cannot mint funding, including at inactive positions. -/
theorem processEffectiveBalanceUpdates_max_le {fork : Fork} {s t : BeaconState preset fork}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : Nat) :
    max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i) := by
  exact processEffectiveBalanceUpdates_induction
    (fun t => max (effectiveAt ⟨fork, t⟩ i) (actualBalanceAt ⟨fork, t⟩ i) ≤
      max (effectiveAt ⟨fork, s⟩ i) (actualBalanceAt ⟨fork, s⟩ i))
    (fun _ _ _ previous step => Nat.le_trans (updateEffectiveBalance_funding step i) previous)
    (Nat.le_refl _) ok

private theorem effectiveKept_pendingDeposits {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f}
    (ok : processPendingDeposits config checks s electra = .ok t) : EffectiveKept s t := by
  -- Registry growth keeps the original indices in range at every step.
  exact (processPendingDeposits_of
    (fun a b => EffectiveKept a b ∧ RegistryLifecycle a b)
    (fun a => ⟨EffectiveKept.refl a, .refl a⟩)
    (fun one two => ⟨EffectiveKept.trans one.1 two.1 one.2.size_le, one.2.trans two.2⟩)
    (fun credited => ⟨effectiveKept_deposit credited,
      registryLifecycle_applyPendingDeposit credited⟩)
    (fun _ _ _ => ⟨effectiveKept_data rfl, .of_data rfl⟩) ok).1

/-- The pending-deposit stage keeps every existing effective balance, at every fork. -/
private theorem effectiveKept_pendingDepositsAtFork {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f}
    (ok : processPendingDepositsAtFork config checks s electra = .ok t) : EffectiveKept s t := by
  unfold processPendingDepositsAtFork at ok
  exact effectiveKept_pendingDeposits ok

/-! ## The pending consolidations keep each effective balance -/

/-- From the pending consolidations to a later state of the epoch, the effective balances.

The registry keeps its size.

A later validator has at least the smaller of its old effective balance and its largest
effective balance at the fork.

On the ring no stage raises an effective balance here, so each one is kept. -/
def ReserveRaised {f : Fork} (c b : BeaconState preset f) : Prop :=
  b.validators.data.size = c.validators.data.size ∧
    ∀ i : Nat,
      (∀ w, b.validators.data[i]? = some w →
        min (effectiveAt ⟨f, c⟩ i) (withdrawalMaxEffectiveBalance preset f w).toNat ≤
          w.effectiveBalance.toNat) ∧
      effectiveAt ⟨f, b⟩ i = effectiveAt ⟨f, c⟩ i

/-- A later state with the same registry keeps what the pending consolidations raised. -/
theorem ReserveRaised.of_validators {f : Fork} {c b d : BeaconState preset f}
    (raised : ReserveRaised c b) (same : d.validators = b.validators) : ReserveRaised c d := by
  refine ⟨by rw [same]; exact raised.1, fun i => ⟨fun w read => ?_, ?_⟩⟩
  · rw [same] at read
    exact (raised.2 i).1 w read
  · rw [← (raised.2 i).2]
    simp only [effectiveAt, same]

/-- A state with the same registry raises nothing. -/
private theorem ReserveRaised.of_same {f : Fork} {c b : BeaconState preset f}
    (same : b.validators = c.validators) : ReserveRaised c b := by
  refine ⟨by rw [same], fun i => ⟨fun w read => ?_, by simp only [effectiveAt, same]⟩⟩
  rw [same] at read
  simp only [effectiveAt, read, Option.map_some, Option.getD_some]
  exact Nat.min_le_left _ _

/-- A raised effective balance is the old one. -/
theorem ReserveRaised.eq_of_lt {f : Fork} {c b : BeaconState preset f}
    (raised : ReserveRaised c b) (_early : f < .pq) (i : Nat) :
    effectiveAt ⟨f, b⟩ i = effectiveAt ⟨f, c⟩ i :=
  (raised.2 i).2

/-- The cap of a validator reads its credentials, not its effective balance. -/
private theorem getMaxEffectiveBalance_withoutEffective {v w : Validator}
    (same : withoutEffective w = withoutEffective v) :
    getMaxEffectiveBalance preset w = getMaxEffectiveBalance preset v := by
  have credentials := congrArg Validator.withdrawalCredentials same
  simp only at credentials
  have compounding : hasCompoundingWithdrawalCredential w = hasCompoundingWithdrawalCredential v :=
    by simp only [hasCompoundingWithdrawalCredential, credentials]
  unfold getMaxEffectiveBalance
  rw [compounding]

/-- The largest effective balance of a validator at a fork reads its credentials, not its
effective balance. -/
private theorem withdrawalMax_withoutEffective {f : Fork} {v w : Validator}
    (same : withoutEffective w = withoutEffective v) :
    withdrawalMaxEffectiveBalance preset f w = withdrawalMaxEffectiveBalance preset f v := by
  have credentials := congrArg Validator.withdrawalCredentials same
  simp only at credentials
  cases v
  cases w
  simp only at credentials
  subst credentials
  rfl

/-- The pending consolidations move balances only, so they keep the registry. -/
private theorem pendingConsolidations_validators {f : Fork} {electra : .pectra ≤ f}
    {s t : BeaconState preset f}
    (computed : processPendingConsolidations s electra = .ok t) : t.validators = s.validators := by
  have pass : ∀ {next : Epoch} {list : List PendingConsolidation} {a : BeaconState preset f}
      {result}, passPendingConsolidations next a list = .ok result →
        result.1.validators = a.validators :=
    fun ok => (passPendingConsolidations_of (fun a b => b.validators = a.validators)
      (fun _ => rfl) (fun one two => two.trans one) (fun _ => True)
      (fun _ _ _ lowered raised => by
        obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
        rfl)
      (fun _ _ => trivial) ok).2
  unfold processPendingConsolidations at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' (split at computed <;> try cases computed)
  exact pass ‹_›

/-- The pending-consolidations stage keeps the registry, at every fork. -/
private theorem reserveRaised_pendingConsolidations {f : Fork} {s t : BeaconState preset f}
    (edge : EpochStage.Edge config checks .pendingConsolidations s t) : ReserveRaised s t := by
  simp only [EpochStage.Edge] at edge
  split at edge
  · exact .of_same (pendingConsolidations_validators edge)
  · subst edge
    exact .of_same rfl

/-- The epoch stages before the pending consolidations keep every existing effective balance.

Registry updates and pending deposits keep them, and the other stages keep the validators. -/
private theorem effectiveKept_beforeConsolidations {f : Fork} {s c : BeaconState preset f}
    {stages : List EpochStage}
    (before : stages <+: EpochStage.stagesBefore .pendingConsolidations)
    (head : EpochTrace (EpochStage.action config checks) stages s c) :
    EffectiveKept s c ∧ s.validators.data.size ≤ c.validators.data.size := by
  refine head.transport
    (fun a b => EffectiveKept a b ∧ a.validators.data.size ≤ b.validators.data.size)
    (fun a => ⟨EffectiveKept.refl a, Nat.le_refl _⟩)
    (fun one two => ⟨EffectiveKept.trans one.1 two.1 one.2, Nat.le_trans one.2 two.2⟩) ?_
  intro k member a b computed
  have edge := EpochStage.action_cases.mp computed
  have inside := before.subset member
  cases k
  case registry =>
    exact ⟨effectiveKept_registry edge, edge.finiteExitLifecycle.size_le⟩
  case pendingDeposits =>
    refine ⟨?_, edge.finiteExitLifecycle.size_le⟩
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact effectiveKept_pendingDepositsAtFork edge
    · exact edge ▸ EffectiveKept.refl _
  case effectiveBalances | pendingConsolidations => exact absurd inside (by decide)
  all_goals
    have same := edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩
    exact ⟨effectiveKept_data (congrArg (·.data) same),
      Nat.le_of_eq (congrArg (·.data.size) same).symm⟩

/-- The stages before payments keep each effective balance up to the pending consolidations.

The pending consolidations keep the registry.

Before them, registry updates and pending deposits keep existing effective balances.

The other stages keep the validators. -/
theorem effectiveKept_epochBeforePayments
    {fork : Fork} {s t : BeaconState preset fork}
    (ok : epochBeforePayments config checks s = .ok t) :
    ∃ c, EffectiveKept s c ∧ ReserveRaised c t := by
  rw [epochBeforePayments_eq_run] at ok
  have trace := EpochTrace.run_ok_iff.mp ok
  rw [show EpochStage.prefixStages = EpochStage.stagesBefore .pendingConsolidations ++
    [.pendingConsolidations] from rfl] at trace
  obtain ⟨c, next, head, step, tail⟩ := EpochTrace.cut.mp trace
  cases tail
  exact ⟨c, (effectiveKept_beforeConsolidations (List.prefix_refl _) head).1,
    reserveRaised_pendingConsolidations (EpochStage.action_cases.mp step)⟩

/-- Before PQ, the epoch stages before payments keep every existing effective balance. -/
theorem effectiveKept_epochBeforePayments_of_lt
    {fork : Fork} {s t : BeaconState preset fork}
    (ok : epochBeforePayments config checks s = .ok t) (early : fork < .pq := by decide) :
    EffectiveKept s t := by
  obtain ⟨c, kept, raised⟩ := effectiveKept_epochBeforePayments ok
  exact fun i inside => (raised.eq_of_lt early i).trans (kept i inside)

/-- An epoch stage keeps the balances, unless it is one of six stages.

Those are the rewards, registry updates, slashings, the two pending stages and effective
balances.

Of those, only the rewards, slashings and the two pending stages can change the balances. -/
theorem EpochStage.Edge.balances_eq {f : Fork} {stage : EpochStage}
    {s t : BeaconState preset f} (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .rewards ∧ stage ≠ .registry ∧ stage ≠ .slashings ∧
      stage ≠ .pendingDeposits ∧ stage ≠ .pendingConsolidations ∧ stage ≠ .effectiveBalances) :
    t.balances = s.balances :=
  (edge.records other).2.1

/-- An epoch cut at the pending consolidations and at the effective-balance updates.

Before the pending consolidations every existing effective balance stays.

From them to the update, from PQ, only validators of the reserve rise.

The stages after the update keep the validators and the balances.

The input `before` of the update is the state after the stages before it, and the stages after it
lead from its output `after` to `t`. -/
theorem balanceDrift_epoch_cut {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) :
    ∃ c before after,
      EpochTrace (EpochStage.action config checks)
        (EpochStage.stagesBefore .pendingConsolidations) s c ∧
      EffectiveKept s c ∧ s.validators.data.size ≤ c.validators.data.size ∧
      ReserveRaised c before ∧ processEffectiveBalanceUpdates before = .ok after ∧
      t.validators = after.validators ∧ t.balances = before.balances ∧
      EpochTrace (EpochStage.action config checks)
        (EpochStage.stagesBefore .effectiveBalances) s before ∧
      EpochTrace (EpochStage.action config checks)
        (EpochStage.stagesAfter .effectiveBalances) after t := by
  obtain ⟨c, next, head, step, rest⟩ := processEpoch_cut .pendingConsolidations ok
  obtain ⟨before, after, middle, updated, tail⟩ :=
    EpochTrace.cut_after (first := .pendingConsolidations) (last := .effectiveBalances)
      (by decide) rest
  -- Between the two run the builder payments, which keep the validators.
  have same : before.validators = next.validators := by
    refine EpochTrace.transport (R := fun a b : BeaconState preset f => b.validators = a.validators)
      (fun _ => rfl) (fun one two => two.trans one) (fun k member a b computed => ?_) middle
    have edge := EpochStage.action_cases.mp computed
    cases k
    case payments => exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).1
    all_goals exact absurd member (by decide)
  have raised :=
    (reserveRaised_pendingConsolidations (EpochStage.action_cases.mp step)).of_validators same
  have last := balanceDrift_late tail
  have updated := EpochStage.action_cases.mp updated
  have kept := effectiveKept_beforeConsolidations (List.prefix_refl _) head
  -- The stages before the update are those before the pending consolidations, those, then the
  -- stages between.
  have prefix_ : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .effectiveBalances) s before := by
    rw [show EpochStage.stagesBefore .effectiveBalances =
      EpochStage.stagesBefore .pendingConsolidations ++
        .pendingConsolidations :: EpochStage.stagesBetween .pendingConsolidations
          .effectiveBalances from rfl]
    exact EpochTrace.cut.mpr ⟨c, next, head, step, middle⟩
  exact ⟨c, before, after, head, kept.1, kept.2, raised, updated, last.1,
    last.2.trans (processEffectiveBalanceUpdates_balances updated), prefix_, tail⟩

/-- An epoch keeps every existing effective balance until the pending consolidations.

From PQ the pending consolidations raise only validators of the reserve.

The builder payments after them keep the validators.

The stages after the effective-balance update keep the validators and the balances. -/
theorem balanceDrift_epoch {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) :
    ∃ c before after, EffectiveKept s c ∧ ReserveRaised c before ∧
      processEffectiveBalanceUpdates before = .ok after ∧
      t.validators = after.validators ∧ t.balances = before.balances := by
  obtain ⟨c, before, after, -, kept, -, raised, updated, validators, balances, -, -⟩ :=
    balanceDrift_epoch_cut ok
  exact ⟨c, before, after, kept, raised, updated, validators, balances⟩

/-- Before PQ, an epoch keeps every existing effective balance until its effective-balance update.
-/
theorem balanceDrift_epoch_of_lt {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) (early : f < .pq := by decide) :
    ∃ before after, EffectiveKept s before ∧
      processEffectiveBalanceUpdates before = .ok after ∧
      t.validators = after.validators ∧ t.balances = before.balances := by
  obtain ⟨c, before, after, kept, raised, updated, validators, balances⟩ := balanceDrift_epoch ok
  exact ⟨before, after, fun i inside => (raised.eq_of_lt early i).trans (kept i inside), updated,
    validators, balances⟩

/-- From PQ, the state satisfies the invariant.

The ring has no reserve, so no validator is excluded. Before PQ this always holds. -/
abbrev OutsideReserve {f : Fork} (s : BeaconState preset f) (_i : Nat) : Prop :=
  ∀ _ : .pq ≤ f, Invariant s

theorem OutsideReserve.of_lt {f : Fork} {s : BeaconState preset f} {i : Nat}
    (early : f < .pq) : OutsideReserve s i :=
  fun pq => absurd pq (Nat.not_le_of_lt early)

/-- An epoch keeps the effective balance of a validator outside the reserve until its update.

From PQ the state must satisfy the invariant. -/
theorem balanceDrift_epoch_outside {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) (i : Nat) (inside : i < s.validators.data.size)
    (_outside : OutsideReserve s i) :
    ∃ before after, effectiveAt ⟨f, before⟩ i = effectiveAt ⟨f, s⟩ i ∧
      processEffectiveBalanceUpdates before = .ok after ∧
      t.validators = after.validators ∧ t.balances = before.balances := by
  obtain ⟨c, before, after, -, kept, -, raised, updated, validators, balances, -, -⟩ :=
    balanceDrift_epoch_cut ok
  exact ⟨before, after, (raised.2 i).2.trans (kept i inside), updated, validators, balances⟩

/-- The caching of a slot keeps a validator outside the reserve. -/
private theorem OutsideReserve.processSlot {f : Fork} {s c : BeaconState preset f} {i : Nat}
    (cached : processSlot s = .ok c) (outside : OutsideReserve s i) : OutsideReserve c i := by
  intro pq
  have holds := outside pq
  exact (frame_processSlot cached).invariant holds

/-- The cap of the validator at position `i` of a state, at the state's fork, or 0 without one.

From PQ it is the stored maximum of a compounding validator. -/
def capAt (p : ForkedBeaconState preset) (i : Nat) : Nat :=
  ((p.state.validators.data[i]?).map fun v => (withdrawalMaxEffectiveBalance preset p.fork v).toNat
    ).getD 0

/-- An effective balance at the input of the update is at least a level, or the cap after it.

The level is at most the effective balance at the start of the epoch. -/
private theorem reference_le_before {f : Fork} {s c before after : BeaconState preset f}
    (kept : EffectiveKept s c) (grows : s.validators.data.size ≤ c.validators.data.size)
    (raised : ReserveRaised c before)
    (updated : processEffectiveBalanceUpdates before = .ok after)
    (i : Nat) (inside : i < s.validators.data.size) (level : Nat)
    (previous : level ≤ effectiveAt ⟨f, s⟩ i) :
    min level (capAt ⟨f, after⟩ i) ≤ effectiveAt ⟨f, before⟩ i := by
  by_cases early : f < .pq
  · rw [raised.eq_of_lt early, kept i inside]
    exact (Nat.min_le_left _ _).trans previous
  have insideBefore : i < before.validators.data.size := by
    rw [raised.1]
    omega
  have found : before.validators.data[i]? = some before.validators.data[i] :=
    Array.getElem?_eq_getElem insideBefore
  obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned updated found
  obtain ⟨_, next, _, _, read, _⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq_cap updated found owned
  -- The update keeps the credentials, so the cap after it is the cap before it.
  have cap' : withdrawalMaxEffectiveBalance preset f
      { before.validators.data[i] with effectiveBalance := next } =
        withdrawalMaxEffectiveBalance preset f before.validators.data[i] :=
    withdrawalMax_withoutEffective rfl
  have capAfter : capAt ⟨f, after⟩ i =
      (withdrawalMaxEffectiveBalance preset f before.validators.data[i]).toNat := by
    simp only [capAt, read, Option.map_some, Option.getD_some, cap']
  have lower := (raised.2 i).1 _ found
  rw [kept i inside] at lower
  rw [capAfter]
  simp only [effectiveAt, found, Option.map_some, Option.getD_some]
  omega

private theorem balanceDrift_update_upper {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : Nat) :
    effectiveAt ⟨f, t⟩ i ≤ max (effectiveAt ⟨f, s⟩ i) (actualBalanceAt ⟨f, s⟩ i) := by
  have result := processEffectiveBalanceUpdates_induction
    (fun t => t.balances = s.balances ∧
      effectiveAt ⟨f, t⟩ i ≤ max (effectiveAt ⟨f, s⟩ i) (actualBalanceAt ⟨f, s⟩ i))
    (fun a index b previous step => ?_)
    ⟨rfl, Nat.le_max_left _ _⟩ ok
  · exact result.2
  · simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨old, found, balance, read, next, updated, set⟩ := step
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    refine ⟨previous.1, ?_⟩
    have found' := getValidatorAt_eq_ok_iff.mp found
    have read' := getBalanceAt_eq_ok_iff.mp read
    by_cases eq : i = index
    · subst i
      have bound := updatedEffectiveBalance_le_max updated
      have funded : balance.toNat = actualBalanceAt ⟨f, s⟩ index := by
        simp only [actualBalanceAt, ← previous.1, read', Option.map_some, Option.getD_some]
      have oldBound := previous.2
      simp only [effectiveAt, found', Option.map_some, Option.getD_some] at oldBound
      simp only [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self, Option.map_some, Option.getD_some]
      rw [funded] at bound
      omega
    · simpa [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Ne.symm eq] using previous.2

/-- A slot keeps an existing effective balance or leaves it no greater than its actual balance. -/
private theorem effective_origin_slot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) (i : ℕ) (inside : i < s.validators.data.size)
    (outside : OutsideReserve s i) :
    effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, s⟩ i ∨
      effectiveAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, t⟩ i := by
  have life := advanceSlot_registryGrows ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, epoch⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · have outside := outside.processSlot run.cachedOk
    rw [cachedEq] at epoch outside
    obtain ⟨before, after, keptS, updated, validators, balances⟩ :=
      balanceDrift_epoch_outside epoch i inside outside
    have sizes := (sameSizes_processEffectiveBalanceUpdates updated).1
    have insideTail : i < run.epoched.validators.data.size := by
      simpa using Nat.lt_of_lt_of_le inside life
    have insideBefore : i < before.validators.data.size := by
      rw [validators] at insideTail
      omega
    have found : before.validators.data[i]? = some before.validators.data[i] :=
      Array.getElem?_eq_getElem insideBefore
    obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned updated found
    obtain ⟨_, new, _, _, read, updatedOk⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq_cap updated found owned
    have eNew : effectiveAt ⟨f, run.result⟩ i = new.toNat := by
      simp only [effectiveAt, validators, read, Option.map_some, Option.getD_some]
    have bNew : actualBalanceAt ⟨f, run.result⟩ i =
        balance.toNat := by
      simp only [actualBalanceAt, balances, owned, Option.map_some, Option.getD_some]
    have keptS' : effectiveAt ⟨f, before⟩ i = effectiveAt ⟨f, s⟩ i := keptS
    rcases updatedEffectiveBalance_cases updatedOk with same | rounded
    · left
      rw [eNew, ← keptS', same]
      simp [effectiveAt, found]
    · right
      rw [eNew, bNew, rounded, UInt64.toNat_min, toNat_rounded]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _)
  · rw [AdvanceSlotRun.result, same, cachedEq]
    exact .inl rfl

private theorem balanceDrift_slot_upper_outside {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t)
    (i : Nat) (inside : i < s.validators.data.size) (outside : OutsideReserve s i) :
    effectiveAt ⟨f, t⟩ i ≤ max (effectiveAt ⟨f, s⟩ i) (actualBalanceAt ⟨f, t⟩ i) := by
  rcases effective_origin_slot ok i inside outside with kept | funded
  · rw [kept]; exact Nat.le_max_left _ _
  · exact funded.trans (Nat.le_max_right _ _)

/-- In a state with the invariant, every validator is outside the reserve; the ring has none. -/
theorem OutsideReserve.of_invariant {f : Fork} {s : BeaconState preset f} (holds : Invariant s)
    (i : Nat) : OutsideReserve s i :=
  fun _ => holds

/-- A slot leaves an existing effective balance at most its old value or its new balance.

From PQ the state must satisfy the invariant. -/
theorem balanceDrift_slot_upper {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) (holds : Invariant s)
    (i : Nat) (inside : i < s.validators.data.size) :
    effectiveAt ⟨f, t⟩ i ≤ max (effectiveAt ⟨f, s⟩ i) (actualBalanceAt ⟨f, t⟩ i) :=
  balanceDrift_slot_upper_outside ok i inside (.of_invariant holds i)

/-- Before PQ, a slot leaves an effective balance at most its old value or its new balance. -/
theorem balanceDrift_slot_upper_of_lt {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t)
    (i : Nat) (inside : i < s.validators.data.size) (early : f < .pq := by decide) :
    effectiveAt ⟨f, t⟩ i ≤ max (effectiveAt ⟨f, s⟩ i) (actualBalanceAt ⟨f, t⟩ i) :=
  balanceDrift_slot_upper_outside ok i inside (.of_lt early)

/-- The states that the upgrades due at a slot pass through, from a given state.

The given state is one of them, and so is the result of each due upgrade from one of them. -/
inductive UpgradesReach (config : Config) (checks : SignatureChecks) :
    ForkedBeaconState preset → ForkedBeaconState preset → Prop
  | refl (forked : ForkedBeaconState preset) : UpgradesReach config checks forked forked
  | step {forked reached : ForkedBeaconState preset}
      {next : {post : ForkedBeaconState preset // forked.fork < post.fork}}
      (due : upgradeDue config forked = true)
      (computed : upgradeNext config checks forked = .ok next)
      (rest : UpgradesReach config checks next.val reached) :
      UpgradesReach config checks forked reached

/-- The merge at a Heze state that the upgrades reach, with PQ due, changes `i`'s effective balance.

The state is the one the upgrades actually pass through, from the slot's own output. -/
def UpgradesMerge (config : Config) (checks : SignatureChecks) (forked : ForkedBeaconState preset)
    (i : Nat) : Prop :=
  ∃ heze : BeaconState preset .hegota, UpgradesReach config checks forked ⟨.hegota, heze⟩ ∧
    upgradeDue config ⟨.hegota, heze⟩ = true ∧ ¬ MergeKeepsAt heze i

/-- A slot step of the run upgrades to PQ through a merge that changes `i`'s effective balance.

The ring has no reserve; this is the exception it leaves for readers of a lower bound (r820, r829).
-/
def _root_.EthLib.Consensus.Run.ReserveOn {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (i : Nat) : Prop :=
  ∃ (m n : ForkedBeaconState preset) (head : Run config checks x m)
    (ok : advanceSlotAcross config checks m = .ok n) (rest : Run config checks n y),
    (head.snoc (.slot ok)).append rest = tail ∧
      ∃ advanced, advanceSlot config checks m.state = .ok advanced ∧
        UpgradesMerge config checks ⟨m.fork, advanced⟩ i

/-- Every state of the run keeps validator `i` outside the reserve, as `OutsideReserve` says. -/
abbrev _root_.EthLib.Consensus.Run.OutsideAll {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (i : Nat) : Prop :=
  ∀ (m : ForkedBeaconState preset) (pre : Run config checks x m) (post : Run config checks m y),
    pre.append post = tail → OutsideReserve m.state i

/-- A run that ends before PQ keeps every validator outside the reserve. -/
theorem _root_.EthLib.Consensus.Run.outsideAll_of_lt {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : y.fork < .pq) (i : Nat) : tail.OutsideAll i :=
  fun _ _ post _ => .of_lt (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) early)

/-- From the invariant, every state of a run keeps every validator outside the reserve. -/
theorem _root_.EthLib.Consensus.Run.outsideAll_of_invariant {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (holds : Invariant x.state) (i : Nat) : tail.OutsideAll i :=
  fun _ pre _ _ _ => pre.invariant holds

/-- From the invariant, a run that never has validator `i` in the reserve keeps it outside. -/
theorem _root_.EthLib.Consensus.Run.outsideAll_of_not {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (holds : Invariant x.state) {i : Nat}
    (_none : ¬ tail.ReserveOn i) : tail.OutsideAll i :=
  tail.outsideAll_of_invariant holds i

/-- Upgrades that reach a Heze state with the upgrade to PQ due end at PQ. -/
theorem processUpgrades_reach {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after)
    {heze : BeaconState preset .hegota}
    (reach : UpgradesReach config checks forked ⟨.hegota, heze⟩)
    (due : upgradeDue config ⟨.hegota, heze⟩ = true) : Fork.pq ≤ after.fork := by
  generalize target : (⟨.hegota, heze⟩ : ForkedBeaconState preset) = reached at reach
  induction reach generalizing after with
  | refl forked =>
    subst target
    rw [processUpgrades] at computed
    simp only [due, ↓reduceIte] at computed
    obtain ⟨next, -, rest⟩ := bind_ok_iff.mp computed
    have later : Fork.hegota < next.val.fork := next.property
    have pq : Fork.pq ≤ next.val.fork := by
      revert later
      generalize next.val.fork = f
      cases f <;> decide
    exact Nat.le_trans pq (processUpgrades_fork_le rest)
  | step stepDue stepOk _ ih =>
    rw [processUpgrades] at computed
    simp only [stepDue, ↓reduceIte] at computed
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    rw [stepOk] at nextOk
    cases nextOk
    exact ih rest target

/-- A run that ends before PQ merges no validator. -/
theorem _root_.EthLib.Consensus.Run.not_reserveOn_of_lt {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (early : y.fork < .pq) (i : Nat) : ¬ tail.ReserveOn i := by
  rintro ⟨m, n, -, ok, rest, -, advanced, advancedOk, heze, reach, due, -⟩
  obtain ⟨next, nextAdvanced, upgraded⟩ := bind_ok_iff.mp ok
  rw [advancedOk] at nextAdvanced
  cases nextAdvanced
  -- The upgrade to PQ is due at the Heze state, so the slot ends at PQ.
  have pqDue : Fork.pq ≤ n.fork := processUpgrades_reach upgraded reach due
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans pqDue
    (fork_le_of_chainSteps rest.chainSteps)) early)

/-- A run that does not merge validator `i` has a prefix that does not either. -/
private theorem _root_.EthLib.Consensus.Run.not_reserveOn_pre {x m n : ForkedBeaconState preset}
    {pre : Run config checks x m} {step : Step config checks m n} {i : Nat}
    (none : ¬ (pre.snoc step).ReserveOn i) : ¬ pre.ReserveOn i := by
  rintro ⟨a, b, head, ok, rest, split, merged⟩
  exact none ⟨a, b, head, ok, rest.snoc step, by rw [← split]; rfl, merged⟩

/-- A run that does not merge validator `i` keeps its effective balance at its last slot's merge. -/
private theorem _root_.EthLib.Consensus.Run.not_reserveOn_last {x m n : ForkedBeaconState preset}
    {pre : Run config checks x m} {ok : advanceSlotAcross config checks m = .ok n} {i : Nat}
    (none : ¬ (pre.snoc (.slot ok)).ReserveOn i) {advanced : BeaconState preset m.fork}
    (advancedOk : advanceSlot config checks m.state = .ok advanced)
    (heze : BeaconState preset .hegota)
    (reach : UpgradesReach config checks ⟨m.fork, advanced⟩ ⟨.hegota, heze⟩)
    (due : upgradeDue config ⟨.hegota, heze⟩ = true) : MergeKeepsAt heze i :=
  Classical.byContradiction fun merged =>
    none ⟨m, n, pre, ok, .nil, rfl, advanced, advancedOk, heze, reach, due, merged⟩

/-- Each Heze state that a slot step of the run reaches with PQ due has distinct owners. -/
def _root_.EthLib.Consensus.Run.OwnersAtMerge {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) : Prop :=
  ∀ (m n : ForkedBeaconState preset) (head : Run config checks x m)
    (ok : advanceSlotAcross config checks m = .ok n) (rest : Run config checks n y),
    (head.snoc (.slot ok)).append rest = tail →
      ∀ advanced, advanceSlot config checks m.state = .ok advanced →
        ∀ heze : BeaconState preset .hegota,
          UpgradesReach config checks ⟨m.fork, advanced⟩ ⟨.hegota, heze⟩ →
            upgradeDue config ⟨.hegota, heze⟩ = true → OwnersDistinct heze (by decide)

/-- The upgrades of a slot never move to an earlier fork. -/
private theorem UpgradesReach.fork_le {forked reached : ForkedBeaconState preset}
    (reach : UpgradesReach config checks forked reached) : forked.fork ≤ reached.fork := by
  induction reach with
  | refl => exact Nat.le_refl _
  | @step _ _ next _ _ _ ih => exact Nat.le_of_lt (Nat.lt_of_lt_of_le next.property ih)

/-- The upgrades of a slot keep the owners distinct up to each Heze state they reach. -/
private theorem UpgradesReach.ownersDistinct {forked : ForkedBeaconState preset}
    {heze : BeaconState preset .hegota}
    (reach : UpgradesReach config checks forked ⟨.hegota, heze⟩)
    (start : ∀ late : .hegota ≤ forked.fork, OwnersDistinct forked.state late) :
    OwnersDistinct heze (by decide) := by
  generalize target : (⟨.hegota, heze⟩ : ForkedBeaconState preset) = reached at reach
  induction reach with
  | refl forked =>
    subst target
    exact start (Nat.le_refl _)
  | @step forked reached next _ computed rest ih =>
    refine ih (fun late => ?_) target
    have before : next.val.fork < .pq := by
      have := rest.fork_le
      rw [← target] at this
      exact Nat.lt_of_le_of_lt this (show Fork.hegota < Fork.pq by decide)
    exact upgradeNext_ownersDistinct computed late before

/-- A run after a run from genesis has distinct owners at each Heze state its slots reach. -/
theorem _root_.EthLib.Consensus.Run.ownersAtMerge_of_genesis {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (genesis : Genesis config checks g)
    (tail : Run config checks x y) : tail.OwnersAtMerge := by
  intro m n head ok rest _ advanced advancedOk heze reach _
  have before : m.fork < .pq :=
    Nat.lt_of_le_of_lt reach.fork_le (show Fork.hegota < Fork.pq by decide)
  refine reach.ownersDistinct fun late => ?_
  exact advanceSlot_ownersDistinct before advancedOk
    ((shared.append head).validatorPqOwnersDistinct genesis late before)

/-- At each Heze state a slot of the run reaches with PQ due, the owners are distinct, or kept.

Distinct owners come with ordered caps; otherwise the merge keeps `i`'s effective balance. -/
private def _root_.EthLib.Consensus.Run.MergeSplit {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (i : Nat) : Prop :=
  ∀ (m n : ForkedBeaconState preset) (head : Run config checks x m)
    (ok : advanceSlotAcross config checks m = .ok n) (rest : Run config checks n y),
    (head.snoc (.slot ok)).append rest = tail →
      ∀ advanced, advanceSlot config checks m.state = .ok advanced →
        ∀ heze : BeaconState preset .hegota,
          UpgradesReach config checks ⟨m.fork, advanced⟩ ⟨.hegota, heze⟩ →
            upgradeDue config ⟨.hegota, heze⟩ = true →
              (CapOrder preset ∧ OwnersDistinct heze (by decide)) ∨ MergeKeepsAt heze i

private theorem _root_.EthLib.Consensus.Run.MergeSplit.of_owners {x y : ForkedBeaconState preset}
    {tail : Run config checks x y} (caps : CapOrder preset) (owners : tail.OwnersAtMerge)
    (i : Nat) : tail.MergeSplit i :=
  fun m n head ok rest split advanced advancedOk heze reach due =>
    .inl ⟨caps, owners m n head ok rest split advanced advancedOk heze reach due⟩

private theorem _root_.EthLib.Consensus.Run.MergeSplit.of_unmerged
    {x y : ForkedBeaconState preset} {tail : Run config checks x y} {i : Nat}
    (none : ¬ tail.ReserveOn i) : tail.MergeSplit i :=
  fun m n head ok rest split advanced advancedOk heze reach due =>
    .inr (Classical.byContradiction fun merged =>
      none ⟨m, n, head, ok, rest, split, advanced, advancedOk, heze, reach, due, merged⟩)

private theorem _root_.EthLib.Consensus.Run.MergeSplit.pre {x m n : ForkedBeaconState preset}
    {pre : Run config checks x m} {step : Step config checks m n} {i : Nat}
    (all : (pre.snoc step).MergeSplit i) : pre.MergeSplit i :=
  fun a b head ok rest split =>
    all a b head ok (rest.snoc step) (by rw [← split]; rfl)

private theorem _root_.EthLib.Consensus.Run.MergeSplit.last {x m n : ForkedBeaconState preset}
    {pre : Run config checks x m} {ok : advanceSlotAcross config checks m = .ok n} {i : Nat}
    (all : (pre.snoc (.slot ok)).MergeSplit i) :
    ∀ advanced, advanceSlot config checks m.state = .ok advanced →
      ∀ heze : BeaconState preset .hegota,
        UpgradesReach config checks ⟨m.fork, advanced⟩ ⟨.hegota, heze⟩ →
          upgradeDue config ⟨.hegota, heze⟩ = true →
            (CapOrder preset ∧ OwnersDistinct heze (by decide)) ∨ MergeKeepsAt heze i :=
  all m n pre ok .nil rfl

private theorem _root_.EthLib.Consensus.Run.OutsideAll.pre {x m n : ForkedBeaconState preset}
    {pre : Run config checks x m} {step : Step config checks m n} {i : Nat}
    (all : (pre.snoc step).OutsideAll i) : pre.OutsideAll i :=
  fun k head rest split => all k head (rest.snoc step) (by rw [← split]; rfl)

private theorem _root_.EthLib.Consensus.Run.OutsideAll.suffix {x m y : ForkedBeaconState preset}
    {head : Run config checks x m} {rest : Run config checks m y} {i : Nat}
    (all : (head.append rest).OutsideAll i) : rest.OutsideAll i :=
  fun k a b split => all k (head.append a) b (by rw [← Run.append_assoc, split])

private theorem _root_.EthLib.Consensus.Run.OutsideAll.last {x m n : ForkedBeaconState preset}
    {pre : Run config checks x m} {step : Step config checks m n} {i : Nat}
    (all : (pre.snoc step).OutsideAll i) : OutsideReserve m.state i :=
  all m pre (Run.nil.snoc step) rfl

/-- The upgrade to PQ keeps an effective balance, clears it, or sets it at most the balance. -/
private theorem effectiveAt_upgradeToPq_cases {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) (i : Nat) :
    effectiveAt ⟨.pq, post⟩ i = effectiveAt ⟨.hegota, pre⟩ i ∨ effectiveAt ⟨.pq, post⟩ i = 0 ∨
      effectiveAt ⟨.pq, post⟩ i ≤ actualBalanceAt ⟨.pq, post⟩ i :=
  upgradeToPq_effectiveBalance_cases ok i

/-- Before PQ, an upgrade never raises an effective balance. -/
private theorem balanceDrift_upgrade_upper {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t) (early : t.val.fork < .pq) (i : Nat) :
    effectiveAt t.val i ≤ effectiveAt s i := by
  have reset {f : Fork} {a b : BeaconState preset f} {electra : .pectra ≤ f}
      {index : ValidatorIndex} (ok : queuePreActivation a electra index = .ok b) :
      effectiveAt ⟨f, b⟩ i ≤ effectiveAt ⟨f, a⟩ i := by
    simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, balance, _, validator, rfl⟩ := ok
    obtain ⟨_, rfl⟩ := setBalance_ok balance
    obtain ⟨inside, rfl⟩ := setValidator_ok validator
    by_cases eq : i = index.toNat
    · subst i
      simp [effectiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    · simp [effectiveAt, BeaconState.putValidator, BeaconState.putBalance,
        Serialization.Ssz.RootedForkList.data_set,
        Ne.symm eq]
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToAltair_spec upgraded).1, Nat.le_refl]
  · subst ok; exact Nat.le_refl _
  · subst ok; exact Nat.le_refl _
  · subst ok; exact Nat.le_refl _
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, middle, queued, compounded⟩ := upgraded
    have one := foldlM_ok_invariant
      (fun t => effectiveAt ⟨.pectra, t⟩ i ≤ effectiveAt ⟨.dencun, state⟩ i)
      (fun _ _ _ previous ok => (reset ok).trans previous) (Nat.le_refl _) queued
    refine foldlM_ok_invariant
      (fun t => effectiveAt ⟨.pectra, t⟩ i ≤ effectiveAt ⟨.dencun, state⟩ i)
      (fun a index b previous ok => ?_) one compounded
    unfold queueCompoundingExcess at ok
    split at ok
    · split at ok
      · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes (liftAccessor_ok.mp ok)
        exact previous
      · cases ok; exact previous
    · cases ok; exact previous
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToFulu_spec upgraded).1, Nat.le_refl]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToGloas_spec upgraded).1, Nat.le_refl]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact Nat.le_refl _
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact absurd early (Nat.lt_irrefl _)

/-- Before PQ, the upgrades of a slot never raise an effective balance. -/
theorem balanceDrift_upgrades_upper_of_lt_pq {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (early : t.fork < .pq) (i : Nat) :
    effectiveAt t i ≤ effectiveAt s i := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have nextEarly : next.val.fork < .pq :=
      Nat.lt_of_le_of_lt (processUpgrades_fork_le rest) early
    exact (ih next rest early).trans (balanceDrift_upgrade_upper nextOk nextEarly i)
  | case2 s notDue => cases ok; exact Nat.le_refl _

/-- The upgrades of a slot leave an effective balance at most its old value or its new balance.

At the upgrade to PQ the merge can raise a target's effective balance to its merged balance (r820).
-/
theorem balanceDrift_upgrades_upper {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (i : Nat) :
    effectiveAt t i ≤ max (effectiveAt s i) (actualBalanceAt t i) := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    by_cases early : next.val.fork < .pq
    · have later := ih next rest
      have step := balanceDrift_upgrade_upper nextOk early i
      omega
    · -- The upgrade to PQ is the last one.
      rw [processUpgrades_eq_of_pq (Nat.le_of_not_lt early) rest]
      obtain ⟨state, upgraded, rfl, reached, upgradedOk⟩ :=
        upgradeNext_toPq nextOk (Nat.le_of_not_lt early)
      rw [reached]
      rcases effectiveAt_upgradeToPq_cases upgradedOk i with kept | cleared | bounded <;> omega
  | case2 s notDue => cases ok; exact Nat.le_max_left _ _

/-- A slot inside one epoch only caches the slot.

It runs no epoch transition and no upgrade, so it keeps the fork. -/
theorem advanceSlotAcross_of_same_epoch {middle last : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks middle = .ok last)
    (same : getCurrentEpoch last.state = getCurrentEpoch middle.state) :
    ∃ (cached : BeaconState preset middle.fork) (next : Slot),
      processSlot middle.state = .ok cached ∧
        last = ⟨middle.fork, { cached with slot := next }⟩ := by
  obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
  have epoch : getCurrentEpoch next = getCurrentEpoch middle.state := by
    have slot : last.state.slot = next.slot := processUpgrades_induction
      (property := fun t => t.state.slot = next.slot)
      (fun prior ok => (upgradeFrame_upgradeNext ok).slot.trans prior) rfl upgraded
    have eq : getCurrentEpoch last.state = getCurrentEpoch next := by
      simp only [getCurrentEpoch, slot]
    exact eq.symm.trans same
  obtain ⟨run, rfl⟩ := advanceSlot_steps advanced
  have notFirst : run.next % preset.SLOTS_PER_EPOCH ≠ 0 := by
    intro firstSlot
    have sum := run.next_toNat
    have rem : run.next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using congrArg UInt64.toNat firstSlot
    have eq := congrArg UInt64.toNat epoch
    simp only [getCurrentEpoch_toNat] at eq
    have divide := Nat.mod_add_div run.next.toNat preset.SLOTS_PER_EPOCH.toNat
    have before := Nat.mod_add_div middle.state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    rw [eq] at divide
    omega
  rw [processUpgrades_of_not_due (upgradeDue_of_not_first notFirst)] at upgraded
  cases upgraded
  have epochOk := run.epochedOk
  rw [epochIfLast_of_inside notFirst, Except.ok.injEq] at epochOk
  exact ⟨run.cached, run.next, run.cachedOk, by rw [AdvanceSlotRun.result, ← epochOk]⟩

/-- Induct over a run inside one epoch, with the run so far.

Inside one epoch no slot crosses an epoch boundary.

So a slot step only processes the slot and sets it.

A block step applies one signed block. -/
theorem Run.induction_of_same_epoch {x : ForkedBeaconState preset}
    (motive : (z : ForkedBeaconState preset) → Run config checks x z → Prop)
    (start : motive x .nil)
    (blockStep : ∀ {f : Fork} {s t : BeaconState preset f} (engine : ExecutionEngine preset f)
      (signed : SignedBeaconBlock preset f) (due : upgradeDue config ⟨f, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t)
      (pre : Run config checks x ⟨f, s⟩), motive ⟨f, s⟩ pre →
        motive ⟨f, t⟩ (pre.snoc (.block engine signed due ok)))
    (slotStep : ∀ {middle last : ForkedBeaconState preset} {cached : BeaconState preset middle.fork}
      {next : Slot} (pre : Run config checks x middle)
      (ok : advanceSlotAcross config checks middle = .ok last),
      last = ⟨middle.fork, { cached with slot := next }⟩ →
      processSlot middle.state = .ok cached →
      getCurrentEpoch ({ cached with slot := next } : BeaconState preset middle.fork) =
        getCurrentEpoch middle.state → motive middle pre →
      motive last (pre.snoc (.slot ok)))
    {y : ForkedBeaconState preset} (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    motive y tail := by
  refine Run.induction_of_same_period 1 motive start blockStep ?_ tail (by simp only [same])
  intro middle last pre ok inside prior
  have kept : getCurrentEpoch last.state = getCurrentEpoch middle.state := by
    rcases inside with equal | inside
    · exact equal
    · exact (inside (UInt64.toNat_inj.mp (by simp))).elim
  obtain ⟨cached, next, cachedOk, lastEq⟩ := advanceSlotAcross_of_same_epoch ok kept
  rw [lastEq] at kept
  exact slotStep pre ok lastEq cachedOk kept prior

/-- Within one epoch, each existing index keeps its effective balance. -/
theorem Run.effectiveKept_of_same_epoch {x y : ForkedBeaconState preset}
    (_tail : Run config checks x y)
    (_same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    EffectiveKept x.state y.state :=
  Run.induction_of_same_epoch (fun z _ => EffectiveKept x.state z.state) (EffectiveKept.refl _)
    (fun _ _ _ ok pre prior => by
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      exact EffectiveKept.trans prior (effectiveKept_processBlock run.processedOk)
        (registryGrows_of_chainSteps pre.chainSteps))
    (fun _ _ lastEq cachedOk _ prior => by
      subst lastEq
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      exact prior)
    _tail _same

/-- Within one epoch, every state keeps the active indices of that epoch, at every fork.

Only blocks change the registry within an epoch, and a block keeps membership in the active
indices up to its fixed epoch. -/
theorem Run.forkActiveKept_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    ForkActiveKept (getCurrentEpoch x.state) x.state y.state := by
  refine Run.induction_of_same_epoch (fun z _ => getCurrentEpoch z.state = getCurrentEpoch x.state →
      ForkActiveKept (getCurrentEpoch x.state) x.state z.state)
    (fun _ => ForkActiveKept.refl _ _) ?_ ?_ tail same same
  · intro _ s t _ _ _ ok _ prior epoch
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have slot := (frame_processBlock run.processedOk).slot
    have before : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epoch]; simp only [getCurrentEpoch, slot]
    exact (prior before).trans ((forkActiveKept_processBlock run.processedOk).mono
      (before ▸ getCurrentEpoch_le_activityFixedEpoch s))
  · intro _ _ _ _ _ _ lastEq cachedOk kept prior epoch
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior (kept.symm.trans epoch)

/-- Within one epoch, a run keeps its fork: an upgrade starts an epoch. -/
private theorem Run.fork_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) : y.fork = x.fork :=
  Run.induction_of_same_epoch (fun z _ => z.fork = x.fork) rfl
    (fun _ _ _ _ _ prior => prior) (fun _ _ lastEq _ _ prior => by subst lastEq; exact prior)
    tail same

/-- Within one epoch, every state reads the attesting sets of the first one.

Only an epoch transition writes them. -/
theorem Run.setsKept_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    ∀ (pq : .pq ≤ x.fork) (pq' : .pq ≤ y.fork) (epoch : Epoch),
      getAttestingSet y.state pq' epoch = getAttestingSet x.state pq epoch := by
  refine Run.induction_of_same_epoch (fun z _ => ∀ (pq : .pq ≤ x.fork) (pq' : .pq ≤ z.fork)
      (epoch : Epoch), getAttestingSet z.state pq' epoch = getAttestingSet x.state pq epoch)
    (fun _ _ _ => rfl) ?_ ?_ tail same
  · intro _ s t _ _ _ ok _ prior pq pq' epoch
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    rw [getAttestingSet_processBlock pq' run.processedOk]
    exact prior pq pq' epoch
  · intro _ _ _ _ _ _ lastEq cachedOk _ prior pq pq' epoch
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior pq pq' epoch

/-- Within one epoch, every state reads the same total active balance, errors included, at every
fork.

From PQ the first state's attesting sets must name its validators, since the registry may grow. -/
theorem Run.totalActive_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (inRange : AttestingSetsInRange x.state) :
    getTotalActiveBalance y.state = getTotalActiveBalance x.state := by
  have sets := tail.setsKept_of_same_epoch same
  have grows := registryGrows_of_chainSteps tail.chainSteps
  -- The second state reads the same sets, so each member still names a validator.
  have inRangeAfter : AttestingSetsInRange y.state := by
    intro pq' epoch attestingSet read index member
    have pq : .pq ≤ x.fork := by rw [← tail.fork_of_same_epoch same]; exact pq'
    rw [sets pq pq' epoch] at read
    exact Nat.lt_of_lt_of_le (inRange pq epoch attestingSet read index member) grows
  exact DirectSafety.total_active_congr_atFork (tail.forkActiveKept_of_same_epoch same) same
    (tail.effectiveKept_of_same_epoch same) (fun pq pq' => sets pq pq' _) inRange inRangeAfter
    (by rw [tail.fork_of_same_epoch same])

/-- The positions of a list of validators, counted from `k`, that are active at an epoch. -/
private theorem filterMap_zipIdx_active (e : Epoch) (l : List Validator) (k : Nat) :
    (l.zipIdx k).filterMap (fun (v, i) => if isActiveValidator v e then some i else none) =
      (List.range' k l.length).filter
        (fun i => ((l[i - k]?).map (isActiveValidator · e)).getD false) := by
  induction l generalizing k with
  | nil => rfl
  | cons v l ih =>
    rw [List.zipIdx_cons, List.filterMap_cons, List.length_cons, List.range'_succ,
      List.filter_cons, ih (k + 1)]
    -- Past the head, a position reads the tail one place earlier.
    have tail : (List.range' (k + 1) l.length).filter
          (fun i => ((l[i - (k + 1)]?).map (isActiveValidator · e)).getD false) =
        (List.range' (k + 1) l.length).filter
          (fun i => (((v :: l)[i - k]?).map (isActiveValidator · e)).getD false) := by
      apply List.filter_congr
      intro i member
      have later : k + 1 ≤ i := (List.mem_range'_1.mp member).1
      have shift : i - k = (i - (k + 1)) + 1 := by omega
      rw [shift, List.getElem?_cons_succ]
    rw [tail]
    by_cases active : isActiveValidator v e <;> simp [active]

/-- The active positions of a state at an epoch, in order. -/
private theorem activePositions_eq (st : BeaconState preset f) (e : Epoch) :
    st.validators.data.toList.zipIdx.filterMap
        (fun (v, i) => if isActiveValidator v e then some i else none) =
      (List.range' 0 st.validators.data.size).filter (fun i => isActiveAt st e i) := by
  rw [filterMap_zipIdx_active, Array.length_toList]
  apply List.filter_congr
  intro i _
  simp [isActiveAt, Array.getElem?_toList]

/-- Two states with the same activity at one epoch, the same effective balance at each position
of the first, and a registry that grows, read the same total active stake, errors included. -/
private theorem getTotalActiveStake_congr {s t : BeaconState preset f}
    (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (active : ActiveKept (getCurrentEpoch s) s t)
    (effective : ∀ i, i < s.validators.data.size → effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, s⟩ i)
    (grows : s.validators.data.size ≤ t.validators.data.size) :
    getTotalActiveStake t = getTotalActiveStake s := by
  classical
  -- The registry grows only by validators inactive at the epoch.
  have positions : (List.range' 0 t.validators.data.size).filter
        (fun i => isActiveAt t (getCurrentEpoch s) i) =
      (List.range' 0 s.validators.data.size).filter
        (fun i => isActiveAt s (getCurrentEpoch s) i) := by
    obtain ⟨extra, sized⟩ : ∃ extra, t.validators.data.size = s.validators.data.size + extra :=
      ⟨_, (Nat.add_sub_cancel' grows).symm⟩
    rw [sized, ← List.range'_append, List.filter_append, Nat.one_mul, Nat.zero_add]
    have none : (List.range' s.validators.data.size extra).filter
        (fun i => isActiveAt t (getCurrentEpoch s) i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i member
      have outside : s.validators.data.size ≤ i := by
        have := (List.mem_range'_1.mp member).1
        omega
      rw [active _ (UInt64.le_refl _) i]
      simp [isActiveAt, Array.getElem?_eq_none outside]
    rw [none, List.append_nil]
    exact List.filter_congr fun i _ => by rw [active _ (UInt64.le_refl _) i]
  unfold getTotalActiveStake
  simp only [epoch, activePositions_eq, positions]
  cases listed : (((List.range' 0 s.validators.data.size).filter
      (fun i => isActiveAt s (getCurrentEpoch s) i)).mapM Uint64.ofNatChecked) with
  | error e => rfl
  | ok indices =>
    simp only [liftArith, Except.mapError, bind, Except.bind]
    -- Each index is a position of the first registry.
    have inRange : ∀ i ∈ indices, i.toNat < s.validators.data.size := by
      intro i member
      obtain ⟨n, inList, value⟩ := mapM_ok_mem listed i member
      have := (List.mem_range'_1.mp (List.mem_filter.mp inList).1).2
      rw [(Uint64.ofNatChecked_ok_iff.mp value).2]
      omega
    have noneT : indices.find? (t.validators.data.size ≤ ·.toNat) = none := by
      apply List.find?_eq_none.mpr
      intro i member
      have := inRange i member
      simp only [decide_eq_true_eq]
      omega
    have noneS : indices.find? (s.validators.data.size ≤ ·.toNat) = none := by
      apply List.find?_eq_none.mpr
      intro i member
      have := inRange i member
      simp only [decide_eq_true_eq]
      omega
    have sum : Models.stake (fun i => balanceAt t i.toNat) indices.toFinset =
        Models.stake (fun i => balanceAt s i.toNat) indices.toFinset :=
      Finset.sum_congr rfl fun i member =>
        effective i.toNat (inRange i (List.mem_toFinset.mp member))
    simp only [getTotalBalance, noneT, noneS, sumMarked_markIndices_eq_stake, sum]

/-- Within one epoch, a run keeps the activity of every position at that epoch. -/
private theorem Run.activeKept_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    ActiveKept (getCurrentEpoch x.state) x.state y.state := by
  refine Run.induction_of_same_epoch (fun z _ => getCurrentEpoch z.state = getCurrentEpoch x.state →
      ActiveKept (getCurrentEpoch x.state) x.state z.state)
    (fun _ => ActiveKept.refl _ _) ?_ ?_ tail same same
  · intro _ s t _ _ _ ok _ prior epoch
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have slot := (frame_processBlock run.processedOk).slot
    have before : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epoch]; simp only [getCurrentEpoch, slot]
    exact (prior before).trans ((activeKept_processBlock run.processedOk).mono
      (before ▸ getCurrentEpoch_le_activityFixedEpoch s))
  · intro _ _ _ _ _ _ lastEq cachedOk kept prior epoch
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior (kept.symm.trans epoch)

/-- Within one epoch, every state reads the same base reward total, errors included.

Before PQ it is the total active balance; from PQ it is the stake of every active validator. -/
theorem Run.baseRewardTotal_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    getBaseRewardTotal config y.state = getBaseRewardTotal config x.state := by
  have fork := tail.fork_of_same_epoch same
  have effective := tail.effectiveKept_of_same_epoch same
  have active := tail.activeKept_of_same_epoch same
  have grows := registryGrows_of_chainSteps tail.chainSteps
  by_cases pq : Fork.pq ≤ x.fork
  · obtain ⟨f, s⟩ := x
    obtain ⟨h, t⟩ := y
    dsimp only at fork same effective active grows pq ⊢
    subst fork
    simp only [getBaseRewardTotal, pq, ↓reduceIte]
    exact getTotalActiveStake_congr same active effective grows
  · have before : x.fork < .pq := Nat.lt_of_not_le pq
    have total := tail.totalActive_of_same_epoch same (.of_lt before _)
    obtain ⟨f, s⟩ := x
    obtain ⟨h, t⟩ := y
    dsimp only at fork pq total ⊢
    subst fork
    simp only [getBaseRewardTotal, pq, ↓reduceIte]
    exact total

/-- Within one epoch, an existing index cannot gain effective balance. -/
theorem Run.effectiveAt_le_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (i : Nat) (present : i < x.state.validators.data.size) :
    effectiveAt y i ≤ effectiveAt x i :=
  Nat.le_of_eq (tail.effectiveKept_of_same_epoch same i present)

private theorem balanceDrift_credits_append (i : Nat) (a b : List (ForkedBeaconState preset))
    (x : ForkedBeaconState preset) :
    pathCredits i (a ++ x :: b) = pathCredits i (a ++ [x]) + pathCredits i (x :: b) := by
  induction a with
  | nil => simp [pathCredits]
  | cons first rest ih =>
    cases rest with
    | nil => simp [pathCredits]
    | cons second rest => simpa [pathCredits, Nat.add_assoc] using ih

private theorem balanceDrift_gain {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (present : i < x.state.validators.data.size) (outside : tail.OutsideAll i) :
    max (effectiveAt y i) (actualBalanceAt y i) ≤
      max (effectiveAt x i) (actualBalanceAt x i) + pathCredits i tail.balancePath := by
  induction tail with
  | nil => simp [Run.balancePath, pathCredits]
  | @snoc middle last pre step ih =>
    have bound := ih outside.pre
    have atLast := outside.last
    have inside := Nat.lt_of_lt_of_le present (registryGrows_of_chainSteps pre.chainSteps)
    obtain ⟨initial, path⟩ := Run.balancePath_last pre
    cases step with
    | @block fork before after engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      have kept := effectiveKept_processBlock run.processedOk i inside
      have credits : pathCredits i (pre.snoc (.block engine signed due ok)).balancePath =
          pathCredits i pre.balancePath +
            (actualBalanceAt ⟨fork, run.result⟩ i - actualBalanceAt ⟨fork, before⟩ i) := by
        simp only [Run.balancePath, Step.balancePath, path, List.append_assoc]
        simp only [List.cons_append, List.nil_append]
        rw [balanceDrift_credits_append]
        simp [pathCredits]
      rw [credits, kept]
      dsimp only at *
      omega
    | slot ok =>
      obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
      have update := balanceDrift_slot_upper_outside advanced i inside atLast
      change effectiveAt ⟨middle.fork, next⟩ i ≤
        max (effectiveAt middle i) (actualBalanceAt ⟨middle.fork, next⟩ i) at update
      have upgrade := balanceDrift_upgrades_upper upgraded i
      have credits : pathCredits i (pre.snoc (.slot ok)).balancePath =
          pathCredits i pre.balancePath +
            ((actualBalanceAt ⟨middle.fork, next⟩ i - actualBalanceAt middle i) +
              (actualBalanceAt last i - actualBalanceAt ⟨middle.fork, next⟩ i)) := by
        simp only [Run.balancePath, Step.balancePath, advanced, Except.toOption,
          path, List.append_assoc]
        simp only [List.cons_append, List.nil_append]
        rw [balanceDrift_credits_append]
        simp [pathCredits]
      rw [credits]
      omega

/-- The update keeps an effective balance at least a level at most a funded reference, or the cap.
-/
private theorem balanceDrift_reference_update {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : Nat) (reference : Gwei)
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (funded : reference.toNat ≤ actualBalanceAt ⟨f, s⟩ i) (level : Nat)
    (below : level ≤ reference.toNat) (previous : level ≤ effectiveAt ⟨f, s⟩ i) :
    min level (capAt ⟨f, t⟩ i) ≤ effectiveAt ⟨f, t⟩ i := by
  rcases found : s.validators.data[i]? with _ | v
  -- Past the registry both read as zero.
  · have size := (sameSizes_processEffectiveBalanceUpdates ok).1
    have outside : t.validators.data[i]? = none := by
      rw [Array.getElem?_eq_none_iff] at found ⊢
      omega
    simp [capAt, effectiveAt, outside]
  · obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned ok found
    obtain ⟨capped', next, capCases, -, read, changed⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq_cap ok found owned
    -- The update keeps the credentials, so the cap after is the cap of the old validator.
    have capT : capAt ⟨f, t⟩ i = (withdrawalMaxEffectiveBalance preset f v).toNat := by
      have same := withdrawalMax_withoutEffective (preset := preset) (f := f)
        (w := { v with effectiveBalance := next }) (v := v) rfl
      simp only [capAt, read, Option.map_some, Option.getD_some, same]
    simp only [actualBalanceAt, owned, effectiveAt, found, Option.map_some, Option.getD_some]
      at funded previous
    simp only [effectiveAt, read, Option.map_some, Option.getD_some, capT]
    rcases updatedEffectiveBalance_cases changed with rfl | rfl
    · exact (Nat.min_le_left _ _).trans previous
    · rw [UInt64.toNat_min, Base.Uint64.toNat_sub_mod]
      have rounded : reference.toNat ≤ balance.toNat -
          balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
        simpa only [aligned, Nat.sub_zero] using
          Base.rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat funded
      -- From PQ a frozen cap is the old effective balance, which is above the level.
      rcases capCases with frozen | largest
      · rw [frozen]
        omega
      · rw [largest]
        omega

/-- An epoch keeps an effective balance at least a level at most a funded reference, or the cap
after it. -/
private theorem balanceDrift_reference_epoch {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t)
    (i : Nat) (inside : i < s.validators.data.size) (reference : Gwei)
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (funded : reference.toNat ≤ actualBalanceAt ⟨f, t⟩ i) (level : Nat)
    (below : level ≤ reference.toNat) (previous : level ≤ effectiveAt ⟨f, s⟩ i) :
    min level (capAt ⟨f, t⟩ i) ≤ effectiveAt ⟨f, t⟩ i := by
  obtain ⟨c, before, after, -, kept, grows, raised, updated, validators, balances, -, -⟩ :=
    balanceDrift_epoch_cut ok
  -- The pending consolidations only raise it, up to the cap after the update.
  have prior := reference_le_before kept grows raised updated i inside level previous
  have bound := balanceDrift_reference_update updated i reference aligned
    (by simpa only [actualBalanceAt, balances] using funded) _
    ((Nat.min_le_left _ _).trans below) prior
  have capT : capAt ⟨f, t⟩ i = capAt ⟨f, after⟩ i := by simp only [capAt, validators]
  have effective : effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, after⟩ i := by
    simp only [effectiveAt, validators]
  rw [capT, effective]
  omega

/-- A slot keeps an effective balance at least a level at most a funded reference, or the cap
after it. -/
private theorem balanceDrift_reference_slot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t)
    (i : Nat) (inside : i < s.validators.data.size) (reference : Gwei)
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (funded : reference.toNat ≤ actualBalanceAt ⟨f, t⟩ i) (level : Nat)
    (below : level ≤ reference.toNat) (previous : level ≤ effectiveAt ⟨f, s⟩ i) :
    min level (capAt ⟨f, t⟩ i) ≤ effectiveAt ⟨f, t⟩ i := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at advance
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := epochIfLast_cases advance
  · exact balanceDrift_reference_epoch advance i inside reference aligned funded level below
      previous
  · rw [AdvanceSlotRun.result, same]
    exact (Nat.min_le_left _ _).trans previous

private theorem balanceDrift_preActivation_excludes {f : Fork} {s : BeaconState preset f}
    (indexable : s.RegistryIndexable) (i : Nat) (v : Validator)
    (found : s.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ index ∈ preActivationIndices s, index.toNat ≠ i := by
  intro index member equal
  obtain ⟨w, read, waiting⟩ := preActivation_waiting indexable member
  rw [equal, found, Option.some.injEq] at read
  subst w
  exact activated waiting

private theorem balanceDrift_upgrade_active {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok t) (early : t.val.fork < .pq)
    (i : Nat) (v : Validator) (found : s.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    effectiveAt t.val i = effectiveAt s i := by
  have reset {f : Fork} {a b : BeaconState preset f} {electra : .pectra ≤ f}
      {index : ValidatorIndex} (different : index.toNat ≠ i)
      (ok : queuePreActivation a electra index = .ok b) :
      effectiveAt ⟨f, b⟩ i = effectiveAt ⟨f, a⟩ i := by
    simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, balance, _, validator, rfl⟩ := ok
    obtain ⟨_, rfl⟩ := setBalance_ok balance
    obtain ⟨inside, rfl⟩ := setValidator_ok validator
    simp [effectiveAt, BeaconState.putValidator, BeaconState.putBalance,
      Serialization.Ssz.RootedForkList.data_set, different]
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToAltair_spec upgraded).1]
  · subst ok; rfl
  · subst ok; rfl
  · subst ok; rfl
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, middle, queued, compounded⟩ := upgraded
    have pass : ∀ (xs : List ValidatorIndex) {a b : BeaconState preset .pectra},
        (∀ j ∈ xs, j.toNat ≠ i) →
        xs.foldlM (fun s j => queuePreActivation s (by decide) j) a = .ok b →
        effectiveAt ⟨.pectra, b⟩ i = effectiveAt ⟨.pectra, a⟩ i := by
      intro xs
      induction xs with
      | nil => intro a b _ ok; cases ok; rfl
      | cons j xs ih =>
        intro a b different ok
        obtain ⟨middle, first, rest⟩ := bind_ok_iff.mp ok
        exact (ih (fun k member => different k (List.mem_cons_of_mem j member)) rest).trans
          (reset (different j List.mem_cons_self) first)
    have excluded := balanceDrift_preActivation_excludes
      (BeaconState.RegistryWithinLimit.indexable (state.validators.bound (by decide))) i v found
      activated
    have one := pass _ (by exact excluded) queued
    have second := foldlM_ok_invariant
        (fun t => effectiveAt ⟨.pectra, t⟩ i = effectiveAt ⟨.dencun, state⟩ i)
        (fun a index b previous ok => ?_) one compounded
    · exact second
    · unfold queueCompoundingExcess at ok
      split at ok
      · split at ok
        · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes (liftAccessor_ok.mp ok)
          exact previous
        · cases ok; exact previous
      · cases ok; exact previous
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToFulu_spec upgraded).1]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [effectiveAt, (upgradeToGloas_spec upgraded).1]
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact absurd early (Nat.lt_irrefl _)

/-- The upgrades of a slot keep an activated validator's effective balance unless merged.

The merge at the upgrade to PQ clears an activated source's effective balance (r820).

The premise reads only the Heze state that the upgrades from `s` actually reach (r829). -/
theorem balanceDrift_upgrades_active {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t)
    (i : Nat) (v : Validator) (found : s.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- At a Heze state that the upgrades reach with PQ due, the merge keeps the effective balance.
    (unmerged : ∀ heze : BeaconState preset .hegota,
      UpgradesReach config checks s ⟨.hegota, heze⟩ → upgradeDue config ⟨.hegota, heze⟩ = true →
        MergeKeepsAt heze i) :
    effectiveAt t i = effectiveAt s i := by
  fun_induction processUpgrades config checks s generalizing t v with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    -- Before PQ the upgrade keeps the activation; the upgrade to PQ is the last one.
    by_cases early : next.val.fork < .pq
    · obtain ⟨w, located, lifecycle⟩ :=
        (registryLifecycle_upgradeNext nextOk early).validators i v found
      exact (ih next rest w located (by rwa [lifecycle.activationEpoch activated])
          (fun heze reach hezeDue => unmerged heze (.step due nextOk reach) hezeDue)).trans
        (balanceDrift_upgrade_active nextOk early i v found activated)
    · rw [processUpgrades_eq_of_pq (Nat.le_of_not_lt early) rest]
      obtain ⟨state, upgraded, rfl, reached, upgradedOk⟩ :=
        upgradeNext_toPq nextOk (Nat.le_of_not_lt early)
      rw [reached]
      exact upgradeToPq_effectiveBalance_of_mergeKeepsAt upgradedOk
        (unmerged state (.refl _) due)
  | case2 s notDue => cases ok; rfl

/-- The effective balance at a registry position of a Heze state, or zero past its end. -/
private def hezeEb (s : BeaconState preset .hegota) (i : Nat) : Nat :=
  ((s.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0

/-- The balance at a registry position of a Heze state, or zero past its end. -/
private def hezeBal (s : BeaconState preset .hegota) (i : Nat) : Nat :=
  ((s.balances.data[i]?).map (·.toNat)).getD 0

/-- With distinct owners, the merge keeps an effective balance, clears it, or sets a merged one.

A source is cleared with its balance.

A target takes the merged effective balance of its balance. -/
private theorem mergeConsolidationRegistrations_split {pre merged : BeaconState preset .hegota}
    (owners : OwnersDistinct pre (by decide))
    (ok : mergeConsolidationRegistrations pre = .ok merged) (i : Nat) :
    hezeEb merged i = hezeEb pre i ∨ (hezeEb merged i = 0 ∧ hezeBal merged i = 0) ∨
      ∃ b, merged.balances.data[i]? = some b ∧
        hezeEb merged i = (mergedEffective preset b).toNat := by
  unfold mergeConsolidationRegistrations at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨epoch, -, ok⟩ := ok
  obtain ⟨⟨first, targetOf⟩, firstFold, ok⟩ := ok
  obtain ⟨second, secondFold, ok⟩ := ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  have one := foldlM_ok_invariant_of_mem
      (fun (bt : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex)) =>
        hezeEb bt.1 i = hezeEb pre i ∨ (hezeEb bt.1 i = 0 ∧ hezeBal bt.1 i = 0 ∧
          ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data.toList,
            isPqConsolidation r.pqData = false → r.validatorIndex.toNat ≠ i)) ?_
      (b := (pre, [])) (.inl rfl) firstFold
  · -- Each target takes the merged effective balance of its balance, and no balance moves.
    have two : second.balances = first.balances ∧
        (hezeEb second i = hezeEb first i ∨ ∃ b, first.balances.data[i]? = some b ∧
          hezeEb second i = (mergedEffective preset b).toNat) := by
      refine foldlM_ok_invariant (fun b => b.balances = first.balances ∧
          (hezeEb b i = hezeEb first i ∨ ∃ c, first.balances.data[i]? = some c ∧
            hezeEb b i = (mergedEffective preset c).toNat)) ?_ ⟨rfl, .inl rfl⟩ secondFold
      intro b target b' ⟨balances, held⟩ step
      unfold setTargetEffectiveBalance at step
      simp only [bind_ok_iff] at step
      obtain ⟨balance, found, validator, -, step⟩ := step
      have read := getBalance_eq_ok_iff.mp found
      have write : ∀ w : Validator, w.effectiveBalance = mergedEffective preset balance →
          b.setValidator target w = .ok b' →
          b'.balances = first.balances ∧
            (hezeEb b' i = hezeEb first i ∨ ∃ c, first.balances.data[i]? = some c ∧
              hezeEb b' i = (mergedEffective preset c).toNat) := by
        intro w effective set
        obtain ⟨inside, rfl⟩ := setValidator_ok set
        refine ⟨balances, ?_⟩
        by_cases hit : target.toNat = i
        · subst hit
          refine .inr ⟨balance, by rw [← balances]; exact read, ?_⟩
          simp [hezeEb, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
            Array.getElem?_set_self inside, effective]
        · rcases held with kept | ⟨c, cRead, cEq⟩
          · left
            simp only [hezeEb] at kept ⊢
            simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
              Array.getElem?_set, hit] using kept
          · right
            refine ⟨c, cRead, ?_⟩
            simp only [hezeEb] at cEq ⊢
            simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
              Array.getElem?_set, hit] using cEq
      split at step
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at step
      split at step
      · split at step
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at step
        · exact write _ rfl step
      · exact write _ rfl step
    obtain ⟨balances, two⟩ := two
    simp only [hezeEb, hezeBal] at one two ⊢
    rw [balances]
    rcases two with kept | ⟨c, cRead, cEq⟩
    · rcases one with keptOne | ⟨zero, balance, -⟩
      · exact .inl (kept.trans keptOne)
      · exact .inr (.inl ⟨kept.trans zero, balance⟩)
    · rcases one with - | ⟨-, balance, -⟩
      · exact .inr (.inr ⟨c, cRead, cEq⟩)
      · -- A cleared source has no balance, so its merged effective balance is zero too.
        rw [cRead] at balance
        have zero : c = 0 := by
          simp only [Option.map_some, Option.getD_some] at balance
          exact UInt64.toNat_inj.mp (by simpa using balance)
        subst zero
        exact .inr (.inl ⟨by rw [cEq]; simp [mergedEffective, UInt64.min_def, UInt64.zero_le],
          by rw [cRead]; rfl⟩)
  intro ⟨b, t⟩ registration ⟨b', t'⟩ member held step
  unfold mergeConsolidationEntry at step
  dsimp only at held step ⊢
  repeat' first
    | (simp only [bind_ok_iff] at step)
    | (split at step)
    | (obtain ⟨_, _, step⟩ := step)
  all_goals try exact held
  rename_i isCons _ position found target targetOk keyed tv _ _ sv _ _ bal balOk b1 inc b2 zero set
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  have consolidation : isPqConsolidation registration.pqData = true := by
    simpa using isCons
  -- The target holds a key, so it is a registration that is not a consolidation.
  obtain ⟨key, keyMember, keyKind, keyNamed⟩ : ∃ r, r ∈ (pre.validatorPqRegistrations
      (by decide)).data ∧ isPqConsolidation r.pqData = false ∧ r.validatorIndex = target := by
    simpa [List.contains_iff_mem] using keyed
  by_cases source : registration.validatorIndex.toNat = i
  · subst source
    refine .inr ⟨?_, ?_, ?_⟩
    · simp [hezeEb, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    · simp [hezeBal, BeaconState.putValidator, BeaconState.putBalance]
    · intro r rMember rKind same
      have equal := List.inj_on_of_nodup_map owners rMember member (UInt64.toNat_inj.mp same)
      rw [equal, consolidation] at rKind
      exact Bool.noConfusion rKind
  · have sourceNe : registration.validatorIndex.toNat ≠ i := source
    rcases held with kept | ⟨cleared, balance, notKey⟩
    · left
      simp only [hezeEb] at kept ⊢
      simpa [BeaconState.putValidator, BeaconState.putBalance,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set, sourceNe] using kept
    · have targetNe : target.toNat ≠ i := fun same =>
        notKey key (Array.mem_toList_iff.mpr keyMember) keyKind (by rw [keyNamed]; exact same)
      refine .inr ⟨?_, ?_, notKey⟩
      · simp only [hezeEb] at cleared ⊢
        simpa [BeaconState.putValidator, BeaconState.putBalance,
          Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set, sourceNe] using cleared
      · simp only [hezeBal] at balance ⊢
        simpa [BeaconState.putValidator, BeaconState.putBalance,
          Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set, sourceNe, targetNe]
          using balance

/-- With distinct owners, the upgrade to PQ keeps an effective balance, clears it, or merges it.
-/
private theorem effectiveAt_upgradeToPq_split {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (owners : OwnersDistinct pre (by decide)) (i : Nat) :
    effectiveAt ⟨.pq, post⟩ i = effectiveAt ⟨.hegota, pre⟩ i ∨
      (effectiveAt ⟨.pq, post⟩ i = 0 ∧ actualBalanceAt ⟨.pq, post⟩ i = 0) ∨
      ∃ b, post.balances.data[i]? = some b ∧
        effectiveAt ⟨.pq, post⟩ i = (mergedEffective preset b).toNat := by
  obtain ⟨merged, -, mergeOk, -, -⟩ := upgradeToPq_merged ok
  have computed := upgradeToPq_validators ok mergeOk
  have sizes := (computeValidators_spec computed).1
  -- The upgrade carries the effective balances and the balances of the merged state.
  have effective : effectiveAt ⟨.pq, post⟩ i = hezeEb merged i := by
    by_cases inside : i < merged.validators.data.size
    · have kept := (computeValidators_kept computed i inside (sizes ▸ inside)).2.2.1
      simp [effectiveAt, hezeEb, Array.getElem?_eq_getElem inside,
        Array.getElem?_eq_getElem (sizes ▸ inside : i < post.validators.data.size), kept]
    · have outside : post.validators.data.size ≤ i := by omega
      simp [effectiveAt, hezeEb, Array.getElem?_eq_none outside,
        Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
  have balances := upgradeToPq_balances ok mergeOk
  have balance : actualBalanceAt ⟨.pq, post⟩ i = hezeBal merged i := by
    simp [actualBalanceAt, hezeBal, balances]
  rw [effective, balance, balances]
  exact mergeConsolidationRegistrations_split owners mergeOk i

/-- The upgrades of a slot keep an activated effective balance, clear it, or merge it.

At the Heze state they reach with PQ due, the owners are distinct, or the merge keeps it. -/
private theorem balanceDrift_upgrades_split {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t)
    (i : Nat) (v : Validator) (found : s.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (merges : ∀ heze : BeaconState preset .hegota,
      UpgradesReach config checks s ⟨.hegota, heze⟩ → upgradeDue config ⟨.hegota, heze⟩ = true →
        (CapOrder preset ∧ OwnersDistinct heze (by decide)) ∨ MergeKeepsAt heze i) :
    effectiveAt t i = effectiveAt s i ∨ (effectiveAt t i = 0 ∧ actualBalanceAt t i = 0) ∨
      (CapOrder preset ∧ .pq ≤ t.fork ∧ ∃ b, t.state.balances.data[i]? = some b ∧
        effectiveAt t i = (mergedEffective preset b).toNat) := by
  fun_induction processUpgrades config checks s generalizing t v with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    by_cases early : next.val.fork < .pq
    · obtain ⟨w, located, lifecycle⟩ :=
        (registryLifecycle_upgradeNext nextOk early).validators i v found
      have step := balanceDrift_upgrade_active nextOk early i v found activated
      exact (ih next rest w located (by rwa [lifecycle.activationEpoch activated])
          (fun heze reach hezeDue => merges heze (.step due nextOk reach) hezeDue)).imp_left
        (·.trans step)
    · rw [processUpgrades_eq_of_pq (Nat.le_of_not_lt early) rest]
      obtain ⟨state, upgraded, rfl, reached, upgradedOk⟩ :=
        upgradeNext_toPq nextOk (Nat.le_of_not_lt early)
      rw [reached]
      rcases merges state (.refl _) due with ⟨caps, owners⟩ | keeps
      · rcases effectiveAt_upgradeToPq_split upgradedOk owners i with kept | cleared | target
        · exact .inl kept
        · exact .inr (.inl cleared)
        · exact .inr (.inr ⟨caps, Nat.le_refl _, target⟩)
      · exact .inl (upgradeToPq_effectiveBalance_of_mergeKeepsAt upgradedOk keeps)
  | case2 s notDue => cases ok; exact .inl rfl

/-- Before PQ, each state of the balance path of a run has a cap at least the cap at its start. -/
theorem _root_.EthLib.Consensus.Run.capAt_balancePath_of_lt_pq {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (caps : CapOrder preset) (early : y.fork < .pq)
    {i : Nat} {v : Validator} (found : x.state.validators.data[i]? = some v) :
    ∀ p ∈ tail.balancePath, (withdrawalMaxEffectiveBalance preset x.fork v).toNat ≤ capAt p i := by
  intro p member
  rcases tail.mem_balancePath_split member with
    ⟨rp, rest, -⟩ | ⟨q, n, rq, ok, rest, adv, -, advanced, rfl, -⟩
  · obtain ⟨w, read, mono⟩ := rp.validatorCap_mono caps i v found
    have pEarly : p.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) early
    have xEarly : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps rp.chainSteps) pEarly
    rw [capBoundAt_of_lt_pq xEarly, capBoundAt_of_lt_pq pEarly] at mono
    simpa [capAt, read] using UInt64.le_iff_toNat_le.mp mono
  · obtain ⟨w, read, mono⟩ := rq.validatorCap_mono caps i v found
    obtain ⟨z, readZ, mono'⟩ := (Internal.CapStep.slot advanced).1.monotone i w read
    have qEarly : q.fork < .pq := Nat.lt_of_le_of_lt
      (fork_le_of_chainSteps ((Run.nil.snoc (Step.slot ok)).append rest).chainSteps) early
    have xEarly : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps rq.chainSteps) qEarly
    rw [capBoundAt_of_lt_pq xEarly, capBoundAt_of_lt_pq qEarly] at mono
    rw [capBoundAt_of_lt_pq qEarly, capBoundAt_of_lt_pq qEarly] at mono'
    simpa [capAt, readZ] using UInt64.le_iff_toNat_le.mp (UInt64.le_trans mono mono')

/-- The core of the floor, under the split at each merge. -/
private theorem effectiveAt_ge_of_balanceFloor_split
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator at `x` has an activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (reference : Gwei)
    -- The reference is a whole number of increments.
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The balance is at least the reference at every state of the balance path of the run.
    (floor : ∀ p ∈ tail.balancePath, reference.toNat ≤ actualBalanceAt p i)
    -- The reference is at most the effective balance at `x`.
    (previous : reference.toNat ≤ effectiveAt x i)
    -- At each merge the run reaches, the owners are distinct or the effective balance is kept.
    (split : tail.MergeSplit i) :
    reference.toNat ≤ effectiveAt y i ∨
      ∃ p ∈ tail.balancePath, capAt p i ≤ effectiveAt y i := by
  -- A level at most the reference, which is the reference or a cap on the path, stays below.
  have level : ∃ m, m ≤ effectiveAt y i ∧ m ≤ reference.toNat ∧
      (reference.toNat ≤ m ∨ ∃ p ∈ tail.balancePath, capAt p i ≤ m) := by
    induction tail with
    | nil => exact ⟨reference.toNat, previous, Nat.le_refl _, .inl (Nat.le_refl _)⟩
    | @snoc middle last pre step ih =>
      have inside := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1
        (registryGrows_of_chainSteps pre.chainSteps)
      obtain ⟨w, located⟩ : ∃ w, middle.state.validators.data[i]? = some w :=
        ⟨_, Array.getElem?_eq_getElem inside⟩
      -- Before PQ the run keeps the activation.
      have assigned (early : middle.fork < .pq) : w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
        obtain ⟨u, read, lifecycle⟩ := (pre.registryLifecycle early).validators i v found
        rw [located, Option.some.injEq] at read
        subst read
        rwa [lifecycle.activationEpoch activated]
      obtain ⟨m, atMiddle, below, origin⟩ :=
        ih (fun p member => floor p (List.mem_append_left _ member))
          split.pre
      have earlier : (reference.toNat ≤ m ∨ ∃ p ∈ pre.balancePath, capAt p i ≤ m) →
          reference.toNat ≤ m ∨ ∃ p ∈ (pre.snoc step).balancePath, capAt p i ≤ m :=
        fun held => held.imp_right fun ⟨p, member, low⟩ => ⟨p, List.mem_append_left _ member, low⟩
      cases step with
      | @block fork before after engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        refine ⟨m, ?_, below, earlier origin⟩
        rw [effectiveKept_processBlock blockRun.processedOk i inside]
        exact atMiddle
      | slot ok =>
        obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
        have inPath : (⟨middle.fork, next⟩ : ForkedBeaconState preset) ∈
            (Step.slot (config := config) (checks := checks) ok).balancePath := by
          simp [Step.balancePath, advanced, Except.toOption]
        have funded := floor ⟨middle.fork, next⟩ (List.mem_append_right _ inPath)
        have bound := balanceDrift_reference_slot advanced i inside reference aligned funded m
          below atMiddle
        have lastIn : last ∈ (Step.slot (config := config) (checks := checks) ok).balancePath := by
          simp [Step.balancePath, advanced, Except.toOption]
        have atLast := floor last (List.mem_append_right _ lastIn)
        -- The upgrades keep the effective balance, clear it with its balance, or set a merged one.
        have cases : effectiveAt last i = effectiveAt ⟨middle.fork, next⟩ i ∨
            (effectiveAt last i = 0 ∧ actualBalanceAt last i = 0) ∨
            (CapOrder preset ∧ .pq ≤ last.fork ∧ ∃ b, last.state.balances.data[i]? = some b ∧
              effectiveAt last i = (mergedEffective preset b).toNat) := by
          by_cases early : middle.fork < .pq
          · obtain ⟨a, read, life⟩ :=
              (registryLifecycle_advanceSlot early advanced).validators i w located
            exact balanceDrift_upgrades_split upgraded i a read
              (by rw [life.activationEpoch (assigned early)]; exact assigned early)
              (split.last next advanced)
          · left
            rw [processUpgrades_eq_of_pq (forked := ⟨middle.fork, next⟩) (Nat.le_of_not_lt early)
              upgraded]
        rcases cases with kept | ⟨cleared, empty⟩ | ⟨caps, pq, b, read, merged⟩
        · refine ⟨min m (capAt ⟨middle.fork, next⟩ i), by rw [kept]; exact bound,
            (Nat.min_le_left _ _).trans below, ?_⟩
          by_cases low : capAt ⟨middle.fork, next⟩ i ≤ m
          · exact .inr ⟨_, List.mem_append_right _ inPath, by omega⟩
          · rw [Nat.min_eq_left (Nat.le_of_lt (Nat.lt_of_not_le low))]
            exact earlier origin
        · -- A cleared source has no balance, so the reference is zero.
          rw [empty] at atLast
          exact ⟨0, Nat.zero_le _, Nat.zero_le _, .inl atLast⟩
        · -- A target takes its balance in whole increments, or the PQ cap, at least its cap.
          have balance : actualBalanceAt last i = b.toNat := by simp [actualBalanceAt, read]
          rw [balance] at atLast
          have capped : capAt last i ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
            unfold capAt
            cases located' : last.state.validators.data[i]? with
            | none => exact Nat.zero_le _
            | some u =>
              have bounded := UInt64.le_iff_toNat_le.mp
                (withdrawalMaxEffectiveBalance_le_capMaxAt caps last.fork u)
              simpa [capMaxAt, pq] using bounded
          have toNatMin : ∀ p q : UInt64, (min p q).toNat = min p.toNat q.toNat := by
            intro p q
            rw [UInt64.min_def]
            split <;> rename_i le <;> simp [UInt64.le_iff_toNat_le] at le <;> omega
          have small : b % preset.EFFECTIVE_BALANCE_INCREMENT ≤ b := by
            rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
            exact Nat.mod_le _ _
          have value : effectiveAt last i = min (b.toNat - b.toNat %
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
            rw [merged, mergedEffective, toNatMin, UInt64.toNat_sub_of_le _ _ small,
              UInt64.toNat_mod]
          -- An aligned reference at most the balance is at most its whole increments.
          have whole : reference.toNat ≤
              b.toNat - b.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
            have refSplit :=
              Nat.mod_add_div reference.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
            have balSplit := Nat.mod_add_div b.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
            have quotient := Nat.mul_le_mul_left preset.EFFECTIVE_BALANCE_INCREMENT.toNat
              (Nat.div_le_div_right (c := preset.EFFECTIVE_BALANCE_INCREMENT.toNat) atLast)
            rw [aligned] at refSplit
            omega
          refine ⟨min reference.toNat (capAt last i), ?_, Nat.min_le_left _ _, ?_⟩
          · rw [value]
            omega
          · by_cases low : reference.toNat ≤ capAt last i
            · exact .inl (by rw [Nat.min_eq_left low])
            · exact .inr ⟨last, List.mem_append_right _ lastIn, by omega⟩
  obtain ⟨m, atY, -, origin⟩ := level
  exact origin.imp (fun low => low.trans atY) fun ⟨p, member, low⟩ => ⟨p, member, low.trans atY⟩

/-- An effective balance stays at or above a reference while the balance does, or at or above a cap
on the way, at every fork.

So it stays at least the smaller of the reference and the smallest cap on the balance path.
From PQ the cap of a compounding validator is its stored maximum. In a constructed state below the
reference, the update lowers the effective balance to it
(`review/pq-unit3-receiver/FloorCapControl.lean`); whether a reachable run does is open.

The balance path holds every state where an update of the effective balances reads the balance. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_ge_of_balanceFloor
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (caps : CapOrder preset)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator at `x` has an activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (reference : Gwei)
    -- The reference is a whole number of increments.
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The balance is at least the reference at every state of the balance path of the run.
    (floor : ∀ p ∈ tail.balancePath, reference.toNat ≤ actualBalanceAt p i)
    -- The reference is at most the effective balance at `x`.
    (previous : reference.toNat ≤ effectiveAt x i)
    -- At each merge the run reaches, the registration owners are distinct.
    (owners : tail.OwnersAtMerge) :
    reference.toNat ≤ effectiveAt y i ∨
      ∃ p ∈ tail.balancePath, capAt p i ≤ effectiveAt y i :=
  effectiveAt_ge_of_balanceFloor_split tail i v found activated reference aligned floor previous
    (.of_owners caps owners i)

/-- The same floor from an arbitrary start, for a run that does not merge the validator. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_ge_of_balanceFloor_of_unmerged
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (reference : Gwei)
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (floor : ∀ p ∈ tail.balancePath, reference.toNat ≤ actualBalanceAt p i)
    (previous : reference.toNat ≤ effectiveAt x i) (unmerged : ¬ tail.ReserveOn i) :
    reference.toNat ≤ effectiveAt y i ∨
      ∃ p ∈ tail.balancePath, capAt p i ≤ effectiveAt y i :=
  effectiveAt_ge_of_balanceFloor_split tail i v found activated reference aligned floor previous
    (.of_unmerged unmerged)

/-- The core of the minimum floor, under the split at each merge. -/
private theorem effectiveAt_ge_min_capAt_split
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (reference : Gwei)
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (floor : ∀ p ∈ tail.balancePath, reference.toNat ≤ actualBalanceAt p i)
    (previous : reference.toNat ≤ effectiveAt x i) (split : tail.MergeSplit i) :
    (tail.balancePath.map (capAt · i)).foldr min reference.toNat ≤ effectiveAt y i := by
  -- The fold is at most its start and at most each element.
  have start : ∀ l : List Nat, l.foldr min reference.toNat ≤ reference.toNat := by
    intro l
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih => exact (Nat.min_le_right _ _).trans ih
  have element : ∀ (l : List Nat) (a : Nat), a ∈ l → l.foldr min reference.toNat ≤ a := by
    intro l
    induction l with
    | nil => intro a member; cases member
    | cons b l ih =>
      intro a member
      rcases List.mem_cons.mp member with rfl | rest
      · exact Nat.min_le_left _ _
      · exact (Nat.min_le_right _ _).trans (ih a rest)
  rcases effectiveAt_ge_of_balanceFloor_split tail i v found activated reference aligned
    floor previous split with reached | ⟨p, member, low⟩
  · exact (start _).trans reached
  · exact (element _ _ (List.mem_map.mpr ⟨p, member, rfl⟩)).trans low

/-- The same floor as a minimum: an effective balance stays at least the smaller of a reference
and every cap on the balance path. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_ge_min_capAt
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (reference : Gwei)
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (floor : ∀ p ∈ tail.balancePath, reference.toNat ≤ actualBalanceAt p i)
    (previous : reference.toNat ≤ effectiveAt x i) (unmerged : ¬ tail.ReserveOn i) :
    (tail.balancePath.map (capAt · i)).foldr min reference.toNat ≤ effectiveAt y i :=
  effectiveAt_ge_min_capAt_split tail i v found activated reference aligned floor previous
    (.of_unmerged unmerged)

/-- The same minimum floor on a run whose merges have distinct owners, with the caps ordered. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_ge_min_capAt_of_owners
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (caps : CapOrder preset)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (reference : Gwei)
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (floor : ∀ p ∈ tail.balancePath, reference.toNat ≤ actualBalanceAt p i)
    (previous : reference.toNat ≤ effectiveAt x i) (owners : tail.OwnersAtMerge) :
    (tail.balancePath.map (capAt · i)).foldr min reference.toNat ≤ effectiveAt y i :=
  effectiveAt_ge_min_capAt_split tail i v found activated reference aligned floor previous
    (.of_owners caps owners i)

/-- Before PQ, an effective balance stays at or above a reference while the balance does.

The reference is at most the cap at `x`, and before PQ no cap on the path falls below it. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_ge_of_balanceFloor_of_lt_pq
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (caps : CapOrder preset)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (reference : Gwei)
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (floor : ∀ p ∈ tail.balancePath, reference.toNat ≤ actualBalanceAt p i)
    (previous : reference.toNat ≤ effectiveAt x i)
    (cap : reference ≤ withdrawalMaxEffectiveBalance preset x.fork v)
    (early : y.fork < .pq) :
    reference.toNat ≤ effectiveAt y i := by
  rcases tail.effectiveAt_ge_of_balanceFloor_of_unmerged i v found activated reference aligned
    floor previous (tail.not_reserveOn_of_lt early i) with reached | ⟨p, member, low⟩
  · exact reached
  · exact (UInt64.le_iff_toNat_le.mp cap).trans
      ((tail.capAt_balancePath_of_lt_pq caps early found p member).trans low)

/-- The core of the loss bound, under the split at each merge. -/
private theorem effective_loss_from_floor_split {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (drop : Nat)
    -- Where an update of effective balances reads it, the balance is at least `x`'s less the drop.
    (floor : ∀ p ∈ tail.balancePath, actualBalanceAt x i ≤ actualBalanceAt p i + drop)
    -- At each merge the run reaches, the owners are distinct or the effective balance is kept.
    (split : tail.MergeSplit i) :
    effectiveAt x i - effectiveAt y i ≤
        (effectiveAt x i + drop - actualBalanceAt x i) +
          (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) ∨
      ∃ p ∈ tail.balancePath, capAt p i ≤ effectiveAt y i := by
  let amount := min (effectiveAt x i) (actualBalanceAt x i - drop)
  let rounded := amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have effective : effectiveAt x i = v.effectiveBalance.toNat := by simp [effectiveAt, found]
  have amount_le : amount ≤ v.effectiveBalance.toNat := by dsimp [amount]; omega
  have rounded_le : rounded ≤ amount := Nat.sub_le _ _
  have small : rounded < 2 ^ 64 := lt_of_le_of_lt (rounded_le.trans amount_le)
    v.effectiveBalance.toNat_lt
  let reference : Gwei := rounded.toUInt64
  have value : reference.toNat = rounded := by
    dsimp [reference]; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  by_cases affordable : drop ≤ actualBalanceAt x i
  · have bound := effectiveAt_ge_of_balanceFloor_split tail i v found activated reference
      (by rw [value]; dsimp [rounded]
          have division := Nat.mod_add_div amount preset.EFFECTIVE_BALANCE_INCREMENT.toNat
          have eq : amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT.toNat =
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
                (amount / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by omega
          rw [eq, Nat.mul_mod_right])
      (fun p member => by
        have below := floor p member
        rw [value]; dsimp [rounded, amount]; omega)
      (by rw [value]; omega) split
    rcases bound with bound | capped
    · left
      have remainder := Nat.mod_lt amount increment
      rw [value] at bound
      dsimp [rounded, amount] at *
      omega
    · exact .inr capped
  · left
    omega

/-- An effective-balance loss is at most a drop less the initial headroom, and one increment, or
the effective balance ends at least a cap on the way.

The drop bounds how far the balance falls below its value at `x`, at every state of the path.

The headroom is the actual balance above the effective balance. -/
theorem effective_loss_from_floor {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (drop : Nat)
    -- Where an update of effective balances reads it, the balance is at least `x`'s less the drop.
    (floor : ∀ p ∈ tail.balancePath, actualBalanceAt x i ≤ actualBalanceAt p i + drop)
    -- The run does not merge the validator at an upgrade to PQ.
    (unmerged : ¬ tail.ReserveOn i) :
    effectiveAt x i - effectiveAt y i ≤
        (effectiveAt x i + drop - actualBalanceAt x i) +
          (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) ∨
      ∃ p ∈ tail.balancePath, capAt p i ≤ effectiveAt y i :=
  effective_loss_from_floor_split tail increment i v found activated drop floor
    (.of_unmerged unmerged)

/-- The same loss bound on a run whose merges have distinct owners, with the caps ordered. -/
theorem effective_loss_from_floor_of_owners {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (caps : CapOrder preset)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (drop : Nat)
    -- Where an update of effective balances reads it, the balance is at least `x`'s less the drop.
    (floor : ∀ p ∈ tail.balancePath, actualBalanceAt x i ≤ actualBalanceAt p i + drop)
    -- At each merge the run reaches, the registration owners are distinct.
    (owners : tail.OwnersAtMerge) :
    effectiveAt x i - effectiveAt y i ≤
        (effectiveAt x i + drop - actualBalanceAt x i) +
          (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) ∨
      ∃ p ∈ tail.balancePath, capAt p i ≤ effectiveAt y i :=
  effective_loss_from_floor_split tail increment i v found activated drop floor
    (.of_owners caps owners i)

/-- Before PQ, an effective-balance loss is at most a drop less the initial headroom, and one
increment. -/
theorem effective_loss_from_floor_of_lt_pq {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (drop : Nat)
    (floor : ∀ p ∈ tail.balancePath, actualBalanceAt x i ≤ actualBalanceAt p i + drop)
    (early : y.fork < .pq) :
    effectiveAt x i - effectiveAt y i ≤
      (effectiveAt x i + drop - actualBalanceAt x i) +
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) := by
  rcases effective_loss_from_floor tail increment i v found activated drop floor
      (tail.not_reserveOn_of_lt early i) with
    bound | ⟨p, member, low⟩
  · exact bound
  -- Before PQ every cap on the path is at least the cap at `x`, which bounds the effective balance.
  · have xEarly : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
    have capped := UInt64.le_iff_toNat_le.mp
      (shared.effectiveBalance_capped_of_lt_pq genesis caps xEarly v (Array.mem_of_getElem? found))
    have path := tail.capAt_balancePath_of_lt_pq caps early found p member
    have effective : effectiveAt x i = v.effectiveBalance.toNat := by simp [effectiveAt, found]
    omega

private theorem balanceDrift_band_update {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : Nat)
    (below : effectiveAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, s⟩ i + preset.downwardBand)
    (above : actualBalanceAt ⟨f, s⟩ i ≤ effectiveAt ⟨f, s⟩ i + preset.upwardBand) :
    effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, s⟩ i := by
  rcases found : s.validators.data[i]? with _ | v
  -- Past the registry, both effective balances read as zero.
  · have size := (sameSizes_processEffectiveBalanceUpdates ok).1
    have outside : t.validators.data[i]? = none := by
      rw [Array.getElem?_eq_none_iff] at found ⊢
      omega
    simp [effectiveAt, found, outside]
  · obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned ok found
    obtain ⟨_, next, _, _, read, changed⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq_cap ok found owned
    simp only [actualBalanceAt, owned, effectiveAt, found, Option.map_some, Option.getD_some]
      at below above
    simp only [effectiveAt, read, found, Option.map_some, Option.getD_some]
    -- Inside both bands the update keeps the old value; leaving a band contradicts them.
    rcases updatedEffectiveBalance_split changed with ⟨kept, -, -⟩ | ⟨-, outside⟩
    · rw [kept]
    · omega

private theorem balanceDrift_band_epoch {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t)
    (i : Nat) (present : i < s.validators.data.size) (outside : OutsideReserve s i)
    (below : effectiveAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i + preset.downwardBand)
    (above : actualBalanceAt ⟨f, t⟩ i ≤ effectiveAt ⟨f, s⟩ i + preset.upwardBand) :
    effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, s⟩ i := by
  obtain ⟨before, after, same, updated, validators, balances⟩ :=
    balanceDrift_epoch_outside ok i present outside
  have funded : actualBalanceAt ⟨f, t⟩ i = actualBalanceAt ⟨f, before⟩ i := by
    simp only [actualBalanceAt, balances]
  rw [← same, funded] at below above
  have bound := balanceDrift_band_update updated i below above
  rw [← same, ← bound]
  simp only [effectiveAt, validators]

private theorem balanceDrift_band_slot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v)
    (outside : OutsideReserve s i)
    (below : effectiveAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i + preset.downwardBand)
    (above : actualBalanceAt ⟨f, t⟩ i ≤ effectiveAt ⟨f, s⟩ i + preset.upwardBand) :
    effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, s⟩ i := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have advance := run.epochedOk
  have outside := outside.processSlot run.cachedOk
  rw [cachedEq] at advance outside
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := epochIfLast_cases advance
  · exact balanceDrift_band_epoch advance i (Array.getElem?_eq_some_iff.mp found).1 outside below
      above
  · rw [AdvanceSlotRun.result, same]
    rfl

private theorem effectiveAt_eq_of_balanceBand_outside
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (outside : tail.OutsideAll i) (unmerged : ¬ tail.ReserveOn i)
    -- The validator at `x` has an activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- At every state of the balance path, the balance lies within the bands around `x`'s value.
    (band : ∀ p ∈ tail.balancePath,
      effectiveAt x i ≤ actualBalanceAt p i + preset.downwardBand ∧
        actualBalanceAt p i ≤ effectiveAt x i + preset.upwardBand) :
    effectiveAt y i = effectiveAt x i := by
  induction tail with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have inside := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1
      (registryGrows_of_chainSteps pre.chainSteps)
    obtain ⟨w, located⟩ : ∃ w, middle.state.validators.data[i]? = some w :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    -- Before PQ the run keeps the activation.
    have assigned (early : middle.fork < .pq) : w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
      obtain ⟨u, read, lifecycle⟩ := (pre.registryLifecycle early).validators i v found
      rw [located, Option.some.injEq] at read
      subst read
      rwa [lifecycle.activationEpoch activated]
    have prior := ih outside.pre (Run.not_reserveOn_pre unmerged)
      fun p member => band p (List.mem_append_left _ member)
    have later (p : ForkedBeaconState preset) (member : p ∈ step.balancePath) :=
      band p (List.mem_append_right _ member)
    cases step with
    | @block fork before after engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      rw [effectiveKept_processBlock run.processedOk i
        (Array.getElem?_eq_some_iff.mp located).1]
      exact prior
    | slot ok =>
      obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
      have inBand := later ⟨middle.fork, next⟩
        (by simp [Step.balancePath, advanced, Except.toOption])
      rw [← prior] at inBand
      have updated := balanceDrift_band_slot advanced i w located outside.last inBand.1 inBand.2
      -- From PQ no upgrade follows the slot.
      have kept : effectiveAt last i = effectiveAt ⟨middle.fork, next⟩ i := by
        by_cases early : middle.fork < .pq
        · obtain ⟨a, read, life⟩ :=
            (registryLifecycle_advanceSlot early advanced).validators i w located
          exact balanceDrift_upgrades_active upgraded i a read
            (by rw [life.activationEpoch (assigned early)]; exact assigned early)
            (fun heze reach due => Run.not_reserveOn_last unmerged advanced heze reach due)
        · rw [processUpgrades_eq_of_pq (forked := ⟨middle.fork, next⟩) (Nat.le_of_not_lt early)
            upgraded]
      rw [kept]
      exact updated.trans prior

/-- An effective balance stays at its value at `x` while the balance stays in its bands.

The bands reach the downward threshold below that value and the upward threshold above it.

The balance path holds every state where an update of the effective balances reads the balance.

From PQ the validator may instead be in the reserve at some state of the run.

There the pending consolidations can raise it. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_eq_of_balanceBand
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (holds : Invariant x.state)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator at `x` has an activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- At every state of the balance path, the balance lies within the bands around `x`'s value.
    (band : ∀ p ∈ tail.balancePath,
      effectiveAt x i ≤ actualBalanceAt p i + preset.downwardBand ∧
        actualBalanceAt p i ≤ effectiveAt x i + preset.upwardBand) :
    effectiveAt y i = effectiveAt x i ∨ tail.ReserveOn i := by
  by_cases reserve : tail.ReserveOn i
  · exact .inr reserve
  · exact .inl (effectiveAt_eq_of_balanceBand_outside tail i v found
      (tail.outsideAll_of_invariant holds i) reserve activated band)

/-- Before PQ, an effective balance stays at its value at `x` while its balance stays in bands. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_eq_of_balanceBand_of_lt
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (band : ∀ p ∈ tail.balancePath,
      effectiveAt x i ≤ actualBalanceAt p i + preset.downwardBand ∧
        actualBalanceAt p i ≤ effectiveAt x i + preset.upwardBand)
    (early : y.fork < .pq) :
    effectiveAt y i = effectiveAt x i :=
  effectiveAt_eq_of_balanceBand_outside tail i v found (tail.outsideAll_of_lt early i)
    (tail.not_reserveOn_of_lt early i) activated band

/-- The validator at position `i` of a state has a cap above a reference. -/
private abbrev CapAbove (reference : Nat) (p : ForkedBeaconState preset) (i : Nat) : Prop :=
  ∃ w, p.state.validators.data[i]? = some w ∧
    reference < (withdrawalMaxEffectiveBalance preset p.fork w).toNat

private theorem balanceDrift_escape_update {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i reference : Nat)
    (aligned : reference % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (previous : reference ≤ effectiveAt ⟨f, s⟩ i)
    (cap : ∀ w, t.validators.data[i]? = some w →
      reference ≤ (withdrawalMaxEffectiveBalance preset f w).toNat)
    (fall : actualBalanceAt ⟨f, s⟩ i + preset.downwardBand < effectiveAt ⟨f, s⟩ i →
      reference ≤ actualBalanceAt ⟨f, s⟩ i) :
    reference ≤ effectiveAt ⟨f, t⟩ i ∧ (reference < effectiveAt ⟨f, t⟩ i →
      reference < effectiveAt ⟨f, s⟩ i ∨
        (reference + preset.upwardBand < actualBalanceAt ⟨f, s⟩ i ∧
          CapAbove reference ⟨f, t⟩ i)) := by
  rcases found : s.validators.data[i]? with _ | v
  -- Past the registry, both effective balances read as zero.
  · have size := (sameSizes_processEffectiveBalanceUpdates ok).1
    have outside : t.validators.data[i]? = none := by
      rw [Array.getElem?_eq_none_iff] at found ⊢
      omega
    simp only [effectiveAt, found, outside, Option.map_none, Option.getD_none] at previous ⊢
    omega
  · obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned ok found
    obtain ⟨capped', next, capCases, -, read, changed⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq_cap ok found owned
    -- The update keeps the credentials, so the cap after is the cap of the old validator.
    have capped := cap _ read
    change reference ≤ (withdrawalMaxEffectiveBalance preset f v).toNat at capped
    simp only [actualBalanceAt, owned, effectiveAt, found, Option.map_some, Option.getD_some]
      at fall previous ⊢
    simp only [read, Option.map_some, Option.getD_some]
    rcases updatedEffectiveBalance_split changed with ⟨rfl, -, -⟩ | ⟨rfl, outside⟩
    · exact ⟨previous, Or.inl⟩
    · rw [UInt64.toNat_min, Base.Uint64.toNat_sub_mod]
      -- Leaving a band, the balance is at least the reference: it fell from above, or rose.
      have funded : reference ≤ balance.toNat := by
        rcases outside with down | up
        · exact fall down
        · omega
      have rounded : reference ≤ balance.toNat -
          balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
        simpa only [aligned, Nat.sub_zero] using
          Base.rounded_mono preset.EFFECTIVE_BALANCE_INCREMENT.toNat funded
      -- From PQ a frozen cap is the old effective balance, so it cannot rise past it.
      rcases capCases with frozen | largest
      · rw [frozen]
        exact ⟨Nat.le_min.mpr ⟨rounded, previous⟩,
          fun above => Or.inl (Nat.lt_of_lt_of_le above (Nat.min_le_right _ _))⟩
      rw [largest]
      refine ⟨Nat.le_min.mpr ⟨rounded, capped⟩, fun above => ?_⟩
      rcases outside with down | up
      · exact Or.inl (by omega)
      · -- A rise above the reference needs a cap above it.
        have under := Nat.lt_of_lt_of_le above (Nat.min_le_right _ _)
        exact Or.inr ⟨by omega, _, read, under⟩

private theorem balanceDrift_escape_epoch {f : Fork} {s t : BeaconState preset f}
    (ok : processEpoch config checks s = .ok t) (i reference : Nat) (v : Validator)
    (found : s.validators.data[i]? = some v) (outside : OutsideReserve s i)
    (aligned : reference % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (previous : reference ≤ effectiveAt ⟨f, s⟩ i)
    (cap : reference ≤ capAt ⟨f, t⟩ i)
    (fall : actualBalanceAt ⟨f, t⟩ i + preset.downwardBand < effectiveAt ⟨f, s⟩ i →
      reference ≤ actualBalanceAt ⟨f, t⟩ i) :
    reference ≤ effectiveAt ⟨f, t⟩ i ∧ (reference < effectiveAt ⟨f, t⟩ i →
      reference < effectiveAt ⟨f, s⟩ i ∨
        (reference + preset.upwardBand < actualBalanceAt ⟨f, t⟩ i ∧
          CapAbove reference ⟨f, t⟩ i)) := by
  obtain ⟨before, after, same, updated, validators, balances⟩ :=
    balanceDrift_epoch_outside ok i (Array.getElem?_eq_some_iff.mp found).1 outside
  -- The cap after the update is the cap at `t`, which is above the reference.
  have capAfter : ∀ z, after.validators.data[i]? = some z →
      reference ≤ (withdrawalMaxEffectiveBalance preset f z).toNat := by
    intro z read
    rw [← validators] at read
    simpa [capAt, read] using cap
  have funded : actualBalanceAt ⟨f, t⟩ i = actualBalanceAt ⟨f, before⟩ i := by
    simp only [actualBalanceAt, balances]
  have effective : effectiveAt ⟨f, t⟩ i = effectiveAt ⟨f, after⟩ i := by
    simp only [effectiveAt, validators]
  have bound := balanceDrift_escape_update updated i reference aligned (same ▸ previous) capAfter
    (by rw [same, ← funded]; exact fall)
  rw [effective, funded, ← same]
  refine ⟨bound.1, fun above => (bound.2 above).imp_right fun ⟨peak, z, read, under⟩ =>
    ⟨peak, z, ?_, under⟩⟩
  simpa only [validators] using read

private theorem balanceDrift_escape_slot {f : Fork} {s t : BeaconState preset f}
    (ok : advanceSlot config checks s = .ok t) (i reference : Nat) (v : Validator)
    (found : s.validators.data[i]? = some v) (outside : OutsideReserve s i)
    (aligned : reference % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (previous : reference ≤ effectiveAt ⟨f, s⟩ i)
    (cap : reference ≤ capAt ⟨f, t⟩ i)
    (fall : actualBalanceAt ⟨f, t⟩ i + preset.downwardBand < effectiveAt ⟨f, s⟩ i →
      reference ≤ actualBalanceAt ⟨f, t⟩ i) :
    reference ≤ effectiveAt ⟨f, t⟩ i ∧ (reference < effectiveAt ⟨f, t⟩ i →
      reference < effectiveAt ⟨f, s⟩ i ∨
        (reference + preset.upwardBand < actualBalanceAt ⟨f, t⟩ i ∧
          CapAbove reference ⟨f, t⟩ i)) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have advance := run.epochedOk
  have outside := outside.processSlot run.cachedOk
  rw [cachedEq] at advance outside
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := epochIfLast_cases advance
  · exact balanceDrift_escape_epoch advance i reference v found outside aligned previous cap fall
  · rw [AdvanceSlotRun.result, same]
    exact ⟨previous, Or.inl⟩

private theorem balanceDrift_escape_run {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (outside : tail.OutsideAll i) (unmerged : ¬ tail.ReserveOn i)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (aligned : effectiveAt x i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (capped : ∀ p ∈ tail.balancePath, effectiveAt x i ≤ capAt p i)
    (low : ∀ p ∈ tail.balancePath, effectiveAt x i ≤ actualBalanceAt p i + preset.downwardBand)
    (escape : ∀ p q, [p, q].Sublist tail.balancePath →
      effectiveAt x i + preset.upwardBand < actualBalanceAt p i →
      CapAbove (effectiveAt x i) p i → effectiveAt x i ≤ actualBalanceAt q i) :
    effectiveAt x i ≤ effectiveAt y i ∧ (effectiveAt x i < effectiveAt y i →
      ∃ p ∈ tail.balancePath, effectiveAt x i + preset.upwardBand < actualBalanceAt p i ∧
        CapAbove (effectiveAt x i) p i) := by
  induction tail with
  | nil => exact ⟨Nat.le_refl _, fun above => absurd above (Nat.lt_irrefl _)⟩
  | @snoc middle last pre step ih =>
    have inside := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1
      (registryGrows_of_chainSteps pre.chainSteps)
    obtain ⟨w, located⟩ : ∃ w, middle.state.validators.data[i]? = some w :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    -- Before PQ the run keeps the activation.
    have assigned (early : middle.fork < .pq) : w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
      obtain ⟨u, read, lifecycle⟩ := (pre.registryLifecycle early).validators i v found
      rw [located, Option.some.injEq] at read
      subst read
      rwa [lifecycle.activationEpoch activated]
    have prior := ih outside.pre (Run.not_reserveOn_pre unmerged)
      (fun p member => capped p (List.mem_append_left _ member))
      (fun p member => low p (List.mem_append_left _ member))
      fun p q sub => escape p q (sub.trans (List.sublist_append_left _ _))
    cases step with
    | @block fork before after engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      rw [effectiveKept_processBlock run.processedOk i
        (Array.getElem?_eq_some_iff.mp located).1]
      refine ⟨prior.1, fun above => ?_⟩
      obtain ⟨p, member, peak, capped⟩ := prior.2 above
      exact ⟨p, List.mem_append_left _ member, peak, capped⟩
    | slot ok =>
      obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
      have inPath : (⟨middle.fork, next⟩ : ForkedBeaconState preset) ∈
          (Step.slot (config := config) (checks := checks) ok).balancePath := by
        simp [Step.balancePath, advanced, Except.toOption]
      -- A fall out of the downward band reaches the reference only after a rise above it.
      have fall : actualBalanceAt ⟨middle.fork, next⟩ i + preset.downwardBand <
          effectiveAt middle i → effectiveAt x i ≤ actualBalanceAt ⟨middle.fork, next⟩ i := by
        intro dropped
        by_cases above : effectiveAt x i < effectiveAt middle i
        · obtain ⟨p, member, peak, capped⟩ := prior.2 above
          exact escape p _ (List.Sublist.append (List.singleton_sublist.mpr member)
            (List.singleton_sublist.mpr inPath)) peak capped
        · have floor := low _ (List.mem_append_right _ inPath)
          omega
      have updated := balanceDrift_escape_slot advanced i (effectiveAt x i) w located
        outside.last aligned prior.1 (capped _ (List.mem_append_right _ inPath)) fall
      -- From PQ no upgrade follows the slot.
      have kept : effectiveAt last i = effectiveAt ⟨middle.fork, next⟩ i := by
        by_cases early : middle.fork < .pq
        · obtain ⟨a, read, life⟩ :=
            (registryLifecycle_advanceSlot early advanced).validators i w located
          exact balanceDrift_upgrades_active upgraded i a read
            (by rw [life.activationEpoch (assigned early)]; exact assigned early)
            (fun heze reach due => Run.not_reserveOn_last unmerged advanced heze reach due)
        · rw [processUpgrades_eq_of_pq (forked := ⟨middle.fork, next⟩) (Nat.le_of_not_lt early)
            upgraded]
      rw [kept]
      refine ⟨updated.1, fun above => ?_⟩
      rcases updated.2 above with earlier | ⟨peak, capped⟩
      · obtain ⟨p, member, rest⟩ := prior.2 earlier
        exact ⟨p, List.mem_append_left _ member, rest⟩
      · exact ⟨_, List.mem_append_right _ inPath, peak, capped⟩

/-- An effective balance keeps at least its value at `x`, at every fork, unless it falls.

It falls only past the downward threshold, or after a rise above the upward threshold.

The balance path holds every state where an update of the effective balances reads the balance.

From PQ the validator may instead be in the reserve at some state of the run.

There the pending consolidations can raise it, and a later update can round it below its value.

From PQ a cap on the path may also be below its value. In a constructed state, the update lowers
the effective balance to a stored maximum below it
(`review/pq-unit3-receiver/FloorCapControl.lean`); whether a reachable run does is open. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_ge_of_noEscape
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (holds : Invariant x.state)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator at `x` has an activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The effective balance at `x` is a whole number of increments.
    (aligned : effectiveAt x i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- At every state of the balance path, the balance is within the downward band.
    (low : ∀ p ∈ tail.balancePath, effectiveAt x i ≤ actualBalanceAt p i + preset.downwardBand)
    -- Take a state with a balance above the upward threshold and a cap above the value at `x`.
    --
    -- At every later state of the path, the balance stays at or above that value.
    (escape : ∀ p q, [p, q].Sublist tail.balancePath →
      effectiveAt x i + preset.upwardBand < actualBalanceAt p i →
      (∃ w, p.state.validators.data[i]? = some w ∧
        effectiveAt x i < (withdrawalMaxEffectiveBalance preset p.fork w).toNat) →
      effectiveAt x i ≤ actualBalanceAt q i) :
    effectiveAt x i ≤ effectiveAt y i ∨ tail.ReserveOn i ∨
      ∃ p ∈ tail.balancePath, capAt p i < effectiveAt x i := by
  by_cases reserve : tail.ReserveOn i
  · exact .inr (.inl reserve)
  by_cases capped : ∀ p ∈ tail.balancePath, effectiveAt x i ≤ capAt p i
  · exact .inl (balanceDrift_escape_run tail i v found (tail.outsideAll_of_invariant holds i)
      reserve activated aligned capped low escape).1
  · push Not at capped
    exact .inr (.inr capped)

/-- Before PQ, an effective balance keeps at least its value at `x` unless it falls. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_ge_of_noEscape_of_lt
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (caps : CapOrder preset)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (aligned : effectiveAt x i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (cap : effectiveAt x i ≤ (withdrawalMaxEffectiveBalance preset x.fork v).toNat)
    (low : ∀ p ∈ tail.balancePath, effectiveAt x i ≤ actualBalanceAt p i + preset.downwardBand)
    (escape : ∀ p q, [p, q].Sublist tail.balancePath →
      effectiveAt x i + preset.upwardBand < actualBalanceAt p i →
      (∃ w, p.state.validators.data[i]? = some w ∧
        effectiveAt x i < (withdrawalMaxEffectiveBalance preset p.fork w).toNat) →
      effectiveAt x i ≤ actualBalanceAt q i)
    (early : y.fork < .pq) :
    effectiveAt x i ≤ effectiveAt y i :=
  (balanceDrift_escape_run tail i v found (tail.outsideAll_of_lt early i)
    (tail.not_reserveOn_of_lt early i) activated aligned
    (fun p member => cap.trans (tail.capAt_balancePath_of_lt_pq caps early found p member))
    low escape).1

private theorem effective_gain_outside {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (present : i < x.state.validators.data.size) (outside : tail.OutsideAll i) :
    effectiveAt y i - effectiveAt x i ≤
      (actualBalanceAt x i - effectiveAt x i) + pathCredits i tail.balancePath := by
  have bound := balanceDrift_gain tail i present outside
  omega

/-- An effective-balance gain is at most the initial excess balance and the credits.

From PQ the state must satisfy the invariant; the PQ merge raises a target at most to its balance.
-/
theorem effective_gain_from_balance {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (holds : Invariant x.state)
    (i : Nat) (present : i < x.state.validators.data.size) :
    effectiveAt y i - effectiveAt x i ≤
      (actualBalanceAt x i - effectiveAt x i) + pathCredits i tail.balancePath :=
  effective_gain_outside tail i present (tail.outsideAll_of_invariant holds i)

/-- Before PQ, an effective-balance gain is at most the initial excess balance and the credits. -/
theorem effective_gain_from_balance_of_lt {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (i : Nat) (present : i < x.state.validators.data.size) (early : y.fork < .pq) :
    effectiveAt y i - effectiveAt x i ≤
      (actualBalanceAt x i - effectiveAt x i) + pathCredits i tail.balancePath :=
  effective_gain_outside tail i present (tail.outsideAll_of_lt early i)

private def AdmissionFunded {f : Fork} (n : Nat) (s : BeaconState preset f) : Prop :=
  ∀ i, n ≤ i → effectiveAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, s⟩ i

private theorem admissionFunded_empty {f : Fork} (s : BeaconState preset f) :
    AdmissionFunded s.validators.data.size s := by
  intro i large
  simp [effectiveAt, Array.getElem?_eq_none large]

private theorem admissionFunded_increase {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {index amount : UInt64} (holds : AdmissionFunded n s)
    (ok : increaseBalance s index amount = .ok t) : AdmissionFunded n t := by
  intro i large
  have prior := holds i large
  have validators := increaseBalance_validators ok
  simp only [effectiveAt, validators] at *
  cases found : s.balances.data[i]? with
  | none =>
    have zero : actualBalanceAt ⟨f, s⟩ i = 0 := by simp [actualBalanceAt, found]
    rw [zero] at prior
    exact prior.trans (Nat.zero_le _)
  | some balance =>
    obtain ⟨now, located, value⟩ := balance_increaseBalance ok found
    simp only [actualBalanceAt, found, located, Option.map_some, Option.getD_some] at *
    omega

private theorem admissionFunded_decrease {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {index amount : UInt64} (holds : AdmissionFunded n s)
    (old : index.toNat < n) (ok : decreaseBalance s index amount = .ok t) :
    AdmissionFunded n t := by
  intro i large
  have prior := holds i large
  have validators := decreaseBalance_validators ok
  simp only [effectiveAt, validators] at *
  cases found : s.balances.data[i]? with
  | none =>
    have zero : actualBalanceAt ⟨f, s⟩ i = 0 := by simp [actualBalanceAt, found]
    rw [zero] at prior
    exact prior.trans (Nat.zero_le _)
  | some balance =>
    obtain ⟨now, located, value⟩ := balance_decreaseBalance ok found
    have different : index.toNat ≠ i := by omega
    simpa only [actualBalanceAt, found, located, Option.map_some, Option.getD_some,
      value, ite_eq_right different] using prior

private theorem admissionFunded_syncRewards {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {reward proposerReward : Gwei} {proposer : Except AccessorError ValidatorIndex}
    {members : List (ValidatorIndex × Bool)} (holds : AdmissionFunded n s)
    (old : ∀ member ∈ members, member.1.toNat < n)
    (ok : members.foldlM (applySyncReward reward proposerReward proposer) s = .ok t) :
    AdmissionFunded n t := by
  induction members generalizing s with
  | nil => cases ok; exact holds
  | cons member rest ih =>
    obtain ⟨middle, stepped, folded⟩ := bind_ok_iff.mp ok
    apply ih (s := middle) ?_ (fun item mem => old item (List.mem_cons_of_mem _ mem)) folded
    cases signed : member.2
    · exact admissionFunded_decrease holds (old member (List.mem_cons_self))
        ((applySyncReward_ok_iff_of_unsigned signed).mp stepped)
    · obtain ⟨run, rfl⟩ := applySyncReward_ok_of_signed signed stepped
      exact admissionFunded_increase (admissionFunded_increase holds run.raisedOk) run.paidOk

private theorem balanceDrift_indexOfPubkey_lt {f : Fork} {s : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {index : ValidatorIndex} {n : Nat}
    (existsOld : ∃ j, j < n ∧ ∃ v, s.validators.data[j]? = some v ∧ v.pubkey = key)
    (ok : validatorIndexOfPubkey s key = .ok index) : index.toNat < n := by
  unfold validatorIndexOfPubkey at ok
  split at ok
  · rename_i position found
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff] at ok
    rw [(Base.Uint64.ofNatChecked_ok_iff.mp ok).2]
    obtain ⟨inside, _, first⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    obtain ⟨j, old, v, located, keyEq⟩ := existsOld
    by_contra large
    have earlier : j < position := by omega
    have different := first j earlier
    have value : s.validators.data[j]'(by omega) = v := by
      exact (Array.getElem?_eq_some_iff.mp located).2
    simp [value, keyEq] at different
  · cases ok

private theorem balanceDrift_old_key {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {key : Cryptography.Bls.BLSPubkey}
    (kept : validatorKeys s <+: validatorKeys t) (member : key ∈ validatorKeys s) :
    ∃ j, j < s.validators.data.size ∧ ∃ v,
      t.validators.data[j]? = some v ∧ v.pubkey = key := by
  obtain ⟨j, inside, value⟩ := List.mem_iff_getElem.mp member
  have later := (List.prefix_iff_getElem?.mp kept) j inside
  rw [value] at later
  simp only [validatorKeys, List.getElem?_map, Array.getElem?_toList] at later
  cases found : t.validators.data[j]? with
  | none => simp [found] at later
  | some v =>
    exact ⟨j, by simpa [validatorKeys] using inside, v, found, by simpa [found] using later⟩

private theorem admissionFunded_sync {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {altair : .altair ≤ f ∧ f < .pq} {aggregate : SyncAggregate preset}
    (holds : AdmissionFunded n s)
    (old : ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toArray,
      ∀ index, validatorIndexOfPubkey s key = .ok index → index.toNat < n)
    (ok : processSyncAggregate config checks s altair aggregate = .ok t) :
    AdmissionFunded n t := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok ok
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  apply admissionFunded_syncRewards holds ?_ folded
  intro member mem
  have memberIn := Array.mem_toList_iff.mp mem
  obtain ⟨key, keyIn, indexed⟩ := array_mapM_ok_mem run.membersOk member.1
    (Array.of_mem_zip memberIn).1
  exact old key keyIn member.1 indexed

private theorem admissionFunded_add {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (holds : AdmissionFunded n s) (matched : BalancesMatch s)
    (ok : addValidatorToRegistry s key credentials amount = .ok t) : AdmissionFunded n t := by
  obtain ⟨validators, balances⟩ := addValidatorToRegistry_push ok matched
  change s.balances.data.size = s.validators.data.size at matched
  intro i large
  by_cases same : s.validators.data.size = i
  · subst i
    have rounded : amount % preset.EFFECTIVE_BALANCE_INCREMENT ≤ amount :=
      Base.Uint64.mod_le _ _
    simp only [effectiveAt, actualBalanceAt, validators, balances,
      Array.getElem?_push, matched,
      ↓reduceIte, Option.map_some, Option.getD_some,
      getValidatorFromDeposit, UInt64.toNat_min,
      UInt64.toNat_sub_of_le _ _ rounded]
    omega
  · simpa only [effectiveAt, actualBalanceAt, validators, balances,
      Array.getElem?_push, matched, Ne.symm same, ↓reduceIte] using holds i large

private theorem admissionFunded_deposit {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {deposit : PendingDeposit} (holds : AdmissionFunded n s)
    (matched : BalancesMatch s)
    (ok : applyPendingDeposit config checks s deposit = .ok t) : AdmissionFunded n t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, ok⟩ | ⟨-, added, add, rest⟩
  · exact holds
  · exact admissionFunded_increase holds ok
  -- A registration of PQ data writes neither the registry nor the balances.
  · have funded := admissionFunded_add holds matched add
    rcases rest with rfl | ⟨_, _, -, rfl⟩ | ⟨index, validator, _, -, -, read, -, written⟩
    · exact funded
    · exact funded
    -- From PQ the exit at once writes only the exit and withdrawable epochs of the new validator.
    · obtain ⟨inside, rfl⟩ := setValidator_ok written
      have found := getValidator_eq_ok_iff.mp read
      intro i large
      have prior := funded i large
      by_cases same : i = index.toNat
      · subst same
        simpa [effectiveAt, actualBalanceAt, BeaconState.putValidator,
          Serialization.Ssz.RootedForkList.data_set, found] using prior
      · simpa [effectiveAt, actualBalanceAt, BeaconState.putValidator,
          Serialization.Ssz.RootedForkList.data_set, Ne.symm same] using prior

private theorem admissionFunded_applyDeposit {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {key : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature} (holds : AdmissionFunded n s)
    (matched : BalancesMatch s)
    (ok : applyDeposit config checks s key credentials amount signature = .ok t) :
    AdmissionFunded n t := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
  · exact holds
  · exact holds
  · simpa only [AdmissionFunded, effectiveAt, actualBalanceAt] using
      admissionFunded_add holds matched added
  · exact admissionFunded_deposit holds matched ok

private theorem admissionFunded_processDeposit {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {before : f < .hegota} {deposit : Deposit}
    (holds : AdmissionFunded n s) (matched : BalancesMatch s)
    (ok : processDeposit config checks before s deposit = .ok t) : AdmissionFunded n t := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact admissionFunded_applyDeposit
    (s := { s with eth1DepositIndex := fun _ => next }) holds matched credited

private theorem admissionFunded_kept {f : Fork} {s t : BeaconState preset f}
    {n : Nat} (holds : AdmissionFunded n s) (kept : EffectiveKept s t)
    (size : t.validators.data.size = s.validators.data.size)
    (balances : t.balances = s.balances) : AdmissionFunded n t := by
  intro i large
  by_cases inside : i < s.validators.data.size
  · rw [kept i inside]
    simpa only [actualBalanceAt, balances] using holds i large
  · have absent : t.validators.data[i]? = none := by
      apply Array.getElem?_eq_none; omega
    simp [effectiveAt, absent]

private theorem admissionFunded_exit {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {index : ValidatorIndex} (holds : AdmissionFunded n s)
    (ok : initiateValidatorExit config s index = .ok t) : AdmissionFunded n t := by
  have balances : t.balances = s.balances := by
    obtain ⟨_, _, unchanged | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
    · rw [unchanged.2]
    · obtain ⟨_, rfl⟩ := setValidator_ok set
      exact (exitQueue_validators_removed queue).2
  exact admissionFunded_kept holds (effectiveKept_exit ok) (sameSizes_initiateValidatorExit ok).1
    balances

private theorem admissionFunded_blsChange {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {signed : SignedBLSToExecutionChange} (holds : AdmissionFunded n s)
    (ok : processBlsToExecutionChange config checks s signed = .ok t) : AdmissionFunded n t := by
  have balances : t.balances = s.balances := by
    rw [processBlsToExecutionChange_frame ok]
  exact admissionFunded_kept holds (effectiveKept_blsChange ok)
    (sameSizes_processBlsToExecutionChange ok).1 balances

private theorem admissionFunded_partial {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} {index : ValidatorIndex} {v : Validator}
    {amount owed : Gwei} (holds : AdmissionFunded n s)
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    AdmissionFunded n t := by
  obtain ⟨validators, balances, _⟩ := requestPartialWithdrawal_kept ok
  simpa only [AdmissionFunded, effectiveAt, actualBalanceAt, validators, balances] using holds

private theorem admissionFunded_withdrawalRequest {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} {request : WithdrawalRequest} (_beforePq : f < .pq)
    (holds : AdmissionFunded n s)
    (ok : processWithdrawalRequest config s electra request = .ok t) : AdmissionFunded n t := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact holds
  · exact admissionFunded_exit holds exited
  · exact admissionFunded_partial holds withdrawn

private theorem admissionFunded_compounding {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} {index : ValidatorIndex}
    (holds : AdmissionFunded n s) (old : index.toNat < n)
    (ok : switchToCompoundingValidator s electra index = .ok t) : AdmissionFunded n t := by
  have size := (switchToCompoundingValidator_compounding ok).1.1
  have kept := effectiveKept_compounding ok
  have balances : ∀ i, n ≤ i → t.balances.data[i]? = s.balances.data[i]? := by
    rcases switchToCompoundingValidator_run_or_credentials ok with
        ⟨run, after⟩ | ⟨rv, rc, rRead, rWrite⟩
    case inr =>
      obtain ⟨_, switched⟩ := setValidator_ok rWrite
      intro i _
      rw [switched]
      rfl
    obtain ⟨queue, queued⟩ := queueExcessActiveBalance_steps run.queuedOk
    obtain ⟨_, switched⟩ := setValidator_ok run.switchedOk
    -- The new credentials keep the balances.
    have same : run.switched.balances = s.balances := by
      rw [switched]
      rfl
    intro i large
    have different : i ≠ index.toNat := by omega
    rw [after.trans queued, queue.getElem?_balances_result, same]
    simp [different]
  intro i large
  by_cases inside : i < s.validators.data.size
  · rw [kept i inside]
    simpa only [actualBalanceAt, balances i large] using holds i large
  · have absent : t.validators.data[i]? = none := by
      apply Array.getElem?_eq_none; omega
    simp [effectiveAt, absent]

private theorem admissionFunded_consolidate {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} {sourceIndex targetIndex : ValidatorIndex}
    {source : Validator} (holds : AdmissionFunded n s)
    (found : s.validators.data[sourceIndex.toNat]? = some source)
    (ok : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    AdmissionFunded n t :=
  admissionFunded_kept holds (effectiveKept_consolidate found ok)
    (sameSizes_queueConsolidation ok).1 (queueConsolidation_balances ok)

private theorem admissionFunded_consolidationRequest {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} {request : ConsolidationRequest}
    (holds : AdmissionFunded n s)
    (pending : ∀ i v, n ≤ i → s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH)
    (ok : processConsolidationRequest config s electra request = .ok t) : AdmissionFunded n t := by
  rcases consolidationRequest_cases ok with rfl | ⟨index, validator, switch, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact holds
  · -- A validator from the index `n` on is not active, so it cannot pass the switch check.
    refine admissionFunded_compounding holds (Nat.lt_of_not_le fun large => ?_) switched
    have epochs := pending index.toNat validator large switch.found
    have inactive : isActiveValidator validator (getCurrentEpoch s) = false := by
      simp only [isActiveValidator, epochs.1, epochs.2, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      by_cases h : FAR_FUTURE_EPOCH ≤ getCurrentEpoch s
      · exact Or.inr (UInt64.not_lt.mpr h)
      · exact Or.inl h
    have valid := switch.valid
    simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true] at valid
    have active : isActiveValidator validator (getCurrentEpoch s) = true := by
      simpa only [isActiveValidatorAtFork_eq] using valid.1.2
    rw [inactive] at active
    cases active
  · exact admissionFunded_consolidate holds accepted.sourceAt queued

private theorem admissionFunded_requests {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {body : BeaconBlockBody preset f} {electra : .pectra ≤ f ∧ f < .glamsterdam}
    (holds : AdmissionFunded n s)
    (pending : ∀ i v, n ≤ i → s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH)
    (ok : processExecutionRequests config s body electra = .ok t) : AdmissionFunded n t := by
  -- Execution requests in the block body end at Gloas, before PQ.
  have beforePq : f < .pq := Nat.lt_of_lt_of_le electra.2 (by decide)
  let Funded (a : BeaconState preset f) : Prop := AdmissionFunded n a ∧
    ∀ i v, n ≤ i → a.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH
  have preserved : Funded s → Funded t :=
    processExecutionRequests_step_of (fun a b => Funded a → Funded b) (fun _ prior => prior)
      (fun one two prior => two (one prior))
      (fun ok prior => by
        obtain ⟨validators, balances⟩ := processDepositRequest_registry_balances ok
        exact ⟨by simpa only [AdmissionFunded, effectiveAt, actualBalanceAt, validators, balances]
            using prior.1,
          by simpa only [validators] using prior.2⟩)
      (fun ok prior => ⟨admissionFunded_withdrawalRequest beforePq prior.1 ok,
        processWithdrawalRequest_epochs_unassigned beforePq ok prior.2⟩)
      (fun ok prior => ⟨admissionFunded_consolidationRequest prior.1 prior.2 ok,
        processConsolidationRequest_epochs_unassigned ok prior.2⟩) ok
  exact (preserved ⟨holds, pending⟩).1

private theorem balanceDrift_unassigned_before {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h} {n : Nat}
    -- Each validator keeps an activation or exit epoch once it is assigned.
    (kept : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w : Validator, t.validators.data[i]? = some w ∧
        (v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch = v.activationEpoch) ∧
        (v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch = v.exitEpoch))
    (pending : ∀ i v, n ≤ i → t.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH) :
    ∀ i v, n ≤ i → s.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH := by
  intro i v large found
  obtain ⟨w, located, activation, exit⟩ := kept i v found
  have epochs := pending i w large located
  constructor
  · by_contra assigned
    exact assigned ((activation assigned).symm.trans epochs.1)
  · by_contra assigned
    exact assigned ((exit assigned).symm.trans epochs.2)

/-- A registry lifecycle keeps each assigned activation and exit epoch. -/
private theorem RegistryLifecycle.assignmentsKept {f h : Fork}
    {s : BeaconState preset f} {t : BeaconState preset h} (lifecycle : RegistryLifecycle s t) :
    ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w : Validator, t.validators.data[i]? = some w ∧
        (v.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch = v.activationEpoch) ∧
        (v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch = v.exitEpoch) := fun i v found =>
  let ⟨w, located, life⟩ := lifecycle.validators i v found
  ⟨w, located, life.activationEpoch, life.exitEpoch⟩

/-- Block operations fund every validator that they admit, from its deposit.

The three folds before the deposits keep the registry size, so no entry needs funding there.

After them each step funds new entries if the entries of its end state are still unassigned.

The end state of the operations has all new entries unassigned. -/
private theorem admissionFunded_operations {f : Fork} {s t : BeaconState preset f}
    {body : BeaconBlockBody preset f} {parentSlot : Slot}
    (matched : BalancesMatch s)
    (ok : processOperations config checks s body parentSlot = .ok t) :
    AdmissionFunded s.validators.data.size t := by
  let n := s.validators.data.size
  let Pending (a : BeaconState preset f) : Prop := ∀ i v, n ≤ i → a.validators.data[i]? = some v →
    v.activationEpoch = FAR_FUTURE_EPOCH ∧ v.exitEpoch = FAR_FUTURE_EPOCH
  let Funds (a b : BeaconState preset f) : Prop := RegistryLifecycle a b ∧
    (Pending b → AdmissionFunded n a → BalancesMatch a → AdmissionFunded n b ∧ BalancesMatch b)
  have refl (a : BeaconState preset f) : Funds a a := ⟨.refl a, fun _ funded m => ⟨funded, m⟩⟩
  have trans {a b c : BeaconState preset f} (one : Funds a b) (two : Funds b c) : Funds a c :=
    ⟨one.1.trans two.1, fun pending funded m =>
      have middle := one.2 (balanceDrift_unassigned_before two.1.assignmentsKept pending) funded m
      two.2 pending middle.1 middle.2⟩
  obtain ⟨attested, before, rest⟩ :=
    processOperations_parts_of SameSizes Funds SameSizes.refl (fun one two => one.trans two)
      (fun ok => sameSizes_processProposerSlashing ok)
      (fun ok => sameSizes_processAttesterSlashing ok)
      (fun ok => sameSizes_processAttestation ok)
      refl trans
      (fun deposited => ⟨registryLifecycle_processDeposit deposited, fun _ funded m =>
        ⟨admissionFunded_processDeposit funded m deposited,
          balancesMatch_processDeposit deposited m⟩⟩)
      (fun exited => ⟨registryLifecycle_processVoluntaryExit exited, fun _ funded m =>
        ⟨admissionFunded_exit funded (processVoluntaryExit_initiates exited),
          balancesMatch_of_sameSizes (sameSizes_processVoluntaryExit exited) m⟩⟩)
      (fun changed => ⟨registryLifecycle_processBlsToExecutionChange changed, fun _ funded m =>
        ⟨admissionFunded_blsChange funded changed,
          balancesMatch_of_sameSizes (sameSizes_processBlsToExecutionChange changed) m⟩⟩)
      (fun requested => ⟨registryLifecycle_processExecutionRequests requested,
        fun pending funded m => ⟨admissionFunded_requests funded (balanceDrift_unassigned_before
          (registryLifecycle_processExecutionRequests requested).assignmentsKept pending) requested,
          (frame_processExecutionRequests requested).toFrame.balancesMatch m⟩⟩) ok
  have initial : AdmissionFunded n attested := by
    change AdmissionFunded s.validators.data.size attested
    rw [← before.1]
    exact admissionFunded_empty _
  exact (rest.2 (processOperations_new_validator_epochs_unassigned ok) initial
    (balancesMatch_of_sameSizes before matched)).1

/-- A block funds every validator that it admits.

The steps before the operations keep the size of the registry and the keys.

They also keep the current sync committee.

The sync aggregate then pays only validators whose keys were in the registry before the block. -/
private theorem admissionFunded_block {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (matched : BalancesMatch s)
    (keys : ∀ altair : .altair ≤ f ∧ f < .pq,
      ∀ key ∈ (s.currentSyncCommittee altair).value.pubkeys.toList, key ∈ validatorKeys s)
    (ok : processBlock config checks engine s block = .ok t) :
    AdmissionFunded s.validators.data.size t := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  have head (altair : .altair ≤ f ∧ f < .pq) :
      input.currentSyncCommittee altair = s.currentSyncCommittee altair :=
    OperationsInput.step_of (fun a b : BeaconState preset f =>
        b.currentSyncCommittee altair = a.currentSyncCommittee altair) (fun _ => rfl)
      (fun one two => two.trans one)
      (fun _ paid => processParentExecutionPayload_currentSyncCommittee altair paid)
      (fun headed => by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed; rfl)
      (fun _ executed => processBlockExecution_currentSyncCommittee altair executed)
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        rfl)
      (fun _ voted => by obtain ⟨_, _, rest⟩ := processEth1Data_eq voted; rw [← rest])
      started
  have frame := frame_operationsInput started
  have funded := admissionFunded_operations (frame.balancesMatch matched) operated
  rw [started.validators_size_eq] at funded
  split at synced
  · rename_i altair
    apply admissionFunded_sync funded ?_ synced
    intro key member index indexed
    apply balanceDrift_indexOfPubkey_lt ?_ indexed
    apply balanceDrift_old_key
      (frame.pubkeysPrefix.trans (frame_processOperations operated).pubkeysPrefix)
    apply keys altair key
    have same : last.currentSyncCommittee altair = s.currentSyncCommittee altair := by
      rw [processOperations_currentSyncCommittee altair operated, head altair]
    simpa only [same, Vector.toList_toArray] using (Array.mem_toList_iff.mpr member)
  · cases synced
    exact funded

private theorem admissionFunded_pendingDeposits {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} (holds : AdmissionFunded n s)
    (matched : BalancesMatch s)
    (ok : processPendingDeposits config checks s electra = .ok t) : AdmissionFunded n t := by
  -- Each deposit keeps the balances matched, which the next deposit needs.
  have funded := processPendingDeposits_of
    (fun a b => AdmissionFunded n a ∧ BalancesMatch a → AdmissionFunded n b ∧ BalancesMatch b)
    (fun _ prior => prior) (fun one two prior => two (one prior))
    (fun credited prior => ⟨admissionFunded_deposit prior.1 prior.2 credited,
      (frame_applyPendingDeposit credited).balancesMatch prior.2⟩) (fun _ _ _ prior => prior) ok
  exact (funded ⟨holds, matched⟩).1

/-- The pending-deposit stage funds every validator that it admits, at every fork. -/
private theorem admissionFunded_pendingDepositsAtFork {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} (holds : AdmissionFunded n s)
    (matched : BalancesMatch s)
    (ok : processPendingDepositsAtFork config checks s electra = .ok t) : AdmissionFunded n t := by
  unfold processPendingDepositsAtFork at ok
  exact admissionFunded_pendingDeposits holds matched ok

private theorem admissionFunded_passConsolidations {f : Fork} {n : Nat} {nextEpoch : Epoch}
    {entries : List PendingConsolidation} {s : BeaconState preset f} {result}
    (holds : AdmissionFunded n s)
    (old : ∀ entry ∈ entries, entry.sourceIndex.toNat < n)
    (ok : passPendingConsolidations nextEpoch s entries = .ok result) :
    AdmissionFunded n result.1 := by
  induction entries generalizing s result with
  | nil => cases ok; exact holds
  | cons entry rest ih =>
    unfold passPendingConsolidations at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · cases ok
    split at ok
    · split at ok
      · cases ok
      rename_i output passed
      cases ok
      exact ih (result := output) holds
        (fun entry mem => old entry (List.mem_cons_of_mem _ mem)) passed
    split at ok
    · cases ok; exact holds
    split at ok
    · cases ok
    split at ok
    · cases ok
    rename_i lowered loweredOk
    split at ok
    · cases ok
    rename_i raised raisedOk
    have lowered := admissionFunded_decrease holds (old entry (List.mem_cons_self))
      (liftAccessor_ok.mp loweredOk)
    split at ok
    · cases ok
    rename_i output passed
    cases ok
    exact ih (result := output) (admissionFunded_increase lowered (liftAccessor_ok.mp raisedOk))
      (fun entry mem => old entry (List.mem_cons_of_mem _ mem)) passed

private theorem admissionFunded_consolidations {f : Fork} {s t : BeaconState preset f}
    {n : Nat} {electra : .pectra ≤ f} (holds : AdmissionFunded n s)
    (old : ∀ entry ∈ (s.pendingConsolidations electra).data.toList,
      entry.sourceIndex.toNat < n)
    (ok : processPendingConsolidations s electra = .ok t) : AdmissionFunded n t := by
  -- The step is one pass over the queue, then a write of the queue only.
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  rename_i next nextOk
  have added := liftAccessor_ok.mp nextOk
  rw [liftArith, mapError_ok_iff, Base.Uint64.addChecked_ok_iff] at added
  obtain rfl := UInt64.toNat_inj.mp (added.2.trans (Base.Uint64.toNat_add_of_lt added.1).symm)
  split at ok
  · cases ok
  rename_i result passed
  cases ok
  exact admissionFunded_passConsolidations holds old passed

/-- Validators admitted by an epoch start with an effective balance funded by their balance.

Before pending deposits the registry, the balances and the consolidation queue keep their sizes.

Pending deposits and consolidations then fund new entries, and later stages keep the funding. -/
private theorem admissionFunded_epoch {f : Fork} {s t : BeaconState preset f}
    (matched : BalancesMatch s) (sources : PendingSources s)
    (ok : processEpoch config checks s = .ok t) :
    AdmissionFunded s.validators.data.size t := by
  have transport {a b : BeaconState preset f} {n : Nat} (funded : AdmissionFunded n a)
      (same : b.validators = a.validators ∧ b.balances = a.balances) : AdmissionFunded n b := by
    intro i large
    simpa only [effectiveAt, actualBalanceAt, same.1, same.2] using funded i large
  obtain ⟨reset, deposited, head, depositedOk, tail⟩ := processEpoch_cut .pendingDeposits ok
  have start : SameSizes s reset ∧ reset.pendingConsolidations = s.pendingConsolidations := by
    refine head.transport
      (fun a b => SameSizes a b ∧ b.pendingConsolidations = a.pendingConsolidations)
      (fun a => ⟨SameSizes.refl a, rfl⟩) (fun one two => ⟨one.1.trans two.1, two.2.trans one.2⟩)
      ?_
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    cases k
    case rewards => exact ⟨processRewardsAndPenalties_sameSizes edge, edge.samePendingQueue nofun⟩
    case registry => exact ⟨sameSizes_processRegistryUpdates edge, edge.samePendingQueue nofun⟩
    case slashings => exact ⟨sameSizes_processSlashings edge, edge.samePendingQueue nofun⟩
    case justification | inactivity | eth1Reset =>
      have kept := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
      exact ⟨⟨congrArg (·.data.size) kept.1, congrArg (·.data.size) kept.2.1⟩, kept.2.2.1⟩
    all_goals exact absurd member (by decide)
  have size := start.1.1
  obtain ⟨settled, consolidated, early, consolidatedOk, tail⟩ :=
    tail.cut_after (last := .pendingConsolidations) (by decide)
  obtain ⟨cleared, paid, late, paidOk, tail⟩ := tail.cut_after (last := .payments) (by decide)
  obtain ⟨ready, balanced, between, balancedOk, tail⟩ :=
    tail.cut_after (last := .effectiveBalances) (by decide)
  -- The stages around the consolidations keep the registry, the balances and the queue.
  have earlySame := EpochTrace.records (by decide) early
  -- The payments follow the consolidations at once.
  have lateSame : cleared = consolidated :=
    late.eq_of_forall_ok_self fun _ member => by simp [EpochStage.stagesBetween,
      EpochStage.stagesAfter, EpochStage.epochStages, EpochStage.prefixStages,
      EpochStage.middleStages, EpochStage.tailStages] at member
  -- Before pending deposits the registry has its old size, so no entry needs funding yet.
  have pending : AdmissionFunded s.validators.data.size consolidated := by
    have depositEdge := EpochStage.action_cases.mp depositedOk
    have depositQueue : deposited.pendingConsolidations = reset.pendingConsolidations :=
      depositEdge.samePendingQueue nofun
    have consolidationEdge := EpochStage.action_cases.mp consolidatedOk
    simp only [EpochStage.Edge] at depositEdge consolidationEdge
    rw [← size]
    by_cases electra : Fork.pectra ≤ f
    · simp only [electra, ↓reduceDIte] at depositEdge consolidationEdge
      have atDeposited := admissionFunded_pendingDepositsAtFork (admissionFunded_empty reset)
        (balancesMatch_of_sameSizes start.1 matched) depositEdge
      apply admissionFunded_consolidations
        (transport atDeposited ⟨earlySame.1, earlySame.2.1⟩) ?_ consolidationEdge
      simpa only [earlySame.2.2.1, depositQueue, start.2, size] using sources electra
    · simp only [electra, ↓reduceDIte] at depositEdge consolidationEdge
      subst depositEdge consolidationEdge
      exact transport (admissionFunded_empty _) ⟨earlySame.1, earlySame.2.1⟩
  have paidEdge := EpochStage.action_cases.mp paidOk
  have atCleared : AdmissionFunded s.validators.data.size cleared := lateSame ▸ pending
  have atPaid := transport atCleared
    ⟨paidEdge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩,
      -- `by decide` reads the list of excluded stages, whatever its length.
      paidEdge.balances_eq (by decide)⟩
  have betweenSame := sameBalancesRegistryScores_between between
  have atReady := transport atPaid ⟨betweenSame.2.1, betweenSame.1⟩
  have updated := EpochStage.action_cases.mp balancedOk
  change processEffectiveBalanceUpdates ready = .ok balanced at updated
  have atBalanced : AdmissionFunded s.validators.data.size balanced := by
    intro i large
    have bound := balanceDrift_update_upper updated i
    simpa only [actualBalanceAt, processEffectiveBalanceUpdates_balances updated] using
      bound.trans (max_le (atReady i large) (Nat.le_refl _))
  exact transport atBalanced (balanceDrift_late tail)

private theorem admissionFunded_slot {f : Fork} {s t : BeaconState preset f}
    (matched : BalancesMatch s) (sources : PendingSources s)
    (ok : advanceSlot config checks s = .ok t) : AdmissionFunded s.validators.data.size t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have advance := run.epochedOk
  rw [cachedEq] at advance
  obtain ⟨_, advance⟩ | ⟨_, same⟩ := epochIfLast_cases advance
  · have funded := admissionFunded_epoch (s := _) (t := run.epoched) (by exact matched)
      (by exact sources) advance
    exact funded
  · rw [AdvanceSlotRun.result, same]
    exact admissionFunded_empty s

private theorem balanceDrift_join_of_admission {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) (i : Nat)
    (newKey : x.state.validators.data.size ≤ i)
    (matched : BalancesMatch x.state)
    (admitted : ∀ {a b : ForkedBeaconState preset}, Run config checks g a →
      (step : Step config checks a b) → a.state.validators.data.size ≤ i →
      max (effectiveAt b i) (actualBalanceAt b i) ≤ pathCredits i step.balancePath)
    (outside : tail.OutsideAll i) :
    max (effectiveAt y i) (actualBalanceAt y i) ≤ pathCredits i tail.balancePath := by
  induction tail with
  | nil =>
    have absent : x.state.balances.data[i]? = none := by
      apply Array.getElem?_eq_none; rw [matched]; exact newKey
    simp [Run.balancePath, pathCredits, effectiveAt, actualBalanceAt, absent,
      Array.getElem?_eq_none newKey]
  | @snoc middle last pre step ih =>
    have prior := ih outside.pre
    have credits : pathCredits i (pre.snoc step).balancePath =
        pathCredits i pre.balancePath + pathCredits i step.balancePath := by
      obtain ⟨initial, path⟩ := Run.balancePath_last pre
      cases step with
      | block engine signed due ok =>
        simp only [Run.balancePath, Step.balancePath, path, List.append_assoc,
          List.cons_append, List.nil_append]
        rw [balanceDrift_credits_append]
        simp [pathCredits]
      | slot ok =>
        obtain ⟨next, advanced, _⟩ := bind_ok_iff.mp ok
        simp only [Run.balancePath, Step.balancePath, advanced, Except.toOption,
          path, List.append_assoc, List.cons_append, List.nil_append]
        rw [balanceDrift_credits_append]
        simp [pathCredits]
    rw [credits]
    by_cases present : i < middle.state.validators.data.size
    · have gained := balanceDrift_gain (.snoc .nil step) i present
        (Run.OutsideAll.suffix (head := pre) (rest := Run.nil.snoc step) outside)
      have single : pathCredits i (Run.snoc Run.nil step).balancePath =
          pathCredits i step.balancePath := by
        cases step with
        | block engine signed due ok => simp [Run.balancePath, Step.balancePath, pathCredits]
        | slot ok =>
          obtain ⟨next, advanced, _⟩ := bind_ok_iff.mp ok
          simp [Run.balancePath, Step.balancePath, advanced, Except.toOption, pathCredits]
      rw [single] at gained
      omega
    · exact (admitted (shared.append pre) step (by omega)).trans (Nat.le_add_left _ _)

private theorem balanceDrift_admission_step {g x y : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (sources : PendingSources x.state) (step : Step config checks x y)
    (i : Nat) (absent : x.state.validators.data.size ≤ i) :
    max (effectiveAt y i) (actualBalanceAt y i) ≤ pathCredits i step.balancePath := by
  have matched := reachable_balancesMatch run genesis
  change x.state.balances.data.size = x.state.validators.data.size at matched
  have zero : actualBalanceAt x i = 0 := by
    have missing : x.state.balances.data[i]? = none :=
      Array.getElem?_eq_none (by simpa only [matched] using absent)
    simp only [actualBalanceAt, missing, Option.map_none, Option.getD_none]
  cases step with
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have funded := admissionFunded_block matched
      (fun altair => (run.syncCommittee_keys genesis altair).1)
      blockRun.processedOk i absent
    simp only [Step.balancePath, pathCredits, zero, Nat.sub_zero, Nat.add_zero]
    exact max_le funded (Nat.le_refl _)
  | slot ok =>
    obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
    have funded := admissionFunded_slot matched sources advanced i absent
    change effectiveAt ⟨x.fork, next⟩ i ≤ actualBalanceAt ⟨x.fork, next⟩ i at funded
    have upper := balanceDrift_upgrades_upper upgraded i
    simp only [Step.balancePath, advanced, Except.toOption, pathCredits, zero,
      Nat.sub_zero, Nat.add_zero]
    omega

private theorem balanceDrift_join_of_sources {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (sources : ∀ {a : ForkedBeaconState preset}, Run config checks g a → PendingSources a.state)
    (i : Nat) (newKey : x.state.validators.data.size ≤ i) (outside : tail.OutsideAll i) :
    effectiveAt y i ≤ pathCredits i tail.balancePath := by
  apply (Nat.le_max_left _ _).trans
  apply balanceDrift_join_of_admission shared tail i newKey
    (reachable_balancesMatch shared genesis) _ outside
  intro a b run step absent
  exact balanceDrift_admission_step run genesis (sources run) step i absent

/-- New keys are bounded from their actual admission balance, not a fictitious zero receipt.

The withdrawal delay is positive. -/
theorem joining_growth_from_admission {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (i : Nat) (newKey : x.state.validators.data.size ≤ i) :
    effectiveAt y i ≤ pathCredits i tail.balancePath :=
  -- A validator admitted along a run starts with an effective balance funded by its own balance.
  balanceDrift_join_of_sources shared tail genesis
    (fun run => run.pendingConsolidation_sources genesis delay) i newKey
    (tail.outsideAll_of_invariant (shared.invariant genesis.invariant) i)

/-- Before PQ, new keys are bounded from their actual admission balance. -/
theorem joining_growth_from_admission_of_lt {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (genesis : Genesis (config := config) (checks := checks) g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (i : Nat) (newKey : x.state.validators.data.size ≤ i) (early : y.fork < .pq) :
    effectiveAt y i ≤ pathCredits i tail.balancePath :=
  balanceDrift_join_of_sources shared tail genesis
    (fun run => run.pendingConsolidation_sources genesis delay) i newKey
    (tail.outsideAll_of_lt early i)

/-! ## The proposer across the steps of a slashing -/

section SlashDebit

variable {fork : Fork}

/-- A state reads the same proposer as an earlier state when it keeps four things of it.

These are the slot, the payload inputs, activity and effective balances. -/
theorem getBeaconProposerIndex_of_kept {r w : BeaconState preset fork}
    (keeps : StepKeeps r w) (inputs : PayloadInputs r w) (effective : EffectiveKept r w) :
    getBeaconProposerIndex w = getBeaconProposerIndex r := by
  -- From Fulu the proposer is read from the lookahead, so activity is read only before PQ.
  apply getBeaconProposerIndex_congr_of_seed inputs.slot
    (fun fulu => by rw [inputs.proposerLookahead])
    (fun _ => by unfold getSeed getRandaoMix; rw [inputs.randaoMixes])
    (fun early => keeps.2.2.getActiveValidatorIndicesChecked_eq
      (getCurrentEpoch_le_activityFixedEpoch r) (Nat.lt_of_lt_of_le early (by decide))
      (Nat.lt_of_lt_of_le early (by decide)))
  intro _ j inside
  have same := effective j inside
  have inside' := Nat.lt_of_lt_of_le inside keeps.1
  simp only [effectiveAt, Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem inside',
    Option.map_some, Option.getD_some] at same
  rw [Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem inside', Option.map_some,
    Option.map_some, UInt64.toNat_inj.mp same]

/-- The proposer read after the first steps of a slashing equals that of an earlier state.

The two reads are equal whether they succeed or fail. -/
theorem getBeaconProposerIndex_slashDebit
    {r u exited marked lowered : BeaconState preset fork} {index : ValidatorIndex}
    {current : Validator} {withdrawableEpoch : Epoch}
    {slashings : Serialization.Ssz.RootedVector Gwei preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat}
    {penalty : Gwei}
    -- The state before the slashing keeps the slot, payload inputs and activity of the earlier one.
    --
    -- It also keeps the effective balances of the earlier state.
    (keeps : StepKeeps r u) (inputs : PayloadInputs r u) (effective : EffectiveKept r u)
    -- The first steps of the slashing are its exit, slashed mark, slashings write and debit.
    (exitOk : initiateValidatorExit config u index = .ok exited)
    (currentOk : getValidator exited index = .ok current)
    (markedOk : exited.setValidator index { current with slashed := true, withdrawableEpoch } =
      .ok marked)
    (lowerOk : decreaseBalance { marked with slashings } index penalty = .ok lowered) :
    getBeaconProposerIndex lowered = getBeaconProposerIndex r := by
  have exitGrows := (frame_initiateValidatorExit exitOk).registryGrows
  have markedSize := (sameSizes_setValidator markedOk).1
  have keepsLowered : StepKeeps r lowered :=
    ((keeps.trans (stepKeeps_initiateValidatorExit exitOk)).trans
      ((stepKeeps_setValidator currentOk (fun _ _ => by rfl) markedOk).trans
        (StepKeeps.of_validators (state := marked) (after := { marked with slashings })))).trans
      (stepKeeps_decreaseBalance lowerOk)
  have inputsLowered : PayloadInputs r lowered :=
    ((inputs.trans (payloadInputs_initiateValidatorExit exitOk)).trans
      ((payloadInputs_setValidator markedOk).trans
        (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
          PayloadInputs marked { marked with slashings }))).trans
      (payloadInputs_decreaseBalance lowerOk)
  have effectiveLowered : EffectiveKept r lowered :=
    EffectiveKept.trans effective
      (EffectiveKept.trans
        (EffectiveKept.trans (effectiveKept_exit exitOk)
          (effectiveKept_setValidator currentOk markedOk rfl) exitGrows)
        (EffectiveKept.trans (effectiveKept_data (s := marked) (t := { marked with slashings }))
          (effectiveKept_decrease lowerOk) (Nat.le_refl _))
        (exitGrows.trans (Nat.le_of_eq markedSize.symm)))
      keeps.1
  exact getBeaconProposerIndex_of_kept keepsLowered inputsLowered effectiveLowered

end SlashDebit

/-- An epoch-crossing slot ends within the hysteresis bands if the fork does not advance.

The same holds from Fulu when the slot ends before Gloas.

It assumes `preset.IncrementWithinUpwardBand`: a positive increment within the upward band. -/
theorem hysteresis_of_crossing_slot {m n : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok n) (bands : preset.IncrementWithinUpwardBand)
    (stable : n.fork ≤ m.fork ∨ (.fusaka ≤ m.fork ∧ n.fork < .glamsterdam))
    (crossing : (getCurrentEpoch m.state).toNat < (getCurrentEpoch n.state).toNat)
    (early : m.fork < .pq) : Hysteresis n.state := by
  obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
  have slot : n.state.slot = next.slot := processUpgrades_slot upgraded
  have boundary := nextSlot_boundary_of_crossing (advanceSlotAcross_cases ok).1
    (by simpa only [getCurrentEpoch_toNat] using crossing)
  obtain rfl := processUpgrades_eq_of_window (z := ⟨m.fork, next⟩) upgraded stable
  exact hysteresis_of_advanceSlot bands advanced boundary early

/-- An effective balance of a state with the invariant is a whole number of increments.

It assumes `MaxEffectiveBalancesAligned preset`, the aligned caps of the preset.

An index outside the registry reads zero. -/
theorem Invariant.effective_aligned {x : ForkedBeaconState preset} (holds : Invariant x.state)
    (aligned : MaxEffectiveBalancesAligned preset) (i : ℕ) :
    effectiveAt x i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
  have whole := holds.aligned aligned
  cases found : x.state.validators.data[i]? with
  | none => simp [effectiveAt, found]
  | some v =>
    have := congrArg UInt64.toNat (whole v (Array.mem_of_getElem? found))
    simpa [effectiveAt, found, UInt64.toNat_mod] using this

/-- A step keeps an existing effective balance or leaves it backed by its ending balance.

The step stays on one fork or runs from Fulu to before Gloas. -/
private theorem effective_origin_step {m n : ForkedBeaconState preset}
    (step : Step config checks m n) (i : ℕ) (inside : i < m.state.validators.data.size)
    (outside : OutsideReserve m.state i)
    (stable : n.fork ≤ m.fork ∨ (.fusaka ≤ m.fork ∧ n.fork < .glamsterdam)) :
    effectiveAt n i = effectiveAt m i ∨ effectiveAt n i ≤ actualBalanceAt n i := by
  cases step with
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact .inl (effectiveKept_processBlock blockRun.processedOk i inside)
  | slot ok =>
    obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
    obtain rfl := processUpgrades_eq_of_window (z := ⟨m.fork, next⟩) upgraded stable
    exact effective_origin_slot advanced i inside outside

/-- An existing effective balance ends equal to its start value, or it has a funded origin.

A funded origin splits the run at a witness, whose effective balance equals the end value.

There that effective balance is at most the witness's balance.

The run stays on one fork or starts from Fulu and ends before Gloas. -/
private theorem Run.effective_origin_outside {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (stable : y.fork ≤ x.fork ∨ (.fusaka ≤ x.fork ∧ y.fork < .glamsterdam))
    (i : Nat) (inside : i < x.state.validators.data.size) (outside : tail.OutsideAll i) :
    effectiveAt y i = effectiveAt x i ∨
      ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m) (post : Run config checks m y),
        pre.append post = tail ∧ effectiveAt y i = effectiveAt m i ∧
          effectiveAt m i ≤ actualBalanceAt m i := by
  induction tail with
  | nil => exact .inl rfl
  | @snoc m n pre step ih =>
    have xm := fork_le_of_chainSteps pre.chainSteps
    have mn := step.chainStep.fork_le
    have mid : m.fork ≤ x.fork ∨ (.fusaka ≤ x.fork ∧ m.fork < .glamsterdam) :=
      stable.elim (fun fixed => .inl (Nat.le_trans mn fixed))
        (fun ⟨f, e⟩ => .inr ⟨f, Nat.lt_of_le_of_lt mn e⟩)
    have last : n.fork ≤ m.fork ∨ (.fusaka ≤ m.fork ∧ n.fork < .glamsterdam) :=
      stable.elim (fun fixed => .inl (Nat.le_trans fixed xm))
        (fun ⟨f, e⟩ => .inr ⟨Nat.le_trans f xm, e⟩)
    have room := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
    rcases effective_origin_step step i room outside.last last with kept | set
    · rcases ih mid outside.pre with same | ⟨k, head, rest, split, eq, below⟩
      · exact .inl (kept.trans same)
      · exact .inr ⟨k, head, rest.snoc step, by simp only [Run.append, split], kept.trans eq, below⟩
    · exact .inr ⟨n, pre.snoc step, .nil, rfl, rfl, set⟩

/-- An existing effective balance ends equal to its start value, or it has a funded origin.

A funded origin splits the run at a witness, whose effective balance equals the end value.

There that effective balance is at most the witness's balance.

The run stays on one fork or starts from Fulu and ends before Gloas. -/
theorem Run.effective_origin {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (holds : Invariant x.state)
    (stable : y.fork ≤ x.fork ∨ (.fusaka ≤ x.fork ∧ y.fork < .glamsterdam))
    (i : Nat) (inside : i < x.state.validators.data.size) :
    effectiveAt y i = effectiveAt x i ∨
      ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m) (post : Run config checks m y),
        pre.append post = tail ∧ effectiveAt y i = effectiveAt m i ∧
          effectiveAt m i ≤ actualBalanceAt m i :=
  tail.effective_origin_outside stable i inside (tail.outsideAll_of_invariant holds i)

/-- Before PQ, an effective balance ends at its start value, or it has a funded origin. -/
theorem Run.effective_origin_of_lt {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (stable : y.fork ≤ x.fork ∨ (.fusaka ≤ x.fork ∧ y.fork < .glamsterdam))
    (early : y.fork < .pq) (i : Nat) (inside : i < x.state.validators.data.size) :
    effectiveAt y i = effectiveAt x i ∨
      ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m) (post : Run config checks m y),
        pre.append post = tail ∧ effectiveAt y i = effectiveAt m i ∧
          effectiveAt m i ≤ actualBalanceAt m i :=
  tail.effective_origin_outside stable i inside (tail.outsideAll_of_lt early i)

/-- A slot step of a run from genesis, from before PQ to an epoch's first slot, keeps two bands.

At each position whose validator has not had its cap raised at PQ, the band at the update cap holds.

Every effective balance is within the downward band.

This covers the slot that crosses into PQ.

There `upgradeToPq` keeps the effective balances, the balances and the credentials.

A cap that rises there can leave the balance above the upward band. -/
theorem updateHysteresisAt_of_run_slot {g middle last : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (run : Run config checks g middle) (ok : advanceSlotAcross config checks middle = .ok last)
    (first : last.state.slot % preset.SLOTS_PER_EPOCH = 0) (early : middle.fork < .pq) :
    (∀ i, (.pq ≤ last.fork → ∀ validator, last.state.validators.data[i]? = some validator →
        ¬ capRaised preset validator) → UpdateHysteresisAt last.state i) ∧
      ∀ (i : Nat) (validator : Validator) (balance : Gwei),
        last.state.validators.data[i]? = some validator →
        last.state.balances.data[i]? = some balance →
        validator.effectiveBalance.toNat ≤ balance.toNat + preset.downwardBand :=
  have holds := hysteresisUnraised_of_run_slot genesis bands caps activation run ok first early
  ⟨holds.updateHysteresisAt, holds.down⟩

end EthLib.Consensus
