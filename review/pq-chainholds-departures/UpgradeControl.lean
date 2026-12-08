module

public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Transition.UpgradePq
import Std.Data.TreeSet.Lemmas
import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Transition.PqRegistrations

/-!
# Control: the Heze to PQ upgrade can lower the departure count

Scratch control for ChainHolds:935/:999 at 12175143ab9. Not for landing.

`departingAt` and `departedSince` are verbatim copies of the definitions in
`Totality/Departures.lean` at 12175143ab9, which cannot be imported there because its imports
(`Totality/Supply` and others) do not build at that commit.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset}

namespace DepartureControl

/-- Verbatim copy of `departingAt` (Totality/Departures.lean:37 at 12175143ab9). -/
def departingAt {fork : Fork} (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  ((List.range state.validators.data.size).filter fun position =>
    isActiveAt state (UInt64.ofNat (epoch - 1)) position &&
      !isActiveAt state (UInt64.ofNat epoch) position).length

/-- Verbatim copy of `departedSince` (Totality/Departures.lean:44 at 12175143ab9). -/
def departedSince {fork : Fork} (state : BeaconState preset fork) (first : Nat) : Nat :=
  ((List.range' first ((getCurrentEpoch state).toNat - first)).map (departingAt state)).sum

/-- The departure test of one position at one epoch. -/
def departs {fork : Fork} (state : BeaconState preset fork) (y p : Nat) : Bool :=
  isActiveAt state (UInt64.ofNat (y - 1)) p && !isActiveAt state (UInt64.ofNat y) p

private theorem active_iff {v : Validator} {y : Nat} (lt : y < 2 ^ 64) :
    isActiveValidator v (UInt64.ofNat y) = true ↔
      v.activationEpoch.toNat ≤ y ∧ y < v.exitEpoch.toNat := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' lt]

/-- A successful upgrade to PQ keeps the slot. -/
theorem upgradeToPq_slot {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.slot = pre.slot := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    rfl
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

private theorem mem_of_foldl_insert {i : Nat} :
    ∀ (l : List (Validator × Nat)) (acc : Std.TreeSet Nat),
      (l.foldl (fun (s : Std.TreeSet Nat) e => s.insert e.2) acc).contains i = true →
        acc.contains i = true ∨ ∃ e ∈ l, e.2 = i
  | [], acc, h => Or.inl h
  | e :: l, acc, h => by
    rcases mem_of_foldl_insert l (acc.insert e.2) h with h | ⟨x, mem, eq⟩
    · rw [Std.TreeSet.contains_insert] at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Or.inr ⟨e, List.mem_cons_self, by simpa using h⟩
      · exact Or.inl h
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ mem, eq⟩

/-- A PQ signer is active at the upgrade epoch. -/
theorem active_of_signer {cap : UInt64} {pre : BeaconState preset .hegota}
    {keys : Std.TreeSet Nat} {i : Nat} (signer : (pqSignerIndices cap pre keys).contains i = true) :
    ∃ v, pre.validators.data[i]? = some v ∧ isActiveValidator v (getCurrentEpoch pre) = true := by
  unfold pqSignerIndices at signer
  rcases mem_of_foldl_insert _ _ signer with empty | ⟨e, mem, rfl⟩
  · simp at empty
  have mem := List.mem_mergeSort.mp (List.mem_of_mem_take mem)
  rw [List.mem_filter] at mem
  obtain ⟨zipped, chosen⟩ := mem
  rw [List.mem_zipIdx_iff_getElem?] at zipped
  refine ⟨e.1, ?_, (Bool.and_eq_true_iff.mp chosen).2⟩
  simpa using zipped

private theorem countP_lt {α : Type} {p q : α → Bool} {l : List α} (imp : ∀ x ∈ l, p x → q x)
    {a : α} (mem : a ∈ l) (qa : q a = true) (pa : p a = false) : l.countP p < l.countP q := by
  induction l with
  | nil => cases mem
  | cons x l ih =>
    simp only [List.countP_cons]
    have rest := List.countP_mono_left (fun y m => imp y (List.mem_cons_of_mem _ m))
    rcases List.mem_cons.mp mem with rfl | m
    · simp [qa, pa]
      exact Nat.lt_succ_of_le rest
    · have := ih (fun y m => imp y (List.mem_cons_of_mem _ m)) m
      have step : (if p x = true then 1 else 0) ≤ (if q x = true then 1 else 0) := by
        by_cases hp : p x = true
        · simp [hp, imp x List.mem_cons_self hp]
        · simp [hp]
      omega

private theorem sum_le {f g : Nat → Nat} :
    ∀ {l : List Nat}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: l, le => by
    simp only [List.map_cons, List.sum_cons]
    have := le x List.mem_cons_self
    have := sum_le (l := l) (fun y m => le y (List.mem_cons_of_mem _ m))
    omega

private theorem sum_lt {f g : Nat → Nat} :
    ∀ {l : List Nat}, (∀ x ∈ l, f x ≤ g x) → (∃ x ∈ l, f x < g x) →
      (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, mem, _⟩ => by cases mem
  | x :: l, le, ⟨y, mem, lt⟩ => by
    simp only [List.map_cons, List.sum_cons]
    have head := le x List.mem_cons_self
    have rest := sum_le (l := l) (fun z m => le z (List.mem_cons_of_mem _ m))
    rcases List.mem_cons.mp mem with rfl | m
    · omega
    · have := sum_lt (l := l) (fun z m => le z (List.mem_cons_of_mem _ m)) ⟨y, m, lt⟩
      omega

private theorem far_toNat : (FAR_FUTURE_EPOCH : Epoch).toNat = 2 ^ 64 - 1 := rfl

private theorem min_toNat (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def, Nat.min_def]
  split <;> split <;> rename_i h₁ h₂ <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

/-- Before the upgrade epoch, a position departs after a successful upgrade to PQ only if it
departed before it. -/
theorem departs_upgradeToPq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {y p : Nat}
    (early : y < (getCurrentEpoch pre).toNat) (d : departs post y p = true) :
    departs pre y p = true := by
  have bound := UInt64.toNat_lt (getCurrentEpoch pre)
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators ok)
  unfold departs isActiveAt at d ⊢
  rcases Nat.lt_or_ge p pre.validators.data.size with hi | hi
  rotate_left
  · have none : post.validators.data[p]? = none := Array.getElem?_eq_none (by omega)
    simp [none] at d
  have ho : p < post.validators.data.size := size ▸ hi
  have eqw := upgradePqValidator_eq (each p hi ho)
  rw [Array.getElem?_eq_getElem hi]
  rw [Array.getElem?_eq_getElem ho] at d
  simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true'] at d ⊢
  obtain ⟨d1, d2⟩ := d
  rw [active_iff (by omega)] at d1
  rw [← Bool.not_eq_true, active_iff (by omega)] at d2
  rw [active_iff (by omega), ← Bool.not_eq_true, active_iff (by omega)]
  rw [eqw] at d1 d2
  revert d1 d2
  split
  · intro d1 d2
    omega
  split
  · intro d1 _
    simp only [far_toNat] at d1
    omega
  split
  · intro d1 _
    simp only [far_toNat] at d1
    omega
  · intro d1 d2
    simp only [min_toNat] at d1 d2
    omega

/-- A registered validator that left the active set at an epoch before the upgrade epoch, and after
its activation, departs there before the upgrade and not after it.

It is not a signer, since a signer is active at the upgrade epoch, so the upgrade sets its activation
epoch to the far future. -/
theorem departs_upgradeToPq_registered {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i y : Nat}
    {v : Validator} (found : pre.validators.data[i]? = some v)
    (registered : (pqRegisteredIndices pre).contains i = true) (exit : v.exitEpoch.toNat = y)
    (activated : v.activationEpoch.toNat < y) (early : y < (getCurrentEpoch pre).toNat) :
    departs pre y i = true ∧ departs post y i = false := by
  have bound := UInt64.toNat_lt (getCurrentEpoch pre)
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators ok)
  have hi := (Array.getElem?_eq_some_iff.mp found).1
  have hv : pre.validators.data[i] = v := (Array.getElem?_eq_some_iff.mp found).2
  have ho : i < post.validators.data.size := size ▸ hi
  have notSigner : (pqSignerIndices config.MAX_ACTIVE_VALIDATORS pre
      (pqRegisteredIndices pre)).contains i = false := by
    cases h : (pqSignerIndices config.MAX_ACTIVE_VALIDATORS pre
      (pqRegisteredIndices pre)).contains i
    · rfl
    · obtain ⟨u, found', active⟩ := active_of_signer h
      rw [found] at found'
      cases found'
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        UInt64.lt_iff_toNat_lt] at active
      omega
  have eqw := upgradePqValidator_eq (each i hi ho)
  simp only [notSigner, registered, Bool.false_eq_true, ite_false, ite_true] at eqw
  unfold departs isActiveAt
  rw [found, Array.getElem?_eq_getElem ho, eqw, hv]
  simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  refine ⟨⟨(active_iff (by omega)).mpr ⟨by omega, by omega⟩, ?_⟩, Or.inl ?_⟩
  · rw [← Bool.not_eq_true, active_iff (by omega)]
    omega
  · rw [← Bool.not_eq_true, active_iff (by omega), far_toNat]
    omega

private theorem departingAt_eq {fork : Fork} (state : BeaconState preset fork) (y : Nat) :
    departingAt state y = (List.range state.validators.data.size).countP (departs state y) := by
  rw [List.countP_eq_length_filter]
  rfl

private theorem size_upgradeToPq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.validators.data.size = pre.validators.data.size :=
  (computeValidators_spec (upgradeToPq_validators ok)).1

/-- Before the upgrade epoch, a successful upgrade to PQ never raises the departures of an epoch. -/
theorem departingAt_upgradeToPq_le {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {y : Nat}
    (early : y < (getCurrentEpoch pre).toNat) : departingAt post y ≤ departingAt pre y := by
  rw [departingAt_eq, departingAt_eq, size_upgradeToPq ok]
  exact List.countP_mono_left fun p _ d => departs_upgradeToPq ok early d

/-- The current epoch is the same after a successful upgrade to PQ. -/
theorem getCurrentEpoch_upgradeToPq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    getCurrentEpoch post = getCurrentEpoch pre := by
  simp only [getCurrentEpoch, upgradeToPq_slot ok]

/-- A successful upgrade to PQ never raises the count of departures since an epoch. -/
theorem departedSince_upgradeToPq_le {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) (first : Nat) :
    departedSince post first ≤ departedSince pre first := by
  unfold departedSince
  rw [getCurrentEpoch_upgradeToPq ok]
  exact sum_le fun y member => departingAt_upgradeToPq_le ok (by
    rw [List.mem_range'_1] at member
    omega)

/-- The count of departures since an epoch falls at a successful upgrade to PQ when a registered
validator left the active set after its activation, from that epoch and before the upgrade epoch. -/
theorem departedSince_upgradeToPq_lt {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {first i y : Nat}
    {v : Validator} (found : pre.validators.data[i]? = some v)
    (registered : (pqRegisteredIndices pre).contains i = true) (exit : v.exitEpoch.toNat = y)
    (activated : v.activationEpoch.toNat < y) (since : first ≤ y)
    (early : y < (getCurrentEpoch pre).toNat) :
    departedSince post first < departedSince pre first := by
  unfold departedSince
  rw [getCurrentEpoch_upgradeToPq ok]
  refine sum_lt (fun z member => departingAt_upgradeToPq_le ok (by
    rw [List.mem_range'_1] at member
    omega)) ⟨y, by rw [List.mem_range'_1]; omega, ?_⟩
  obtain ⟨before, after⟩ := departs_upgradeToPq_registered ok found registered exit activated early
  rw [departingAt_eq, departingAt_eq, size_upgradeToPq ok]
  exact countP_lt (fun p _ d => departs_upgradeToPq ok early d)
    (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1) before after

/-- Proposed invariant: from Heze and before PQ, each registered validator has not started to
exit. -/
def RegistrationsUnexited {fork : Fork} (state : BeaconState preset fork) : Prop :=
  ∀ (heze : .hegota ≤ fork), fork < .pq →
    ∀ r ∈ (state.validatorPqRegistrations heze).data, ∃ v,
      state.validators.data[r.validatorIndex.toNat]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH

private theorem mem_of_foldl_insert_reg {i : Nat} :
    ∀ (l : List ValidatorPQRegistration) (acc : Std.TreeSet Nat),
      (l.foldl (fun (s : Std.TreeSet Nat) r => s.insert r.validatorIndex.toNat) acc).contains i =
          true →
        acc.contains i = true ∨ ∃ r ∈ l, r.validatorIndex.toNat = i
  | [], acc, h => Or.inl h
  | e :: l, acc, h => by
    rcases mem_of_foldl_insert_reg l (acc.insert e.validatorIndex.toNat) h with h | ⟨x, mem, eq⟩
    · rw [Std.TreeSet.contains_insert] at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Or.inr ⟨e, List.mem_cons_self, by simpa using h⟩
      · exact Or.inl h
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ mem, eq⟩

/-- Under the invariant, a registered index holds a validator that has not started to exit. -/
theorem exit_far_of_registered {pre : BeaconState preset .hegota}
    (unexited : RegistrationsUnexited pre) {i : Nat}
    (registered : (pqRegisteredIndices pre).contains i = true) :
    ∃ v, pre.validators.data[i]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH := by
  unfold pqRegisteredIndices at registered
  rw [← Array.foldl_toList] at registered
  rcases mem_of_foldl_insert_reg _ _ registered with empty | ⟨r, mem, rfl⟩
  · simp at empty
  exact unexited (by decide) (by decide) r (Array.mem_toList_iff.mp mem)

/-- Under the invariant, before the upgrade epoch a position departs after a successful upgrade to
PQ exactly when it departed before it. -/
theorem departs_upgradeToPq_iff {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (unexited : RegistrationsUnexited pre) {y p : Nat}
    (early : y < (getCurrentEpoch pre).toNat) :
    departs post y p = departs pre y p := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨departs_upgradeToPq ok early, fun d => ?_⟩
  have bound := UInt64.toNat_lt (getCurrentEpoch pre)
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators ok)
  unfold departs isActiveAt at d ⊢
  rcases Nat.lt_or_ge p pre.validators.data.size with hi | hi
  rotate_left
  · have none : pre.validators.data[p]? = none := Array.getElem?_eq_none hi
    simp [none] at d
  have ho : p < post.validators.data.size := size ▸ hi
  have eqw := upgradePqValidator_eq (each p hi ho)
  rw [Array.getElem?_eq_getElem ho]
  rw [Array.getElem?_eq_getElem hi] at d
  simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true'] at d ⊢
  obtain ⟨d1, d2⟩ := d
  rw [active_iff (by omega)] at d1
  rw [← Bool.not_eq_true, active_iff (by omega)] at d2
  rw [active_iff (by omega), ← Bool.not_eq_true, active_iff (by omega), eqw]
  split
  · exact ⟨d1, d2⟩
  split
  · rename_i _ registered
    obtain ⟨u, found, far⟩ := exit_far_of_registered unexited registered
    rw [Array.getElem?_eq_getElem hi] at found
    cases found
    rw [far, far_toNat] at d1 d2
    omega
  split
  · rename_i _ _ reserve
    simp only [Bool.and_eq_true, beq_iff_eq] at reserve
    rw [reserve.1.2, far_toNat] at d1 d2
    omega
  · simp only [min_toNat]
    omega

/-- Under the invariant, a successful upgrade to PQ keeps the count of departures since an epoch.

With `departedSince_upgradeToPq_lt`, this separates the arbitrary-state decrease from the
reachable case. -/
theorem departedSince_upgradeToPq_eq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (unexited : RegistrationsUnexited pre) (first : Nat) :
    departedSince post first = departedSince pre first := by
  unfold departedSince
  rw [getCurrentEpoch_upgradeToPq ok]
  congr 1
  refine List.map_congr_left fun y member => ?_
  rw [List.mem_range'_1] at member
  rw [departingAt_eq, departingAt_eq, size_upgradeToPq ok]
  congr 1
  funext p
  exact departs_upgradeToPq_iff ok unexited (by omega)

/-- Writer check: before PQ, starting an exit removes the registration of the validator, so the
invariant is kept. -/
theorem registrationsUnexited_initiateValidatorExit {fork : Fork} {config : Config}
    {state after : BeaconState preset fork} {index : ValidatorIndex}
    (holds : RegistrationsUnexited state)
    (computed : initiateValidatorExit config state index = .ok after) :
    RegistrationsUnexited after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact holds
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  intro heze early r member
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [BeaconState.putValidator, notPq, ↓reduceIte, Array.mem_filter, bne_iff_ne,
    ne_eq] at member
  obtain ⟨member, other⟩ := member
  obtain ⟨v, found, far⟩ := holds heze early r member
  refine ⟨v, ?_, far⟩
  have apart : r.validatorIndex.toNat ≠ index.toNat := fun same => other (UInt64.toNat_inj.mp same)
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set, Ne.symm apart, ↓reduceIte]
  exact found

private theorem unexited_with {fork : Fork} {state : BeaconState preset fork}
    (heze : .hegota ≤ fork) (holds : RegistrationsUnexited state) {v : UInt64}
    (index : v.toNat < state.validators.data.size)
    (far : state.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH)
    {regs : Array ValidatorPQRegistration}
    (sub : ∀ r ∈ regs, r ∈ (state.validatorPqRegistrations heze).data ∨ r.validatorIndex = v) :
    RegistrationsUnexited { state with validatorPqRegistrations := fun _ => ⟨regs⟩ } := by
  intro heze' early r member
  rcases sub r member with old | rfl
  · exact holds heze' early r old
  · exact ⟨_, Array.getElem?_eq_getElem index, far⟩

/-- Writer check: a Heze registration request registers only a validator that has not started
to exit, so the invariant is kept. -/
theorem registrationsUnexited_processValidatorPqRegistrationRequest {fork : Fork}
    {state after : BeaconState preset fork} {heze : .hegota ≤ fork}
    {request : ValidatorPQRegistrationRequest} (holds : RegistrationsUnexited state)
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    RegistrationsUnexited after := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; exact holds)
    | (cases computed; done)
    | skip
  case h_1 =>
    rename_i _ position _ _ v conv far _ _ _ _ _ _
    have index : v.toNat = position.val := by
      cases h : Uint64.ofNatChecked position.val with
      | error e => simp [liftAccessor, liftArith, Except.mapError, h] at conv
      | ok k =>
        simp [liftAccessor, liftArith, Except.mapError, h] at conv
        subst conv
        exact (Uint64.ofNatChecked_ok_iff.mp h).2
    have inside : v.toNat < state.validators.data.size := index ▸ position.isLt
    have far' : state.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH := by
      simp only [index]
      simpa using far
    cases computed
    apply unexited_with heze holds inside far'
    intro r member
    exact (Array.mem_or_eq_of_mem_set member).imp id (fun eq => by rw [eq])
  case h_2 =>
    rename_i _ position _ _ v conv far _ _ _ _ _
    have index : v.toNat = position.val := by
      cases h : Uint64.ofNatChecked position.val with
      | error e => simp [liftAccessor, liftArith, Except.mapError, h] at conv
      | ok k =>
        simp [liftAccessor, liftArith, Except.mapError, h] at conv
        subst conv
        exact (Uint64.ofNatChecked_ok_iff.mp h).2
    have inside : v.toNat < state.validators.data.size := index ▸ position.isLt
    have far' : state.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH := by
      simp only [index]
      simpa using far
    cases computed
    apply unexited_with heze holds inside far'
    intro r member
    rw [Array.mem_push] at member
    exact member.imp id (fun eq => by rw [eq])

end DepartureControl

end EthLib.Consensus
