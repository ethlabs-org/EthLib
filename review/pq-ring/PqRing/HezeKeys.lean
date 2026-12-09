import PqRing.Upgrade
import EthLib.Consensus.Proofs.Transition.RegisteredEligible

/-!
# Heze registrations: in range, and changed only by a request naming the validator

Ring lane R2 (#13, the Heze-run lift). Two Heze-side facts that the ring's upgrade reads.

- `HezeInRange.of_registeredEligible`: EthLib's `RegisteredValidatorsEligible`, which
  `Run.registeredEligible` proves on every Heze state of a run from the Phase 0 genesis, gives
  `HezeInRange`, a sufficient premise of K2 (`upgrade_depositKey_of_hezeInRange`).
  `hezeInRange_of_run` composes it through `Run.registeredEligible`, and `upgrade_depositKey_of_run`
  is K2 on a run from genesis. K0 does not need it.
  Composing it with `Run.registeredEligible` waits for EthLib's `AttesterRecords`, which
  `ActiveKept` imports.
- The port of upstream ethereum/EthLib #5852 (registration payload provenance) to our Heze rule,
  stated on the entries that name one validator: a registration request that does not name
  validator `i` leaves the registrations of `i` as they are
  (`processValidatorPqRegistrationRequest_regsNaming`), and so does a payload none of whose
  requests names `i` (`processParentPqRegistrations_regsNaming`). So the Heze key of `i` is
  unchanged (`hezeKeyOf_processParentPqRegistrations`). This is the payload step of U4.5's Heze
  premise; b306's Heze arm of RegistrationsKept can reuse the same lemmas. Lifting it over a Heze
  run (the exits and consolidations that remove a registration, and every other block and epoch
  step) is open.

A request names `i` when its BLS key is that of validator `i` in the state, read as the
`findValidatorByPubkey` position, which the requests of a payload do not move.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- **`HezeInRange` from `RegisteredValidatorsEligible`.** -/
theorem HezeInRange.of_registeredEligible {pre : BeaconState preset .hegota}
    (eligible : RegisteredValidatorsEligible pre (by decide)) : HezeInRange pre := by
  intro r member
  obtain ⟨v, found, -⟩ := eligible r member
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- The registrations of a state that name validator `i`, in order. -/
def regsNaming (state : BeaconState preset fork) (heze : .hegota ≤ fork) (i : ValidatorIndex) :
    List ValidatorPQRegistration :=
  (state.validatorPqRegistrations heze).data.toList.filter (·.validatorIndex == i)

/-- A request names validator `i` when its key is that of `i` in the state. -/
def NamesValidator (state : BeaconState preset fork) (pubkey : Cryptography.Bls.BLSPubkey)
    (i : ValidatorIndex) : Prop :=
  (findValidatorByPubkey state pubkey).map (·.val) = some i.toNat

/-- Replacing an entry that the filter drops, by one it drops, keeps the filter. -/
theorem filter_set_of_false {α : Type} (p : α → Bool) :
    ∀ (l : List α) (k : Nat) (x : α), (∀ h : k < l.length, p l[k] = false) → p x = false →
      (l.set k x).filter p = l.filter p
  | [], _, _, _, _ => rfl
  | a :: l, 0, x, old, new => by
    have := old (by simp)
    simp only [List.set_cons_zero, List.filter_cons, new, Bool.false_eq_true, ↓reduceIte]
    simp at this
    simp [this]
  | a :: l, k + 1, x, old, new => by
    simp only [List.set_cons_succ, List.filter_cons]
    rw [filter_set_of_false p l k x (fun h => old (by simpa using h)) new]

set_option linter.unusedTactic false in
/-- **#5852, one request.** A Heze registration request that does not name validator `i`
leaves the validators and the registrations of `i` as they are. -/
theorem processValidatorPqRegistrationRequest_regsNaming {heze : .hegota ≤ fork}
    {state next : BeaconState preset fork} {request : ValidatorPQRegistrationRequest}
    {i : ValidatorIndex} (ok : processValidatorPqRegistrationRequest state heze request = .ok next)
    (other : ¬ NamesValidator state request.validatorPubkey i) :
    next.validators = state.validators ∧ regsNaming next heze i = regsNaming state heze i := by
  unfold processValidatorPqRegistrationRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  cases found : findValidatorByPubkey state request.validatorPubkey with
  | none => simp only [found, Except.ok.injEq] at ok; subst ok; exact ⟨rfl, rfl⟩
  | some position =>
  simp only [found] at ok
  cases indexOk : liftAccessor (liftArith (ofNatChecked position.val)) with
  | error e => simp only [indexOk, reduceCtorEq] at ok
  | ok index =>
  simp only [indexOk] at ok
  have named : index.toNat = position.val :=
    (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp indexOk))).2
  have notI : index ≠ i := by
    intro same
    apply other
    unfold NamesValidator
    rw [found, ← same, named]
    rfl
  repeat' split at ok
  all_goals first | (injection ok with h; subst h; exact ⟨rfl, rfl⟩) | (cases ok; done) | skip
  all_goals
    injection ok with h
    subst h
    refine ⟨rfl, ?_⟩
    unfold regsNaming
    dsimp only
    all_goals (try (rw [Array.toList_push, List.filter_append]; simp [notI]; done))
    all_goals
      have hit := Array.findFinIdx?_eq_some_iff.mp ‹Array.findFinIdx? _ _ = some _›
      rw [Array.toList_set]
      apply filter_set_of_false
      · intro h
        simp only [Array.getElem_toList, beq_eq_false_iff_ne, ne_eq]
        intro eq
        apply notI
        have named := hit.1
        simp only [Fin.getElem_fin, beq_iff_eq] at named
        rw [← named]
        exact eq
      · simpa using notI

/-- A Heze builder registration request keeps the validators and the validator registrations. -/
theorem processBuilderPqRegistrationRequest_keeps {heze : .hegota ≤ fork}
    {state next : BeaconState preset fork} {request : BuilderPQRegistrationRequest}
    (ok : processBuilderPqRegistrationRequest state heze request = .ok next) :
    next.validators = state.validators ∧
      next.validatorPqRegistrations = state.validatorPqRegistrations := by
  obtain ⟨_, rfl⟩ := processBuilderPqRegistrationRequest_eq ok
  exact ⟨rfl, rfl⟩

/-- A fold in `Except` keeps an invariant that each successful step on a member keeps. -/
theorem foldlM_invariant_mem {α β ε : Type} {f : β → α → Except ε β} {P : β → Prop} :
    ∀ {l : List α}, (∀ b a b', a ∈ l → P b → f b a = .ok b' → P b') →
      ∀ {init r : β}, P init → l.foldlM f init = .ok r → P r
  | [], _, init, r, holds, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ holds
  | a :: l, step, init, r, holds, ok => by
    rw [List.foldlM_cons] at ok
    cases first : f init a with
    | error e => simp [first, bind, Except.bind] at ok
    | ok b =>
      simp only [first, bind, Except.bind] at ok
      exact foldlM_invariant_mem (fun b a' b' member => step b a' b' (List.mem_cons_of_mem _ member))
        (step init a b List.mem_cons_self holds first) ok

/-- Equal registries name the same position for a key. -/
theorem NamesValidator.congr {a b : BeaconState preset fork}
    (same : a.validators = b.validators) {pubkey : Cryptography.Bls.BLSPubkey} {i : ValidatorIndex} :
    NamesValidator a pubkey i ↔ NamesValidator b pubkey i := by
  unfold NamesValidator findValidatorByPubkey
  rw [same]

/-- **#5852, one payload.** If no validator registration request of a payload names validator
`i`, the payload leaves the registrations of `i` as they are. -/
theorem processParentPqRegistrations_regsNaming {heze : .hegota ≤ fork}
    {state after : BeaconState preset fork} {requests : ExecutionRequests preset fork}
    {i : ValidatorIndex} (ok : processParentPqRegistrations state requests = .ok after)
    (none : ∀ r ∈ (requests.validatorPqRegistrations heze).data,
      ¬ NamesValidator state r.validatorPubkey i) :
    regsNaming after heze i = regsNaming state heze i := by
  unfold processParentPqRegistrations at ok
  rw [dite_eq_left_of_eq_true (eq_true heze)] at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  next mid midOk =>
  have validatorsPart : mid.validators = state.validators ∧
      regsNaming mid heze i = regsNaming state heze i := by
    rw [← Array.foldlM_toList] at midOk
    refine foldlM_invariant_mem (P := fun s => s.validators = state.validators ∧
      regsNaming s heze i = regsNaming state heze i) ?_ ⟨rfl, rfl⟩ midOk
    intro s r s' member ⟨vals, regs⟩ step
    have other : ¬ NamesValidator s r.validatorPubkey i := fun names =>
      none r (Array.mem_toList_iff.mp member) ((NamesValidator.congr vals).mp names)
    obtain ⟨v, g⟩ := processValidatorPqRegistrationRequest_regsNaming step other
    exact ⟨v.trans vals, g.trans regs⟩
  have builderPart : after.validators = mid.validators ∧
      after.validatorPqRegistrations = mid.validatorPqRegistrations := by
    rw [← Array.foldlM_toList] at ok
    refine foldlM_invariant (P := fun s => s.validators = mid.validators ∧
      s.validatorPqRegistrations = mid.validatorPqRegistrations) ?_ ⟨rfl, rfl⟩ ok
    intro s r s' ⟨vals, regs⟩ step
    obtain ⟨v, g⟩ := processBuilderPqRegistrationRequest_keeps step
    exact ⟨v.trans vals, g.trans regs⟩
  unfold regsNaming at validatorsPart ⊢
  rw [builderPart.2]
  exact validatorsPart.2

/-- The Heze key of `i` reads only the registrations that name `i`. -/
theorem hezeKeyOf_eq_regsNaming (pre : BeaconState preset .hegota) (i : ValidatorIndex) :
    hezeKeyOf pre i =
      ((regsNaming pre (by decide) i).find? (!isPqConsolidation ·.pqData)).map (·.pqData) := by
  unfold hezeKeyOf regsNaming
  rw [List.find?_filter, List.find?_filter]
  simp only [and_comm]

/-- **#5852 for U4.5.** A Heze payload none of whose validator registration requests names `i`
leaves the Heze key of `i` as it is. -/
theorem hezeKeyOf_processParentPqRegistrations {state after : BeaconState preset .hegota}
    {requests : ExecutionRequests preset .hegota} {i : ValidatorIndex}
    (ok : processParentPqRegistrations state requests = .ok after)
    (none : ∀ r ∈ (requests.validatorPqRegistrations (by decide)).data,
      ¬ NamesValidator state r.validatorPubkey i) :
    hezeKeyOf after i = hezeKeyOf state i := by
  rw [hezeKeyOf_eq_regsNaming, hezeKeyOf_eq_regsNaming,
    processParentPqRegistrations_regsNaming ok none]

/-- **`HezeInRange` on a run from genesis.** Every Heze state that a run from the Phase 0 genesis
reaches names only existing validators, by EthLib's `Run.registeredEligible`. -/
theorem hezeInRange_of_run {config : Config} {checks : SignatureChecks}
    {g : ForkedBeaconState preset} {pre : BeaconState preset .hegota}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g) :
    HezeInRange pre :=
  HezeInRange.of_registeredEligible (run.registeredEligible genesis
    (show Base.Fork.hegota ≤ Base.Fork.hegota by decide) (show Base.Fork.hegota < Base.Fork.pq by decide))

/-- **K2 from a run from genesis.** The K2 headline with its premise discharged on a Heze state
that a run from the Phase 0 genesis reaches. -/
theorem upgrade_depositKey_of_run {config : Config} {checks : SignatureChecks} {rc : RingConfig}
    {g : ForkedBeaconState preset} {pre : BeaconState preset .hegota} {r : RingState preset}
    {s₀ t s : BeaconState preset .pq} {deposit : PendingDeposit}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g)
    (ok : upgradeToPqRing config rc pre = .ok r)
    (before : KChain r.beacon s₀) (created : addValidatorPq config s₀ deposit = .ok t)
    (after : KChain t s) :
    ∃ index : ValidatorIndex, index.toNat = s₀.validators.data.size ∧
      ((keyOf s index = some (depositPqData deposit) ∧
          (regsOf s).filter (·.validatorIndex == index) = [⟨index, depositPqData deposit⟩]) ∨
        (keyOf s index = none ∧ ∃ w, t.validators.data[index.toNat]? = some w ∧
          w.activationEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = getCurrentEpoch s₀)) :=
  upgrade_depositKey_of_hezeInRange ok (hezeInRange_of_run run genesis) before created after

#print axioms hezeInRange_of_run
#print axioms upgrade_depositKey_of_run
#print axioms HezeInRange.of_registeredEligible
#print axioms processValidatorPqRegistrationRequest_regsNaming
#print axioms processParentPqRegistrations_regsNaming
#print axioms hezeKeyOf_processParentPqRegistrations

end EthLib.Consensus.Ring
