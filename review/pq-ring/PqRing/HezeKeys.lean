import PqRing.Upgrade

/-!
# Heze registrations: changed only by a request naming the validator

Ring lane R2, the Heze-run lift. A Heze-side fact that the ring's upgrade reads.

- The port of upstream ethereum/EthLib #5852 (registration payload provenance) to our Heze rule.

  It is stated on the entries that name one validator.

  A request that does not name `i` keeps the registrations of `i`.

  That is `processValidatorPqRegistrationRequest_regsNaming`.

  A payload none of whose requests names `i` keeps them, and the registry.

  That is `processParentPqRegistrations_regsNaming`.

  So the key that `hezeKeyOf` gives `i` is unchanged (`hezeKeyOf_processParentPqRegistrations`).

  The upgrade reads `hezeKeyOf` of the state through its finality filter.

  That key is unchanged too (`hezeKeyOf_removeUnfinalized_processParentPqRegistrations`).

  This is the payload step of U4.5's Heze premise.

  Pari's Heze arm of RegistrationsKept can reuse the same lemmas.

  Lifting it over a Heze run is open: the exits and consolidations, and every other step.

A request names `i` when `findValidatorByPubkey` returns position `i` for its BLS key.

The requests of a payload do not move that position.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- The registrations of a state that name validator `i`, in order. -/
def regsNaming (state : BeaconState preset fork) (heze : .hegota ≤ fork ∧ fork < .pq) (i :
  ValidatorIndex) :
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
/-- **#5852, one request.** Take a Heze registration request that does not name validator `i`.

It leaves the validators and the registrations of `i` as they are. -/
theorem processValidatorPqRegistrationRequest_regsNaming {heze : .hegota ≤ fork ∧ fork < .pq}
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
  cases foundTarget : findValidatorByPubkey state request.targetPubkey with
  | none => simp only [foundTarget, Except.ok.injEq] at ok; subst ok; exact ⟨rfl, rfl⟩
  | some targetPosition =>
  simp only [foundTarget] at ok
  cases indexOk : liftAccessor (liftArith (ofNatChecked position.val)) with
  | error e => simp only [indexOk, reduceCtorEq] at ok
  | ok index =>
  simp only [indexOk] at ok
  cases targetOk : liftAccessor (liftArith (ofNatChecked targetPosition.val)) with
  | error e => simp only [targetOk, reduceCtorEq] at ok
  | ok targetIndex =>
  simp only [targetOk] at ok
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
theorem processBuilderPqRegistrationRequest_keeps {heze : .hegota ≤ fork ∧ fork < .pq}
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

/-- **#5852, one payload.** Take a payload.

Suppose none of its validator registration requests names validator `i`.

Then the payload leaves the registrations of `i` as they are. -/
theorem processParentPqRegistrations_regsNaming {heze : .hegota ≤ fork ∧ fork < .pq}
    {state after : BeaconState preset fork} {requests : ExecutionRequests preset fork}
    {i : ValidatorIndex} (ok : processParentPqRegistrations state requests = .ok after)
    (none : ∀ r ∈ (requests.validatorPqRegistrations heze.1).data,
      ¬ NamesValidator state r.validatorPubkey i) :
    after.validators = state.validators ∧ regsNaming after heze i = regsNaming state heze i := by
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
  refine ⟨builderPart.1.trans validatorsPart.1, ?_⟩
  unfold regsNaming at validatorsPart ⊢
  rw [builderPart.2]
  exact validatorsPart.2

/-- The PQ data that the upgrade reads for `i` depends on the registry and the entries naming `i`.
-/
theorem hezePqData_eq_regsNaming (pre : BeaconState preset .hegota) (i : ValidatorIndex) :
    hezePqData pre i =
      (((regsNaming pre (by decide) i).filter fun r =>
        !(pre.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes).contains
          (pqKey r.pqData) && !isConsolidationEntry r).getLast?).map (·.pqData) := by
  unfold hezePqData regsNaming
  rw [upgradeValidatorRegistrations_eq_filter]
  rw [Array.toList_filter, List.filter_filter, List.filter_filter]
  congr 2
  apply List.filter_congr
  intro r _
  simp only [Bool.and_comm]

/-- **#5852 for U4.5.** A Heze payload none of whose registration requests names `i` is neutral.

It leaves the key that `hezeKeyOf` gives `i` on the unfiltered state as it is.

The upgrade reads the filtered state: `hezeKeyOf_removeUnfinalized_processParentPqRegistrations`. -/
theorem hezeKeyOf_processParentPqRegistrations {state after : BeaconState preset .hegota}
    {requests : ExecutionRequests preset .hegota} {i : ValidatorIndex}
    (ok : processParentPqRegistrations state requests = .ok after)
    (none : ∀ r ∈ (requests.validatorPqRegistrations (by decide)).data,
      ¬ NamesValidator state r.validatorPubkey i) :
    hezeKeyOf after i = hezeKeyOf state i := by
  obtain ⟨validators, regs⟩ := processParentPqRegistrations_regsNaming ok none
  have data : hezePqData after i = hezePqData state i := by
    rw [hezePqData_eq_regsNaming, hezePqData_eq_regsNaming, regs, validators]
  unfold hezeKeyOf
  rw [data, validators]

/-- The upgrade's finality filter keeps, of the entries naming `i`, those of a finalized slot. -/
theorem regsNaming_removeUnfinalizedPqRegistrations (state : BeaconState preset .hegota)
    (i : ValidatorIndex) :
    regsNaming (removeUnfinalizedPqRegistrations state) (by decide) i =
      (regsNaming state (by decide) i).filter fun r => decide (r.slot.toNat ≤
        state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
  unfold regsNaming
  simp only [Array.toList_filter, List.filter_filter, Bool.and_comm]

/-- **#5852 for U4.5, through the filter.** Such a payload keeps the key that the upgrade gives `i`.

The upgrade reads `hezeKeyOf` of the filtered state, `removeUnfinalizedPqRegistrations`.

The payload writes only the registrations, so it keeps the finalized slot of the filter. -/
theorem hezeKeyOf_removeUnfinalized_processParentPqRegistrations
    {state after : BeaconState preset .hegota} {requests : ExecutionRequests preset .hegota}
    {i : ValidatorIndex} (ok : processParentPqRegistrations state requests = .ok after)
    (none : ∀ r ∈ (requests.validatorPqRegistrations (by decide)).data,
      ¬ NamesValidator state r.validatorPubkey i) :
    hezeKeyOf (removeUnfinalizedPqRegistrations after) i =
      hezeKeyOf (removeUnfinalizedPqRegistrations state) i := by
  obtain ⟨validators, regs⟩ := processParentPqRegistrations_regsNaming ok none
  have finalized : after.finalizedCheckpoint = state.finalizedCheckpoint := by
    obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq ok
    rfl
  have data : hezePqData (removeUnfinalizedPqRegistrations after) i =
      hezePqData (removeUnfinalizedPqRegistrations state) i := by
    rw [hezePqData_eq_regsNaming, hezePqData_eq_regsNaming,
      regsNaming_removeUnfinalizedPqRegistrations, regsNaming_removeUnfinalizedPqRegistrations,
      regs, finalized]
    simp only [validators]
  unfold hezeKeyOf
  rw [data]
  simp only [removeUnfinalizedPqRegistrations, validators]

#print axioms processValidatorPqRegistrationRequest_regsNaming
#print axioms processParentPqRegistrations_regsNaming
#print axioms regsNaming_removeUnfinalizedPqRegistrations
#print axioms hezeKeyOf_removeUnfinalized_processParentPqRegistrations
#print axioms hezeKeyOf_processParentPqRegistrations

end EthLib.Consensus.Ring
