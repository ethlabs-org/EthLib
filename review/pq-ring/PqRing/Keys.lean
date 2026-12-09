import PqRing.Model
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Transition.PqDepositIdentity

/-!
# Every validator active from the upgrade holds a registered key, fixed for its life

Ring lane R2, rows K0–K2 (#13 r640, a5f9's scoping, r667's separator). Spec: consensus-specs
`pq-fast/gloas-min-ring` at ff6b25d3e, `specs/_features/pq/`.

At ff6b25d3e a registration is written at PQ only by the new-validator branch of
`apply_pending_deposit` (beacon-chain.md:1777–1797, `addValidatorPq` below): an XMSS deposit
registers its new validator unless its key is registered already, and every new validator left
unregistered is exited at once (EIP-8530). Late registration is removed (:1928), so is the
finality gate, and no PQ step removes a registration (:1411, :1440).

The statements, over `KChain r s`, a PQ segment of stamped steps from the upgrade output `r`:
- **K0** `KChain.registered_of_active`: a validator active at an epoch `e ≥ F`, the upgrade epoch,
  is registered. The invariant is `Exited F`: an unregistered validator has exited by the current
  epoch, and either was never activated, activates only after its exit, or exited by `F`.
- **K2** `addValidatorPq_new` and `KChain.depositKey_kept`: a validator created at PQ either holds
  the key its deposit registered, in the one registration that names its index, or is
  unregistered and exited; later steps keep both. It needs only that no registration names the
  new index (r667's separator, weakest form); otherwise an older registration naming that index
  gives the new validator its key. `InRange`, kept by every step (`KStep.inRange`), implies it
  (`InRange.unnamed`). That the key bytes are unique across indices is not claimed: a `KStep` may
  append the same bytes for a fresh index.
- **Proposers are covered by composition, not by a ring corollary proved here.** A drawn proposer
  is in the draw's candidate list (EthLib `mem_of_computeProposerIndices`, Proofs/Proposers.lean:
  36–48). The ring's `getBeaconProposerIndices` lists only validators active at the epoch and not
  slashed (Model.lean:692–698). K0 on the stamped segment then makes a proposer drawn for an epoch
  from `F` on registered. This gives neither a full-run nor a cross-branch result.
- **K1** for the upgrade cohort is in `PqRing.Upgrade`, with the base of `Exited` and `InRange`
  and the headlines from the upgrade (`upgrade_registered_of_active`, `upgrade_depositKey`).

`KStep` is an abstract stamped step: the fields are the laws a PQ step keeps. `KChain` is a
sequence of them, not a lift over EthLib's `Run`, which has no ring steps. Its instances are
the deposit (`KStep.of_addValidatorPq`), the ring's `processRegistryUpdates`
(`KStep.of_processRegistryUpdates`), and any step that changes no registration, keeps the size of
the registry, and changes epochs only as an exit or an activation does (`KStep.of_frame`). That
these cover every PQ step is a census of the spec, not a Lean fact, until the ring's transition
is assembled.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-! ## Reads -/

/-- The validator registrations of a state, in order. -/
def regsOf (state : BeaconState preset .pq) : List ValidatorPQRegistration :=
  (state.validatorPqRegistrations (by decide)).data.toList

/-- The registered PQ data of a validator: the first registration that names it, as
`get_validator_xmss_pubkey` and `get_validator_vrf_root` read it. -/
def keyOf (state : BeaconState preset .pq) (index : ValidatorIndex) : Option (Vector UInt8 64) :=
  ((regsOf state).find? (·.validatorIndex == index)).map (·.pqData)

/-- The activation eligibility epoch of a validator, `FAR_FUTURE_EPOCH` past the registry. -/
def eligibilityOf (state : BeaconState preset .pq) (index : ValidatorIndex) : Epoch :=
  (state.validators.data[index.toNat]?.map (·.activationEligibilityEpoch)).getD FAR_FUTURE_EPOCH

/-- `is_registered_validator`. -/
def isRegistered (state : BeaconState preset .pq) (index : ValidatorIndex) : Bool :=
  ((regsOf state).map (·.validatorIndex)).contains index

/-- Registrations name only validators of the registry. -/
def InRange (state : BeaconState preset .pq) : Prop :=
  ∀ r ∈ regsOf state, r.validatorIndex.toNat < state.validators.data.size

/-- The K0 invariant: every unregistered validator has exited by the current epoch, and was never
activated, activates only after its exit, or exited by `F`. -/
def Exited (F : Epoch) (state : BeaconState preset .pq) : Prop :=
  ∀ (i : ValidatorIndex) (v : Validator), state.validators.data[i.toNat]? = some v →
    keyOf state i = none →
    v.exitEpoch.toNat ≤ (getCurrentEpoch state).toNat ∧
      (v.activationEpoch = FAR_FUTURE_EPOCH ∨ v.exitEpoch.toNat < v.activationEpoch.toNat ∨
        v.exitEpoch.toNat ≤ F.toNat)

/-- `keyOf` finds a registration exactly when one names the index. -/
theorem keyOf_isSome_iff {s : BeaconState preset .pq} {i : ValidatorIndex} :
    (keyOf s i).isSome ↔ ∃ r ∈ regsOf s, r.validatorIndex = i := by
  unfold keyOf
  rw [Option.isSome_map, List.find?_isSome]
  simp

/-- `isRegistered` is `keyOf` finding a registration. -/
theorem isRegistered_iff {s : BeaconState preset .pq} {i : ValidatorIndex} :
    isRegistered s i = true ↔ (keyOf s i).isSome := by
  rw [keyOf_isSome_iff]
  unfold isRegistered
  simp

/-- A registration found in a prefix is found, unchanged, in the whole list. -/
theorem keyOf_of_prefix {a b : BeaconState preset .pq} {i : ValidatorIndex}
    (kept : regsOf a <+: regsOf b) (registered : (keyOf a i).isSome) : keyOf b i = keyOf a i := by
  obtain ⟨rest, whole⟩ := kept
  unfold keyOf at registered ⊢
  rw [← whole, List.find?_append]
  cases found : (regsOf a).find? (·.validatorIndex == i) with
  | none => simp [found] at registered
  | some r => simp

/-- An index unregistered after a prefix extension was unregistered before. -/
theorem keyOf_none_of_prefix {a b : BeaconState preset .pq} {i : ValidatorIndex}
    (kept : regsOf a <+: regsOf b) (absent : keyOf b i = none) : keyOf a i = none := by
  cases h : keyOf a i with
  | none => rfl
  | some k =>
    have := keyOf_of_prefix (i := i) kept (by rw [h]; rfl)
    rw [absent, h] at this
    cases this

/-- **K0 at one state.** Under `Exited F`, a validator active at an epoch `e ≥ F` is
registered. -/
theorem registered_of_active {F e : Epoch} {s : BeaconState preset .pq} (exited : Exited F s)
    {i : ValidatorIndex} {v : Validator} (found : s.validators.data[i.toNat]? = some v)
    (active : isActiveValidator v e = true) (late : F.toNat ≤ e.toNat) : (keyOf s i).isSome := by
  cases absent : keyOf s i with
  | some k => rfl
  | none =>
    exfalso
    obtain ⟨-, never | after | early⟩ := exited i v found absent
    all_goals
      unfold isActiveValidator at active
      simp only [Bool.and_eq_true, decide_eq_true_eq] at active
      obtain ⟨activated, before⟩ := active
      have a := UInt64.le_iff_toNat_le.mp activated
      have b := UInt64.lt_iff_toNat_lt.mp before
    · have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      rw [never, far] at a
      have := v.exitEpoch.toNat_lt
      omega
    · omega
    · omega

/-! ## Stamped steps -/

/-- One PQ step: the registrations of `before` are a prefix of those of `after`, any appended one
names a validator past the old registry, the registry does not shrink, the clock does not go
back, and `InRange` and `Exited` are kept. -/
structure KStep (before after : BeaconState preset .pq) : Prop where
  clock : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch after).toNat
  kept : regsOf before <+: regsOf after
  fresh : ∀ rest, regsOf after = regsOf before ++ rest →
    ∀ r ∈ rest, before.validators.data.size ≤ r.validatorIndex.toNat
  grows : before.validators.data.size ≤ after.validators.data.size
  inRange : InRange before → InRange after
  exited : ∀ F, Exited F before → Exited F after

/-- The state itself. -/
theorem KStep.refl (s : BeaconState preset .pq) : KStep s s where
  clock := Nat.le_refl _
  kept := List.prefix_refl _
  fresh rest same r member := by
    have : rest = [] := by simpa using same
    subst this; cases member
  grows := Nat.le_refl _
  inRange := id
  exited _ := id

/-- Stamped steps compose. -/
theorem KStep.trans {a b c : BeaconState preset .pq} (ab : KStep a b) (bc : KStep b c) :
    KStep a c where
  clock := Nat.le_trans ab.clock bc.clock
  kept := ab.kept.trans bc.kept
  fresh rest whole r member := by
    obtain ⟨one, first⟩ := ab.kept
    obtain ⟨two, second⟩ := bc.kept
    rw [← second, ← first, List.append_assoc] at whole
    have rest_eq := List.append_cancel_left whole
    subst rest_eq
    rcases List.mem_append.mp member with inOne | inTwo
    · exact ab.fresh one first.symm r inOne
    · exact Nat.le_trans ab.grows (bc.fresh two (by rw [← second]) r inTwo)
  grows := Nat.le_trans ab.grows bc.grows
  inRange := bc.inRange ∘ ab.inRange
  exited F ex := bc.exited F (ab.exited F ex)

/-- The PQ segment of a branch: a sequence of stamped steps. -/
inductive KChain : BeaconState preset .pq → BeaconState preset .pq → Prop
  | refl (s : BeaconState preset .pq) : KChain s s
  | step {a b c : BeaconState preset .pq} : KStep a b → KChain b c → KChain a c

/-- A chain of stamped steps is one stamped step. -/
theorem KChain.keeps {x s : BeaconState preset .pq} : KChain x s → KStep x s
  | .refl s => .refl s
  | .step ab bc => ab.trans bc.keeps

/-- A chain glued after another. -/
theorem KChain.append {a b c : BeaconState preset .pq} : KChain a b → KChain b c → KChain a c
  | .refl _, bc => bc
  | .step ab rest, bc => .step ab (rest.append bc)

/-- **RegistrationsKept at PQ.** A registration at the start of a segment is unchanged at its
end, exit initiation included. -/
theorem KChain.registrationsKept {x s : BeaconState preset .pq} {i : ValidatorIndex}
    (segment : KChain x s) (registered : (keyOf x i).isSome) : keyOf s i = keyOf x i :=
  keyOf_of_prefix segment.keeps.kept registered

/-- **K0.** On a PQ segment from `r` with `Exited F r`, every validator active at
an epoch `e ≥ F` is registered. -/
theorem KChain.registered_of_active {F e : Epoch} {r s : BeaconState preset .pq}
    (segment : KChain r s) (exited : Exited F r) {i : ValidatorIndex}
    {v : Validator} (found : s.validators.data[i.toNat]? = some v)
    (active : isActiveValidator v e = true) (late : F.toNat ≤ e.toNat) : (keyOf s i).isSome :=
  Ring.registered_of_active (segment.keeps.exited F exited) found active late

/-- **K2, after creation.** A validator named by exactly one registration keeps that registration,
and stays named by it alone, along a segment. -/
theorem KChain.depositKey_kept {t s : BeaconState preset .pq} {i : ValidatorIndex}
    {reg : ValidatorPQRegistration} (segment : KChain t s)
    (inside : i.toNat < t.validators.data.size)
    (only : (regsOf t).filter (·.validatorIndex == i) = [reg]) :
    (regsOf s).filter (·.validatorIndex == i) = [reg] ∧ keyOf s i = keyOf t i := by
  have keeps := segment.keeps
  obtain ⟨rest, whole⟩ := keeps.kept
  have fresh := keeps.fresh rest whole.symm
  have empty : rest.filter (·.validatorIndex == i) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r member named
    have := fresh r member
    simp only [beq_iff_eq] at named
    rw [named] at this
    omega
  refine ⟨by rw [← whole, List.filter_append, only, empty]; rfl, ?_⟩
  apply keyOf_of_prefix keeps.kept
  rw [keyOf_isSome_iff]
  have : reg ∈ (regsOf t).filter (·.validatorIndex == i) := by rw [only]; simp
  exact ⟨reg, (List.mem_filter.mp this).1, by simpa using (List.mem_filter.mp this).2⟩

/-! ## Steps that change epochs only as an exit or an activation does -/

/-- How an exit or an activation may move one validator's epochs: the activation epoch stays, or
it was `FAR_FUTURE_EPOCH` and becomes later than `cur`; the exit epoch stays, or it was
`FAR_FUTURE_EPOCH`. -/
def EpochsMoved (cur : Nat) (v w : Validator) : Prop :=
  (w.activationEpoch = v.activationEpoch ∨
      (v.activationEpoch = FAR_FUTURE_EPOCH ∧ cur < w.activationEpoch.toNat)) ∧
    (w.exitEpoch = v.exitEpoch ∨ v.exitEpoch = FAR_FUTURE_EPOCH)

theorem EpochsMoved.refl (cur : Nat) (v : Validator) : EpochsMoved cur v v :=
  ⟨.inl rfl, .inl rfl⟩

theorem EpochsMoved.trans {cur : Nat} {u v w : Validator} (uv : EpochsMoved cur u v)
    (vw : EpochsMoved cur v w) : EpochsMoved cur u w := by
  obtain ⟨a₁, e₁⟩ := uv
  obtain ⟨a₂, e₂⟩ := vw
  refine ⟨?_, ?_⟩
  · rcases a₂ with same | ⟨far, later⟩
    · rcases a₁ with same' | moved
      · exact .inl (same.trans same')
      · exact .inr ⟨moved.1, same ▸ moved.2⟩
    · rcases a₁ with same' | moved
      · exact .inr ⟨same' ▸ far, later⟩
      · exact .inr ⟨moved.1, later⟩
  · rcases e₂ with same | far
    · rcases e₁ with same' | far'
      · exact .inl (same.trans same')
      · exact .inr far'
    · rcases e₁ with same' | far'
      · exact .inr (same' ▸ far)
      · exact .inr far'

/-- The current epoch is below `FAR_FUTURE_EPOCH` on a preset with two slots an epoch. -/
theorem currentEpoch_lt_far (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (s : BeaconState preset .pq) : (getCurrentEpoch s).toNat < FAR_FUTURE_EPOCH.toNat := by
  have ne := getCurrentEpoch_ne_farFuture twoSlots s
  have lt := (getCurrentEpoch s).toNat_lt
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have : (getCurrentEpoch s).toNat ≠ 2 ^ 64 - 1 := fun h =>
    ne (UInt64.toNat_inj.mp (h.trans far.symm))
  omega

/-- **A step that changes no registration, keeps the size of the registry, and moves epochs only
as an exit or an activation does, is a stamped step.** -/
theorem KStep.of_frame (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {before after : BeaconState preset .pq}
    (clock : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch after).toNat)
    (regs : regsOf after = regsOf before)
    (size : after.validators.data.size = before.validators.data.size)
    (moved : ∀ (j : Nat) (w : Validator), after.validators.data[j]? = some w →
      ∃ v, before.validators.data[j]? = some v ∧
        EpochsMoved (getCurrentEpoch before).toNat v w) :
    KStep before after where
  clock := clock
  kept := regs ▸ List.prefix_refl _
  fresh rest whole r member := by
    rw [regs] at whole
    have : rest = [] := by simpa using whole
    subst this; cases member
  grows := Nat.le_of_eq size.symm
  inRange range r member := by
    rw [regs] at member
    rw [size]
    exact range r member
  exited F ex i w found absent := by
    have absentBefore : keyOf before i = none := by
      unfold keyOf at absent ⊢; rw [regs] at absent; exact absent
    obtain ⟨v, foundBefore, ⟨act, exit⟩⟩ := moved _ w found
    obtain ⟨exitLe, disj⟩ := ex i v foundBefore absentBefore
    have notFar : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro far
      have := currentEpoch_lt_far twoSlots before
      rw [far] at exitLe
      omega
    have sameExit : w.exitEpoch = v.exitEpoch := exit.resolve_right notFar
    rw [sameExit]
    refine ⟨Nat.le_trans exitLe clock, ?_⟩
    rcases act with sameAct | ⟨_, later⟩
    · rw [sameAct]; exact disj
    · exact .inr (.inl (Nat.lt_of_le_of_lt exitLe later))

/-! ## The ring's `process_registry_updates` -/

/-- What the fold of `processRegistryUpdates` keeps between the state it starts from and each
state it reaches. -/
def UpdatesFrame (s₀ s : RingState preset) : Prop :=
  regsOf s.beacon = regsOf s₀.beacon ∧ s.beacon.validators.data.size = s₀.beacon.validators.data.size ∧
    s.beacon.slot = s₀.beacon.slot ∧ s.beacon.finalizedCheckpoint = s₀.beacon.finalizedCheckpoint ∧
    ∀ (j : Nat) (w : Validator), s.beacon.validators.data[j]? = some w →
      ∃ v, s₀.beacon.validators.data[j]? = some v ∧
        EpochsMoved (getCurrentEpoch s₀.beacon).toNat v w

theorem UpdatesFrame.refl (s : RingState preset) : UpdatesFrame s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ w found => ⟨w, found, .refl _ _⟩⟩

/-- One validator written at a position, moved as an exit or an activation moves it. -/
theorem UpdatesFrame.put {s₀ s : RingState preset} (frame : UpdatesFrame s₀ s) {position : Nat}
    {inside : position < s.beacon.validators.data.size} {old new : Validator}
    (found : s.beacon.validators.data[position]? = some old)
    (move : EpochsMoved (getCurrentEpoch s₀.beacon).toNat old new) :
    UpdatesFrame s₀ { s with beacon := s.beacon.putValidator position inside new } := by
  obtain ⟨regs, size, slot, finalized, moved⟩ := frame
  refine ⟨regs, by simpa [BeaconState.putValidator] using size, slot, finalized,
    fun j w read => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.set,
    Array.getElem?_set] at read
  split at read
  · next hit =>
    subst hit
    cases read
    obtain ⟨v, foundStart, first⟩ := moved _ old found
    exact ⟨v, foundStart, first.trans move⟩
  · exact moved j w read

/-- The ring's `initiateValidatorExit` keeps the frame: it moves only an exit epoch that was
`FAR_FUTURE_EPOCH`. -/
theorem UpdatesFrame.initiateValidatorExit {config : Config} {s₀ s t : RingState preset}
    {index : ValidatorIndex} (frame : UpdatesFrame s₀ s)
    (ok : Ring.initiateValidatorExit config s index = .ok t) : UpdatesFrame s₀ t := by
  unfold Ring.initiateValidatorExit at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  next validator readOk =>
  split at ok
  · cases ok; exact frame
  next notExiting =>
  split at ok
  · cases ok
  next pair churnOk =>
  obtain ⟨u, exitEpoch⟩ := pair
  split at ok
  · cases ok
  next withdrawable _ =>
  split at ok
  · cases ok
  next beacon setOk =>
  cases ok
  unfold computeExitEpochAndUpdateChurn at churnOk
  simp only [bind, Except.bind, pure, Except.pure] at churnOk
  split at churnOk
  · cases churnOk
  split at churnOk
  · cases churnOk
  split at churnOk
  · cases churnOk
  cases churnOk
  have found := getValidator_eq_ok_iff.mp (mapError_ok_iff.mp readOk)
  obtain ⟨inside, rfl⟩ := setValidator_ok (mapError_ok_iff.mp setOk)
  have far : validator.exitEpoch = FAR_FUTURE_EPOCH := by simpa using notExiting
  exact UpdatesFrame.put (s := { s with beacon := { s.beacon with
      exitBalanceToConsume := _, earliestExitEpoch := _ } })
    ⟨frame.1, frame.2.1, frame.2.2.1, frame.2.2.2.1, frame.2.2.2.2⟩ found
    ⟨.inl rfl, .inr far⟩

/-- A fold in `Except` keeps an invariant that each successful step keeps. -/
theorem foldlM_invariant {α β ε : Type} {f : β → α → Except ε β} {P : β → Prop}
    (step : ∀ b a b', P b → f b a = .ok b' → P b') :
    ∀ {l : List α} {init r : β}, P init → l.foldlM f init = .ok r → P r
  | [], init, r, holds, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ holds
  | a :: l, init, r, holds, ok => by
    rw [List.foldlM_cons] at ok
    cases first : f init a with
    | error e => simp [first, bind, Except.bind] at ok
    | ok b =>
      simp only [first, bind, Except.bind] at ok
      exact foldlM_invariant step (step init a b holds first) ok

/-- The ring's `processRegistryUpdates` keeps the frame: it queues, ejects through
`initiateValidatorExit`, and activates a validator whose activation epoch was
`FAR_FUTURE_EPOCH` at `compute_activation_exit_epoch` of the current epoch, which is later. -/
theorem processRegistryUpdates_frame {config : Config} {s t : RingState preset}
    (ok : processRegistryUpdates config s = .ok t) : UpdatesFrame s t := by
  unfold processRegistryUpdates at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  next activationEpoch activationOk =>
  have later : (getCurrentEpoch s.beacon).toNat < activationEpoch.toNat := by
    have := (computeActivationExitEpoch_ok_iff.mp (mapError_ok_iff.mp activationOk)).2
    omega
  refine foldlM_invariant (P := UpdatesFrame s) ?_ (UpdatesFrame.refl s) ok
  intro acc position next frame step
  simp only [pure, Except.pure] at step
  split at step
  · cases step
  next validator readOk =>
  have found := getValidatorAt_eq_ok_iff.mp (mapError_ok_iff.mp readOk)
  split at step
  · -- Queue: only the eligibility epoch moves.
    split at step
    · cases step
    split at step
    · cases step
    next beacon setOk =>
    cases step
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok (mapError_ok_iff.mp setOk)
    exact frame.put found ⟨.inl rfl, .inl rfl⟩
  · split at step
    · -- Ejection.
      split at step
      · cases step
      exact frame.initiateValidatorExit step
    · split at step
      · -- Activation of a validator not yet activated.
        next _ _ eligible =>
        split at step
        · cases step
        next beacon setOk =>
        cases step
        obtain ⟨inside, rfl⟩ := setValidatorAt_ok (mapError_ok_iff.mp setOk)
        have far : validator.activationEpoch = FAR_FUTURE_EPOCH := by
          unfold isEligibleForActivation at eligible
          simp at eligible
          exact eligible.2
        exact frame.put found ⟨.inr ⟨far, later⟩, .inl rfl⟩
      · cases step; exact frame

/-- **The ring's `processRegistryUpdates` is a stamped step.** -/
theorem KStep.of_processRegistryUpdates (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {config : Config} {s t : RingState preset} (ok : processRegistryUpdates config s = .ok t) :
    KStep s.beacon t.beacon := by
  obtain ⟨regs, size, slot, -, moved⟩ := processRegistryUpdates_frame ok
  have clock : getCurrentEpoch t.beacon = getCurrentEpoch s.beacon := by
    unfold getCurrentEpoch; rw [slot]
  exact .of_frame twoSlots (Nat.le_of_eq (by rw [clock])) regs size moved

/-! ## The new-validator branch of `apply_pending_deposit` at ff6b25d3e (beacon-chain.md:1777–1797) -/

/-- The XMSS key of a deposit's 48-byte key field, bytes 16 to 47. -/
def depositXmssKey (deposit : PendingDeposit) : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => deposit.pubkey.bytes[16 + i.val]

/-- `Bytes64(xmss_pubkey + deposit.signature[:32])`: the key, then the VRF root. -/
def depositPqData (deposit : PendingDeposit) : Vector UInt8 64 :=
  Vector.ofFn fun i : Fin 64 =>
    if h : i.val < 32 then deposit.pubkey.bytes[16 + i.val] else deposit.signature[i.val - 32]

/-- `if is_xmss_deposit: ...`: the registration of the new validator, unless its key is
registered. -/
def registerDepositKey (state : BeaconState preset .pq) (index : ValidatorIndex)
    (deposit : PendingDeposit) : BeaconState preset .pq :=
  if PqDepositIdentity.isXmssPubkey deposit.pubkey then
    let registrations := (state.validatorPqRegistrations (by decide)).data
    if registrations.any (pqKey ·.pqData == depositXmssKey deposit) then state
    else { state with validatorPqRegistrations := fun _ =>
      ⟨registrations.push ⟨index, depositPqData deposit⟩⟩ }
  else state

/-- The new-validator branch of `apply_pending_deposit` [Modified in PQ] (ff6b25d3e :1777–1797),
from `index = get_index_for_new_validator(state)` on, after the checks that precede it: the new
validator, its registration if its deposit names a key not registered yet, and, if it is not
registered then, its exit at once (EIP-8530). -/
def addValidatorPq (config : Config) (state : BeaconState preset .pq) (deposit : PendingDeposit) :
    Except TransitionError (BeaconState preset .pq) := do
  let index ← liftAccessor (getIndexForNewValidator state)
  let state ← addValidatorToRegistry state deposit.pubkey deposit.withdrawalCredentials
    deposit.amount
  let state := registerDepositKey state index deposit
  -- `if not is_registered_validator(state, index)`
  if isRegistered state index then return state
  let epoch := getCurrentEpoch state
  let validator ← liftAccessor (getValidator state index)
  let withdrawableEpoch ← liftAccessor (liftArith
    (addChecked epoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
  liftAccessor (state.setValidator index { validator with exitEpoch := epoch, withdrawableEpoch })

/-- A new validator keeps the registrations. -/
theorem addValidatorToRegistry_regsOf {s t : BeaconState preset .pq}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey withdrawalCredentials amount = .ok t) :
    regsOf t = regsOf s := by
  have altair : Fork.altair ≤ Fork.pq := by decide
  unfold addValidatorToRegistry at computed
  simp only [altair, ↓reduceDIte, addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
  rfl

/-- The registration of a deposit keeps the registry and appends at most its own entry. -/
theorem registerDepositKey_spec (s : BeaconState preset .pq) (index : ValidatorIndex)
    (deposit : PendingDeposit) :
    (registerDepositKey s index deposit).validators = s.validators ∧
      (registerDepositKey s index deposit).slot = s.slot ∧
      (regsOf (registerDepositKey s index deposit) = regsOf s ∨
        regsOf (registerDepositKey s index deposit) =
          regsOf s ++ [⟨index, depositPqData deposit⟩]) := by
  unfold registerDepositKey
  by_cases x : PqDepositIdentity.isXmssPubkey deposit.pubkey = true
  · by_cases k : ((s.validatorPqRegistrations (by decide)).data.any
        (pqKey ·.pqData == depositXmssKey deposit)) = true
    · simp [x, k]
    · simp [x, k, regsOf]
  · simp [x]

/-- What a successful `addValidatorPq` does: the new validator at index `n`, the old size; its
registration if any; and its exit at once if it is not registered then. -/
theorem addValidatorPq_cases {config : Config} {s t : BeaconState preset .pq}
    {deposit : PendingDeposit} (ok : addValidatorPq config s deposit = .ok t) :
    ∃ (index : ValidatorIndex) (u : BeaconState preset .pq),
      index.toNat = s.validators.data.size ∧
      u.validators.data = s.validators.data.push
        (getValidatorFromDeposit preset .pq deposit.pubkey deposit.withdrawalCredentials
          deposit.amount) ∧
      u.slot = s.slot ∧
      (regsOf u = regsOf s ∨ regsOf u = regsOf s ++ [⟨index, depositPqData deposit⟩]) ∧
      ((isRegistered u index = true ∧ t = u) ∨
        (isRegistered u index = false ∧ ∃ (v : Validator) (w : Epoch)
          (inside : index.toNat < u.validators.data.size),
          u.validators.data[index.toNat]? = some v ∧
          t = u.putValidator index.toNat inside
            { v with exitEpoch := getCurrentEpoch u, withdrawableEpoch := w })) := by
  unfold addValidatorPq at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  next index indexOk =>
  split at ok
  · cases ok
  next added addedOk =>
  have indexAt := (getIndexForNewValidator_ok_iff.mp (liftAccessor_ok.mp indexOk)).2
  obtain ⟨validators, slot, regs⟩ := registerDepositKey_spec added index deposit
  refine ⟨index, registerDepositKey added index deposit, indexAt, ?_, ?_, ?_, ?_⟩
  · rw [validators]; exact addValidatorToRegistry_validators_eq_push addedOk
  · rw [slot]; exact addValidatorToRegistry_slot addedOk
  · rw [← addValidatorToRegistry_regsOf addedOk]; exact regs
  by_cases registered : isRegistered (registerDepositKey added index deposit) index = true
  · simp only [registered, ↓reduceIte, Except.ok.injEq] at ok
    exact .inl ⟨registered, ok.symm⟩
  have unregistered : isRegistered (registerDepositKey added index deposit) index = false := by
    simpa using registered
  simp only [unregistered, Bool.false_eq_true, ↓reduceIte] at ok
  split at ok
  · cases ok
  next v readOk =>
  split at ok
  · cases ok
  next w _ =>
  obtain ⟨inside, rfl⟩ := setValidator_ok (liftAccessor_ok.mp ok)
  exact .inr ⟨unregistered, v, w, inside,
    getValidator_eq_ok_iff.mp (liftAccessor_ok.mp readOk), rfl⟩

/-- Everything the stamped-step laws read of a successful `addValidatorPq`. -/
theorem addValidatorPq_summary {config : Config} {s t : BeaconState preset .pq}
    {deposit : PendingDeposit} (ok : addValidatorPq config s deposit = .ok t) :
    ∃ index : ValidatorIndex, index.toNat = s.validators.data.size ∧
      t.validators.data.size = s.validators.data.size + 1 ∧
      getCurrentEpoch t = getCurrentEpoch s ∧
      (regsOf t = regsOf s ∨ regsOf t = regsOf s ++ [⟨index, depositPqData deposit⟩]) ∧
      (∀ j < s.validators.data.size, t.validators.data[j]? = s.validators.data[j]?) ∧
      ∃ w, t.validators.data[index.toNat]? = some w ∧ w.activationEpoch = FAR_FUTURE_EPOCH ∧
        (isRegistered t index = true ∨ w.exitEpoch = getCurrentEpoch s) := by
  obtain ⟨index, u, indexAt, uvals, uslot, uregs, branch⟩ := addValidatorPq_cases ok
  have uclock : getCurrentEpoch u = getCurrentEpoch s := by
    unfold getCurrentEpoch; rw [uslot]
  have usize : u.validators.data.size = s.validators.data.size + 1 := by rw [uvals]; simp
  have uold : ∀ j < s.validators.data.size, u.validators.data[j]? = s.validators.data[j]? := by
    intro j below
    rw [uvals, Array.getElem?_push, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have unew : u.validators.data[index.toNat]? =
      some (getValidatorFromDeposit preset .pq deposit.pubkey deposit.withdrawalCredentials
        deposit.amount) := by
    rw [uvals, indexAt, Array.getElem?_push_size]
  refine ⟨index, indexAt, ?_⟩
  rcases branch with ⟨registered, rfl⟩ | ⟨unregistered, v, w, inside, found, rfl⟩
  · exact ⟨usize, uclock, uregs, uold, _, unew, rfl, .inl registered⟩
  · have read : ∀ j, (u.putValidator index.toNat inside
          { v with exitEpoch := getCurrentEpoch u, withdrawableEpoch := w }).validators.data[j]? =
        if index.toNat = j then some { v with exitEpoch := getCurrentEpoch u, withdrawableEpoch := w }
        else u.validators.data[j]? := by
      intro j
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.set,
        Array.getElem?_set]
    have clockT : getCurrentEpoch (u.putValidator index.toNat inside
        { v with exitEpoch := getCurrentEpoch u, withdrawableEpoch := w }) = getCurrentEpoch s :=
      uclock
    refine ⟨by simpa [BeaconState.putValidator] using usize, clockT,
      uregs, fun j below => ?_, { v with exitEpoch := getCurrentEpoch u, withdrawableEpoch := w },
      by rw [read]; simp, ?_, .inr uclock⟩
    · rw [read, uold j below]
      simp only [ite_eq_right_iff]
      omega
    · rw [unew] at found
      cases found
      rfl

/-- **The new validator of a deposit is a stamped step.** -/
theorem KStep.of_addValidatorPq {config : Config} {s t : BeaconState preset .pq}
    {deposit : PendingDeposit} (ok : addValidatorPq config s deposit = .ok t) : KStep s t := by
  obtain ⟨index, indexAt, size, clock, regs, old, w, found, never, exits⟩ := addValidatorPq_summary ok
  have kept : regsOf s <+: regsOf t := by
    rcases regs with same | appended
    · rw [same]; exact List.prefix_refl _
    · rw [appended]; exact List.prefix_append _ _
  refine ⟨Nat.le_of_eq (by rw [clock]), kept, ?_, by omega, ?_, ?_⟩
  · intro rest whole r member
    rcases regs with same | appended
    · rw [same] at whole
      have : rest = [] := by simpa using whole
      subst this; cases member
    · rw [appended] at whole
      have := List.append_cancel_left whole
      subst this
      simp only [List.mem_singleton] at member
      subst member
      exact Nat.le_of_eq indexAt.symm
  · intro range r member
    rw [size]
    rcases regs with same | appended
    · rw [same] at member; have := range r member; omega
    · rw [appended] at member
      rcases List.mem_append.mp member with old' | new
      · have := range r old'; omega
      · simp only [List.mem_singleton] at new
        subst new; simp only; omega
  · intro F ex i v read absent
    have absentBefore := keyOf_none_of_prefix kept absent
    by_cases below : i.toNat < s.validators.data.size
    · rw [old _ below] at read
      rw [clock]
      exact ex i v read absentBefore
    · have atIndex : i.toNat < t.validators.data.size := (Array.getElem?_eq_some_iff.mp read).1
      have same : i = index := by
        apply UInt64.toNat_inj.mp
        omega
      subst same
      rw [found] at read
      cases read
      rcases exits with registered | exitNow
      · rw [isRegistered_iff, absent] at registered
        cases registered
      · rw [exitNow, clock]
        exact ⟨Nat.le_refl _, .inl never⟩

/-- **K2 at creation.** On a state where no registration names index `n`, the old size of the
registry, the new validator of a deposit at `n` either holds the key its deposit registered, in
the one registration that names `n`, or is unregistered, not activated and exited at the current
epoch. Uniqueness of the key bytes across indices is not claimed. -/
theorem addValidatorPq_new {config : Config} {s t : BeaconState preset .pq}
    {deposit : PendingDeposit}
    (unnamed : ∀ r ∈ regsOf s, r.validatorIndex.toNat ≠ s.validators.data.size)
    (ok : addValidatorPq config s deposit = .ok t) :
    ∃ index : ValidatorIndex, index.toNat = s.validators.data.size ∧
      ((keyOf t index = some (depositPqData deposit) ∧
          (regsOf t).filter (·.validatorIndex == index) = [⟨index, depositPqData deposit⟩]) ∨
        (keyOf t index = none ∧ ∃ w, t.validators.data[index.toNat]? = some w ∧
          w.activationEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = getCurrentEpoch s)) := by
  obtain ⟨index, indexAt, -, -, regs, -, w, found, never, exits⟩ := addValidatorPq_summary ok
  -- No old registration names the new index.
  have unnamed : (regsOf s).filter (·.validatorIndex == index) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r member named
    simp only [beq_iff_eq] at named
    exact unnamed r member (by rw [named, indexAt])
  have unnamedFind : (regsOf s).find? (·.validatorIndex == index) = none := by
    rw [List.find?_eq_none]
    intro r member named
    have : r ∈ (regsOf s).filter (·.validatorIndex == index) := List.mem_filter.mpr ⟨member, named⟩
    rw [unnamed] at this; cases this
  refine ⟨index, indexAt, ?_⟩
  rcases regs with same | appended
  · -- No registration: the new validator is unregistered, so it exited.
    have absent : keyOf t index = none := by
      unfold keyOf; rw [same, unnamedFind]; rfl
    rcases exits with registered | exitNow
    · rw [isRegistered_iff, absent] at registered; cases registered
    · exact .inr ⟨absent, w, found, never, exitNow⟩
  · left
    refine ⟨?_, ?_⟩
    · unfold keyOf
      rw [appended, List.find?_append, unnamedFind]
      simp
    · rw [appended, List.filter_append, unnamed]
      simp

/-- Registrations that name only existing validators do not name the next index. -/
theorem InRange.unnamed {s : BeaconState preset .pq} (range : InRange s) :
    ∀ r ∈ regsOf s, r.validatorIndex.toNat ≠ s.validators.data.size :=
  fun r member same => absurd (range r member) (by omega)

/-- **K2, an unregistered validator stays unregistered.** Later registrations name only
validators past the registry at their step, so no later step names an existing validator. -/
theorem KChain.unregistered_kept {t s : BeaconState preset .pq} {i : ValidatorIndex}
    (segment : KChain t s) (inside : i.toNat < t.validators.data.size) (absent : keyOf t i = none) :
    keyOf s i = none := by
  have keeps := segment.keeps
  obtain ⟨rest, whole⟩ := keeps.kept
  have fresh := keeps.fresh rest whole.symm
  have absentRest : rest.find? (·.validatorIndex == i) = none := by
    rw [List.find?_eq_none]
    intro r member named
    have := fresh r member
    simp only [beq_iff_eq] at named
    rw [named] at this
    omega
  unfold keyOf at absent ⊢
  rw [Option.map_eq_none_iff] at absent
  rw [← whole, List.find?_append, absent, absentRest]
  rfl

#print axioms KChain.registered_of_active
#print axioms KChain.registrationsKept
#print axioms KChain.depositKey_kept
#print axioms KChain.unregistered_kept
#print axioms KStep.of_frame
#print axioms KStep.of_processRegistryUpdates
#print axioms KStep.of_addValidatorPq
#print axioms addValidatorPq_new

end EthLib.Consensus.Ring
