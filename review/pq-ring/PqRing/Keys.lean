import PqRing.Model
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.DepositPubkey

/-!
# Every validator active from the upgrade holds a registered key, fixed for its life

Ring lane R2, rows K0–K2.

PQ-FORK.md describes K0 in "Ring: K0 reads a ghost legacy set".

Spec: consensus-specs `pq-orbit` at 1747ff569, `specs/_features/pq/`.

There the record holds the key, and no PQ step writes the key fields of an existing validator.

The new-validator branch of `apply_pending_deposit` is `addValidatorPq` (beacon-chain.md:2142–2177).

It writes the keys its deposit names, and exits the validator at once for a legacy key.

The statements, over `KChain r s L₀ L`, a PQ segment of stamped steps from the upgrade output `r`:
- **K0** `KChain.legacy_not_active`: no legacy validator is active from the upgrade epoch `F` on.

  The legacy set `L` holds the validators with keys derived from BLS keys.

  The record does not tell them apart, so `L` is a ghost set that the steps carry.

  It starts as `L₀`, the validators the upgrade does not register; a legacy deposit adds one.

  The invariant is `LegacyExited L F`: every validator of `L` has exited by the current epoch.

  It also was never activated, activates only after its exit, or exited by `F`.
- **Proposers are covered by composition, not by a ring corollary proved here.**

  A drawn proposer is in the draw's candidate list (`mem_of_computeProposerIndices`).

  That lemma is EthLib's Proofs/Proposers.lean:36–48.

  The ring's `getBeaconProposerIndices` lists only validators active and not slashed.

  That is Model.lean:692–698.

  K0 on the stamped segment then puts a proposer drawn for an epoch from `F` outside the legacy set.

  This gives neither a full-run nor a cross-branch result.
- **K1** for the upgrade cohort is in `PqRing.UpgradeDirect`, with the base of `LegacyExited`.

  The two-step headlines `upgrade_legacy_not_active` and `upgrade_depositKey` are historical.

`KStep` is an abstract stamped step: the fields are the laws a PQ step keeps.

`KChain` is a sequence of them, not a lift over EthLib's `Run`, which has no ring steps.

Its instances are the deposit (`of_addValidatorPq`) and the registry updates.

The registry updates are `KStep.of_processRegistryUpdates`.

So is a step that keeps the registry's size and keys and moves epochs as an exit or an activation.

That one is `KStep.of_frame`.

That these cover every PQ step is a census of the spec, not a Lean fact.

It stays so until the ring's transition is assembled.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-! ## Reads -/

/-- The validator registrations of a PQ state: none.

From 3d396fa7a the PQ state holds no registration list (beacon-chain.md:706–709). -/
def regsOf (_state : BeaconState preset .pq) : List ValidatorPQRegistration := []

/-- The PQ key of a validator, its XMSS key then its VRF root, as the record holds them.

They are `state.validators[index].pubkey` and `.vrf_root` from the upgrade on (ring spec 1747ff569).

It is `none` past the registry. -/
def keyOf (state : BeaconState preset .pq) (index : ValidatorIndex) : Option (PQData) :=
  (state.validators.data[index.toNat]?).map fun v => v.xmssPubkey ++ v.vrfRoot

/-- The activation eligibility epoch of a validator, `FAR_FUTURE_EPOCH` past the registry. -/
def eligibilityOf (state : BeaconState preset .pq) (index : ValidatorIndex) : Epoch :=
  (state.validators.data[index.toNat]?.map (·.activationEligibilityEpoch)).getD FAR_FUTURE_EPOCH

/-- `is_registered_validator`. -/
def isRegistered (state : BeaconState preset .pq) (index : ValidatorIndex) : Bool :=
  ((regsOf state).map (·.validatorIndex)).contains index

/-- The K0 invariant over a ghost set `L` of legacy validators.

A legacy validator holds keys derived from its BLS key.

Every index of `L` is in the registry, and its validator has exited by the current epoch.

It also was never activated, activates only after its exit, or exited by `F`.

The record holds the derived key in place of the BLS key.

So the state does not tell a legacy validator from a registered one, and the steps carry `L`. -/
def LegacyExited (L : ValidatorIndex → Prop) (F : Epoch) (state : BeaconState preset .pq) :
    Prop :=
  ∀ i : ValidatorIndex, L i → i.toNat < state.validators.data.size ∧
    ∀ v : Validator, state.validators.data[i.toNat]? = some v →
      v.exitEpoch.toNat ≤ (getCurrentEpoch state).toNat ∧
        (v.activationEpoch = FAR_FUTURE_EPOCH ∨ v.exitEpoch.toNat < v.activationEpoch.toNat ∨
          v.exitEpoch.toNat ≤ F.toNat)

/-- `keyOf` finds a key exactly for a validator of the registry. -/
theorem keyOf_isSome_iff {s : BeaconState preset .pq} {i : ValidatorIndex} :
    (keyOf s i).isSome ↔ i.toNat < s.validators.data.size := by
  unfold keyOf
  rw [Option.isSome_map]
  constructor
  · intro present
    obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp present
    exact (Array.getElem?_eq_some_iff.mp found).1
  · intro inside
    rw [Array.getElem?_eq_getElem inside]
    rfl

/-- **K0 at one state.** Under `LegacyExited L F`, no validator of `L` is active from `F` on. -/
theorem legacy_not_active {L : ValidatorIndex → Prop} {F e : Epoch} {s : BeaconState preset .pq}
    (exited : LegacyExited L F s) {i : ValidatorIndex} (legacy : L i) {v : Validator}
    (found : s.validators.data[i.toNat]? = some v) (active : isActiveValidator v e = true)
    (late : F.toNat ≤ e.toNat) : False := by
  obtain ⟨-, never | after | early⟩ := (exited i legacy).2 v found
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

/-- One PQ step: the key of every validator of `before` is unchanged.

The registry does not shrink, the clock does not go back, and `LegacyExited` carries `L` to `L'`.

A step of a `KChain` fixes `L'` exactly (`legacyNext`); a `KStep` of a whole segment composes.

From the upgrade on, no PQ step writes the key fields of an existing validator. -/
structure KStep (before after : BeaconState preset .pq) (L L' : ValidatorIndex → Prop) :
    Prop where
  clock : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch after).toNat
  kept : ∀ i : ValidatorIndex, i.toNat < before.validators.data.size →
    keyOf after i = keyOf before i
  grows : before.validators.data.size ≤ after.validators.data.size
  exited : ∀ F, LegacyExited L F before → LegacyExited L' F after

/-- The state itself. -/
theorem KStep.refl (s : BeaconState preset .pq) (L : ValidatorIndex → Prop) : KStep s s L L where
  clock := Nat.le_refl _
  kept _ _ := rfl
  grows := Nat.le_refl _
  exited _ := id

/-- Stamped steps compose. -/
theorem KStep.trans {a b c : BeaconState preset .pq} {L₁ L₂ L₃ : ValidatorIndex → Prop}
    (ab : KStep a b L₁ L₂) (bc : KStep b c L₂ L₃) : KStep a c L₁ L₃ where
  clock := Nat.le_trans ab.clock bc.clock
  kept i inside := (bc.kept i (Nat.lt_of_lt_of_le inside ab.grows)).trans (ab.kept i inside)
  grows := Nat.le_trans ab.grows bc.grows
  exited F ex := bc.exited F (ab.exited F ex)

/-- One step creates a legacy validator at `n`, the old size of the registry.

It appends a validator there, and that validator exits at the step's epoch.

From 1747ff569 a deposit exits its new validator exactly when its key is legacy. -/
def LegacyCreated (before after : BeaconState preset .pq) : Prop :=
  before.validators.data.size < after.validators.data.size ∧
    ∃ v, after.validators.data[before.validators.data.size]? = some v ∧
      v.exitEpoch = getCurrentEpoch before

/-- The exact law of one step for the legacy set.

`L'` is `L`, and the validator the step creates at `n` if it is legacy (`LegacyCreated`). -/
def legacyNext (before after : BeaconState preset .pq) (L : ValidatorIndex → Prop) :
    ValidatorIndex → Prop :=
  fun i => L i ∨ (i.toNat = before.validators.data.size ∧ LegacyCreated before after)

/-- A step that keeps the size of the registry keeps the legacy set. -/
theorem legacyNext_of_size {before after : BeaconState preset .pq} {L : ValidatorIndex → Prop}
    (size : after.validators.data.size = before.validators.data.size) :
    legacyNext before after L = L := by
  funext i
  apply propext
  unfold legacyNext LegacyCreated
  constructor
  · rintro (legacy | ⟨-, grows, -⟩)
    · exact legacy
    · omega
  · exact .inl

/-- The PQ segment of a branch: a sequence of stamped steps, with the legacy set at its ends.

Each step fixes the legacy set after it by the exact law `legacyNext`.

Each step also adds at most one validator, so `legacyNext` sees every validator it creates.

So the set at the end is determined by the set at the start and the states.

The size bound is on the step of a chain, not a field of `KStep`.

A `KStep` also stands for a whole segment (`KStep.trans`, `KChain.keeps`). -/
inductive KChain : BeaconState preset .pq → BeaconState preset .pq → (ValidatorIndex → Prop) →
    (ValidatorIndex → Prop) → Prop
  | refl (s : BeaconState preset .pq) (L : ValidatorIndex → Prop) : KChain s s L L
  | step {a b c : BeaconState preset .pq} {L₁ L₃ : ValidatorIndex → Prop} :
      KStep a b L₁ (legacyNext a b L₁) →
      b.validators.data.size ≤ a.validators.data.size + 1 →
      KChain b c (legacyNext a b L₁) L₃ → KChain a c L₁ L₃

/-- A chain of stamped steps is one stamped step. -/
theorem KChain.keeps {x s : BeaconState preset .pq} {L L' : ValidatorIndex → Prop} :
    KChain x s L L' → KStep x s L L'
  | .refl s L => .refl s L
  | .step ab _ bc => ab.trans bc.keeps

/-- A chain glued after another. -/
theorem KChain.append {a b c : BeaconState preset .pq} {L₁ L₂ L₃ : ValidatorIndex → Prop} :
    KChain a b L₁ L₂ → KChain b c L₂ L₃ → KChain a c L₁ L₃
  | .refl _ _, bc => bc
  | .step ab single rest, bc => .step ab single (rest.append bc)

/-- **RegistrationsKept at PQ.** Take an index of the registry at the start of a segment.

Its XMSS key and VRF root are unchanged at the end of the segment.

That includes exit initiation. -/
theorem KChain.registrationsKept {x s : BeaconState preset .pq} {L L' : ValidatorIndex → Prop}
    {i : ValidatorIndex} (segment : KChain x s L L') (registered : (keyOf x i).isSome) :
    keyOf s i = keyOf x i :=
  segment.keeps.kept i (keyOf_isSome_iff.mp registered)

/-- On a chain from `x`, an index of the registry of `x` is legacy at the end iff at the start.

Each step adds only the index past its registry. -/
theorem KChain.legacy_lt_size_iff {x s : BeaconState preset .pq} {L₀ L : ValidatorIndex → Prop}
    (segment : KChain x s L₀ L) {i : ValidatorIndex} (inside : i.toNat < x.validators.data.size) :
    L i ↔ L₀ i := by
  induction segment with
  | refl => exact Iff.rfl
  | step ab _ _ ih =>
    rw [ih (Nat.lt_of_lt_of_le inside ab.grows)]
    unfold legacyNext
    constructor
    · rintro (legacy | ⟨at_n, -⟩)
      · exact legacy
      · omega
    · exact .inl

/-- **K0.** On a PQ segment from `r` with `LegacyExited L₀ F r`, every legacy validator has exited.

No validator of the legacy set at the end of the segment is active from `F` on. -/
theorem KChain.legacy_not_active {F e : Epoch} {r s : BeaconState preset .pq}
    {L₀ L : ValidatorIndex → Prop} (segment : KChain r s L₀ L) (exited : LegacyExited L₀ F r)
    {i : ValidatorIndex} (legacy : L i) {v : Validator}
    (found : s.validators.data[i.toNat]? = some v) (active : isActiveValidator v e = true)
    (late : F.toNat ≤ e.toNat) : False :=
  Ring.legacy_not_active (segment.keeps.exited F exited) legacy found active late

/-! ## Steps that change epochs only as an exit or an activation does -/

/-- How an exit or an activation may move one validator's epochs:
- the activation epoch stays, or it was `FAR_FUTURE_EPOCH` and becomes later than `cur`;
- the exit epoch stays, or it was `FAR_FUTURE_EPOCH`.

The key fields stay. -/
def EpochsMoved (cur : Nat) (v w : Validator) : Prop :=
  (w.activationEpoch = v.activationEpoch ∨
      (v.activationEpoch = FAR_FUTURE_EPOCH ∧ cur < w.activationEpoch.toNat)) ∧
    (w.exitEpoch = v.exitEpoch ∨ v.exitEpoch = FAR_FUTURE_EPOCH) ∧
    w.xmssPubkey = v.xmssPubkey ∧ w.vrfRoot = v.vrfRoot

theorem EpochsMoved.refl (cur : Nat) (v : Validator) : EpochsMoved cur v v :=
  ⟨.inl rfl, .inl rfl, rfl, rfl⟩

theorem EpochsMoved.trans {cur : Nat} {u v w : Validator} (uv : EpochsMoved cur u v)
    (vw : EpochsMoved cur v w) : EpochsMoved cur u w := by
  obtain ⟨a₁, e₁, k₁, r₁⟩ := uv
  obtain ⟨a₂, e₂, k₂, r₂⟩ := vw
  refine ⟨?_, ?_, k₂.trans k₁, r₂.trans r₁⟩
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

/-- An exit or an activation keeps the K0 clause of one validator. -/
theorem EpochsMoved.exited {cur cur' : Nat} {F : Epoch} {v w : Validator}
    (moved : EpochsMoved cur v w) (clock : cur ≤ cur')
    (held : v.exitEpoch.toNat ≤ cur ∧
      (v.activationEpoch = FAR_FUTURE_EPOCH ∨ v.exitEpoch.toNat < v.activationEpoch.toNat ∨
        v.exitEpoch.toNat ≤ F.toNat)) :
    w.exitEpoch.toNat ≤ cur' ∧
      (w.activationEpoch = FAR_FUTURE_EPOCH ∨ w.exitEpoch.toNat < w.activationEpoch.toNat ∨
        w.exitEpoch.toNat ≤ F.toNat) := by
  obtain ⟨act, exit, -, -⟩ := moved
  obtain ⟨exitLe, clause⟩ := held
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have wExit := w.exitEpoch.toNat_lt
  have wAct := w.activationEpoch.toNat_lt
  have vAct := v.activationEpoch.toNat_lt
  have fLt := F.toNat_lt
  rcases exit with same | vFar
  · -- The exit stays.
    rw [same]
    refine ⟨Nat.le_trans exitLe clock, ?_⟩
    rcases act with sameAct | ⟨_, later⟩
    · rw [sameAct]; exact clause
    · exact .inr (.inl (Nat.lt_of_le_of_lt exitLe later))
  · -- The exit was `FAR_FUTURE_EPOCH`, so the current epoch is too, and nothing moves later.
    rw [vFar, far] at exitLe
    rw [vFar, far] at clause
    refine ⟨by omega, ?_⟩
    rcases act with sameAct | ⟨_, later⟩
    · rw [sameAct]
      rcases clause with never | after | early
      · exact .inl never
      · omega
      · exact .inr (.inr (by omega))
    · omega

/-- **A step that keeps the registry's size and keys, moving epochs as exits do, is stamped.**

It moves epochs only as an exit or an activation does.

It keeps the legacy set (`legacyNext_of_size`). -/
theorem KStep.of_frame {before after : BeaconState preset .pq} {L : ValidatorIndex → Prop}
    (clock : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch after).toNat)
    (size : after.validators.data.size = before.validators.data.size)
    (moved : ∀ (j : Nat) (w : Validator), after.validators.data[j]? = some w →
      ∃ v, before.validators.data[j]? = some v ∧
        EpochsMoved (getCurrentEpoch before).toNat v w) :
    KStep before after L (legacyNext before after L) where
  clock := clock
  kept i inside := by
    have inAfter : i.toNat < after.validators.data.size := size ▸ inside
    obtain ⟨v, found, -, -, key, root⟩ := moved _ _ (Array.getElem?_eq_getElem inAfter)
    unfold keyOf
    rw [Array.getElem?_eq_getElem inAfter, found]
    simp [key, root]
  grows := Nat.le_of_eq size.symm
  exited F ex i legacy := by
    rw [legacyNext_of_size size] at legacy
    obtain ⟨inside, each⟩ := ex i legacy
    refine ⟨size ▸ inside, fun w found => ?_⟩
    obtain ⟨v, foundBefore, move⟩ := moved _ w found
    exact move.exited clock (each v foundBefore)

/-! ## The ring's `process_registry_updates` -/

/-- What the fold of `processRegistryUpdates` keeps between two states.

They are the state it starts from and each state it reaches. -/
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

/-- The ring's `initiateValidatorExit` keeps the frame.

It changes the exit epoch only if it was `FAR_FUTURE_EPOCH`.

That fresh exit also writes the withdrawable epoch and both exit-churn fields. -/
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
    ⟨.inl rfl, .inr far, rfl, rfl⟩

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

/-- The ring's `processRegistryUpdates` keeps the frame.

It queues, and ejects through `initiateValidatorExit`.

It activates a validator whose activation epoch was `FAR_FUTURE_EPOCH`.

It activates it at `compute_activation_exit_epoch` of the current epoch, which is later. -/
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
    exact frame.put found ⟨.inl rfl, .inl rfl, rfl, rfl⟩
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
        exact frame.put found ⟨.inr ⟨far, later⟩, .inl rfl, rfl, rfl⟩
      · cases step; exact frame

/-- **The ring's `processRegistryUpdates` is a stamped step.** -/
theorem KStep.of_processRegistryUpdates {config : Config} {s t : RingState preset}
    {L : ValidatorIndex → Prop} (ok : processRegistryUpdates config s = .ok t) :
    KStep s.beacon t.beacon L (legacyNext s.beacon t.beacon L) := by
  obtain ⟨-, size, slot, -, moved⟩ := processRegistryUpdates_frame ok
  have clock : getCurrentEpoch t.beacon = getCurrentEpoch s.beacon := by
    unfold getCurrentEpoch; rw [slot]
  exact .of_frame (Nat.le_of_eq (by rw [clock])) size moved

/-! ## The new-validator branch of `apply_pending_deposit` at 1747ff569 (beacon-chain.md:2142) -/

/-- PQ `is_legacy_pubkey` of a deposit: its key field names a BLS key.

The validator it creates holds keys derived from that BLS key, and exits at once. -/
def depositIsLegacy (deposit : PendingDeposit) : Bool :=
  isLegacyPubkey deposit.pubkey.bytes

/-- The validator that `add_validator_to_registry` appends for a deposit at 1747ff569.

It is the deposit's validator, with the key of `compute_validator_deposit_pubkey` (9b46ad6ce).

Its VRF root is that of `compute_deposit_vrf_root`.

The 48-byte key field takes the request form of the XMSS key. -/
def depositValidatorPq (preset : Preset) (deposit : PendingDeposit) : Validator :=
  let key := computeValidatorDepositPubkey deposit.pubkey.bytes deposit.withdrawalCredentials
  { validatorOfDeposit preset .pq (requestPubkey key) deposit.withdrawalCredentials
      deposit.amount with
    xmssPubkey := key, vrfRoot := computeDepositVrfRoot deposit.pubkey.bytes deposit.signature }

/-- The new-validator branch of `apply_pending_deposit` [Modified in PQ:EIP8530] (1747ff569).

It runs from `index = get_index_for_new_validator(state)` on (:2142–2177), after the checks.

It appends the new validator with the keys its deposit names.

For a legacy deposit it exits the validator at once, without exit churn. -/
def addValidatorPq (config : Config) (state : BeaconState preset .pq) (deposit : PendingDeposit) :
    Except TransitionError (BeaconState preset .pq) := do
  let index ← liftAccessor (getIndexForNewValidator state)
  let state ← addValidatorToRegistry state
    (requestPubkey (computeValidatorDepositPubkey deposit.pubkey.bytes
        deposit.withdrawalCredentials)) deposit.withdrawalCredentials
    deposit.amount
  let validator ← liftAccessor (getValidator state index)
  -- `add_validator_to_registry(state, pubkey, compute_deposit_vrf_root(deposit), ...)`
  let keyed := { validator with
    xmssPubkey := computeValidatorDepositPubkey deposit.pubkey.bytes deposit.withdrawalCredentials
    vrfRoot := computeDepositVrfRoot deposit.pubkey.bytes deposit.signature }
  if !depositIsLegacy deposit then
    return ← liftAccessor (state.setValidator index keyed)
  -- `if is_legacy_pubkey(deposit.pubkey)`: the validator exits at once.
  let epoch := getCurrentEpoch state
  let withdrawableEpoch ← liftAccessor (liftArith
    (addChecked epoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
  liftAccessor (state.setValidator index { keyed with exitEpoch := epoch, withdrawableEpoch })

/-- A new validator keeps the registrations. -/
theorem addValidatorToRegistry_regsOf {s t : BeaconState preset .pq}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey withdrawalCredentials amount xmssPubkey vrfRoot =
      .ok t) :
    regsOf t = regsOf s := by
  have altair : Fork.altair ≤ Fork.pq := by decide
  unfold addValidatorToRegistry at computed
  simp only [altair, ↓reduceDIte, addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
  rfl

/-- What a successful `addValidatorPq` does: the deposit's validator at index `n`, the old size.

It holds the keys its deposit names; for a legacy deposit, it exits at once. -/
theorem addValidatorPq_cases {config : Config} {s t : BeaconState preset .pq}
    -- The deposit takes `s` to `t`.
    {deposit : PendingDeposit} (ok : addValidatorPq config s deposit = .ok t) :
    ∃ (index : ValidatorIndex) (u : BeaconState preset .pq)
      (inside : index.toNat < u.validators.data.size),
      -- The new index is the old size of the registry.
      index.toNat = s.validators.data.size ∧
      -- The state `u` has the deposit's validator at the end of the registry.
      u.validators.data = s.validators.data.push
        (validatorOfDeposit preset .pq
          (requestPubkey (computeValidatorDepositPubkey deposit.pubkey.bytes
              deposit.withdrawalCredentials))
          deposit.withdrawalCredentials deposit.amount) ∧
      -- The slot and the registrations are those of `s`.
      u.slot = s.slot ∧ regsOf u = regsOf s ∧
      -- A deposit that is not legacy writes the keys that it names.
      ((depositIsLegacy deposit = false ∧
          t = u.putValidator index.toNat inside (depositValidatorPq preset deposit)) ∨
        -- A legacy deposit writes them too, and exits the validator at once.
        (depositIsLegacy deposit = true ∧ ∃ w : Epoch,
          t = u.putValidator index.toNat inside
            { (depositValidatorPq preset deposit) with
              exitEpoch := getCurrentEpoch u, withdrawableEpoch := w })) := by
  unfold addValidatorPq at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  next index indexOk =>
  split at ok
  · cases ok
  next added addedOk =>
  split at ok
  · cases ok
  next v readOk =>
  have indexAt := (getIndexForNewValidator_ok_iff.mp (liftAccessor_ok.mp indexOk)).2
  have pushed := addValidatorToRegistry_validators_eq_push addedOk
  have found := getValidator_eq_ok_iff.mp (liftAccessor_ok.mp readOk)
  -- The validator read back is the one appended.
  have read : v = validatorOfDeposit preset .pq
      (requestPubkey (computeValidatorDepositPubkey deposit.pubkey.bytes
          deposit.withdrawalCredentials))
      deposit.withdrawalCredentials deposit.amount := by
    rw [pushed, indexAt, Array.getElem?_push_size] at found
    exact (Option.some.inj found).symm
  subst read
  by_cases legacy : depositIsLegacy deposit = true
  · simp only [legacy, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    · cases ok
    next w _ =>
    obtain ⟨inside, rfl⟩ := setValidator_ok (liftAccessor_ok.mp ok)
    exact ⟨index, added, inside, indexAt, pushed, addValidatorToRegistry_slot addedOk,
      addValidatorToRegistry_regsOf addedOk, .inr ⟨legacy, w, rfl⟩⟩
  · have fresh : depositIsLegacy deposit = false := by simpa using legacy
    simp only [fresh, Bool.not_false, ↓reduceIte] at ok
    obtain ⟨inside, rfl⟩ := setValidator_ok (liftAccessor_ok.mp ok)
    exact ⟨index, added, inside, indexAt, pushed, addValidatorToRegistry_slot addedOk,
      addValidatorToRegistry_regsOf addedOk, .inl ⟨fresh, rfl⟩⟩

/-- Everything the stamped-step laws read of a successful `addValidatorPq`.

The new validator is at the old size `n`.

It holds the XMSS key and VRF root its deposit names, and is not activated.

It has exited at once exactly when its deposit is legacy. -/
theorem addValidatorPq_summary {config : Config} {s t : BeaconState preset .pq}
    {deposit : PendingDeposit} (ok : addValidatorPq config s deposit = .ok t) :
    ∃ index : ValidatorIndex, index.toNat = s.validators.data.size ∧
      t.validators.data.size = s.validators.data.size + 1 ∧
      getCurrentEpoch t = getCurrentEpoch s ∧ regsOf t = regsOf s ∧
      (∀ j < s.validators.data.size, t.validators.data[j]? = s.validators.data[j]?) ∧
      ∃ w, t.validators.data[index.toNat]? = some w ∧
        w.xmssPubkey = computeValidatorDepositPubkey deposit.pubkey.bytes
            deposit.withdrawalCredentials ∧
        w.vrfRoot = computeDepositVrfRoot deposit.pubkey.bytes deposit.signature ∧
        w.activationEpoch = FAR_FUTURE_EPOCH ∧
        (depositIsLegacy deposit = true → w.exitEpoch = getCurrentEpoch s) ∧
        (depositIsLegacy deposit = false → w.exitEpoch = FAR_FUTURE_EPOCH) := by
  obtain ⟨index, u, inside, indexAt, uvals, uslot, uregs, branch⟩ := addValidatorPq_cases ok
  have uclock : getCurrentEpoch u = getCurrentEpoch s := by
    unfold getCurrentEpoch; rw [uslot]
  have usize : u.validators.data.size = s.validators.data.size + 1 := by rw [uvals]; simp
  -- Writing the new index keeps the other validators, the clock and the registrations.
  have put : ∀ x : Validator, (u.putValidator index.toNat inside x).validators.data.size =
        s.validators.data.size + 1 ∧
      getCurrentEpoch (u.putValidator index.toNat inside x) = getCurrentEpoch s ∧
      regsOf (u.putValidator index.toNat inside x) = regsOf s ∧
      (∀ j < s.validators.data.size,
        (u.putValidator index.toNat inside x).validators.data[j]? = s.validators.data[j]?) ∧
      (u.putValidator index.toNat inside x).validators.data[index.toNat]? = some x := by
    intro x
    have read : ∀ j, (u.putValidator index.toNat inside x).validators.data[j]? =
        if index.toNat = j then some x else u.validators.data[j]? := by
      intro j
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.set,
        Array.getElem?_set]
    refine ⟨by simpa [BeaconState.putValidator] using usize, uclock, uregs,
      fun j below => ?_, by rw [read]; simp⟩
    rw [read, uvals, Array.getElem?_push, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    simp only [ite_eq_right_iff]
    omega
  have far : (validatorOfDeposit preset .pq
      (requestPubkey (computeValidatorDepositPubkey deposit.pubkey.bytes
          deposit.withdrawalCredentials)) deposit.withdrawalCredentials
      deposit.amount).exitEpoch = FAR_FUTURE_EPOCH := rfl
  rcases branch with ⟨fresh, rfl⟩ | ⟨legacy, w, rfl⟩
  · obtain ⟨size, clock, regs, old, new⟩ := put (depositValidatorPq preset deposit)
    refine ⟨index, indexAt, size, clock, regs, old, _, new, rfl, rfl, rfl, ?_, fun _ => far⟩
    intro legacy
    rw [fresh] at legacy
    cases legacy
  · obtain ⟨size, clock, regs, old, new⟩ := put
      { (depositValidatorPq preset deposit) with
        exitEpoch := getCurrentEpoch u, withdrawableEpoch := w }
    refine ⟨index, indexAt, size, clock, regs, old, _, new, rfl, rfl, rfl, fun _ => uclock, ?_⟩
    intro fresh
    rw [legacy] at fresh
    cases fresh

/-- **The new validator of a deposit is a stamped step.**

The legacy set gains the new validator exactly when the deposit exits it at once (`legacyNext`).

`addValidatorPq_legacyCreated` says that this is a legacy deposit. -/
theorem KStep.of_addValidatorPq {config : Config} {s t : BeaconState preset .pq}
    {L : ValidatorIndex → Prop} {deposit : PendingDeposit}
    (ok : addValidatorPq config s deposit = .ok t) : KStep s t L (legacyNext s t L) := by
  obtain ⟨index, indexAt, size, clock, -, old, w, found, -, -, never, -, -⟩ :=
    addValidatorPq_summary ok
  refine ⟨Nat.le_of_eq (by rw [clock]), fun i inside => ?_, by omega, ?_⟩
  · unfold keyOf
    rw [old _ inside]
  · intro F ex i legacy
    rcases legacy with legacy | ⟨at_n, -, created, createdAt, exitNow⟩
    · -- A legacy index is in the old registry, whose validators the deposit keeps.
      obtain ⟨inside, each⟩ := ex i legacy
      refine ⟨by omega, fun v read => ?_⟩
      rw [old _ inside] at read
      rw [clock]
      exact each v read
    · -- The new validator exits at the step's epoch, and was never activated.
      refine ⟨by omega, fun v read => ?_⟩
      rw [indexAt] at found
      rw [at_n, found] at read
      rw [found] at createdAt
      cases read
      cases createdAt
      rw [clock, exitNow]
      exact ⟨Nat.le_refl _, .inl never⟩

/-- A deposit adds one validator. -/
theorem addValidatorPq_size {config : Config} {s t : BeaconState preset .pq}
    {deposit : PendingDeposit} (ok : addValidatorPq config s deposit = .ok t) :
    t.validators.data.size = s.validators.data.size + 1 :=
  let ⟨_, _, size, _⟩ := addValidatorPq_summary ok
  size

/-- **The exact law at a deposit.** A deposit creates a legacy validator iff its key is.

Its key field names a BLS key (`is_legacy_pubkey`); the preset has two slots an epoch. -/
theorem addValidatorPq_legacyCreated (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {config : Config} {s t : BeaconState preset .pq} {deposit : PendingDeposit}
    (ok : addValidatorPq config s deposit = .ok t) :
    LegacyCreated s t ↔ depositIsLegacy deposit = true := by
  obtain ⟨index, indexAt, size, -, -, -, w, found, -, -, -, exitLegacy, exitFresh⟩ :=
    addValidatorPq_summary ok
  rw [indexAt] at found
  constructor
  · rintro ⟨-, v, read, exitNow⟩
    rw [found] at read
    cases read
    cases legacy : depositIsLegacy deposit
    · -- A deposit of a new key leaves its validator unexited, past the current epoch.
      have far := currentEpoch_lt_far twoSlots s
      rw [exitFresh legacy] at exitNow
      rw [← exitNow] at far
      omega
    · rfl
  · intro legacy
    exact ⟨by omega, w, found, exitLegacy legacy⟩

/-- A deposit that is not legacy gives its new validator the XMSS key its key field names.

It gives the VRF root of its signature field, and does not exit the validator.

The legacy set after the step is the one before it (`legacyNext`).

So the new validator holds a key of its own, not one derived from a BLS key. -/
theorem addValidatorPq_notLegacy (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {config : Config} {s t : BeaconState preset .pq} {L : ValidatorIndex → Prop}
    {deposit : PendingDeposit} (ok : addValidatorPq config s deposit = .ok t)
    (fresh : depositIsLegacy deposit = false) :
    ∃ (index : ValidatorIndex) (w : Validator), index.toNat = s.validators.data.size ∧
      t.validators.data[index.toNat]? = some w ∧
      w.xmssPubkey = requestXmssPubkey deposit.pubkey.bytes ∧
      w.vrfRoot = deposit.signature.extract 0 40 ∧ w.exitEpoch = FAR_FUTURE_EPOCH ∧
      legacyNext s t L = L := by
  obtain ⟨index, indexAt, -, -, -, -, w, found, key, root, -, -, far⟩ := addValidatorPq_summary ok
  have notLegacy : isLegacyPubkey deposit.pubkey.bytes = false := fresh
  -- A deposit that is not legacy creates no legacy validator.
  have notCreated : ¬ LegacyCreated s t := fun created => by
    have legacy := (addValidatorPq_legacyCreated twoSlots ok).mp created
    rw [fresh] at legacy
    cases legacy
  refine ⟨index, w, indexAt, found, ?_, ?_, far fresh, ?_⟩
  · rw [key, computeValidatorDepositPubkey, notLegacy]
    rfl
  · rw [root, computeDepositVrfRoot, notLegacy]
    rfl
  · funext i
    apply propext
    unfold legacyNext
    exact ⟨fun step => step.resolve_right fun ⟨_, created⟩ => notCreated created, .inl⟩

#print axioms KChain.legacy_not_active
#print axioms KStep.trans
#print axioms EpochsMoved.exited
#print axioms legacyNext_of_size
#print axioms KChain.registrationsKept
#print axioms KStep.of_frame
#print axioms KStep.of_processRegistryUpdates
#print axioms KStep.of_addValidatorPq
#print axioms addValidatorPq_legacyCreated
#print axioms KChain.legacy_lt_size_iff
#print axioms addValidatorPq_notLegacy

end EthLib.Consensus.Ring
