import PqRing.Model
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Transition.PqDepositIdentity
import EthLib.Consensus.DepositPubkey

/-!
# Every validator active from the upgrade holds a registered key, fixed for its life

Ring lane R2, rows K0–K2 (#13 r640, a5f9's scoping, r667's separator). Spec: consensus-specs
`pq-fast/gloas-min-ring` at ff6b25d3e, `specs/_features/pq/`.

At pq-orbit 1747ff569 (`specs/_features/pq/`) no PQ step writes or removes a registration.

The new-validator branch of `apply_pending_deposit` (beacon-chain.md:2142–2177) writes the keys.

It is `addValidatorPq` below.

The new validator holds the key of `compute_deposit_pubkey`.

Its VRF root is that of `compute_deposit_vrf_root`.

A validator from a legacy deposit, whose key field names a BLS key, exits at once (EIP-8530).

The statements, over `KChain r s`, a PQ segment of stamped steps from the upgrade output `r`:
- **K0** `KChain.registered_of_active`: a validator active at an epoch `e ≥ F`, the upgrade epoch,
  is registered. The invariant is `Exited F`: an unregistered validator has exited by the current
  epoch, and either was never activated, activates only after its exit, or exited by `F`.
- **K2** `upgrade_depositKey` in `PqRing.Upgrade`: a validator created at PQ keeps its record key.

  `addValidatorPq_summary` gives that key, and whether the deposit was legacy.

  That the key bytes are unique across indices is not claimed.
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

/-- The PQ key of a validator, its XMSS key then its VRF root, as the record holds them.

They are `state.validators[index].pubkey` and `.vrf_root` from the upgrade on (ring spec 1747ff569).

It is `none` past the registry. -/
def keyOf (state : BeaconState preset .pq) (index : ValidatorIndex) : Option (Vector UInt8 72) :=
  (state.validators.data[index.toNat]?).map fun v => v.xmssPubkey ++ v.vrfRoot

/-- The activation eligibility epoch of a validator, `FAR_FUTURE_EPOCH` past the registry. -/
def eligibilityOf (state : BeaconState preset .pq) (index : ValidatorIndex) : Epoch :=
  (state.validators.data[index.toNat]?.map (·.activationEligibilityEpoch)).getD FAR_FUTURE_EPOCH

/-- `is_registered_validator`. -/
def isRegistered (state : BeaconState preset .pq) (index : ValidatorIndex) : Bool :=
  ((regsOf state).map (·.validatorIndex)).contains index

/-- The K0 invariant: every unregistered validator has exited by the current epoch, and was never
activated, activates only after its exit, or exited by `F`. -/
def Exited (F : Epoch) (state : BeaconState preset .pq) : Prop :=
  ∀ (i : ValidatorIndex) (v : Validator), state.validators.data[i.toNat]? = some v →
    keyOf state i = none →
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

/-- One PQ step: the key of every validator of `before` is unchanged.

The registry does not shrink, the clock does not go back, and `Exited` is kept.

From the upgrade on, no PQ step writes the key fields of an existing validator. -/
structure KStep (before after : BeaconState preset .pq) : Prop where
  clock : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch after).toNat
  kept : ∀ i : ValidatorIndex, i.toNat < before.validators.data.size →
    keyOf after i = keyOf before i
  grows : before.validators.data.size ≤ after.validators.data.size
  exited : ∀ F, Exited F before → Exited F after

/-- The state itself. -/
theorem KStep.refl (s : BeaconState preset .pq) : KStep s s where
  clock := Nat.le_refl _
  kept _ _ := rfl
  grows := Nat.le_refl _
  exited _ := id

/-- Stamped steps compose. -/
theorem KStep.trans {a b c : BeaconState preset .pq} (ab : KStep a b) (bc : KStep b c) :
    KStep a c where
  clock := Nat.le_trans ab.clock bc.clock
  kept i inside := (bc.kept i (Nat.lt_of_lt_of_le inside ab.grows)).trans (ab.kept i inside)
  grows := Nat.le_trans ab.grows bc.grows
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
  segment.keeps.kept i (keyOf_isSome_iff.mp registered)

/-- **K0.** On a PQ segment from `r` with `Exited F r`, every validator active at
an epoch `e ≥ F` is registered. -/
theorem KChain.registered_of_active {F e : Epoch} {r s : BeaconState preset .pq}
    (segment : KChain r s) (exited : Exited F r) {i : ValidatorIndex}
    {v : Validator} (found : s.validators.data[i.toNat]? = some v)
    (active : isActiveValidator v e = true) (late : F.toNat ≤ e.toNat) : (keyOf s i).isSome :=
  Ring.registered_of_active (segment.keeps.exited F exited) found active late

/-! ## Steps that change epochs only as an exit or an activation does -/

/-- How an exit or an activation may move one validator's epochs.

The activation epoch stays, or it was `FAR_FUTURE_EPOCH` and becomes later than `cur`.

The exit epoch stays, or it was `FAR_FUTURE_EPOCH`.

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

/-- **A step that keeps the size of the registry, and every key, is a stamped step.**

It may move epochs only as an exit or an activation does. -/
theorem KStep.of_frame {before after : BeaconState preset .pq}
    (clock : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch after).toNat)
    (size : after.validators.data.size = before.validators.data.size)
    (moved : ∀ (j : Nat) (w : Validator), after.validators.data[j]? = some w →
      ∃ v, before.validators.data[j]? = some v ∧
        EpochsMoved (getCurrentEpoch before).toNat v w) :
    KStep before after where
  clock := clock
  kept i inside := by
    have inAfter : i.toNat < after.validators.data.size := size ▸ inside
    obtain ⟨v, found, -, -, key, root⟩ := moved _ _ (Array.getElem?_eq_getElem inAfter)
    unfold keyOf
    rw [Array.getElem?_eq_getElem inAfter, found]
    simp [key, root]
  grows := Nat.le_of_eq size.symm
  exited F ex i w found absent := by
    -- A validator of the registry has a key, so `absent` names no validator.
    unfold keyOf at absent
    rw [found] at absent
    cases absent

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
    (ok : processRegistryUpdates config s = .ok t) :
    KStep s.beacon t.beacon := by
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

It is the deposit's validator, with the key of `compute_deposit_pubkey`.

Its VRF root is that of `compute_deposit_vrf_root`.

The 48-byte key field takes the request form of the XMSS key. -/
def depositValidatorPq (preset : Preset) (deposit : PendingDeposit) : Validator :=
  let key := computeDepositPubkey deposit.pubkey.bytes
  { getValidatorFromDeposit preset .pq (requestPubkey key) deposit.withdrawalCredentials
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
    (requestPubkey (computeDepositPubkey deposit.pubkey.bytes)) deposit.withdrawalCredentials
    deposit.amount
  let validator ← liftAccessor (getValidator state index)
  -- `add_validator_to_registry(state, pubkey, compute_deposit_vrf_root(deposit), ...)`
  let keyed := { validator with
    xmssPubkey := computeDepositPubkey deposit.pubkey.bytes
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
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey withdrawalCredentials amount = .ok t) :
    regsOf t = regsOf s := by
  have altair : Fork.altair ≤ Fork.pq := by decide
  unfold addValidatorToRegistry at computed
  simp only [altair, ↓reduceDIte, addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
  rfl

/-- What a successful `addValidatorPq` does: the deposit's validator at index `n`, the old size.

It holds the keys its deposit names; for a legacy deposit, it exits at once. -/
theorem addValidatorPq_cases {config : Config} {s t : BeaconState preset .pq}
    {deposit : PendingDeposit} (ok : addValidatorPq config s deposit = .ok t) :
    ∃ (index : ValidatorIndex) (u : BeaconState preset .pq)
      (inside : index.toNat < u.validators.data.size),
      index.toNat = s.validators.data.size ∧
      u.validators.data = s.validators.data.push
        (getValidatorFromDeposit preset .pq
          (requestPubkey (computeDepositPubkey deposit.pubkey.bytes))
          deposit.withdrawalCredentials deposit.amount) ∧
      u.slot = s.slot ∧ regsOf u = regsOf s ∧
      ((depositIsLegacy deposit = false ∧
          t = u.putValidator index.toNat inside (depositValidatorPq preset deposit)) ∨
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
  have read : v = getValidatorFromDeposit preset .pq
      (requestPubkey (computeDepositPubkey deposit.pubkey.bytes))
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
        w.xmssPubkey = computeDepositPubkey deposit.pubkey.bytes ∧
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
  have far : (getValidatorFromDeposit preset .pq
      (requestPubkey (computeDepositPubkey deposit.pubkey.bytes)) deposit.withdrawalCredentials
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

/-- A deposit that is not legacy gives its new validator the XMSS key its key field names.

It gives the VRF root of its signature field, and does not exit the validator.

So the new validator holds a key of its own, not one derived from a BLS key. -/
theorem addValidatorPq_notLegacy {config : Config} {s t : BeaconState preset .pq}
    {deposit : PendingDeposit} (ok : addValidatorPq config s deposit = .ok t)
    (fresh : depositIsLegacy deposit = false) :
    ∃ (index : ValidatorIndex) (w : Validator), index.toNat = s.validators.data.size ∧
      t.validators.data[index.toNat]? = some w ∧
      w.xmssPubkey = requestXmssPubkey deposit.pubkey.bytes ∧
      w.vrfRoot = deposit.signature.extract 0 36 ∧ w.exitEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨index, indexAt, -, -, -, -, w, found, key, root, -, -, far⟩ := addValidatorPq_summary ok
  have notLegacy : isLegacyPubkey deposit.pubkey.bytes = false := fresh
  refine ⟨index, w, indexAt, found, ?_, ?_, far fresh⟩
  · rw [key, computeDepositPubkey, notLegacy]
    rfl
  · rw [root, computeDepositVrfRoot, notLegacy]
    rfl

/-- **The new validator of a deposit is a stamped step.** -/
theorem KStep.of_addValidatorPq {config : Config} {s t : BeaconState preset .pq}
    {deposit : PendingDeposit} (ok : addValidatorPq config s deposit = .ok t) : KStep s t := by
  obtain ⟨-, -, size, clock, -, old, -⟩ := addValidatorPq_summary ok
  refine ⟨Nat.le_of_eq (by rw [clock]), fun i inside => ?_, by omega, ?_⟩
  · unfold keyOf
    rw [old _ inside]
  · intro F ex i v read absent
    -- A validator of the registry has a key, so `absent` names no validator.
    unfold keyOf at absent
    rw [read] at absent
    cases absent

#print axioms KChain.registered_of_active
#print axioms KChain.registrationsKept
#print axioms KStep.of_frame
#print axioms KStep.of_processRegistryUpdates
#print axioms KStep.of_addValidatorPq
#print axioms addValidatorPq_notLegacy

end EthLib.Consensus.Ring
