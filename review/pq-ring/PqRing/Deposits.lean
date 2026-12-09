import PqRing.Model
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Mutators

/-!
# A deposit's registration, and when it makes an attesting candidate (lane R3, Deposits row)

At PQ (consensus-specs 1dd41bfa6, as at e181c0d1e) a deposit to a new XMSS key registers its
validator whenever the key is not registered yet, whatever its balance. A new validator that then
has no registration (a non-XMSS key, or an XMSS key registered already) exits at once: its exit
epoch is the current epoch and it is withdrawable `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` later. A
new index that an older registration already names is not exited (the spec's
`is_registered_validator` check after the append, r667). The function is R5's mirror of
`apply_pending_deposit` in `EthLib.Consensus.applyPendingDeposit` (`work/fradamt/pq-ring`).
Activations follow Electra's `process_registry_updates` (`PqRing.Model.processRegistryUpdates`),
and a candidate is any validator active at the epoch and not slashed, in index order.

## Results

- **Deposits.** `applyPendingDeposit_newKey` (D1): a deposit to a new key changes nothing, or
  appends its validator at index `i`, the registry size. It appends the registration
  `⟨i, depositPqData d⟩` exactly when the deposit is XMSS and its key is unregistered
  (`depositRegisters`). The appended validator is the deposit's validator if it registers or an
  older registration names `i`, and otherwise that validator with exit epoch `current` and
  withdrawable epoch `current + MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.
  `applyPendingDeposit_knownKey` (D2): a deposit to a known key changes no validator and no
  registration. `applyPendingDeposit_newKey_not_candidate` (D3): in the state after the
  deposit, the new index is no candidate at any queried epoch; its activation epoch is
  `FAR_FUTURE_EPOCH` in every arm.
  `applyPendingDeposit_registered_nodup` (D1′): registration indices stay without duplicates.
- **Registry pass.** `processRegistryUpdates_validator`: each validator ends the pass in one of
  four outcomes (`RegistryOutcome`): queued, with eligibility `current + 1`; ejected (the pass
  calls `initiateValidatorExit`), with its eligibility and activation epochs kept; activated at
  `computeActivationExitEpoch current` by the activation test; or unchanged. The finalized
  checkpoint, the registrations, the attesting sets and the entry balance stay.
  `processRegistryUpdates_queue` (D4) and `processRegistryUpdates_activation` (D5) read off the
  queue and activation outcomes.
- **Q.** `processRegistryUpdates_activation_eligible` (D6): an activation has an eligibility
  epoch at or below the finalized epoch, so, if the finalized epoch is below `FAR_FUTURE_EPOCH`,
  one other than `FAR_FUTURE_EPOCH`. `Q_fails_at_far_finality` checks in the kernel that the
  premise is needed.
- **Candidacy.** `mem_getAttestingCandidates_iff` (D7): for an indexable registry, `i` is a
  candidate at `e` exactly when its validator is active at `e` and not slashed. Registration and
  finalized eligibility are no longer read. `not_candidate_of_exit_le_activation`: a validator
  whose exit epoch is at or before its activation epoch is a candidate at no epoch of that
  state. For later states of a validator exited at deposit, this lemma applies once exit ≤
  activation still holds there: the registry pass keeps a finite exit epoch and activates only at
  `current + 1 + MAX_SEED_LOOKAHEAD` (D5, `processRegistryUpdates_activation`), and the clock only
  moves forward, so an activation set later lands after the exit. That run argument is not a
  theorem here.
- **Key ownership (documented property, upstream EIP-8530 behaviour).** The first depositor to
  an XMSS-derived key holds it, unless a preregistration binding exists (EIP-8205): a deposit to a
  name that exists is credited whatever its credentials. Since spec 0ea9ee01d that costs one
  minimum deposit. `processDepositRequest_drops_unbound` proves the binding case: with a binding
  for the key in state, a request with other credentials or another VRF root is dropped. The
  binding protects only a key whose binding is stored before any deposit names it; see pq-cl
  investigations/reviews/deposit-path-recheck.md for the front-running and griefing cases.

## Premises, named

- `finalized < FAR_FUTURE_EPOCH` for Q, as in r483. On a run it is `checkpoints_ne_far` of the
  run invariant, as `Run.activatedEligible` uses it.
- `fits` (registry size ≤ `2^64`) for candidacy: a position of `2^64` or more wraps onto another
  index, where the spec fails. On a run it holds because `getIndexForNewValidator` refuses a
  registry of `2^64`.
- `registrationsInRegistry` (every registration index is below the registry size) for
  `applyPendingDeposit_registered_nodup`. It is a run invariant, to be discharged by L8's
  `RegistrationsAppend`.

## Timeline

A deterministic corollary for one path: a successful deposit at the transition out of epoch `E₀`
that appends a new XMSS validator and registers it (D1). Registration no longer implies an
activation balance; the queue guard still needs `activation_eligibility_epoch = FAR_FUTURE_EPOCH`
and `MIN_ACTIVATION_BALANCE` ≤ effective balance at a successful registry pass.

- Registry updates run before pending deposits, so the first pass that can queue it is at the
  transition out of `E₀ + 1`, which sets eligibility `E₀ + 2` (D4) if the guard holds then. An
  underfunded registered validator waits at eligibility `FAR_FUTURE_EPOCH` until a top-up.
- If a later pass, at the transition out of some `E'`, activates it, the activation epoch is
  `A = E' + 1 + MAX_SEED_LOOKAHEAD` (D5).
- With `MIN_SEED_LOOKAHEAD = 1`, the attesting-set update at the transition out of `A − 2` is the
  first that considers it, for epoch `A`, provided it is then active at `A` and unslashed.
- Being a candidate does not mean being selected: core admission and the orbit draw can both miss
  it (`compute_attesting_set`).
- A scheduled exit alone does not end candidacy before the exit epoch: candidacy reads activity
  at the epoch, not whether an exit is assigned.
-/

namespace EthLib.Consensus.Ring

open Base Uint64 PqDepositIdentity

variable {preset : Preset} {config : Config}

/-! ## Deposits -/

/-- The registrations of a PQ state. -/
abbrev registrationsOf (b : BeaconState preset .pq) : Array ValidatorPQRegistration :=
  (b.validatorPqRegistrations (by decide)).data

/-- Whether the new validator of deposit `d` registers: an XMSS deposit whose key no
registration holds. -/
def depositRegisters (b : BeaconState preset .pq) (d : PendingDeposit) : Bool :=
  isXmssDeposit d && !isRegisteredXmssPubkey b (by decide) (xmssPubkeyOf d.pubkey)

/-- The validator a deposit creates. -/
abbrev depositValidator (d : PendingDeposit) : Validator :=
  getValidatorFromDeposit preset .pq d.pubkey d.withdrawalCredentials d.amount

/-- Whether an older registration names index `i`. -/
def namedBefore (b : BeaconState preset .pq) (i : ValidatorIndex) : Bool :=
  (registrationsOf b).any (·.validatorIndex == i)

/-- A new validator keeps the registrations. -/
theorem addValidatorToRegistry_registrations {b b' : BeaconState preset .pq} {pubkey}
    {credentials : Bytes32} {amount : Gwei}
    (h : addValidatorToRegistry b pubkey credentials amount = .ok b') :
    registrationsOf b' = registrationsOf b := by
  unfold addValidatorToRegistry at h
  simp only [show Fork.altair ≤ Fork.pq from by decide, ↓reduceDIte, addValidatorToRegistryAltair,
    liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

/-- D1. A deposit to a key that no validator has changes nothing, or appends a validator at
index `i`, the registry size. It appends the registration `⟨i, depositPqData d⟩` exactly when
`depositRegisters`. The appended validator is the deposit's when it registers or an older
registration names `i`; otherwise it exits at once. -/
theorem applyPendingDeposit_newKey {checks : SignatureChecks} {b b' : BeaconState preset .pq}
    {d : PendingDeposit} (new : b.validators.data.findIdx? (·.pubkey == d.pubkey) = none)
    (h : applyPendingDeposit config checks b d = .ok b') :
    b' = b ∨
      ∃ i : ValidatorIndex, i.toNat = b.validators.data.size ∧
        registrationsOf b' = registrationsOf b ++
          (if depositRegisters b d then #[⟨i, depositPqData d⟩] else #[]) ∧
        ((depositRegisters b d || namedBefore b i) = true →
          b'.validators.data = b.validators.data.push (depositValidator (preset := preset) d)) ∧
        ((depositRegisters b d || namedBefore b i) = false →
          ∃ withdrawable, addChecked (getCurrentEpoch b) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
              .ok withdrawable ∧
            b'.validators.data = b.validators.data.push { depositValidator (preset := preset) d with
              exitEpoch := getCurrentEpoch b, withdrawableEpoch := withdrawable }) := by
  by_cases bls : d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
  · unfold applyPendingDeposit at h
    simp only [new, show Fork.hegota ≤ Fork.pq from by decide, bls, and_self, ↓reduceIte, pure,
      Except.pure, Except.ok.injEq] at h
    exact .inl h.symm
  rcases applyPendingDeposit_new_pq (Nat.le_refl _) new (by simp [bls]) h with ⟨rfl, -⟩ |
    ⟨-, added, addedOk, heze, index, idxOk, arm⟩
  · exact .inl rfl
  have pushed := addValidatorToRegistry_validators_eq_push addedOk
  have regs := addValidatorToRegistry_registrations addedOk
  have atEnd := (getIndexForNewValidator_ok_iff.mp idxOk).2
  have enter : mayEnter added heze d = depositRegisters b d := by
    simp only [mayEnter, depositRegisters, isRegisteredXmssPubkey]
    rw [show (added.validatorPqRegistrations heze).data = registrationsOf added from rfl, regs]
  have named : isRegisteredValidator added (Nat.le_refl _) index = namedBefore b index := by
    simp only [isRegisteredValidator, namedBefore]
    rw [show (added.validatorPqRegistrations _).data = registrationsOf added from rfl, regs]
  refine .inr ⟨index, atEnd, ?_, ?_, ?_⟩
  · rcases arm with ⟨m, rfl⟩ | ⟨m, -, rfl⟩ | ⟨m, -, val, wd, -, -, set⟩
    · rw [enter] at m
      simp [m, registrationsOf, registerDepositIdentity, regs]
    · rw [enter] at m
      simp [m, regs]
    · rw [enter] at m
      obtain ⟨_, rfl⟩ := setValidator_ok set
      change registrationsOf added = _
      simp [m, regs]
  · intro yes
    rcases arm with ⟨m, rfl⟩ | ⟨m, -, rfl⟩ | ⟨m, r, -⟩
    · exact pushed
    · exact pushed
    · rw [enter] at m; rw [named] at r
      simp [m, r] at yes
  · intro no
    rcases arm with ⟨m, -⟩ | ⟨m, r, -⟩ | ⟨-, -, val, wd, vOk, dOk, set⟩
    · rw [enter] at m; simp [m] at no
    · rw [enter] at m; rw [named] at r; simp [m, r] at no
    · have vIs : val = depositValidator (preset := preset) d := by
        rw [getValidator_eq_getValidatorAt, getValidatorAt_eq_ok_iff, pushed, atEnd,
          Array.getElem?_push_size] at vOk
        exact (Option.some.inj vOk).symm
      subst vIs
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      have slot : getCurrentEpoch added = getCurrentEpoch b :=
        by rw [getCurrentEpoch, getCurrentEpoch, addValidatorToRegistry_slot addedOk]
      refine ⟨wd, by rw [← slot]; exact dOk, ?_⟩
      rw [← slot]
      change added.validators.data.set index.toNat _ inside = _
      rw [show ∀ x, added.validators.data.set index.toNat x inside =
          added.validators.data.setIfInBounds index.toNat x from
        fun x => by simp [Array.setIfInBounds_def, inside], pushed, atEnd,
        Array.setIfInBounds_def]
      simp [Array.set_push]

/-- D2. A deposit to a known key changes no validator and no registration. -/
theorem applyPendingDeposit_knownKey {checks : SignatureChecks} {b b' : BeaconState preset .pq}
    {d : PendingDeposit} {position : Nat}
    (known : b.validators.data.findIdx? (·.pubkey == d.pubkey) = some position)
    (h : applyPendingDeposit config checks b d = .ok b') :
    b'.validators = b.validators ∧ registrationsOf b' = registrationsOf b := by
  obtain ⟨_, -, raised⟩ := applyPendingDeposit_known_increase known h
  obtain ⟨_, set⟩ := increaseBalance_ok raised
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact ⟨rfl, rfl⟩

/-! ## Candidacy -/

/-- D7. For an indexable registry, `i` is a candidate at `e` exactly when its validator is
active at `e` and not slashed. -/
theorem mem_getAttestingCandidates_iff {s : RingState preset} {i : ValidatorIndex} {e : Epoch}
    (fits : s.beacon.validators.data.size ≤ 2 ^ 64) :
    i ∈ getAttestingCandidates s e ↔
      ∃ v, s.beacon.validators.data[i.toNat]? = some v ∧ isActiveValidator v e = true ∧
        v.slashed = false := by
  unfold getAttestingCandidates
  constructor
  · intro h
    obtain ⟨⟨v, j⟩, at_j, out⟩ := List.mem_filterMap.mp h
    have at_j := List.mem_zipIdx_iff_getElem?.mp at_j
    simp only [Array.getElem?_toList] at at_j
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at out
    obtain ⟨cond, rfl⟩ := out
    have lt := (Array.getElem?_eq_some_iff.mp at_j).1
    have hj : j.toUInt64.toNat = j := Nat.mod_eq_of_lt (by omega)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at cond
    exact ⟨v, hj.symm ▸ at_j, cond.1, cond.2⟩
  · rintro ⟨v, at_i, active, clean⟩
    refine List.mem_filterMap.mpr ⟨(v, i.toNat), List.mem_zipIdx_iff_getElem?.mpr (by simp [at_i]),
      ?_⟩
    simp [active, clean]

/-- A validator whose exit epoch is at or before its activation epoch is active at no epoch, so
it is never a candidate. A validator with activation epoch `FAR_FUTURE_EPOCH` is a case. -/
theorem not_candidate_of_exit_le_activation {s : RingState preset} {i : ValidatorIndex}
    {v : Validator} (fits : s.beacon.validators.data.size ≤ 2 ^ 64)
    (at_i : s.beacon.validators.data[i.toNat]? = some v)
    (never : v.exitEpoch ≤ v.activationEpoch) (e : Epoch) :
    i ∉ getAttestingCandidates s e := by
  rw [mem_getAttestingCandidates_iff fits]
  rintro ⟨w, at_i', active, -⟩
  rw [at_i] at at_i'
  cases at_i'
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  exact absurd (UInt64.lt_of_le_of_lt (UInt64.le_trans never active.1) active.2) (UInt64.lt_irrefl _)

/-- D3. In the state right after a deposit to a new key, the new index (the old registry size)
is no candidate at any queried epoch: no validator was added, or the added one has activation
epoch `FAR_FUTURE_EPOCH`. This is a statement about that one state, not about later states of a
run. -/
theorem applyPendingDeposit_newKey_not_candidate {checks : SignatureChecks} {s : RingState preset}
    {b' : BeaconState preset .pq} {d : PendingDeposit}
    (new : s.beacon.validators.data.findIdx? (·.pubkey == d.pubkey) = none)
    (h : applyPendingDeposit config checks s.beacon d = .ok b') {i : ValidatorIndex}
    (fresh : i.toNat = s.beacon.validators.data.size) (e : Epoch) :
    i ∉ getAttestingCandidates { s with beacon := b' } e := by
  have small := i.toNat_lt
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  show i ∉ getAttestingCandidates ⟨b', s.attestingSets, s.coreEntryBalance⟩ e
  rcases applyPendingDeposit_newKey new h with rfl | ⟨_, _, -, kept, exited⟩
  · rw [mem_getAttestingCandidates_iff (show s.beacon.validators.data.size ≤ 2 ^ 64 by omega)]
    rintro ⟨v, at_i, -⟩
    simp [fresh] at at_i
  · cases yes : (depositRegisters s.beacon d || namedBefore s.beacon _)
    · obtain ⟨_, -, pushed⟩ := exited yes
      refine not_candidate_of_exit_le_activation (s := ⟨b', s.attestingSets, s.coreEntryBalance⟩)
        (by show b'.validators.data.size ≤ _; rw [pushed]; simp; omega)
        (by show b'.validators.data[i.toNat]? = _; rw [pushed, fresh]; exact Array.getElem?_push_size) ?_ e
      apply UInt64.le_iff_toNat_le.mpr
      have := (getCurrentEpoch s.beacon).toNat_lt
      simp only [getValidatorFromDeposit]
      omega
    · have pushed := kept yes
      refine not_candidate_of_exit_le_activation (s := ⟨b', s.attestingSets, s.coreEntryBalance⟩)
        (by show b'.validators.data.size ≤ _; rw [pushed]; simp; omega)
        (by show b'.validators.data[i.toNat]? = _; rw [pushed, fresh]; exact Array.getElem?_push_size) ?_ e
      exact UInt64.le_refl _

/-- The validator indices that registrations name, in registration order. -/
def registrationIndices (b : BeaconState preset .pq) : List ValidatorIndex :=
  (registrationsOf b).toList.map (·.validatorIndex)

/-- D1′. After a deposit, registration indices still have no duplicates, if every registration
names a validator in the registry. That premise is a run invariant (L8's `RegistrationsAppend`). -/
theorem applyPendingDeposit_registered_nodup {checks : SignatureChecks}
    {b b' : BeaconState preset .pq} {d : PendingDeposit}
    (registrationsInRegistry : ∀ r ∈ registrationsOf b,
      r.validatorIndex.toNat < b.validators.data.size)
    (nodup : (registrationIndices b).Nodup)
    (h : applyPendingDeposit config checks b d = .ok b') :
    (registrationIndices b').Nodup := by
  cases found : b.validators.data.findIdx? (·.pubkey == d.pubkey) with
  | some _ =>
    obtain ⟨-, regs⟩ := applyPendingDeposit_knownKey found h
    simpa [registrationIndices, regs] using nodup
  | none =>
    rcases applyPendingDeposit_newKey found h with rfl | ⟨i, fresh, regs, -⟩
    · exact nodup
    · have old : registrationIndices b' = registrationIndices b ++
          (if depositRegisters b d then [i] else []) := by
        simp only [registrationIndices, regs]
        split <;> simp
      rw [old]
      split
      · refine List.nodup_append.mpr ⟨nodup, List.nodup_singleton _, ?_⟩
        intro a ha c hc
        simp only [List.mem_singleton] at hc
        subst hc
        rintro rfl
        simp only [registrationIndices, List.mem_map, Array.mem_toList_iff] at ha
        obtain ⟨r, hr, rfl⟩ := ha
        have := registrationsInRegistry r hr
        omega
      · simpa using nodup

/-! ## The registry pass -/

/-- What a registry step leaves of the ring: the attesting sets, the entry balance, the finalized
checkpoint, the registrations and the registry size. -/
structure RegistryFrame (u u' : RingState preset) : Prop where
  sets : u'.attestingSets = u.attestingSets
  balance : u'.coreEntryBalance = u.coreEntryBalance
  finalized : u'.beacon.finalizedCheckpoint = u.beacon.finalizedCheckpoint
  registrations : registrationsOf u'.beacon = registrationsOf u.beacon
  size : u'.beacon.validators.data.size = u.beacon.validators.data.size

theorem RegistryFrame.refl (u : RingState preset) : RegistryFrame u u := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem RegistryFrame.trans {u v w : RingState preset} (a : RegistryFrame u v)
    (b : RegistryFrame v w) : RegistryFrame u w :=
  ⟨b.sets.trans a.sets, b.balance.trans a.balance, b.finalized.trans a.finalized,
    b.registrations.trans a.registrations, b.size.trans a.size⟩

/-- A write of one validator keeps the frame and every other position. -/
private theorem setValidatorAt_frame {u : RingState preset} {position : Nat} {v : Validator}
    {beacon : BeaconState preset .pq} (h : u.beacon.setValidatorAt position v = .ok beacon) :
    RegistryFrame u { u with beacon } ∧ beacon.validators.data[position]? = some v ∧
      ∀ q ≠ position, beacon.validators.data[q]? = u.beacon.validators.data[q]? := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok h
  refine ⟨⟨rfl, rfl, rfl, rfl, by simp [BeaconState.putValidator]⟩, ?_, fun q ne => ?_⟩
  · simp [BeaconState.putValidator, inside]
  · simp [BeaconState.putValidator, Ne.symm ne]

/-- `initiateValidatorExit` keeps the frame, every other position, and the eligibility and
activation epochs of the validator it exits. -/
theorem initiateValidatorExit_frame {u u' : RingState preset} {index : ValidatorIndex}
    {v : Validator} (at_i : u.beacon.validators.data[index.toNat]? = some v)
    (h : initiateValidatorExit config u index = .ok u') :
    RegistryFrame u u' ∧
      (∀ q ≠ index.toNat, u'.beacon.validators.data[q]? = u.beacon.validators.data[q]?) ∧
      ∃ w, u'.beacon.validators.data[index.toNat]? = some w ∧
        w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
        w.activationEpoch = v.activationEpoch := by
  unfold initiateValidatorExit at h
  have read : accessor (getValidator u.beacon index) = (.ok v : Except RingError Validator) := by
    simp [accessor, getValidator, at_i, Except.mapError]
  rw [read, ok_bind] at h
  by_cases started : (v.exitEpoch != FAR_FUTURE_EPOCH) = true
  · simp only [started, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨.refl _, fun _ _ => rfl, v, at_i, rfl, rfl⟩
  simp only [started, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨u₁, exitEpoch⟩, churn, h⟩ := bind_ok_iff.mp h
  obtain ⟨withdrawable, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨beacon, set, h⟩ := bind_ok_iff.mp h
  cases h
  -- The churn step writes only the two churn fields of the beacon state.
  have u₁Is : u₁.attestingSets = u.attestingSets ∧ u₁.coreEntryBalance = u.coreEntryBalance ∧
      u₁.beacon.finalizedCheckpoint = u.beacon.finalizedCheckpoint ∧
      registrationsOf u₁.beacon = registrationsOf u.beacon ∧
      u₁.beacon.validators = u.beacon.validators := by
    unfold computeExitEpochAndUpdateChurn at churn
    obtain ⟨_, -, churn⟩ := bind_ok_iff.mp churn
    obtain ⟨_, -, churn⟩ := bind_ok_iff.mp churn
    obtain ⟨⟨_, _⟩, -, churn⟩ := bind_ok_iff.mp churn
    cases churn
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨sets, balance, finalized, regs, validators⟩ := u₁Is
  have set' : u₁.beacon.setValidatorAt index.toNat
      { v with exitEpoch := exitEpoch, withdrawableEpoch := withdrawable } = .ok beacon := by
    rw [← setValidator_eq_setValidatorAt]; exact (mapError_ok_iff.mp set)
  obtain ⟨frame, here, others⟩ := setValidatorAt_frame set'
  refine ⟨⟨frame.sets.trans sets, frame.balance.trans balance, frame.finalized.trans finalized,
      frame.registrations.trans regs, by rw [frame.size, validators]⟩, fun q ne => ?_,
    _, here, rfl, rfl⟩
  rw [others q ne, validators]

/-- The four outcomes of the pass for a validator `v` that ends as `w`, at current epoch
`current`, activation epoch `activation` and finalized epoch `finalized`.

- queue: `v` joins the activation queue, with eligibility `current + 1`;
- eject: `v` is active at or below `EJECTION_BALANCE`, so the pass calls `initiateValidatorExit`
  (which leaves an exit already assigned as it is), its eligibility and activation epochs kept;
- activate: `v` passes the activation test, so it is activated at `activation`;
- keep: none of these. -/
def RegistryOutcome (config : Config) (current activation finalized : Epoch) (v w : Validator) :
    Prop :=
  (isEligibleForActivationQueue preset .pq v = true ∧
    ∃ e : Epoch, e.toNat = current.toNat + 1 ∧ w = { v with activationEligibilityEpoch := e }) ∨
  (isEligibleForActivationQueue preset .pq v = false ∧
    (isActiveValidator v current && v.effectiveBalance ≤ config.EJECTION_BALANCE) = true ∧
    w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
    w.activationEpoch = v.activationEpoch) ∨
  (isEligibleForActivationQueue preset .pq v = false ∧
    (isActiveValidator v current && v.effectiveBalance ≤ config.EJECTION_BALANCE) = false ∧
    v.activationEligibilityEpoch ≤ finalized ∧ v.activationEpoch = FAR_FUTURE_EPOCH ∧
    w = { v with activationEpoch := activation }) ∨
  (isEligibleForActivationQueue preset .pq v = false ∧
    (isActiveValidator v current && v.effectiveBalance ≤ config.EJECTION_BALANCE) = false ∧
    ¬(v.activationEligibilityEpoch ≤ finalized ∧ v.activationEpoch = FAR_FUTURE_EPOCH) ∧ w = v)

/-- A fold of per-position steps, each of which keeps the frame and the other positions and sends
the validator at its position to `P`, sends every validator at a position of the list to `P`. -/
private theorem foldlM_registry {f : RingState preset → Nat → Except RingError (RingState preset)}
    {P : Validator → Validator → Prop} {fin : Checkpoint}
    (step : ∀ u p u', u.beacon.finalizedCheckpoint = fin → f u p = .ok u' →
      ∃ v, u.beacon.validators.data[p]? = some v ∧ RegistryFrame u u' ∧
      (∀ q ≠ p, u'.beacon.validators.data[q]? = u.beacon.validators.data[q]?) ∧
      ∃ w, u'.beacon.validators.data[p]? = some w ∧ P v w) :
    ∀ (l : List Nat) (u t : RingState preset), u.beacon.finalizedCheckpoint = fin → l.Nodup →
      l.foldlM f u = .ok t →
      RegistryFrame u t ∧ (∀ q ∉ l, t.beacon.validators.data[q]? = u.beacon.validators.data[q]?) ∧
      ∀ q ∈ l, ∀ v, u.beacon.validators.data[q]? = some v →
        ∃ w, t.beacon.validators.data[q]? = some w ∧ P v w
  | [], u, t, _, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨.refl _, fun _ _ => rfl, fun _ q => by simp at q⟩
  | p :: rest, u, t, fixed, nodup, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨u₁, h₁, h⟩ := bind_ok_iff.mp h
    obtain ⟨v, at_p, frame, others, w, at_p', out⟩ := step u p u₁ fixed h₁
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nodup
    obtain ⟨frame', outside, inside⟩ :=
      foldlM_registry step rest u₁ t (frame.finalized.trans fixed) nodup h
    refine ⟨frame.trans frame', fun q notIn => ?_, fun q mem v' at_q => ?_⟩
    · simp only [List.mem_cons, not_or] at notIn
      rw [outside q notIn.2, others q notIn.1]
    · rcases List.mem_cons.mp mem with rfl | mem
      · rw [at_p] at at_q
        cases at_q
        exact ⟨w, by rw [outside q fresh, at_p'], out⟩
      · have ne : q ≠ p := fun e => fresh (e ▸ mem)
        exact inside q mem v' (by rw [others q ne, at_q])

/-- D4–D5 core. After a successful pass, every validator `v` at a position ends as some `w` in
one of the four outcomes of `RegistryOutcome`, with the activation epoch
`computeActivationExitEpoch current`. The pass keeps the frame. -/
theorem processRegistryUpdates_validator {s t : RingState preset}
    (h : processRegistryUpdates config s = .ok t) :
    RegistryFrame s t ∧ ∃ activation : Epoch,
      computeActivationExitEpoch preset (getCurrentEpoch s.beacon) = .ok activation ∧
      ∀ (q : Nat) (v : Validator), s.beacon.validators.data[q]? = some v →
        ∃ w, t.beacon.validators.data[q]? = some w ∧
        RegistryOutcome (preset := preset) config (getCurrentEpoch s.beacon) activation
          s.beacon.finalizedCheckpoint.epoch v w := by
  unfold processRegistryUpdates at h
  dsimp only at h
  obtain ⟨activation, hact, h⟩ := bind_ok_iff.mp h
  have hact' := mapError_ok_iff.mp hact
  -- Each step keeps the finalized checkpoint, so every step reads the finalized epoch of `s`.
  have pass := foldlM_registry (fin := s.beacon.finalizedCheckpoint)
    (P := RegistryOutcome (preset := preset) config (getCurrentEpoch s.beacon) activation
      s.beacon.finalizedCheckpoint.epoch) ?step _ s t rfl List.nodup_range h
  case step =>
    intro u p u' fixed hf
    obtain ⟨v, hv, hf⟩ := bind_ok_iff.mp hf
    have at_p : u.beacon.validators.data[p]? = some v :=
      getValidatorAt_eq_ok_iff.mp (mapError_ok_iff.mp hv)
    refine ⟨v, at_p, ?_⟩
    by_cases queue : isEligibleForActivationQueue preset .pq v = true
    · simp only [queue, ↓reduceIte] at hf
      obtain ⟨e', he', hf⟩ := bind_ok_iff.mp hf
      obtain ⟨beacon, set, hf⟩ := bind_ok_iff.mp hf
      simp only [pure, Except.pure, Except.ok.injEq] at hf
      subst hf
      obtain ⟨frame, here, others⟩ := setValidatorAt_frame (mapError_ok_iff.mp set)
      have e'Is := (addChecked_ok_iff.mp (mapError_ok_iff.mp he')).2
      rw [UInt64.toNat_one] at e'Is
      exact ⟨frame, others, _, here, .inl ⟨queue, e', e'Is, rfl⟩⟩
    have queue' : isEligibleForActivationQueue preset .pq v = false := by simpa using queue
    simp only [queue', Bool.false_eq_true, ↓reduceIte] at hf
    by_cases eject : (isActiveValidator v (getCurrentEpoch s.beacon) &&
        decide (v.effectiveBalance ≤ config.EJECTION_BALANCE)) = true
    · simp only [eject, ↓reduceIte] at hf
      obtain ⟨index, hidx, hf⟩ := bind_ok_iff.mp hf
      have hi : index.toNat = p := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp hidx)).2
      obtain ⟨frame, others, w, here, el, ac⟩ :=
        initiateValidatorExit_frame (by rw [hi]; exact at_p) hf
      rw [hi] at others here
      exact ⟨frame, others, w, here, .inr (.inl ⟨queue', eject, el, ac⟩)⟩
    have eject' : (isActiveValidator v (getCurrentEpoch s.beacon) &&
        decide (v.effectiveBalance ≤ config.EJECTION_BALANCE)) = false := by simpa using eject
    simp only [eject', Bool.false_eq_true, ↓reduceIte] at hf
    have test : isEligibleForActivation u.beacon v = true ↔
        (v.activationEligibilityEpoch ≤ s.beacon.finalizedCheckpoint.epoch ∧
          v.activationEpoch = FAR_FUTURE_EPOCH) := by
      simp [isEligibleForActivation, fixed]
    by_cases act : isEligibleForActivation u.beacon v = true
    · simp only [act, ↓reduceIte] at hf
      obtain ⟨beacon, set, hf⟩ := bind_ok_iff.mp hf
      simp only [pure, Except.pure, Except.ok.injEq] at hf
      subst hf
      obtain ⟨frame, here, others⟩ := setValidatorAt_frame (mapError_ok_iff.mp set)
      obtain ⟨le, far⟩ := test.mp act
      exact ⟨frame, others, _, here, .inr (.inr (.inl ⟨queue', eject', le, far, rfl⟩))⟩
    · simp only [act, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hf
      subst hf
      exact ⟨.refl _, fun _ _ => rfl, v, at_p,
        .inr (.inr (.inr ⟨queue', eject', fun h => act (test.mpr h), rfl⟩))⟩
  obtain ⟨frame, -, inside⟩ := pass
  refine ⟨frame, activation, hact', fun q v at_q => inside q ?_ v at_q⟩
  exact List.mem_range.mpr (Array.getElem?_eq_some_iff.mp at_q).1

/-- D4. A validator that may join the activation queue gets eligibility `current + 1`, and
nothing else of it changes. -/
theorem processRegistryUpdates_queue {s t : RingState preset}
    (h : processRegistryUpdates config s = .ok t) {q : Nat} {v : Validator}
    (at_q : s.beacon.validators.data[q]? = some v)
    (queue : isEligibleForActivationQueue preset .pq v = true) :
    ∃ e : Epoch, e.toNat = (getCurrentEpoch s.beacon).toNat + 1 ∧
      t.beacon.validators.data[q]? = some { v with activationEligibilityEpoch := e } := by
  obtain ⟨-, _, -, pass⟩ := processRegistryUpdates_validator h
  obtain ⟨w, at_q', out⟩ := pass q v at_q
  rcases out with ⟨-, e, he, rfl⟩ | ⟨no, -⟩ | ⟨no, -⟩ | ⟨no, -⟩
  · exact ⟨e, he, at_q'⟩
  all_goals simp [queue] at no

/-- D5. A validator that the pass moves off activation epoch `FAR_FUTURE_EPOCH` is activated at
`current + 1 + MAX_SEED_LOOKAHEAD`, its eligibility epoch kept and at or below the finalized
epoch, which the pass keeps. -/
theorem processRegistryUpdates_activation {s t : RingState preset}
    (h : processRegistryUpdates config s = .ok t) {q : Nat} {v w : Validator}
    (at_q : s.beacon.validators.data[q]? = some v)
    (at_q' : t.beacon.validators.data[q]? = some w)
    (unactivated : v.activationEpoch = FAR_FUTURE_EPOCH)
    (activated : w.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    w.activationEpoch.toNat =
        (getCurrentEpoch s.beacon).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ∧
      w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
      w.activationEligibilityEpoch ≤ t.beacon.finalizedCheckpoint.epoch := by
  obtain ⟨frame, activation, hact, pass⟩ := processRegistryUpdates_validator h
  obtain ⟨w', at_q'', out⟩ := pass q v at_q
  rw [at_q'] at at_q''
  cases at_q''
  rcases out with ⟨-, e, -, rfl⟩ | ⟨-, -, -, same⟩ | ⟨-, -, le, -, rfl⟩ | ⟨-, -, -, rfl⟩
  · exact absurd unactivated activated
  · exact absurd (same.trans unactivated) activated
  · refine ⟨?_, rfl, by rw [frame.finalized]; exact le⟩
    unfold computeActivationExitEpoch at hact
    obtain ⟨mid, first, second⟩ := bind_ok_iff.mp hact
    have := (addChecked_ok_iff.mp first).2
    have := (addChecked_ok_iff.mp second).2
    simp only [UInt64.toNat_one] at *
    omega
  · exact absurd unactivated activated

/-- D6 (Q by the Electra rule). An activation has an eligibility epoch other than
`FAR_FUTURE_EPOCH`, given that the finalized epoch is below `FAR_FUTURE_EPOCH`. On a run that
premise is `checkpoints_ne_far` of the run invariant, the route `Run.activatedEligible` takes. -/
theorem processRegistryUpdates_activation_eligible {s t : RingState preset}
    (h : processRegistryUpdates config s = .ok t) {q : Nat} {v w : Validator}
    (at_q : s.beacon.validators.data[q]? = some v)
    (at_q' : t.beacon.validators.data[q]? = some w)
    (unactivated : v.activationEpoch = FAR_FUTURE_EPOCH)
    (activated : w.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (finalizedBelowFar : s.beacon.finalizedCheckpoint.epoch < FAR_FUTURE_EPOCH) :
    w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨-, -, le⟩ := processRegistryUpdates_activation h at_q at_q' unactivated activated
  rw [(processRegistryUpdates_validator h).1.finalized] at le
  intro far
  rw [far] at le
  exact absurd (UInt64.lt_of_lt_of_le finalizedBelowFar le) (UInt64.lt_irrefl _)

/-! ## Preregistration bindings (EIP-8205) -/

/-- A deposit request to an XMSS key that has a preregistration binding in state, with other
withdrawal credentials or another VRF root than the binding's, is dropped: the state is unchanged,
so nothing is queued and the binding stays. Its ETH stays in the deposit contract. This is the
check of `process_deposit_request` (fa80959a1 :2194–2214). Without a binding nothing is checked,
so the first depositor to an XMSS-derived key holds it (EIP-8530). -/
theorem processDepositRequest_drops_unbound {b b' : BeaconState preset .pq}
    {request : DepositRequest} {entry : ValidatorPreregistration}
    (xmss : isXmssPubkey request.pubkey = true)
    (bound : (b.validatorPreregistrations (by decide)).data.find?
      (·.pubkey == xmssPubkeyOf request.pubkey) = some entry)
    (mismatch : preregistrationMatches entry request = false)
    (h : processDepositRequest b (by decide) request = .ok b') : b' = b := by
  unfold processDepositRequest at h
  simp only [show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte, xmss, ↓reduceIte, bound,
    mismatch] at h
  simpa [pure, Except.pure, bind, Except.bind] using h.symm

/-! ## Control: Q needs a finalized epoch below `FAR_FUTURE_EPOCH` -/

namespace QControl

open Serialization.Ssz

/-- An active, non-exiting validator with effective balance `b` Gwei and a fixed key byte. -/
def validatorWith (key : UInt8) (b : Gwei) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, Vector.replicate 32 2, b, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.minimal .pq where
  parentBlockHash := Vector.replicate 32 9
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 1
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 79
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A PQ state at slot 80 with three registered validators (the fixture of
`PqRing.EnterCoreControl`, on the ring mirror's state). -/
def s0 : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[validatorWith 7 32000000000, validatorWith 8 2048000000000,
    validatorWith 9 64000000000] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 2048000000000, 64000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun h => absurd h.2 (by decide)
  nextSyncCommittee := fun h => absurd h.2 (by decide)
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 9
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ =>
    ⟨#[⟨0, Vector.replicate 64 1⟩, ⟨1, Vector.replicate 64 2⟩, ⟨2, Vector.replicate 64 3⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => Vector.replicate _ default
  coreEntryBalance := fun _ => 0


/-- A validator with eligibility and activation epochs `FAR_FUTURE_EPOCH` and 16 ETH, below
`MIN_ACTIVATION_BALANCE`, so it may not join the activation queue. -/
def low : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 16000000000, false, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- The constructed state of `EnterCoreControl` with `low` alone and the finalized epoch at
`FAR_FUTURE_EPOCH`. -/
def farFinal : RingState Preset.minimal :=
  ⟨{ s0 with
      validators := .ofData #[low] (fun h => absurd h (by decide))
      balances := ⟨#[16000000000], fun h => absurd h (by decide)⟩
      finalizedCheckpoint := ⟨FAR_FUTURE_EPOCH, Vector.replicate 32 0⟩ },
    Vector.replicate ATTESTING_SET_EPOCHS (.empty 0), 0⟩

/-- At finalized epoch `FAR_FUTURE_EPOCH` the pass activates `low`, whose eligibility epoch stays
`FAR_FUTURE_EPOCH`: the activation test `FAR ≤ FAR` passes. -/
theorem Q_fails_at_far_finality :
    (match processRegistryUpdates Config.minimal farFinal with
      | .ok t => (t.beacon.validators.data[0]?.map fun w =>
          w.activationEpoch != FAR_FUTURE_EPOCH &&
            w.activationEligibilityEpoch == FAR_FUTURE_EPOCH).getD false
      | .error _ => false) = true := by
  decide +kernel

end QControl

end EthLib.Consensus.Ring
