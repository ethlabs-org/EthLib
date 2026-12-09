import PqRing.Model
import PqRing.EnterCoreControl
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Mutators

/-!
# A deposit's registration, and when it makes an attesting candidate (lane R3, Deposits row)

At PQ (consensus-specs fa80959a1) a deposit to a new XMSS key registers its validator when the key
is not registered yet and the new validator's effective balance is at least
`MIN_ACTIVATION_BALANCE` (`apply_pending_deposit`, beacon-chain.md :1754–1800). That function is
unchanged from b002504af, so `EthLib.Consensus.applyPendingDeposit` at `.pq` is it. Activations
follow Electra's `process_registry_updates` again (`PqRing.Model.processRegistryUpdates`).

## Results

- **Deposits.** `applyPendingDeposit_newKey`: a deposit to a new key changes nothing, or appends
  its validator; it appends the validator's registration exactly when the deposit is XMSS, the key
  is unregistered and the effective balance is at least `MIN_ACTIVATION_BALANCE`.
  `applyPendingDeposit_knownKey`: a deposit to a known key changes no validator and no
  registration. `applyPendingDeposit_newKey_not_candidate`: the new validator is no candidate at
  any epoch; it has every epoch at `FAR_FUTURE_EPOCH`.
- **Registry pass.** `processRegistryUpdates_validator`: each validator ends the pass in one of
  four outcomes (`RegistryOutcome`): queued, with eligibility `current + 1`; ejected, with its
  eligibility and activation epochs kept; activated at `computeActivationExitEpoch current` by
  the activation test; or unchanged. The finalized checkpoint, the registrations, the attesting
  sets and the entry balance stay. `processRegistryUpdates_queue` (D4) and
  `processRegistryUpdates_activation` (D5) read off the queue and activation outcomes.
  EthLib proper still runs b002504af's "no activations" PQ branch; R5's mirror removes it.
- **Q.** `processRegistryUpdates_activation_eligible`: an activation has an eligibility epoch at
  or below the finalized epoch, so, if the finalized epoch is below `FAR_FUTURE_EPOCH`, one other
  than `FAR_FUTURE_EPOCH`. `Q_fails_at_far_finality` checks in the kernel that the premise is
  needed.
- **Candidacy.** `mem_getAttestingCandidates_iff` unfolds candidacy.
  `not_candidate_of_unactivated`: no candidate before its activation.
  `candidate_iff_of_activated`: once activated, a registered validator is a candidate exactly
  when it is active and not slashed, given that the finalized epoch did not fall and that no late
  registration rewrote its eligibility epoch since.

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
- `finalizedMonotone` and `noLateRegistration` in `candidate_iff_of_activated`. A PQ late
  registration sets `activation_eligibility_epoch = current + 1` on an active validator (PQ
  :2339–2347). `noLateRegistration` is field equality (the eligibility epoch still equals the one
  finalized at activation), not the absence of a registration event: a later rewrite can itself
  become finalized, and R2's late-registration route (`PqRing.Registration`) covers that case.
- `registrationsInRegistry` (every registration index is below the registry size) for
  `applyPendingDeposit_registered_nodup`. It is a run invariant, to be discharged by L8's
  `RegistrationsAppend`.

## Timeline

This is a deterministic corollary for one path: a successful deposit at the transition out of
epoch `E₀` that appends a new XMSS validator and registers it (D1). It holds only while that
validator still meets the queue guard (`activation_eligibility_epoch = FAR_FUTURE_EPOCH` and
`MIN_ACTIVATION_BALANCE` ≤ effective balance) at the next successful registry pass.

- Registry updates run before pending deposits (pinned PQ beacon-chain.md :1658–1677), so that
  next pass, at the transition out of `E₀ + 1`, sets eligibility `E₀ + 2` (D4).
- If a later pass, at the transition out of some `E'`, activates it, the activation epoch is
  `A = E' + 1 + MAX_SEED_LOOKAHEAD` (D5).
- With `MIN_SEED_LOOKAHEAD = 1`, the attesting-set update at the transition out of `A − 2` is the
  first that considers it, for epoch `A` (:1741–1750). It does so only if the validator is then
  still registered, its eligibility finalized, active at `A` and unslashed (`get_attesting_candidates`,
  :1209ff).
- Being a candidate does not mean being selected: core admission and the orbit draw can both miss
  it (`compute_attesting_set`, :1552–1568).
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

/-- Whether the new validator of deposit `d`, with effective balance `eb`, registers. -/
def depositRegisters (b : BeaconState preset .pq) (d : PendingDeposit) (eb : Gwei) : Bool :=
  isXmssDeposit d && !isRegisteredXmssPubkey b (by decide) (xmssPubkeyOf d.pubkey) &&
    preset.MIN_ACTIVATION_BALANCE ≤ eb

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

/-- D1. A deposit to a key that no validator has changes nothing, or appends its validator `v` at
index `i`, the registry size. It appends the registration `⟨i, depositPqData d⟩` exactly when the
deposit is XMSS, its key is unregistered, and `v` has at least `MIN_ACTIVATION_BALANCE`. -/
theorem applyPendingDeposit_newKey {checks : SignatureChecks} {b b' : BeaconState preset .pq}
    {d : PendingDeposit} (new : b.validators.data.findIdx? (·.pubkey == d.pubkey) = none)
    (h : applyPendingDeposit config checks b d = .ok b') :
    b' = b ∨
      ∃ i : ValidatorIndex, i.toNat = b.validators.data.size ∧
        b'.validators.data = b.validators.data.push
          (getValidatorFromDeposit preset .pq d.pubkey d.withdrawalCredentials d.amount) ∧
        registrationsOf b' = registrationsOf b ++
          (if depositRegisters b d (getValidatorFromDeposit preset .pq d.pubkey
              d.withdrawalCredentials d.amount).effectiveBalance
            then #[⟨i, depositPqData d⟩] else #[]) := by
  unfold applyPendingDeposit at h
  simp only [new] at h
  by_cases bls : d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
  · simp only [show Fork.hegota ≤ Fork.pq from by decide, bls, and_self, ↓reduceIte, pure,
      Except.pure, Except.ok.injEq] at h
    exact .inl h.symm
  simp only [bls, and_false, ↓reduceIte, show Fork.pq ≤ Fork.pq from Nat.le_refl _,
    ↓reduceDIte] at h
  obtain ⟨created, -, h⟩ := bind_ok_iff.mp h
  cases created
  · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    exact .inl h.symm
  simp only [↓reduceIte] at h
  cases indexOk : liftAccessor (getIndexForNewValidator b) with
  | error _ => simp [indexOk, bind, Except.bind] at h
  | ok index =>
  cases addedOk : addValidatorToRegistry b d.pubkey d.withdrawalCredentials d.amount with
  | error _ => simp [indexOk, addedOk, bind, Except.bind] at h
  | ok added =>
  cases vOk : liftAccessor (getValidator added index) with
  | error _ => simp [indexOk, addedOk, vOk, bind, Except.bind] at h
  | ok v =>
  simp only [indexOk, addedOk, vOk, bind, Except.bind, pure, Except.pure] at h
  simp only [liftAccessor_ok] at indexOk vOk
  have pushed := addValidatorToRegistry_validators_eq_push addedOk
  have regs := addValidatorToRegistry_registrations addedOk
  have atEnd := (getIndexForNewValidator_ok_iff.mp indexOk).2
  have vIs : v = getValidatorFromDeposit preset .pq d.pubkey d.withdrawalCredentials d.amount := by
    rw [getValidator_eq_getValidatorAt, getValidatorAt_eq_ok_iff, pushed, atEnd,
      Array.getElem?_push_size] at vOk
    exact (Option.some.inj vOk).symm
  subst vIs
  refine .inr ⟨index, atEnd, ?_, ?_⟩
  · split at h <;> cases h <;> exact pushed
  · have same : depositRegisters b d (getValidatorFromDeposit preset .pq d.pubkey
        d.withdrawalCredentials d.amount).effectiveBalance =
        mayEnter added (by decide) d (getValidatorFromDeposit preset .pq d.pubkey
          d.withdrawalCredentials d.amount).effectiveBalance := by
      simp only [depositRegisters, mayEnter, isRegisteredXmssPubkey]
      rw [show (added.validatorPqRegistrations (by decide)).data =
        (b.validatorPqRegistrations (by decide)).data from regs]
    rw [same]
    split at h <;> rename_i registers <;> cases h
    · simp [registers, registrationsOf, registerDepositIdentity, regs]
    · simp [registers, regs]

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

/-- Candidacy unfolded: registered, present, active at `e`, not slashed, and with its eligibility
epoch finalized. -/
theorem mem_getAttestingCandidates_iff {s : RingState preset} {i : ValidatorIndex} {e : Epoch} :
    i ∈ getAttestingCandidates s e ↔ i ∈ registeredIndices s ∧
      ∃ v, s.beacon.validators.data[i.toNat]? = some v ∧ isActiveValidator v e = true ∧
        v.slashed = false ∧ v.activationEligibilityEpoch ≤ s.beacon.finalizedCheckpoint.epoch := by
  unfold getAttestingCandidates
  rw [List.mem_filter]
  apply and_congr_right
  intro _
  unfold isAttestingCandidate hasFinalizedRegistration
  cases h : s.beacon.validators.data[i.toNat]? with
  | none => simp
  | some v =>
    cases active : isActiveValidator v e <;> cases slashed : v.slashed <;> simp [active, slashed]

/-- A validator whose activation epoch is `FAR_FUTURE_EPOCH` is no candidate at any epoch. -/
theorem not_candidate_of_unactivated {s : RingState preset} {i : ValidatorIndex} {v : Validator}
    (at_i : s.beacon.validators.data[i.toNat]? = some v)
    (unactivated : v.activationEpoch = FAR_FUTURE_EPOCH) (e : Epoch) :
    i ∉ getAttestingCandidates s e := by
  rw [mem_getAttestingCandidates_iff]
  rintro ⟨-, w, at_i', active, -⟩
  rw [at_i] at at_i'
  cases at_i'
  simp only [isActiveValidator, unactivated, Bool.and_eq_true, decide_eq_true_eq] at active
  have := UInt64.le_iff_toNat_le.mp active.1
  have := UInt64.lt_iff_toNat_lt.mp active.2
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have := v.exitEpoch.toNat_lt
  omega

/-- D3. After a deposit to a new key, the new index (the old registry size) is no candidate at any
epoch: either no validator was added, or the added one has activation epoch `FAR_FUTURE_EPOCH`. -/
theorem applyPendingDeposit_newKey_not_candidate {checks : SignatureChecks} {s : RingState preset}
    {b' : BeaconState preset .pq} {d : PendingDeposit}
    (new : s.beacon.validators.data.findIdx? (·.pubkey == d.pubkey) = none)
    (h : applyPendingDeposit config checks s.beacon d = .ok b') {i : ValidatorIndex}
    (fresh : i.toNat = s.beacon.validators.data.size) (e : Epoch) :
    i ∉ getAttestingCandidates { s with beacon := b' } e := by
  rcases applyPendingDeposit_newKey new h with rfl | ⟨_, _, pushed, -⟩
  · rw [mem_getAttestingCandidates_iff]
    rintro ⟨-, v, at_i, -⟩
    simp [fresh] at at_i
  · exact not_candidate_of_unactivated (v := getValidatorFromDeposit preset .pq d.pubkey
      d.withdrawalCredentials d.amount) (by simp [pushed, fresh]) rfl e

/-- After a deposit, the registered indices still have no duplicates, if every registration
names a validator in the registry. That premise is a run invariant (L8's `RegistrationsAppend`). -/
theorem applyPendingDeposit_registered_nodup {checks : SignatureChecks} {s : RingState preset}
    {b' : BeaconState preset .pq} {d : PendingDeposit}
    (registrationsInRegistry : ∀ r ∈ registrationsOf s.beacon,
      r.validatorIndex.toNat < s.beacon.validators.data.size)
    (nodup : (registeredIndices s).Nodup)
    (h : applyPendingDeposit config checks s.beacon d = .ok b') :
    (registeredIndices { s with beacon := b' }).Nodup := by
  cases found : s.beacon.validators.data.findIdx? (·.pubkey == d.pubkey) with
  | some _ =>
    obtain ⟨-, regs⟩ := applyPendingDeposit_knownKey found h
    simp only [registeredIndices]
    rw [show (b'.validatorPqRegistrations (by decide)).data = registrationsOf b' from rfl, regs]
    exact nodup
  | none =>
    rcases applyPendingDeposit_newKey found h with rfl | ⟨i, fresh, -, regs⟩
    · exact nodup
    · have old : registeredIndices { s with beacon := b' } = registeredIndices s ++
          (if depositRegisters s.beacon d (getValidatorFromDeposit preset .pq d.pubkey
              d.withdrawalCredentials d.amount).effectiveBalance then [i] else []) := by
        simp only [registeredIndices]
        rw [show (b'.validatorPqRegistrations (by decide)).data = registrationsOf b' from rfl, regs]
        split <;> simp [registrationsOf]
      rw [old]
      split
      · refine List.nodup_append.mpr ⟨nodup, List.nodup_singleton _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        rintro rfl
        simp only [registeredIndices, List.mem_map, Array.mem_toList_iff] at ha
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

/-- D7. Once activated with its eligibility epoch finalized, a registered validator is a
candidate exactly when it is active and not slashed. The premises are named for a run:
`eligibleAtActivation` is what D5 gives at the activating pass; `finalizedMonotone` that the
finalized epoch did not fall since; `noLateRegistration` that its eligibility epoch still
equals that one (field equality; a late registration that rewrote it is R2's route). -/
theorem candidate_iff_of_activated {t : RingState preset} {i : ValidatorIndex} {w : Validator}
    {eligibility finalized₀ : Epoch} (at_i : t.beacon.validators.data[i.toNat]? = some w)
    (eligibleAtActivation : eligibility ≤ finalized₀)
    (noLateRegistration : w.activationEligibilityEpoch = eligibility)
    (finalizedMonotone : finalized₀ ≤ t.beacon.finalizedCheckpoint.epoch) (e : Epoch) :
    i ∈ getAttestingCandidates t e ↔
      i ∈ registeredIndices t ∧ isActiveValidator w e = true ∧ w.slashed = false := by
  rw [mem_getAttestingCandidates_iff]
  constructor
  · rintro ⟨registered, w', at_i', active, slashed, -⟩
    rw [at_i] at at_i'
    cases at_i'
    exact ⟨registered, active, slashed⟩
  · rintro ⟨registered, active, slashed⟩
    refine ⟨registered, w, at_i, active, slashed, ?_⟩
    rw [noLateRegistration]
    exact UInt64.le_trans eligibleAtActivation finalizedMonotone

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

open EnterCoreControl (s0)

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
    (match processRegistryUpdates ringMinimalConfig farFinal with
      | .ok t => (t.beacon.validators.data[0]?.map fun w =>
          w.activationEpoch != FAR_FUTURE_EPOCH &&
            w.activationEligibilityEpoch == FAR_FUTURE_EPOCH).getD false
      | .error _ => false) = true := by
  decide +kernel

end QControl

end EthLib.Consensus.Ring
