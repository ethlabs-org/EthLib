import PqRing.Model
import PqRing.Keys
import PqRing.EnterCoreControl
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Mutators

/-!
# A deposit's validator, and when it makes an attesting candidate (lane R3, Deposits row)

At PQ (9b46ad6ce) a deposit reaches its validator by `compute_validator_deposit_pubkey`.

A deposit to a new key with non-BLS withdrawal credentials adds a validator with its keys.

That validator is `depositValidatorPq`.

A legacy deposit exits that validator at once.

Its exit epoch is then the current epoch.

It is withdrawable `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` later.

No deposit writes a registration.

The function is EthLib's `applyPendingDeposit`.

Activations follow Electra's `process_registry_updates` (`PqRing.Model.processRegistryUpdates`).

A candidate is any validator active at the epoch and not slashed, in index order.

## Results

- **Deposits.** `applyPendingDeposit_newKey` (D1) covers a deposit that reaches no validator.

  It changes nothing, or appends its validator at index `i`, the registry size.

  The appended validator is `depositValidatorPq preset d`.

  It exits at once when the deposit is legacy.

  `applyPendingDeposit_knownKey` (D2) covers a deposit that reaches a validator.

  It changes no validator and no registration.

  `applyPendingDeposit_newKey_not_candidate` (D3) covers the state after the deposit.

  There the new index is no candidate at any queried epoch.

  If appended, its activation epoch is `FAR_FUTURE_EPOCH`.

- **Registry pass.** `processRegistryUpdates_validator` covers four outcomes (`RegistryOutcome`).

  Each validator ends the pass in one of them.

  It is queued, with eligibility `current + 1`.

  Or it is ejected, with its eligibility and activation epochs kept.

  The ejection calls `initiateValidatorExit`.

  Or it is activated at `computeActivationExitEpoch current` by the activation test.

  Or it is unchanged.

  The finalized checkpoint, the registrations, the attesting sets and the entry balance stay.

  `processRegistryUpdates_queue` (D4) reads off the queue outcome.

  `processRegistryUpdates_activation` (D5) reads off the activation outcome.

- **Q.** `processRegistryUpdates_activation_eligible` (D6) covers an activation.

  Its eligibility epoch is at or below the finalized epoch.

  So, if the finalized epoch is below `FAR_FUTURE_EPOCH`, it is other than `FAR_FUTURE_EPOCH`.

  `Q_fails_at_far_finality` checks in the kernel that the premise is needed.

- **Candidacy.** `mem_getAttestingCandidates_iff` (D7) covers an indexable registry.

  There `i` is a candidate at `e` exactly when its validator is active at `e` and not slashed.

  Registration and finalized eligibility are no longer read.

  Take a validator whose exit epoch is at or before its activation epoch.

  By `not_candidate_of_exit_le_activation` it is a candidate at no epoch of that state.

  Take later states of a validator exited at deposit.

  This lemma applies to them once exit ≤ activation still holds there.

  The registry pass keeps a finite exit epoch.

  It activates only at `current + 1 + MAX_SEED_LOOKAHEAD` (D5, `processRegistryUpdates_activation`).

  The clock only moves forward, so an activation set later lands after the exit.

  That run argument is not a theorem here.

- **Key ownership (documented property, upstream EIP-8530 behaviour).**

  Take the first accepted deposit that creates the validator.

  Without a preregistration binding, it fixes the validator's withdrawal credentials.

  A deposit to a new key with BLS withdrawal credentials changes nothing.

  Without a binding, a deposit to a name that exists is credited whatever its credentials.

  Since spec 0ea9ee01d that costs one minimum deposit.

  `processDepositRequest_drops_unbound` proves the binding case.

  Take a binding for the key in state.

  Then a request with other credentials or another VRF root is dropped.

  The binding protects only a key whose binding is stored before any deposit names it.

  A review outside this repository records the front-running and griefing cases.

## Premises, named

- `finalized < FAR_FUTURE_EPOCH` for Q, as ruled (PQ-FORK.md records the ruling).

  On a run it is `checkpoints_ne_far` of the run invariant, as `Run.activatedEligible` uses it.

- `fits` (registry size ≤ `2^64`) for candidacy.

  A position of `2^64` or more wraps onto another index, where the spec fails.

  On a run it holds because `getIndexForNewValidator` refuses a registry of `2^64`.

## Timeline

A deterministic corollary follows one path.

A successful deposit at the transition out of epoch `E₀` appends a new validator (D1).

The queue guard needs `activation_eligibility_epoch = FAR_FUTURE_EPOCH`.

It also needs `MIN_ACTIVATION_BALANCE` ≤ effective balance at a successful registry pass.

- Registry updates run before pending deposits.

  So the first pass that can queue it is at the transition out of `E₀ + 1`.

  That pass sets eligibility `E₀ + 2` (D4) if the guard holds then.

  An underfunded registered validator waits at eligibility `FAR_FUTURE_EPOCH` until a top-up.

- Suppose a later pass, at the transition out of some `E'`, activates it.

  Then the activation epoch is `A = E' + 1 + MAX_SEED_LOOKAHEAD` (D5).

- Take `MIN_SEED_LOOKAHEAD = 1`, and suppose it is active at `A` and unslashed at that update.

  Then the attesting-set update at the transition out of `A − 2` is the first that considers it.

  That update considers it for epoch `A`.

- Being a candidate does not mean being selected.

  Core admission and the orbit draw can both miss it (`compute_attesting_set`).

- A scheduled exit alone does not end candidacy before the exit epoch.

  Candidacy reads activity at the epoch, not whether an exit is assigned.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {config : Config}

/-! ## Deposits -/

/-- The registrations of a PQ state: none, since 3d396fa7a removes the list. -/
abbrev registrationsOf (_b : BeaconState preset .pq) : Array ValidatorPQRegistration := #[]

/-- A new validator keeps the registrations. -/
theorem addValidatorToRegistry_registrations {b b' : BeaconState preset .pq} {pubkey}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {credentials : Bytes32} {amount : Gwei}
    (h : addValidatorToRegistry b pubkey credentials amount xmssPubkey vrfRoot = .ok b') :
    registrationsOf b' = registrationsOf b := by
  unfold addValidatorToRegistry at h
  simp only [show Fork.altair ≤ Fork.pq from by decide, ↓reduceDIte, addValidatorToRegistryAltair,
    liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

/-- D1. A deposit that reaches no validator changes nothing, or appends a validator.

The new validator sits at index `i`, the registry size.

The appended validator is the deposit's, with the keys it names (`depositValidatorPq`).

A legacy deposit exits it at once (1747ff569 `apply_pending_deposit`). -/
theorem applyPendingDeposit_newKey {checks : SignatureChecks} {b b' : BeaconState preset .pq}
    {d : PendingDeposit} (new : depositTargetPosition b d.pubkey d.withdrawalCredentials = none)
    (h : applyPendingDeposit config checks b d = .ok b') :
    b' = b ∨
      ∃ i : ValidatorIndex, i.toNat = b.validators.data.size ∧
        (depositIsLegacy d = false →
          b'.validators.data = b.validators.data.push (depositValidatorPq preset d)) ∧
        (depositIsLegacy d = true →
          ∃ withdrawable, addChecked (getCurrentEpoch b) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
              .ok withdrawable ∧
            b'.validators.data = b.validators.data.push { depositValidatorPq preset d with
              exitEpoch := getCurrentEpoch b, withdrawableEpoch := withdrawable }) := by
  by_cases bls : d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
  · unfold applyPendingDeposit at h
    simp only [new, show Fork.hegota ≤ Fork.pq from by decide, bls, and_self, ↓reduceIte, pure,
      Except.pure, Except.ok.injEq] at h
    exact .inl h.symm
  obtain ⟨added, addedOk, arm⟩ := applyPendingDeposit_new_pq (by decide : Fork.izar ≤ .pq) new bls h
  -- The validator added is the deposit's, with the keys it names.
  have pushed : added.validators.data = b.validators.data.push (depositValidatorPq preset d) :=
    addValidatorToRegistry_validators_eq_push addedOk
  have small := addValidatorToRegistry_size_lt addedOk
  have atSize : b.validators.data.size.toUInt64.toNat = b.validators.data.size :=
    Nat.mod_eq_of_lt small
  refine .inr ⟨b.validators.data.size.toUInt64, atSize, fun fresh => ?_, fun legacy => ?_⟩
  · rcases arm with ⟨-, rfl⟩ | ⟨legacy, -⟩
    · exact pushed
    · exact absurd (legacy.symm.trans fresh) (by decide)
  · rcases arm with ⟨fresh, -⟩ | ⟨-, index, val, wd, atEnd, vOk, dOk, set⟩
    · exact absurd (fresh.symm.trans legacy) (by decide)
    have vIs : val = depositValidatorPq preset d := by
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

/-- D2. A deposit that reaches a validator changes no validator and no registration. -/
theorem applyPendingDeposit_knownKey {checks : SignatureChecks} {b b' : BeaconState preset .pq}
    {d : PendingDeposit} {position : Nat}
    (known : depositTargetPosition b d.pubkey d.withdrawalCredentials = some position)
    (h : applyPendingDeposit config checks b d = .ok b') :
    b'.validators = b.validators ∧ registrationsOf b' = registrationsOf b := by
  obtain ⟨_, -, raised⟩ := applyPendingDeposit_known_increase known h
  obtain ⟨_, set⟩ := increaseBalance_ok raised
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact ⟨rfl, rfl⟩

/-! ## Candidacy -/

/-- D7. Take an indexable registry.

Then `i` is a candidate at `e` exactly when its validator is active at `e` and not slashed. -/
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

/-- A validator whose exit epoch is at or before its activation epoch is active at no epoch.

So it is never a candidate.

A validator with activation epoch `FAR_FUTURE_EPOCH` is a case. -/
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

/-- D3. Take the state right after a deposit to a new key.

There the new index (the old registry size) is no candidate at any queried epoch.

Either no validator was added, or the added one has activation epoch `FAR_FUTURE_EPOCH`.

This is a statement about that one state, not about later states of a run. -/
theorem applyPendingDeposit_newKey_not_candidate {checks : SignatureChecks} {s : RingState preset}
    {b' : BeaconState preset .pq} {d : PendingDeposit}
    (new : depositTargetPosition s.beacon d.pubkey d.withdrawalCredentials = none)
    (h : applyPendingDeposit config checks s.beacon d = .ok b') {i : ValidatorIndex}
    (fresh : i.toNat = s.beacon.validators.data.size) (e : Epoch) :
    i ∉ getAttestingCandidates { s with beacon := b' } e := by
  have small := i.toNat_lt
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  show i ∉ getAttestingCandidates ⟨b', s.attestingSets, s.coreEntryBalance⟩ e
  rcases applyPendingDeposit_newKey new h with rfl | ⟨_, _, kept, exited⟩
  · rw [mem_getAttestingCandidates_iff (show s.beacon.validators.data.size ≤ 2 ^ 64 by omega)]
    rintro ⟨v, at_i, -⟩
    simp [fresh] at at_i
  · cases legacy : depositIsLegacy d
    · have pushed := kept legacy
      refine not_candidate_of_exit_le_activation (s := ⟨b', s.attestingSets, s.coreEntryBalance⟩)
        (by show b'.validators.data.size ≤ _; rw [pushed]; simp; omega)
        (by show b'.validators.data[i.toNat]? = _; rw [pushed, fresh]; exact Array.getElem?_push_size) ?_ e
      exact UInt64.le_refl _
    · obtain ⟨_, -, pushed⟩ := exited legacy
      refine not_candidate_of_exit_le_activation (s := ⟨b', s.attestingSets, s.coreEntryBalance⟩)
        (by show b'.validators.data.size ≤ _; rw [pushed]; simp; omega)
        (by show b'.validators.data[i.toNat]? = _; rw [pushed, fresh]; exact Array.getElem?_push_size) ?_ e
      apply UInt64.le_iff_toNat_le.mpr
      have := (getCurrentEpoch s.beacon).toNat_lt
      simp only [depositValidatorPq, getValidatorFromDeposit]
      omega

/-! ## The registry pass -/

/-- What a registry step leaves of the ring.

It leaves the attesting sets, the entry balance and the finalized checkpoint.

It also leaves the registrations and the registry size. -/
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

/-- `initiateValidatorExit` keeps the frame and every other position.

It also keeps the eligibility and activation epochs of the validator it exits. -/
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

/-- The four outcomes of the pass for a validator `v` that ends as `w`.

The current epoch is `current` and the activation epoch is `activation`.

The finalized epoch is `finalized`.

- queue: `v` joins the activation queue, with eligibility `current + 1`;
- eject: `v` is active at or below `EJECTION_BALANCE`, so the pass calls `initiateValidatorExit`.

  That call leaves an exit already assigned as it is.

  The eligibility and activation epochs of `v` are kept;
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

/-- Take a fold of per-position steps.

Each step keeps the frame and the other positions, and sends the validator at its position to `P`.

Then the fold sends every validator at a position of the list to `P`. -/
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

/-- D4–D5 core. After a successful pass, every validator `v` at a position ends as some `w`.

That `w` is in one of the four outcomes of `RegistryOutcome`.

The outcomes use the activation epoch `computeActivationExitEpoch current`.

The pass keeps the frame. -/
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

/-- D4. A validator that may join the activation queue gets eligibility `current + 1`.

Nothing else of it changes. -/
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

/-- D5. Take a validator that the pass moves off activation epoch `FAR_FUTURE_EPOCH`.

It is activated at `current + 1 + MAX_SEED_LOOKAHEAD`.

Its eligibility epoch is kept, and is at or below the finalized epoch, which the pass keeps. -/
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

/-- D6 (Q by the Electra rule). Suppose the finalized epoch is below `FAR_FUTURE_EPOCH`.

Then an activation has an eligibility epoch other than `FAR_FUTURE_EPOCH`.

On a run that premise is `checkpoints_ne_far` of the run invariant.

That is the route `Run.activatedEligible` takes. -/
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

/-- A deposit request whose key names a preregistration binding in state may be dropped.

It is dropped when its withdrawal credentials or its VRF root differ from the binding's.

The key it names is `compute_validator_deposit_pubkey` of its key field and credentials (9b46ad6ce).

The state is unchanged, so nothing is queued and the binding stays.

Its ETH stays in the deposit contract.

This is the check of `process_deposit_request` (9b46ad6ce beacon-chain.md:2620–2645).

Without a binding nothing is checked, so the first depositor to a key holds it (EIP-8530). -/
theorem processDepositRequest_drops_unbound {b b' : BeaconState preset .pq}
    {request : DepositRequest} {entry : ValidatorPreregistration}
    (bound : (b.validatorPreregistrations (by decide)).data.find?
      (·.pubkey == computeValidatorDepositPubkey request.pubkey.bytes
        request.withdrawalCredentials) = some entry)
    (mismatch : preregistrationMatches entry request = false)
    (h : processDepositRequest b (by decide) request = .ok b') : b' = b := by
  unfold processDepositRequest at h
  simp only [show Fork.izar ≤ Fork.pq from by decide, ↓reduceDIte, bound, mismatch] at h
  simpa [pure, Except.pure, bind, Except.bind] using h.symm

/-! ## Control: Q needs a finalized epoch below `FAR_FUTURE_EPOCH` -/

namespace QControl

open EnterCoreControl (s0)

/-- A validator with eligibility and activation epochs `FAR_FUTURE_EPOCH` and 16 ETH.

That is below `MIN_ACTIVATION_BALANCE`, so it may not join the activation queue. -/
def low : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 16000000000, false, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH,
    Validator.zeroKey, Validator.zeroKey⟩

/-- The constructed state of `EnterCoreControl` with `low` alone.

Its finalized epoch is at `FAR_FUTURE_EPOCH`. -/
def farFinal : RingState Preset.minimal :=
  ⟨{ s0 with
      validators := .ofData #[low] (fun h => absurd h (by decide))
      balances := ⟨#[16000000000], fun h => absurd h (by decide)⟩
      finalizedCheckpoint := ⟨FAR_FUTURE_EPOCH, Vector.replicate 32 0⟩ },
    Vector.replicate ATTESTING_SET_EPOCHS (.empty 0), 0⟩

/-- At finalized epoch `FAR_FUTURE_EPOCH` the pass activates `low`.

The eligibility epoch of `low` stays `FAR_FUTURE_EPOCH`: the activation test `FAR ≤ FAR` passes. -/
theorem Q_fails_at_far_finality :
    (match processRegistryUpdates Config.minimal farFinal with
      | .ok t => (t.beacon.validators.data[0]?.map fun w =>
          w.activationEpoch != FAR_FUTURE_EPOCH &&
            w.activationEligibilityEpoch == FAR_FUTURE_EPOCH).getD false
      | .error _ => false) = true := by
  decide +kernel

end QControl

end EthLib.Consensus.Ring
