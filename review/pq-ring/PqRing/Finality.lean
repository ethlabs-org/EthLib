import PqRing.Registration
import EthLib.Consensus.Proofs.Transition.Operations

/-!
# Ring finality: a counted validator has one key on every branch that shares its finalized
checkpoint

Ring lane R2 (#13 r551, the snapshot row of `statements.md`). On the ring model `PqRing.Model`
with the PQ registration writers of `PqRing.Registration`.

## The statements

1. **A set member is a finalized registrant.** `processAttestingSetUpdate_snapshot`: after the
   epoch step the beacon state is unchanged, and each ring slot is unchanged or holds a set whose
   members are registered and `isAttestingCandidate` at that set's epoch, in the state the step
   read. So its eligibility epoch is at most that state's finalized epoch
   (`eligibility_le_finalized_of_isAttestingCandidate`). The sets of the upgrade epoch are L8's
   U5 (#13 r558) and are not restated here; `candidate_keyOf_eq` and `keys_agree` take any
   registered candidate, so U5 feeds them as the epoch step does.
2. **Stamped steps.** `StepKeeps before after`: the registrations of `before` are a prefix of
   those of `after`; a validator that registers in the step gets an eligibility epoch after the
   current epoch of `before`; any other eligibility epoch stays or moves past it. It holds for
   each PQ writer of `PqRing.Registration`: the late registration
   (`StepKeeps.of_processValidatorPqRegistrationRequestPq`), the new validator of a deposit
   (`StepKeeps.of_addValidatorPq`, on a preset with at least two slots an epoch), the queue marking
   (`StepKeeps.of_markActivationEligibility`), and any step that writes neither field
   (`StepKeeps.of_same`). `StepKeeps.trans` composes them; `RegChain` is the PQ segment of a branch.
3. **RegistrationsKept, the PQ arm.** `RegChain.registrationsKept`: on the PQ segment of a run, a
   registration at its start is unchanged at every later state, exit initiation included.
4. **The key at the checkpoint is the key counted.** `RegChain.keyOf_eq_of_eligibility_le`: on
   the segment from `X`, a validator registered at the end whose eligibility epoch is at most the
   epoch of `X` had the same registration in `X`. `candidate_keyOf_eq` applies it to a candidate
   read at a state whose finalized epoch is at most the epoch of `X`.
5. **Agreement.** `keys_agree`: two branches whose PQ segments both run from `X` give a validator
   that each reads as a registered candidate the same registered data, its data in `X`.
   `written_sets_agree` states it for the members of the sets the epoch step writes.

## What "share a finalized checkpoint" needs

The premise of `keys_agree` is a common state `X` on both branches with
`finalized epoch ≤ epoch X` at each reading state. For a finalized checkpoint `C = (F, root)`,
`X` is its checkpoint state: the state of `root` advanced to the first slot of `F`, so
`epoch X = F`. Three things make a branch pass through it; none is composed in Lean here.
- In one store, `Store.Reachable.getCheckpointBlock_of_blockState` (CheckpointBlocks.lean:248)
  shows that a block state's finalized checkpoint names its checkpoint block, an ancestor at or
  before the first slot of `F`. No block of the branch lies between that block and the first slot
  of `F`, so the branch reaches `X` through empty slots, which are deterministic.
- Across two stores, equal roots name one block only under root binding, the hypothesis EthLib
  already carries (r415); `Store.Reachable.finalized_prefix_or_accountable` gives the store-level
  alternative with hash evidence.
- `X` must be a PQ state, so `PQ_FORK_EPOCH ≤ F`. Before PQ the Heze rule lets a validator rewrite
  its key and stamps no eligibility epoch (heze/beacon-chain.md, `process_validator_pq_registration_request`),
  and the upgrade carries the Heze registrations as they are (fork.md:95–102 at f5eee2265
  accepts this). So a key registered in Heze after the last finalized checkpoint before the fork
  is **not** covered until a checkpoint at or after `PQ_FORK_EPOCH` is finalized: such a
  validator has an old eligibility epoch and passes `hasFinalizedRegistration` on two branches
  with different keys (argued from the definitions; no kernel control yet). So "a finalized
  checkpoint at or after the eligibility epoch" is not enough on its own: the statement also
  needs the checkpoint at or after `PQ_FORK_EPOCH`.

The chain steps are the PQ writers listed in `PqRing.Registration`; that they are the only
writers of the two fields at PQ is a census of the spec, not a Lean fact, until L8 ports the rule
into EthLib's transition.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-! ## 1. The snapshot at one state -/

/-- A candidate has a finalized registration. -/
theorem hasFinalizedRegistration_of_isAttestingCandidate {s : RingState preset}
    {index : ValidatorIndex} {epoch : Epoch} (candidate : isAttestingCandidate s index epoch) :
    hasFinalizedRegistration s index := by
  unfold isAttestingCandidate at candidate
  split at candidate
  · split at candidate
    · exact absurd candidate (by simp)
    · exact candidate
  · exact absurd candidate (by simp)

/-- A candidate's eligibility epoch is at most the finalized epoch. -/
theorem eligibility_le_finalized_of_isAttestingCandidate {s : RingState preset}
    {index : ValidatorIndex} {epoch : Epoch} (candidate : isAttestingCandidate s index epoch) :
    (eligibilityOf s.beacon index).toNat ≤ s.beacon.finalizedCheckpoint.epoch.toNat := by
  have finalized := hasFinalizedRegistration_of_isAttestingCandidate candidate
  unfold hasFinalizedRegistration at finalized
  unfold eligibilityOf
  split at finalized
  · next v found =>
    rw [found]
    simpa [UInt64.le_iff_toNat_le] using finalized
  · exact absurd finalized (by simp)

/-- Each core validator `enterCore` returns was in the core or is the entrant. -/
theorem enterCore_mem {config : Config} {s : RingState preset} {core out : List ValidatorIndex}
    {index x : ValidatorIndex} (ok : enterCore config s core index = .ok out) (member : x ∈ out) :
    x ∈ core ∨ x = index := by
  unfold enterCore at ok
  split at ok
  · cases found : getSmallestCoreValidatorIndex s core with
    | error e => simp [found, bind, Except.bind] at ok
    | ok m =>
      simp [found, bind, Except.bind, pure, Except.pure] at ok
      subst ok
      rcases List.mem_insert_iff.mp member with rfl | member
      · exact .inr rfl
      · exact .inl (List.mem_of_mem_erase member)
  · simp [bind, Except.bind, pure, Except.pure] at ok
    subst ok
    rcases List.mem_insert_iff.mp member with rfl | member
    · exact .inr rfl
    · exact .inl member

/-- Each validator in the core `admitEntrants` returns was in the core or among the entrants. -/
theorem admitEntrants_mem {config : Config} {s : RingState preset} :
    ∀ {entrants core : List ValidatorIndex} {budget : Gwei}
      {out : List ValidatorIndex × Option Gwei},
      admitEntrants config s core entrants budget = .ok out →
      ∀ x ∈ out.1, x ∈ core ∨ x ∈ entrants
  | [], core, budget, out, ok, x, member => by
    simp [admitEntrants, pure, Except.pure] at ok
    subst ok
    exact .inl member
  | index :: rest, core, budget, out, ok, x, member => by
    unfold admitEntrants at ok
    cases can : canEnterCore config s core index with
    | error e => simp [can, bind, Except.bind] at ok
    | ok can =>
      simp only [can, bind, Except.bind] at ok
      split at ok
      · simp [pure, Except.pure] at ok
        subst ok
        exact .inl member
      · split at ok
        · simp [pure, Except.pure] at ok
          subst ok
          exact .inl member
        · cases entered : enterCore config s core index with
          | error e => simp [entered] at ok
          | ok core' =>
            simp only [entered] at ok
            rcases admitEntrants_mem ok x member with inCore | inRest
            · rcases enterCore_mem entered inCore with old | rfl
              · exact .inl old
              · exact .inr List.mem_cons_self
            · exact .inr (List.mem_cons_of_mem _ inRest)

/-- `computeCore` keeps the beacon state and the ring, and returns candidates only. -/
theorem computeCore_spec {config : Config} {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (ok : computeCore config s epoch candidates = .ok (s', core)) :
    s'.beacon = s.beacon ∧ s'.attestingSets = s.attestingSets ∧ ∀ x ∈ core, x ∈ candidates := by
  unfold computeCore at ok
  cases previous : arith (subChecked epoch 1) with
  | error e => simp [previous, bind, Except.bind] at ok
  | ok p =>
    simp only [previous, bind, Except.bind] at ok
    cases budget : getCoreEntryBudget config s with
    | error e => simp [budget] at ok
    | ok b =>
      simp only [budget] at ok
      split at ok
      · simp at ok
      · next result admitted =>
        simp [pure, Except.pure] at ok
        obtain ⟨rfl, rfl⟩ := ok
        refine ⟨rfl, rfl, fun x member => ?_⟩
        rw [List.mem_mergeSort] at member
        rcases admitEntrants_mem admitted x member with old | entrant
        · have := List.mem_dedup.mp old
          exact (List.contains_iff_mem.mp (List.mem_filter.mp this).2)
        · unfold getCoreEntrants at entrant
          rw [List.mem_mergeSort] at entrant
          exact (List.mem_filter.mp entrant).1

/-- Each element of a successful `mapM` satisfies what each successful call returns. -/
theorem mem_of_mapM_ok {α β ε : Type} {f : α → Except ε β} {P : β → Prop}
    (each : ∀ a b, f a = .ok b → P b) :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → ∀ b ∈ r, P b
  | [], r, ok, b, member => by
    simp [List.mapM_nil, pure, Except.pure] at ok
    subst ok
    simp at member
  | a :: l, r, ok, b, member => by
    rw [List.mapM_cons] at ok
    cases fa : f a with
    | error e => simp [fa, bind, Except.bind] at ok
    | ok b' =>
      cases rest : l.mapM f with
      | error e => simp [fa, rest, bind, Except.bind] at ok
      | ok r' =>
        simp [fa, rest, bind, Except.bind, pure, Except.pure] at ok
        subst ok
        rcases List.mem_cons.mp member with rfl | member
        · exact each a _ fa
        · exact mem_of_mapM_ok each rest b member

/-- `computeOrbit` draws from the pool only. -/
theorem computeOrbit_mem {rc : RingConfig} {s : RingState preset} {epoch : Epoch}
    {pool orbit : List ValidatorIndex} (ok : computeOrbit rc s epoch pool = .ok orbit) :
    ∀ x ∈ orbit, x ∈ pool := by
  unfold computeOrbit at ok
  cases seed : accessor (getSeed s.beacon epoch rc.DOMAIN_ORBIT) with
  | error e => simp [seed, bind, Except.bind] at ok
  | ok seed' =>
    simp only [seed, bind, Except.bind] at ok
    cases count : arith (ofNatChecked pool.length) with
    | error e => simp [count] at ok
    | ok c =>
      simp only [count] at ok
      split at ok
      · simp at ok
      · next drawn drawnOk =>
        simp [pure, Except.pure] at ok
        subst ok
        intro x member
        rw [List.mem_mergeSort] at member
        refine mem_of_mapM_ok (P := (· ∈ pool)) ?_ drawnOk x member
        intro k b fk
        cases position : accessor ((computeShuffledIndex preset k.toUInt64 c seed').mapError
            AccessorError.shuffle) with
        | error e => simp [position] at fk
        | ok j =>
          simp only [position] at fk
          split at fk
          · next found =>
            simp [pure, Except.pure] at fk
            subst fk
            exact List.mem_of_getElem? found
          · simp [throw, throwThe, MonadExceptOf.throw] at fk

/-- **The snapshot law of the epoch step.** After `processAttestingSetUpdate`, the beacon state is
unchanged, and each ring slot is unchanged or holds a set whose members are all registered and
candidates at that set's epoch, read in the state before the step. -/
theorem processAttestingSetUpdate_snapshot {config : Config} {rc : RingConfig}
    {s s' : RingState preset} (ok : processAttestingSetUpdate config rc s = .ok s') :
    s'.beacon = s.beacon ∧ ∀ p : Fin ATTESTING_SET_EPOCHS,
      s'.attestingSets[p] = s.attestingSets[p] ∨
        ∀ x ∈ s'.attestingSets[p].core ++ s'.attestingSets[p].orbit,
          x ∈ registeredIndices s ∧ isAttestingCandidate s x s'.attestingSets[p].epoch := by
  unfold processAttestingSetUpdate at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · simp at ok
  next epoch _ =>
  split at ok
  · simp at ok
  next result coreOk =>
  obtain ⟨s₁, core⟩ := result
  obtain ⟨beacon, ring, coreMem⟩ := computeCore_spec coreOk
  split at ok
  · simp at ok
  next orbit orbitOk =>
  split at ok
  · simp at ok
  next c _ =>
  simp only [Except.ok.injEq] at ok
  subst ok
  refine ⟨beacon, fun p => ?_⟩
  unfold RingState.withSet
  by_cases same : p.val = (ringPosition epoch).val
  · right
    have written : (s₁.attestingSets.set (ringPosition epoch).val
        ⟨core, orbit, c, epoch⟩ (ringPosition epoch).isLt)[p] = ⟨core, orbit, c, epoch⟩ := by
      simp [same]
    simp only [written]
    intro x member
    have candidate : x ∈ (registeredIndices s).filter (isAttestingCandidate s · epoch) := by
      rcases List.mem_append.mp member with inCore | inOrbit
      · exact coreMem x inCore
      · exact (List.mem_filter.mp (computeOrbit_mem orbitOk x inOrbit)).1
    exact ⟨(List.mem_filter.mp candidate).1, (List.mem_filter.mp candidate).2⟩
  · left
    simp [Ne.symm same, ring]

/-! ## 2. Stamped registration steps -/

/-- One PQ step keeps the registrations as a prefix and stamps every new registrant and every
moved eligibility epoch after the current epoch of `before`. -/
structure StepKeeps (before after : BeaconState preset .pq) : Prop where
  clock : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch after).toNat
  kept : regsOf before <+: regsOf after
  fresh : ∀ i, keyOf before i = none → (keyOf after i).isSome →
    (getCurrentEpoch before).toNat < (eligibilityOf after i).toNat
  stamp : ∀ i, eligibilityOf after i = eligibilityOf before i ∨
    (getCurrentEpoch before).toNat < (eligibilityOf after i).toNat

/-- A step that writes neither the registrations nor an eligibility epoch keeps them. -/
theorem StepKeeps.of_same {before after : BeaconState preset .pq}
    (clock : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch after).toNat)
    (regs : regsOf after = regsOf before)
    (eligibility : ∀ i, eligibilityOf after i = eligibilityOf before i) :
    StepKeeps before after where
  clock := clock
  kept := regs ▸ List.prefix_refl _
  fresh i none some := by
    unfold keyOf at none some
    rw [regs] at some
    rw [none] at some
    simp at some
  stamp i := .inl (eligibility i)

/-- A step that writes no registration and moves an eligibility epoch only past the current
epoch. -/
theorem StepKeeps.of_same' {before after : BeaconState preset .pq}
    (clock : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch after).toNat)
    (regs : regsOf after = regsOf before)
    (stamp : ∀ i, eligibilityOf after i = eligibilityOf before i ∨
      (getCurrentEpoch before).toNat < (eligibilityOf after i).toNat) :
    StepKeeps before after where
  clock := clock
  kept := regs ▸ List.prefix_refl _
  fresh i none some := by
    unfold keyOf at none some
    rw [regs, none] at some
    simp at some
  stamp := stamp

/-- The state itself. -/
theorem StepKeeps.refl (s : BeaconState preset .pq) : StepKeeps s s :=
  .of_same (Nat.le_refl _) rfl fun _ => rfl

/-- `keyOf` after appending one registration. -/
theorem keyOf_append {regs : List ValidatorPQRegistration} {r : ValidatorPQRegistration}
    {i : ValidatorIndex} :
    ((regs ++ [r]).find? (·.validatorIndex == i)).map (·.pqData) =
      match regs.find? (·.validatorIndex == i) with
      | some old => some old.pqData
      | none => if r.validatorIndex = i then some r.pqData else none := by
  rw [List.find?_append]
  cases regs.find? (·.validatorIndex == i)
  · simp only [List.find?_cons, List.find?_nil, Option.none_or]
    split <;> simp_all
  · simp

/-- The eligibility epoch at an index after one validator is replaced. -/
theorem eligibilityOf_putValidator {s : BeaconState preset .pq} {position : Nat}
    {inside : position < s.validators.data.size} {v : Validator} {i : ValidatorIndex} :
    eligibilityOf (s.putValidator position inside v) i =
      if i.toNat = position then v.activationEligibilityEpoch else eligibilityOf s i := by
  unfold eligibilityOf BeaconState.putValidator
  simp only [Serialization.Ssz.RootedForkList.set, Array.getElem?_set]
  split <;> simp_all [eq_comm]

set_option linter.unusedSimpArgs false in
/-- **The late registration is a stamped step.** -/
theorem StepKeeps.of_processValidatorPqRegistrationRequestPq {s t : BeaconState preset .pq}
    {request : ValidatorPQRegistrationRequest}
    (ok : processValidatorPqRegistrationRequestPq s request = .ok t) : StepKeeps s t := by
  unfold processValidatorPqRegistrationRequestPq at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  cases found : findValidatorByPubkey s request.validatorPubkey with
  | none =>
    simp only [found, Except.ok.injEq] at ok
    subst ok
    exact .refl s
  | some position =>
  simp only [found] at ok
  cases indexOk : liftAccessor (liftArith (ofNatChecked position.val)) with
  | error e => simp only [indexOk, reduceCtorEq] at ok
  | ok validatorIndex =>
  simp only [indexOk] at ok
  by_cases c : isActiveValidator s.validators.data[position] (getCurrentEpoch s) = true
  swap
  · simp only [c, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
    subst ok
    exact .refl s
  simp only [c, Bool.false_eq_true, ↓reduceIte] at ok
  clear c
  by_cases c : (s.validators.data[position].exitEpoch == FAR_FUTURE_EPOCH) = true
  swap
  · simp only [c, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
    subst ok
    exact .refl s
  simp only [c, Bool.false_eq_true, ↓reduceIte] at ok
  clear c
  by_cases c : isRegisteredValidator s validatorIndex = true
  · simp only [c, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
    subst ok
    exact .refl s
  simp only [c, Bool.false_eq_true, ↓reduceIte] at ok
  clear c
  by_cases c : hasExecutionWithdrawalCredential s.validators.data[position] = true
  swap
  · simp only [c, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
    subst ok
    exact .refl s
  simp only [c, Bool.false_eq_true, ↓reduceIte] at ok
  clear c
  by_cases c : (credentialAddress s.validators.data[position].withdrawalCredentials ==
      request.sourceAddress) = true
  swap
  · simp only [c, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
    subst ok
    exact .refl s
  simp only [c, Bool.false_eq_true, ↓reduceIte] at ok
  clear c
  by_cases c : isPqConsolidation request.pqData = true
  · simp only [c, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
    subst ok
    exact .refl s
  simp only [c, Bool.false_eq_true, ↓reduceIte] at ok
  clear c
  by_cases c : ((s.validatorPqRegistrations (by decide)).data.any fun x =>
      pqKey x.pqData == pqKey request.pqData) = true
  · simp only [c, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
    subst ok
    exact .refl s
  simp only [c, Bool.false_eq_true, ↓reduceIte] at ok
  clear c
  by_cases c : (getValidatorPreregistration s (pqKey request.pqData)).isSome = true
  · simp only [c, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
    subst ok
    exact .refl s
  simp only [c, Bool.false_eq_true, ↓reduceIte] at ok
  clear c
  by_cases c : (s.validators.data.any fun x =>
      x.pubkey == { bytes := PqDepositIdentity.XMSS_DEPOSIT_PREFIX ++ pqKey request.pqData }) = true
  · simp only [c, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
    subst ok
    exact .refl s
  simp only [c, Bool.false_eq_true, ↓reduceIte] at ok
  clear c
  by_cases c : ((s.pendingDeposits (by decide)).data.any fun x =>
      x.pubkey == { bytes := PqDepositIdentity.XMSS_DEPOSIT_PREFIX ++ pqKey request.pqData }) = true
  · simp only [c, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
    subst ok
    exact .refl s
  simp only [c, Bool.false_eq_true, ↓reduceIte] at ok
  clear c
  cases eligibilityOk : liftAccessor (liftArith (addChecked (getCurrentEpoch s) 1)) with
  | error e => simp only [eligibilityOk, reduceCtorEq] at ok
  | ok eligibility =>
  simp only [eligibilityOk, Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at eligibilityOk
  rw [liftAccessor_ok, liftArith, mapError_ok_iff, ofNatChecked_ok_iff] at indexOk
  have later : (getCurrentEpoch s).toNat < eligibility.toNat := by
    rw [eligibilityOk.2]; simp
  have regs : regsOf (writeLateRegistration s position eligibility ⟨validatorIndex, request.pqData⟩) =
      regsOf s ++ [⟨validatorIndex, request.pqData⟩] := by
    simp [regsOf, writeLateRegistration, BeaconState.putValidator]
  have eligible (i : ValidatorIndex) :
      eligibilityOf (writeLateRegistration s position eligibility ⟨validatorIndex, request.pqData⟩) i =
        if i.toNat = position.val then eligibility else eligibilityOf s i := by
    show eligibilityOf (s.putValidator _ _ _) i = _
    rw [eligibilityOf_putValidator]
  refine ⟨Nat.le_refl _, regs ▸ List.prefix_append _ _, fun i none some => ?_, fun i => ?_⟩
  · unfold keyOf at none some
    rw [Option.map_eq_none_iff] at none
    rw [regs, keyOf_append, none] at some
    simp only at some
    split at some
    · next named =>
      rw [eligible, ite_eq_left (show i.toNat = position.val by rw [← named, indexOk.2])]
      exact later
    · simp at some
  · rw [eligible]
    split
    · exact .inr later
    · exact .inl rfl

/-- A new validator keeps the registrations and the slot. -/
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

/-- A new validator at the end of the registry keeps every eligibility epoch that `eligibilityOf`
reads: the new one is `FAR_FUTURE_EPOCH`, the value past the registry. -/
theorem eligibilityOf_of_push {s t : BeaconState preset .pq} {v : Validator}
    (pushed : t.validators.data = s.validators.data.push v)
    (far : v.activationEligibilityEpoch = FAR_FUTURE_EPOCH) (i : ValidatorIndex) :
    eligibilityOf t i = eligibilityOf s i := by
  unfold eligibilityOf
  rw [pushed, Array.getElem?_push]
  split
  · next atEnd =>
    rw [atEnd, Array.getElem?_eq_none (Nat.le_refl _)]
    simp [far]
  · rfl

set_option linter.unusedSimpArgs false in
/-- **The new validator of a deposit is a stamped step**, on a preset with at least two slots
an epoch, so that the current epoch is below `FAR_FUTURE_EPOCH`. -/
theorem StepKeeps.of_addValidatorPq (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {s t : BeaconState preset .pq} {deposit : PendingDeposit}
    (ok : addValidatorPq s deposit = .ok t) : StepKeeps s t := by
  unfold addValidatorPq at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  cases indexOk : liftAccessor (getIndexForNewValidator s) with
  | error e => simp only [indexOk, reduceCtorEq] at ok
  | ok index =>
  simp only [indexOk] at ok
  cases added : addValidatorToRegistry s deposit.pubkey deposit.withdrawalCredentials
      deposit.amount with
  | error e => simp only [added, reduceCtorEq] at ok
  | ok u =>
  simp only [added] at ok
  rw [liftAccessor_ok, getIndexForNewValidator_ok_iff] at indexOk
  have regsU := addValidatorToRegistry_regsOf added
  have pushed := addValidatorToRegistry_validators_eq_push added
  have eligU := eligibilityOf_of_push pushed rfl
  have clockU : getCurrentEpoch u = getCurrentEpoch s := by
    unfold getCurrentEpoch
    rw [addValidatorToRegistry_slot added]
  have keepU : StepKeeps s u := .of_same (Nat.le_of_eq (by rw [clockU])) regsU eligU
  by_cases x : PqDepositIdentity.isXmssPubkey deposit.pubkey = true
  swap
  · simp only [x, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
    subst ok
    exact keepU
  simp only [x, ↓reduceIte] at ok
  split at ok
  swap
  · simp only [Except.ok.injEq] at ok
    subst ok
    exact keepU
  simp only [Except.ok.injEq] at ok
  -- The registration of the new validator joins the end, and nothing else the step reads moves.
  obtain ⟨r, regsT, named⟩ : ∃ r : ValidatorPQRegistration,
      regsOf t = regsOf s ++ [r] ∧ r.validatorIndex = index := by
    have regsT := congrArg regsOf ok.symm
    simp only [regsOf, Array.toList_push] at regsT
    change regsOf t = regsOf u ++ _ at regsT
    rw [regsU] at regsT
    exact ⟨_, regsT, rfl⟩
  have eligT : ∀ i, eligibilityOf t i = eligibilityOf s i := by
    intro i
    rw [← eligU i, ← ok]
    rfl
  have clockT : getCurrentEpoch t = getCurrentEpoch s := by
    rw [← clockU, ← ok]
    rfl
  have farNat : (getCurrentEpoch s).toNat < FAR_FUTURE_EPOCH.toNat := by
    have ne := getCurrentEpoch_ne_farFuture twoSlots s
    have lt := (getCurrentEpoch s).toNat_lt_size
    have size : UInt64.size = 2 ^ 64 := rfl
    have farIs : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have ne' : (getCurrentEpoch s).toNat ≠ 2 ^ 64 - 1 :=
      fun h => ne (UInt64.toNat_inj.mp (h.trans farIs.symm))
    rw [farIs]
    omega
  refine ⟨Nat.le_of_eq (by rw [clockT]), regsT ▸ List.prefix_append _ _,
    fun i none some => ?_, fun i => .inl (eligT i)⟩
  unfold keyOf at none some
  rw [Option.map_eq_none_iff] at none
  rw [regsT, keyOf_append, none] at some
  simp only at some
  split at some
  · next isNew =>
    rw [eligT]
    unfold eligibilityOf
    rw [Array.getElem?_eq_none (Nat.le_of_eq (by rw [← isNew, named, indexOk.2]))]
    exact farNat
  · simp at some

/-- **The queue marking is a stamped step.** -/
theorem StepKeeps.of_markActivationEligibility {s t : BeaconState preset .pq}
    (ok : markActivationEligibility s = .ok t) : StepKeeps s t := by
  unfold markActivationEligibility at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  cases eligibilityOk : liftAccessor (liftArith (addChecked (getCurrentEpoch s) 1)) with
  | error e => simp only [eligibilityOk, reduceCtorEq] at ok
  | ok eligibility =>
  simp only [eligibilityOk, Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at eligibilityOk
  have later : (getCurrentEpoch s).toNat < eligibility.toNat := by
    rw [eligibilityOk.2]; simp
  refine .of_same' (Nat.le_refl _) rfl fun i => ?_
  unfold eligibilityOf
  simp only [Serialization.Ssz.RootedForkList.ofData, Array.getElem?_map]
  cases s.validators.data[i.toNat]? with
  | none => exact .inl rfl
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    split
    · exact .inr later
    · exact .inl rfl

/-- Stamped steps compose. -/
theorem StepKeeps.trans {a b c : BeaconState preset .pq} (ab : StepKeeps a b)
    (bc : StepKeeps b c) : StepKeeps a c where
  clock := Nat.le_trans ab.clock bc.clock
  kept := ab.kept.trans bc.kept
  fresh i none some := by
    cases middle : keyOf b i with
    | none => exact Nat.lt_of_le_of_lt ab.clock (bc.fresh i middle some)
    | some k =>
      have early := ab.fresh i none (by simp [middle])
      rcases bc.stamp i with same | moved
      · rw [same]; exact early
      · exact Nat.lt_of_le_of_lt ab.clock moved
  stamp i := by
    rcases bc.stamp i with same | moved
    · rw [same]; exact ab.stamp i
    · exact .inr (Nat.lt_of_le_of_lt ab.clock moved)

/-- The PQ segment of a branch: a sequence of stamped steps. -/
inductive RegChain : BeaconState preset .pq → BeaconState preset .pq → Prop
  | refl (s : BeaconState preset .pq) : RegChain s s
  | step {a b c : BeaconState preset .pq} : StepKeeps a b → RegChain b c → RegChain a c

/-- A chain of stamped steps is one stamped step. -/
theorem RegChain.keeps {x s : BeaconState preset .pq} : RegChain x s → StepKeeps x s
  | .refl s => .refl s
  | .step ab bc => ab.trans bc.keeps

/-- A registration found in a prefix is found, unchanged, in the whole list. -/
theorem keyOf_of_prefix {a b : BeaconState preset .pq} {i : ValidatorIndex}
    (kept : regsOf a <+: regsOf b) (registered : (keyOf a i).isSome) : keyOf b i = keyOf a i := by
  obtain ⟨rest, whole⟩ := kept
  unfold keyOf at registered ⊢
  rw [← whole, List.find?_append]
  cases found : (regsOf a).find? (·.validatorIndex == i) with
  | none => simp [found] at registered
  | some r => simp

/-- **RegistrationsKept, the PQ arm.** On the PQ segment of a run, a validator registered at its
start keeps that registration at every later state, through exit initiation: no PQ step removes
or rewrites one. -/
theorem RegChain.registrationsKept {x s : BeaconState preset .pq} {i : ValidatorIndex}
    (segment : RegChain x s) (registered : (keyOf x i).isSome) : keyOf s i = keyOf x i :=
  keyOf_of_prefix segment.keeps.kept registered

/-- **The key at `X` is the key counted.** On the PQ segment from `X`, a validator registered at
the end whose eligibility epoch is at most the epoch of `X` had the same registration in `X`. -/
theorem RegChain.keyOf_eq_of_eligibility_le {x s : BeaconState preset .pq} {i : ValidatorIndex}
    (segment : RegChain x s) (registered : (keyOf s i).isSome)
    (early : (eligibilityOf s i).toNat ≤ (getCurrentEpoch x).toNat) : keyOf s i = keyOf x i := by
  have keeps := segment.keeps
  cases atX : keyOf x i with
  | none => exact absurd (keeps.fresh i atX registered) (Nat.not_lt.mpr early)
  | some k => rw [← atX]; exact keyOf_of_prefix keeps.kept (by simp [atX])

/-- A registered index has a registration. -/
theorem keyOf_isSome_of_mem {s : RingState preset} {i : ValidatorIndex}
    (registered : i ∈ registeredIndices s) : (keyOf s.beacon i).isSome := by
  unfold registeredIndices at registered
  obtain ⟨r, member, named⟩ := List.mem_map.mp registered
  unfold keyOf
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨r, member, by simp [named]⟩

/-- **A candidate's key is the key at its finalized checkpoint.** If the branch's PQ segment
runs from `X` to the state of the candidate read, and that state's finalized epoch is at most the
epoch of `X`, the candidate's registration is the one it had in `X`. -/
theorem candidate_keyOf_eq {x : BeaconState preset .pq} {s : RingState preset}
    {i : ValidatorIndex} {epoch : Epoch} (segment : RegChain x s.beacon)
    (checkpoint : s.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (registered : i ∈ registeredIndices s) (candidate : isAttestingCandidate s i epoch) :
    keyOf s.beacon i = keyOf x i ∧ (keyOf x i).isSome := by
  have same := segment.keyOf_eq_of_eligibility_le (keyOf_isSome_of_mem registered)
    (Nat.le_trans (eligibility_le_finalized_of_isAttestingCandidate candidate) checkpoint)
  exact ⟨same, same ▸ keyOf_isSome_of_mem registered⟩

/-- **Agreement.** Two branches whose PQ segments both run from `X`, reading a validator as a
candidate at states whose finalized epochs are at most the epoch of `X`, give it one registered
key and VRF root, its data in `X`. -/
theorem keys_agree {x : BeaconState preset .pq} {s₁ s₂ : RingState preset} {i : ValidatorIndex}
    {e₁ e₂ : Epoch} (branch₁ : RegChain x s₁.beacon) (branch₂ : RegChain x s₂.beacon)
    (checkpoint₁ : s₁.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (checkpoint₂ : s₂.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (registered₁ : i ∈ registeredIndices s₁) (candidate₁ : isAttestingCandidate s₁ i e₁)
    (registered₂ : i ∈ registeredIndices s₂) (candidate₂ : isAttestingCandidate s₂ i e₂) :
    keyOf s₁.beacon i = keyOf s₂.beacon i ∧ keyOf s₁.beacon i = keyOf x i ∧
      (keyOf x i).isSome := by
  obtain ⟨one, some⟩ := candidate_keyOf_eq branch₁ checkpoint₁ registered₁ candidate₁
  obtain ⟨two, -⟩ := candidate_keyOf_eq branch₂ checkpoint₂ registered₂ candidate₂
  exact ⟨one.trans two.symm, one, some⟩

/-- **Agreement on the written sets.** A validator in the core or orbit that the epoch step
writes on each branch, from states whose finalized epochs are at most the epoch of `X` on a PQ
segment from `X`, has one registration on both branches: its data in `X`. Every later state of
either branch keeps it (`RegChain.registrationsKept`). -/
theorem written_sets_agree {config : Config} {rc : RingConfig} {x : BeaconState preset .pq}
    {s₁ s₁' s₂ s₂' : RingState preset} {i : ValidatorIndex}
    {p₁ p₂ : Fin ATTESTING_SET_EPOCHS}
    (branch₁ : RegChain x s₁.beacon) (branch₂ : RegChain x s₂.beacon)
    (checkpoint₁ : s₁.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (checkpoint₂ : s₂.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (step₁ : processAttestingSetUpdate config rc s₁ = .ok s₁')
    (step₂ : processAttestingSetUpdate config rc s₂ = .ok s₂')
    (written₁ : s₁'.attestingSets[p₁] ≠ s₁.attestingSets[p₁])
    (written₂ : s₂'.attestingSets[p₂] ≠ s₂.attestingSets[p₂])
    (member₁ : i ∈ s₁'.attestingSets[p₁].core ++ s₁'.attestingSets[p₁].orbit)
    (member₂ : i ∈ s₂'.attestingSets[p₂].core ++ s₂'.attestingSets[p₂].orbit) :
    keyOf s₁.beacon i = keyOf s₂.beacon i ∧ keyOf s₁.beacon i = keyOf x i ∧
      (keyOf x i).isSome := by
  have read₁ := ((processAttestingSetUpdate_snapshot step₁).2 p₁).resolve_left written₁ i member₁
  have read₂ := ((processAttestingSetUpdate_snapshot step₂).2 p₂).resolve_left written₂ i member₂
  exact keys_agree branch₁ branch₂ checkpoint₁ checkpoint₂ read₁.1 read₁.2 read₂.1 read₂.2

#print axioms processAttestingSetUpdate_snapshot
#print axioms StepKeeps.of_processValidatorPqRegistrationRequestPq
#print axioms StepKeeps.of_addValidatorPq
#print axioms StepKeeps.of_markActivationEligibility
#print axioms RegChain.registrationsKept
#print axioms RegChain.keyOf_eq_of_eligibility_le
#print axioms candidate_keyOf_eq
#print axioms keys_agree
#print axioms written_sets_agree

end EthLib.Consensus.Ring
