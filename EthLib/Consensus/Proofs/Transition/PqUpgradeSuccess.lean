module

public import EthLib.Consensus.Proofs.Transition.PqDepartedCounts
public import EthLib.Consensus.Proofs.Transition.Totality.ProposerLookahead

/-!
# Proofs: when the upgrade to PQ succeeds, and when it lowers the departed count

The upgrade succeeds under bounds when a signer is at the cap of the proposer draw.

Under the same conditions, a registered validator that already left lowers the count.
-/

@[expose] public section

namespace EthLib.Consensus.PqDepartedCounts

open Base Uint64

variable {preset : Preset} {config : Config}

/-- The assignment of one validator succeeds when the withdrawability delay fits after the epoch.
-/
private theorem upgradePqValidator_ok {epoch delay : Epoch} {signer registered : Bool}
    (v : Validator) (room : epoch.toNat + delay.toNat < 2 ^ 64) :
    ∃ w, upgradePqValidator epoch delay signer registered v = .ok w := by
  unfold upgradePqValidator
  cases signer <;> cases registered <;>
    simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
  all_goals first
    | exact ⟨_, rfl⟩
    | (split
       · exact ⟨_, rfl⟩
       · split
         · exact ⟨_, rfl⟩
         · simp only [liftAccessor, liftArith, Except.mapError, addChecked, room, ↓reduceIte]
           exact ⟨_, rfl⟩)

/-- The assignment of the validators succeeds when the withdrawability delay fits. -/
theorem computeValidators_ok_of_room {pre : BeaconState preset .hegota}
    (room : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) :
    ∃ validators, computeValidators config.MAX_ACTIVE_VALIDATORS
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre = .ok validators := by
  unfold computeValidators
  exact array_mapM_exists_ok fun _ _ => upgradePqValidator_ok _ room

/-- The upgrade to PQ succeeds under bounds, when a signer is at the cap of the proposer draw.

The signer must be active at PQ in the epoch of the upgrade and each epoch of the seed lookahead.

It must be unslashed, and no effective balance may exceed that cap. -/
theorem upgradeToPq_ok_of_signerAtCap {pre : BeaconState preset .hegota}
    (room : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat)
    (seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (fits : DrawFits preset .pq)
    (capped : ∀ v ∈ pre.validators.data, v.effectiveBalance.toNat ≤ drawCap preset .pq)
    (few : pre.validators.data.size ≤ 2 ^ 40)
    {i : Nat} (inside : i < pre.validators.data.size)
    (signs : (pqSignerIndices config.MAX_ACTIVE_VALIDATORS pre
      (pqRegisteredIndices pre)).contains i = true)
    (active : ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat, isActiveValidatorAtFork .pq
      pre.validators.data[i] (getCurrentEpoch pre + offset.toUInt64) = true)
    (unslashed : pre.validators.data[i].slashed = false)
    (atCap : pre.validators.data[i].effectiveBalance.toNat = drawCap preset .pq) :
    ∃ post, upgradeToPq config pre = .ok post := by
  obtain ⟨validators, assigned⟩ := computeValidators_ok_of_room room
  obtain ⟨size, each⟩ := computeValidators_spec assigned
  have kept := computeValidators_kept assigned
  -- The signer keeps its record, and every effective balance stays the same.
  have inNew : i < validators.size := size ▸ inside
  have signer : validators[i] = pre.validators.data[i] := by
    have step := upgradePqValidator_eq (each i inside inNew)
    simp only [signs, ↓reduceIte] at step
    exact step
  have cappedNew : ∀ v ∈ validators, v.effectiveBalance.toNat ≤ drawCap preset .pq := by
    intro v member
    obtain ⟨j, inJ, rfl⟩ := Array.mem_iff_getElem.mp member
    rw [(kept j (size ▸ inJ) inJ).2.2.1]
    exact capped _ (Array.getElem_mem _)
  -- The draw succeeds on any PQ state with these validators, at the epoch of the upgrade.
  have drawn : ∀ (X : BeaconState preset .pq) (e : TransitionError),
      Except.mapError TransitionError.accessor (initializeProposerLookahead X) = .error e →
        X.validators.data = validators → X.slot = pre.slot → False := by
    intro X e failed data slot
    have epoch : getCurrentEpoch X = getCurrentEpoch pre := by
      simp only [getCurrentEpoch, slot]
    have member : X.validators.data[i]'(data ▸ inNew) ∈ X.validators.data := Array.getElem_mem _
    have read : X.validators.data[i]'(data ▸ inNew) = pre.validators.data[i] := by
      simp only [data]
      exact signer
    obtain ⟨_, ok⟩ := initializeProposerLookahead_ok (state := X) (by rw [epoch]; exact seedRoom)
      lookahead (by rw [epoch]; exact slotRoom)
      (fun offset le => by
        have fewX : X.validators.data.size ≤ 2 ^ 40 := by rw [data, size]; exact few
        have activeX : isActiveValidatorAtFork .pq (X.validators.data[i]'(data ▸ inNew))
            (getCurrentEpoch X + offset.toUInt64) = true := by
          rw [read, epoch]
          exact active offset le
        have unslashedX : (X.validators.data[i]'(data ▸ inNew)).slashed = false := by
          rw [read]
          exact unslashed
        have atCapX : (X.validators.data[i]'(data ▸ inNew)).effectiveBalance.toNat =
            drawCap preset .pq := by
          rw [read]
          exact atCap
        exact ⟨fewX, ProposersDrawEnd.of_atCap fits (by rw [data]; exact cappedNew)
          ⟨_, member, activeX, fun _ => unslashedX, atCapX⟩ fewX⟩)
    rw [ok] at failed
    cases failed
  unfold upgradeToPq
  rw [assigned]
  simp only [bind, Except.bind, ptc, ↓reduceDIte, pure, Except.pure, liftAccessor,
    Except.mapError]
  -- The lookahead is drawn on the upgraded state, whose epoch is that of the state before.
  split
  · rename_i e failed
    exact (drawn _ e failed rfl rfl).elim
  · exact ⟨_, rfl⟩

/-- On a successful upgrade, a registered validator that left in the window lowers the count.

So the upgrade that `upgradeToPq_ok_of_signerAtCap` gives lowers the count of departures. -/
theorem departedSince_upgradeToPq_lt_of_signerAtCap {pre : BeaconState preset .hegota}
    (room : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat)
    (seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (fits : DrawFits preset .pq)
    (capped : ∀ v ∈ pre.validators.data, v.effectiveBalance.toNat ≤ drawCap preset .pq)
    (few : pre.validators.data.size ≤ 2 ^ 40)
    {i : Nat} (inside : i < pre.validators.data.size)
    (signs : (pqSignerIndices config.MAX_ACTIVE_VALIDATORS pre
      (pqRegisteredIndices pre)).contains i = true)
    (active : ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat, isActiveValidatorAtFork .pq
      pre.validators.data[i] (getCurrentEpoch pre + offset.toUInt64) = true)
    (unslashed : pre.validators.data[i].slashed = false)
    (atCap : pre.validators.data[i].effectiveBalance.toNat = drawCap preset .pq)
    {first y p : Nat} (registered : (pqRegisteredIndices pre).contains p = true)
    (departs : (isActiveAt pre (UInt64.ofNat (y - 1)) p &&
      !isActiveAt pre (UInt64.ofNat y) p) = true)
    (started : first ≤ y) (early : y < (getCurrentEpoch pre).toNat) :
    ∃ post, upgradeToPq config pre = .ok post ∧
      departedSince post first < departedSince pre first := by
  obtain ⟨post, ok⟩ := upgradeToPq_ok_of_signerAtCap room ptc seedRoom lookahead slotRoom fits
    capped few inside signs active unslashed atCap
  exact ⟨post, ok, departedSince_upgradeToPq_lt ok registered departs started early⟩

end EthLib.Consensus.PqDepartedCounts
