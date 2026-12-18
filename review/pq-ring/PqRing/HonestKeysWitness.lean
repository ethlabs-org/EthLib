import PqRing.BoundaryControl
import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
import EthLib.Consensus.HonestVrf
import EthLib.Consensus.Proofs.LivenessBlock
import EthLib.Consensus.Proofs.Transition.Totality.Shape
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.RingHolds
import EthLib.Consensus.Proofs.Transition.Totality.RunUpgrades
import EthLib.Consensus.Proofs.Transition.Totality.OrbitScaleRun
import EthLib.Consensus.Proofs.Transition.Totality.Reserve
import EthLib.Consensus.Proofs.Transition.Totality.PtcWindow
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HeldStatesSized
import EthLib.Consensus.Proofs.PlausibleLivenessPq

/-!
# The PQ honest-key premise holds at a state upgraded from a constructed Heze state

This is the witness for the restated `ProposalConditions.registered` of pq-orbit-swarm task 434.

The Heze state is `BoundaryControl.heze` with other registrations.

Each validator `i` registers the XMSS key of seed `xmssSeed i` and the VRF root of `vrfSeed i`.

Both stay unevaluated terms: the proofs read the bytes of each key's public parameter only.
-/

namespace EthLib.Consensus.HonestKeysWitness

open Base Cryptography.Bls Cryptography.Xmss.SingleTree

/-! ## The keys -/

/-- The key range: one leaf, at index 0. -/
def leaves : KeyLeaves := ⟨0, 0, by decide⟩

/-- The XMSS seed of validator `i`. -/
def xmssSeed (i : Nat) : Bytes32 := Vector.replicate 32 (20 + i).toUInt8

/-- The VRF seed of validator `i`. -/
def vrfSeed (i : Nat) : Bytes32 := Vector.replicate 32 (40 + i).toUInt8

/-- The XMSS key of validator `i`: the root of its tree, then its public parameter. -/
def xmssKey (i : Nat) : XMSSPubkey :=
  (publicKey (xmssSeed i) leaves).root ++ (publicKey (xmssSeed i) leaves).publicParam

/-- The key bytes are the encoding of the public key. -/
theorem packBytes_xmssKey (i : Nat) :
    packBytes (xmssKey i) = encodePublicKey (publicKey (xmssSeed i) leaves) := by
  apply ByteArray.ext
  simp only [xmssKey, packBytes, encodePublicKey, Vector.toArray_append, ByteArray.data_append]

/-- The PQ data that validator `i` registers: its XMSS key, then its VRF root. -/
def pqData (i : Nat) : PQData := xmssKey i ++ computeVrfRoot (vrfSeed i)

/-- The registration of validator `i`, written at slot 0, so finalized. -/
def registration (i : Nat) : ValidatorPQRegistration :=
  ⟨i.toUInt64, pqData i, i.toUInt64, 0, 0⟩

/-- The key that a registration names is the XMSS key. -/
theorem pqKey_pqData (i : Nat) : pqKey (pqData i) = xmssKey i := by
  ext j hj
  simp [pqKey, pqData, Vector.getElem_append_left hj]

/-- The public parameters of the eight seeds. -/
def paramList : List (List UInt8) :=
  [[0, 144, 195, 55, 170, 49, 147, 194, 31, 125, 8, 142, 127, 130, 253, 195, 21, 248, 25, 78],
    [137, 10, 206, 93, 5, 62, 77, 249, 183, 58, 92, 129, 35, 53, 42, 83, 12, 171, 164, 64],
    [196, 179, 163, 248, 164, 186, 122, 200, 118, 205, 220, 120, 237, 77, 159, 251, 36, 137,
      125, 5],
    [125, 188, 106, 156, 252, 234, 183, 89, 56, 224, 68, 112, 93, 33, 186, 41, 200, 60, 226, 158],
    [87, 76, 21, 31, 187, 13, 103, 21, 240, 108, 39, 175, 255, 174, 25, 176, 95, 25, 165, 36],
    [186, 233, 218, 229, 222, 202, 72, 97, 61, 7, 249, 84, 94, 111, 176, 187, 89, 199, 32, 21],
    [132, 29, 239, 66, 3, 204, 33, 47, 163, 13, 85, 106, 79, 89, 42, 203, 16, 18, 172, 156],
    [223, 129, 220, 97, 219, 164, 127, 95, 124, 16, 104, 131, 84, 101, 49, 166, 32, 143, 50, 29]]

/-- The derived keys of the eight validators of `BoundaryControl.heze`, after their root bytes. -/
def legacyList : List (List UInt8) :=
  [[162, 63, 197, 190, 108, 90, 206, 209, 102, 217, 234, 128, 202, 118, 250, 26, 17, 137, 94, 41],
    [23, 243, 146, 253, 218, 63, 205, 29, 17, 1, 29, 114, 41, 52, 19, 150, 70, 197, 148, 62],
    [184, 125, 48, 137, 223, 140, 128, 240, 16, 166, 11, 91, 18, 45, 235, 63, 189, 131, 25, 74],
    [22, 197, 10, 38, 214, 13, 155, 76, 233, 228, 150, 206, 71, 10, 22, 186, 30, 178, 20, 69],
    [67, 184, 36, 48, 105, 218, 217, 179, 53, 133, 239, 172, 82, 2, 81, 208, 117, 186, 252, 223],
    [203, 39, 205, 131, 71, 59, 11, 225, 163, 205, 214, 91, 137, 163, 143, 64, 95, 72, 201, 44],
    [16, 229, 227, 71, 118, 52, 178, 241, 145, 45, 119, 20, 81, 57, 82, 11, 243, 9, 251, 218],
    [165, 207, 145, 90, 173, 67, 236, 239, 126, 247, 100, 214, 112, 195, 76, 174, 248, 205, 13,
      144]]

/-- No public parameter is the tail of a derived key. -/
theorem paramList_ne : ∀ i < 8, ∀ j < 8, paramList[i]! ≠ legacyList[j]! := by decide

/-- The public parameters of the eight seeds, as the kernel computes them. -/
theorem params : (List.range 8).map (fun i => (keyValues (xmssSeed i) leaves).1.toList) =
    paramList := by
  decide +kernel

/-- The derived keys of the eight validators of `BoundaryControl.heze`, after their root bytes. -/
theorem legacyTails : (List.range 8).map (fun j =>
    ((computeLegacyXmssPubkey
      (BoundaryControl.member (j + 1).toUInt8).pubkey.bytes).toList.drop 20)) =
    legacyList := by
  decide +kernel

/-- No registered XMSS key is the derived key of a validator of `BoundaryControl.heze`. -/
theorem legacy_ne_xmssKey {i j : Nat} (hi : i < 8) (hj : j < 8) :
    computeLegacyXmssPubkey (BoundaryControl.member (j + 1).toUInt8).pubkey.bytes ≠ xmssKey i := by
  intro same
  have tail := congrArg (fun v : XMSSPubkey => v.toList.drop 20) same
  have keyTail : (xmssKey i).toList.drop 20 = (keyValues (xmssSeed i) leaves).1.toList := by
    simp only [xmssKey, publicKey, Vector.toList, Vector.toArray_append, Array.toList_append]
    exact List.drop_left' (by simp)
  have param : (keyValues (xmssSeed i) leaves).1.toList = paramList[i]! := by
    have := congrArg (·[i]!) params
    simpa [List.getElem!_eq_getElem?_getD, hi] using this
  have legacy : ((computeLegacyXmssPubkey
      (BoundaryControl.member (j + 1).toUInt8).pubkey.bytes).toList.drop 20) = legacyList[j]! := by
    have := congrArg (·[j]!) legacyTails
    simpa [List.getElem!_eq_getElem?_getD, hj] using this
  rw [keyTail, param, legacy] at tail
  exact paramList_ne i hi j hj tail.symm

/-! ## The Heze state and its upgrade -/

/-- The registrations of the eight validators. -/
def registrations : Array ValidatorPQRegistration :=
  #[registration 0, registration 1, registration 2, registration 3, registration 4,
    registration 5, registration 6, registration 7]

/-- `BoundaryControl.heze` with the registrations of the XMSS keys of the seeds. -/
def heze : BeaconState Preset.minimal .hegota :=
  { BoundaryControl.heze with validatorPqRegistrations := fun _ => ⟨registrations⟩ }

/-- A registration of the list is one of the eight. -/
theorem mem_registrations {r : ValidatorPQRegistration} (member : r ∈ registrations) :
    ∃ i < 8, r = registration i := by
  simp only [registrations, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false]
    at member
  rcases member with h | h | h | h | h | h | h | h <;> exact ⟨_, by decide, h⟩

/-- The upgrade keeps every registration: each is finalized, and none names a derived key. -/
theorem registrations_kept :
    getValidatorPqRegistrations (removeUnfinalizedPqRegistrations heze) = registrations := by
  rw [getValidatorPqRegistrations_eq_filter]
  -- Each registration is written at slot 0, the finalized slot.
  have finalized : registrations.filter (fun r : ValidatorPQRegistration =>
      r.slot.toNat ≤ heze.finalizedCheckpoint.epoch.toNat * Preset.minimal.SLOTS_PER_EPOCH.toNat) =
      registrations := by
    refine Array.filter_eq_self.mpr fun r member => ?_
    obtain ⟨i, -, rfl⟩ := mem_registrations member
    simp [registration]
  show (registrations.filter _).filter _ = registrations
  rw [finalized]
  refine Array.filter_eq_self.mpr fun r member => ?_
  obtain ⟨i, hi, rfl⟩ := mem_registrations member
  simp only [registration, beq_self_eq_true, Bool.true_and]
  rw [pqKey_pqData, Bool.not_eq_true']
  cases contained :
      (heze.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes).contains
    (xmssKey i) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨v, listed, same⟩ := Array.mem_map.mp (Array.mem_of_contains_eq_true contained)
    have members : v = BoundaryControl.member (0 + 1).toUInt8 ∨
        v = BoundaryControl.member (1 + 1).toUInt8 ∨
        v = BoundaryControl.member (2 + 1).toUInt8 ∨ v = BoundaryControl.member (3 + 1).toUInt8 ∨
        v = BoundaryControl.member (4 + 1).toUInt8 ∨ v = BoundaryControl.member (5 + 1).toUInt8 ∨
        v = BoundaryControl.member (6 + 1).toUInt8 ∨
        v = BoundaryControl.member (7 + 1).toUInt8 := by
      simpa [heze, BoundaryControl.heze, List.mem_toArray] using listed
    rcases members with h | h | h | h | h | h | h | h <;> subst h <;>
      exact legacy_ne_xmssKey hi (by decide) same

/-- The state after the registration filter has the facts that `BoundaryControl.upgrade_ok` reads.

It keeps the validators of `BoundaryControl.heze`, registers all eight, and settles no payment. -/
theorem mergedFacts : BoundaryControl.MergedFacts (removeUnfinalizedPqRegistrations heze) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold pqRegisteredIndices
    rw [registrations_kept]
    decide +kernel
  · decide +kernel
  · decide +kernel

/-- The upgrades from `heze` succeed: to Izar, then to PQ. -/
theorem upgrade_ok : ∃ mid x, upgradeToIzar BoundaryControl.config heze = .ok mid ∧
    upgradeToPq BoundaryControl.config mid = .ok x :=
  BoundaryControl.upgrade_ok (by decide +kernel) (by unfold PqFinalizedNotAhead; decide +kernel)
    mergedFacts

/-- The upgrade to PQ keeps the registry that the upgrade to Izar wrote, of the size of `heze`'s. -/
theorem size_after {mid : BeaconState Preset.minimal .izar} {x : BeaconState Preset.minimal .pq}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    x.validators.data.size = heze.validators.data.size := by
  rw [(upgradeToPq_carry ok).1]
  exact upgradeToIzar_validators_size izar

/-! ## The validators after the upgrade -/

/-- The filtered state registers each of the eight indices. -/
theorem registered_all {i : Nat} (hi : i < 8) :
    (pqRegisteredIndices (removeUnfinalizedPqRegistrations heze)).contains i = true :=
  mergedFacts.2.1 i hi

/-- The PQ data that the upgrade reads for index `i` is the data that `i` registered. -/
theorem upgradePqData_eq {i : Nat} (hi : i < 8) :
    upgradePqData (removeUnfinalizedPqRegistrations heze) i = some (pqData i) := by
  unfold upgradePqData
  rw [registrations_kept]
  interval_cases i <;> rfl

/-- After the upgrade, validator `i` is validator `i` of `heze` with the keys of its data. -/
theorem validator_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) {i : Nat} (hi : i < 8) :
    x.validators.data[i]? = some (upgradePqKeys (some (pqData i)) (heze.validators.data[i]'(by
      have : heze.validators.data.size = 8 := by decide
      omega))) := by
  have computed := upgradeToIzar_validators izar rfl
  rw [(upgradeToPq_carry ok).1]
  have found : (removeUnfinalizedPqRegistrations heze).validators.data[i]? =
      some (heze.validators.data[i]'(by
        have : heze.validators.data.size = 8 := by decide
        omega)) := Array.getElem?_eq_getElem _
  rw [computeValidators_registered computed found (registered_all hi), upgradePqData_eq hi]
  rfl

/-- After the upgrade, validator `i` holds the XMSS key of seed `i` and the VRF root of seed `i`. -/
theorem keys_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) {i : Nat} (hi : i < 8) :
    ∃ v, x.validators.data[i]? = some v ∧ v.xmssPubkey = xmssKey i ∧
      v.vrfRoot = computeVrfRoot (vrfSeed i) := by
  refine ⟨_, validator_after izar ok hi, pqKey_pqData i, ?_⟩
  apply Vector.ext
  intro j hj
  simp only [upgradePqKeys, pqData]
  rw [Vector.getElem_extract, Vector.getElem_append_right (by omega) (by omega)]
  simp

/-- After the upgrade, the proposer of the slot is one of the eight validators. -/
theorem proposer_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    ∃ p, getBeaconProposerIndex x = .ok p ∧ p.toNat < 8 := by
  have size : x.validators.data.size = 8 := by
    rw [size_after izar ok]
    decide
  have inside : (x.slot % Preset.minimal.SLOTS_PER_EPOCH).toNat <
      (Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 1) * Preset.minimal.SLOTS_PER_EPOCH.toNat := by
    have := toNat_mod_lt (i := x.slot) (n := Preset.minimal.SLOTS_PER_EPOCH) (by decide)
    have : Preset.minimal.SLOTS_PER_EPOCH.toNat ≤
        (Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 1) * Preset.minimal.SLOTS_PER_EPOCH.toNat :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  obtain ⟨epoch, proposers, -, drawn, listed⟩ :=
    initializeProposerLookahead_drawn (upgradeToPq_proposerLookahead ok) _ inside
  obtain ⟨validator, found, -⟩ := getBeaconProposerIndices_active drawn _ listed
  refine ⟨_, rfl, ?_⟩
  have := (Array.getElem?_eq_some_iff.mp found).1
  rw [size] at this
  exact this

/-! ## The restated premise holds -/

/-- After the upgrade, the restated `registered` of `ProposalConditions` holds for the eight.

Any honest set among them meets it, with the keys of their seeds. -/
theorem registered_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) {honest : Finset ValidatorIndex}
    (eight : ∀ index ∈ honest, index.toNat < 8) (key : ValidatorIndex → Signatures.SecretKey) :
    ∀ index ∈ honest, ∃ validator, getValidator x index = .ok validator ∧
      (Fork.pq < .pq → validator.pubkey = Signatures.skToPk (key index)) ∧
      ∀ pq : .pq ≤ Fork.pq, ∃ (leaves : KeyLeaves) (privkey : Bytes32),
        packBytes (getValidatorXmssPubkey x (Nat.le_trans (by decide) pq) index) =
          encodePublicKey (publicKey privkey leaves) := by
  intro index member
  obtain ⟨v, found, xmss, -⟩ := keys_after izar ok (eight index member)
  refine ⟨v, getValidator_eq_ok_iff.mpr found, fun before => absurd before (by decide),
    fun _ => ⟨leaves, xmssSeed index.toNat, ?_⟩⟩
  simp only [getValidatorXmssPubkey, found, xmss]
  exact packBytes_xmssKey _

/-! ## The premises that read the gap or an earlier fork -/

/-- With a gap of 0, no slot is in the gap: it would be before the state's slot and not before. -/
theorem not_in_gap {state : BeaconState Preset.minimal .pq} {slot : Slot}
    (before : slot < state.slot) (within : state.slot.toNat ≤ slot.toNat + 0) : False := by
  have := UInt64.lt_iff_toNat_lt.mp before
  omega

/-- After the upgrade, the slot is that of `heze`, 80. -/
theorem slot_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) : x.slot = 80 := by
  -- Both upgrades keep the slot.
  rw [(upgradeToPq_carry ok).2.2.2.2.2.2.2.2.1, upgradeToIzar_slot izar]
  rfl

/-- After the upgrade, no validator of the eight is slashed. -/
theorem unslashed_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) {i : Nat} (hi : i < 8)
    {v : Validator} (found : x.validators.data[i]? = some v) : v.slashed = false := by
  rw [validator_after izar ok hi, Option.some.injEq] at found
  subst found
  have heze8 : ∀ j < 8, ∀ h : j < heze.validators.data.size,
      (heze.validators.data[j]'h).slashed = false := by decide +kernel
  simpa [upgradePqKeys] using heze8 i hi _

/-! ## The shape of the upgraded state -/

/-- `heze` has one entry for each validator in every list the registry indexes, and its caps. -/
theorem shaped_heze : Shaped heze := by
  -- Every list that the shape reads is that of `BoundaryControl.heze`.
  --
  -- So the kernel never reaches the unevaluated keys of the registrations.
  have base : Shaped BoundaryControl.heze := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold BalancesMatch; decide +kernel
    · intro _; exact ⟨rfl, rfl⟩
    · intro _; rfl
    · unfold EffectiveBalancesCapped; decide +kernel
    · intro _; unfold BoundaryControl.heze; simp
  have validators : heze.validators = BoundaryControl.heze.validators := rfl
  have balances : heze.balances = BoundaryControl.heze.balances := rfl
  have previous :
      heze.previousEpochParticipation = BoundaryControl.heze.previousEpochParticipation :=
    rfl
  have current : heze.currentEpochParticipation = BoundaryControl.heze.currentEpochParticipation :=
    rfl
  have scores : heze.inactivityScores = BoundaryControl.heze.inactivityScores := rfl
  have consolidations : heze.pendingConsolidations = BoundaryControl.heze.pendingConsolidations :=
    rfl
  obtain ⟨b, p, i, c, n⟩ := base
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold BalancesMatch at b ⊢; rw [validators, balances]; exact b
  · unfold ParticipationMatches at p ⊢; rw [validators, previous, current]; exact p
  · unfold InactivityScoresMatch at i ⊢; rw [validators, scores]; exact i
  · unfold EffectiveBalancesCapped at c ⊢; rw [validators]; exact c
  · unfold ConsolidationsInside at n ⊢; rw [validators, consolidations]; exact n


/-- A successful upgrade to Izar is the step `upgradeNext` takes from a Heze state.

It is stated for any state, so the proof never unfolds the witness. -/
theorem upgradeNext_of_upgradeToIzar {config : Config} {pre : BeaconState Preset.minimal .hegota}
    {x : BeaconState Preset.minimal .izar} (ok : upgradeToIzar config pre = .ok x) :
    upgradeNext config (checks := .bls) ⟨.hegota, pre⟩ =
      .ok ⟨⟨.izar, x⟩, (by decide : Fork.hegota < .izar)⟩ := by
  simp only [upgradeNext, ok, bind, Except.bind, pure, Except.pure]

/-- A successful upgrade to PQ is the step `upgradeNext` takes from an Izar state.

It is stated for any state, so the proof never unfolds the witness. -/
theorem upgradeNext_of_upgradeToPq {config : Config} {pre : BeaconState Preset.minimal .izar}
    {x : BeaconState Preset.minimal .pq} (ok : upgradeToPq config pre = .ok x) :
    upgradeNext config (checks := .bls) ⟨.izar, pre⟩ =
      .ok ⟨⟨.pq, x⟩, (by decide : Fork.izar < .pq)⟩ := by
  simp only [upgradeNext, ok, bind, Except.bind, pure, Except.pure]

/-- The upgraded state keeps that shape.

The upgrade to Izar keeps the shape, and so does the upgrade to PQ after it. -/
theorem shaped_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) : Shaped x := by
  have atIzar := upgradeNext_shaped (checks := .bls) ⟨by decide, by decide⟩
    (upgradeNext_of_upgradeToIzar izar) shaped_heze
  have shaped :=
    upgradeNext_shaped ⟨by decide, by decide⟩ (upgradeNext_of_upgradeToPq ok) atIzar
  exact ⟨shaped.balancesMatch, shaped.participationMatches, shaped.inactivityScoresMatch,
    shaped.capped, shaped.inside⟩

/-! ## The attesting sets of the upgraded state -/

/-- The attesting sets of the upgraded state are well formed. -/
theorem sets_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (_izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) : AttestingSetsWellFormed x :=
  upgradeToPq_attestingSetsWellFormed ok

/-- The upgraded state holds the attesting sets of its current and its previous epoch. -/
theorem held_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    AttestingSetHeld x (getCurrentEpoch x) ∧ AttestingSetHeld x (getPreviousEpoch x) := by
  have ring := RingHolds.of_upgradeToPq (by decide) ok
  have epoch : getCurrentEpoch x = 10 := by
    simp only [getCurrentEpoch, computeEpochAtSlot, slot_after izar ok]; rfl
  have previous : getPreviousEpoch x = 9 := by
    unfold getPreviousEpoch; rw [epoch]; rfl
  refine ⟨fun pq => (ring pq _).mpr ?_, fun pq => (ring pq _).mpr ?_⟩
  · rw [epoch]; unfold inWindow; decide
  · rw [previous, epoch]; unfold inWindow; decide

/-! ## The budget of the upgraded state -/

/-- The cap of the PQ draws, 2048 ETH, which every validator of `heze` holds. -/
def cap : Nat := 2048000000000

/-- The budget of the witness: eight validators at the cap. -/
def budget : Nat := 8 * cap

/-- The witness state differs from `BoundaryControl.heze` only in its registrations. -/
theorem heze_validators : heze.validators = BoundaryControl.heze.validators := rfl

@[inherit_doc heze_validators]
theorem heze_slashings_eq : heze.slashings = BoundaryControl.heze.slashings := rfl

@[inherit_doc heze_validators]
theorem heze_pending_eq : heze.pendingDeposits = BoundaryControl.heze.pendingDeposits := rfl

@[inherit_doc heze_validators]
theorem heze_scores_eq : heze.inactivityScores = BoundaryControl.heze.inactivityScores := rfl

@[inherit_doc heze_validators]
theorem heze_deposit_eq :
    heze.depositBalanceToConsume = BoundaryControl.heze.depositBalanceToConsume := rfl

@[inherit_doc heze_validators]
theorem heze_exit_eq : heze.exitBalanceToConsume = BoundaryControl.heze.exitBalanceToConsume := rfl

/-- The upgrade's keys change neither the credentials nor the effective balance. -/
theorem upgradePqKeys_credentials (data : Option PQData) (v : Validator) :
    (upgradePqKeys data v).withdrawalCredentials = v.withdrawalCredentials ∧
      (upgradePqKeys data v).effectiveBalance = v.effectiveBalance := ⟨rfl, rfl⟩

/-- What the budget reads of `heze`, each by definition.

There is no pending deposit, no slashing and no balance to consume.

Every score is 0, and every balance is at the cap.

A kernel decision over these lists does not end here, so each is stated as an equation. -/
theorem heze_pending : (BoundaryControl.heze.pendingDeposits (by decide)).data.toList = [] := rfl

@[inherit_doc heze_pending]
theorem heze_slashings : BoundaryControl.heze.slashings.elements = Vector.replicate _ 0 := rfl

@[inherit_doc heze_pending]
theorem heze_scores :
    (BoundaryControl.heze.inactivityScores (by decide)).data = Array.replicate 8 0 := rfl

@[inherit_doc heze_pending]
theorem heze_balances : BoundaryControl.heze.balances.data = Array.replicate 8 2048000000000 := rfl

@[inherit_doc heze_pending]
theorem heze_deposit : BoundaryControl.heze.depositBalanceToConsume (by decide) = 0 := rfl

@[inherit_doc heze_pending]
theorem heze_exit : BoundaryControl.heze.exitBalanceToConsume (by decide) = 0 := rfl

/-- Each validator of `heze` has compounding credentials and an effective balance at the cap. -/
theorem heze_validator_facts : ∀ v ∈ BoundaryControl.heze.validators.data,
    v.withdrawalCredentials[0] = 2 ∧ v.effectiveBalance.toNat = cap := by
  unfold cap
  decide +kernel

/-- Each validator after the upgrade has the credentials and effective balance of one of `heze`. -/
theorem validator_after_facts {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    ∀ v ∈ x.validators.data, v.withdrawalCredentials[0] = 2 ∧ v.effectiveBalance.toNat = cap := by
  intro v member
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
  have size : x.validators.data.size = 8 := by
    rw [size_after izar ok]; decide
  have found := validator_after izar ok (i := i) (by omega)
  rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at found
  rw [found, (upgradePqKeys_credentials _ _).1, (upgradePqKeys_credentials _ _).2]
  have listed : heze.validators.data[i]'(by
      have : heze.validators.data.size = 8 := by decide
      omega) ∈ BoundaryControl.heze.validators.data := by
    rw [← heze_validators]; exact Array.getElem_mem _
  exact heze_validator_facts _ listed

/-- A sum read in step over two lists is at most the length times a bound on each term. -/
private theorem sum_zipWith_le {α β : Type} (f : α → β → Nat) (bound : Nat) :
    ∀ (l : List α) (m : List β), (∀ a ∈ l, ∀ b ∈ m, f a b ≤ bound) →
      (l.zipWith f m).sum ≤ l.length * bound
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: l, b :: m, each => by
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
    have head := each a (by simp) b (by simp)
    have tail := sum_zipWith_le f bound l m fun a' ha b' hb =>
      each a' (List.mem_cons_of_mem _ ha) b' (List.mem_cons_of_mem _ hb)
    rw [Nat.succ_mul]
    omega

/-- What the two upgrades carry from `heze` to the PQ state.

The upgrade to Izar carries these fields from `heze`, and the upgrade to PQ keeps them. -/
theorem carried_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    pendingAmount (x.pendingDeposits (by decide)).data.toList ≤
        pendingAmount (heze.pendingDeposits (by decide)).data.toList ∧
      (x.inactivityScores (by decide)).data = (heze.inactivityScores (by decide)).data ∧
      x.depositBalanceToConsume (by decide) = heze.depositBalanceToConsume (by decide) ∧
      x.slashings = heze.slashings ∧
      x.exitBalanceToConsume (by decide) = heze.exitBalanceToConsume (by decide) ∧
      x.balances.data = (removeUnfinalizedPqRegistrations heze).balances.data := by
  obtain ⟨-, balances, -, -, scores, deposits, -, -, -, -, -, -, -, -, -, -, -, -, -, -, slashings,
    -, exit, deposit, -⟩ := upgradeToPq_carry ok
  obtain ⟨amounts, scores', -, -, deposit', -, -, -, slashings'⟩ := upgradeToIzar_carried izar
  refine ⟨?_, scores.trans scores', deposit.trans deposit', slashings.trans slashings',
    exit.trans (upgradeToIzar_exitBalanceToConsume izar),
    balances.trans (upgradeToIzar_balances izar rfl)⟩
  rw [deposits]
  exact amounts

/-- The upgraded state is within the budget of eight validators at the cap, with scores of 0. -/
theorem withinBudget_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) : WithinBudget budget 0 x := by
  obtain ⟨amounts, scores, deposit, slashings, exit, carried⟩ := carried_after izar ok
  have size : x.validators.data.size = 8 := by
    rw [size_after izar ok]; decide
  have balances : x.balances.data = BoundaryControl.heze.balances.data := by
    rw [carried]
    rfl
  have facts := validator_after_facts izar ok
  refine ⟨?_, (shaped_after izar ok).balancesMatch, ?_, ?_, ?_, ?_, ?_⟩
  · unfold BeaconState.RegistryWithinLimit; rw [size]; decide
  · intro v member
    obtain ⟨credential, effective⟩ := facts v member
    have prefixed : hasCompoundingWithdrawalCredential v = true := by
      simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
        COMPOUNDING_WITHDRAWAL_PREFIX, credential]
    simp only [withdrawalMaxEffectiveBalance, show Fork.pectra ≤ Fork.pq by decide, ↓reduceIte,
      getMaxEffectiveBalance, prefixed]
    rw [UInt64.le_iff_toNat_le, effective]
    decide
  · -- Every term of the stake is the cap, and the queue of deposits is empty.
    have stake : stakeSum x ≤ budget := by
      unfold stakeSum budget
      have := sum_zipWith_le (fun (v : Validator) (b : Gwei) =>
          max v.effectiveBalance.toNat b.toNat) cap x.validators.data.toList x.balances.data.toList
        fun v hv b hb => by
          rw [(facts v (Array.mem_toList_iff.mp hv)).2,
            show b.toNat = cap from by
              have := Array.mem_toList_iff.mp hb
              rw [balances, heze_balances] at this
              rw [(Array.mem_replicate.mp this).2]; rfl]
          simp
      simpa [size] using this
    have pending : pendingDepositSum x = 0 := by
      rw [pendingDepositSum_of_electra (by decide)]
      have := amounts
      have zero : pendingAmount (heze.pendingDeposits (by decide)).data.toList = 0 := by
        rw [heze_pending_eq, heze_pending]; rfl
      omega
    omega
  · unfold slashedBalanceSum
    rw [slashings, heze_slashings_eq, heze_slashings]
    simp
  · intro _ score member
    have : score ∈ (BoundaryControl.heze.inactivityScores (by decide)).data := by
      have eq : (x.inactivityScores (by decide)).data =
          (BoundaryControl.heze.inactivityScores (by decide)).data := by
        rw [scores, heze_scores_eq]
      rw [← eq]; exact member
    rw [heze_scores] at this
    rw [(Array.mem_replicate.mp this).2]; rfl
  · intro _
    refine ⟨?_, ?_⟩
    · rw [deposit, heze_deposit_eq, heze_deposit]; decide
    · rw [exit, heze_exit_eq, heze_exit]; decide

/-! ## The scale fits and the rooms of the upgraded state -/

/-- The scale of the orbits: eight, the size of the registry. -/
def scale : Nat := 8

/-- Every attesting set of the upgraded state fits the scale at every epoch. -/
theorem orbitScaleFit_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) (epoch : Epoch) :
    OrbitScaleFitAt x (by decide) epoch scale := by
  have size : x.validators.data.size = 8 := by
    rw [size_after izar ok]; decide
  refine (upgradeToPq_sizes ok).orbitScaleFitAt (by decide) epoch (by rw [size]; decide) ?_
  rw [size]
  unfold scale BoundaryControl.config
  decide

/-- The budget leaves room for the shares of a full set of signatures, at that scale. -/
theorem signerRoom :
    budget + Preset.minimal.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
      (64 * (Preset.minimal.baseRewardCeiling * max 1 scale)) / 448 +
        Preset.minimal.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
          (64 * (Preset.minimal.baseRewardCeiling * max 1 scale)) < 2 ^ 64 := by
  unfold budget cap scale
  decide +kernel

/-- The registry of eight times the committees of an epoch fits in 64 bits. -/
theorem committeeRoom_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    x.validators.data.size * (Preset.minimal.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      Preset.minimal.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  rw [size_after izar ok]
  decide

/-- The budget leaves room for the rewards of a full block of attestations. -/
theorem room_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    budget + (parameters Preset.minimal .pq).MAX_ATTESTATIONS.toNat *
        (x.validators.data.size * (64 * Preset.minimal.baseRewardCeiling) / 448) +
      x.validators.data.size * (64 * Preset.minimal.baseRewardCeiling) < 2 ^ 64 := by
  rw [size_after izar ok]
  unfold budget cap
  decide +kernel

/-- The slot of the upgraded state is in the tree of a VRF seed. -/
theorem inTree_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    x.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat := by
  rw [slot_after izar ok]
  decide

/-- The slot of the upgraded state plus the buffer of roots fits in 64 bits. -/
theorem slotRoom_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    x.slot.toNat + Preset.minimal.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 := by
  rw [slot_after izar ok]
  decide

/-- The stake of the upgraded state is within the budget, so its base reward curve has room. -/
theorem baseRewardRoom_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) : BaseRewardRoom x := by
  have size : x.validators.data.size = 8 := by
    rw [size_after izar ok]; decide
  have sum : effectiveBalanceSum x ≤ budget := by
    unfold effectiveBalanceSum budget
    have bound : ∀ (l : List Validator), (∀ v ∈ l, v.effectiveBalance.toNat = cap) →
        (l.map (·.effectiveBalance.toNat)).sum = l.length * cap := by
      intro l each
      induction l with
      | nil => simp
      | cons v l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [each v (by simp), ih fun w hw => each w (List.mem_cons_of_mem _ hw), Nat.succ_mul]
        omega
    rw [bound _ fun v hv => (validator_after_facts izar ok v (Array.mem_toList_iff.mp hv)).2]
    simp [size]
  have stake := stakeEffectiveSum_le (state := x) (getCurrentEpoch x)
  unfold BaseRewardRoom
  have : budget < 2 ^ 64 := by unfold budget cap; decide
  have increment : Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64 :=
    UInt64.toNat_lt _
  omega

/-- At most the eight validators are active at any epoch of the upgraded state. -/
theorem active_le_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) (epoch : Epoch) :
    (getActiveValidatorIndices x epoch).length ≤ 8 := by
  have sets := sets_after izar ok
  have := length_getActiveValidatorIndices_le x sets.nodup sets.inRange epoch
  rw [size_after izar ok] at this
  exact this

/-- The active validators times the committees of the current epoch fit in 64 bits. -/
theorem shuffleRoom_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    (getActiveValidatorIndices x (getCurrentEpoch x)).length *
      ((getCommitteeCountPerSlot x (getCurrentEpoch x)).toNat *
        Preset.minimal.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
  have active := active_le_after izar ok (getCurrentEpoch x)
  have count := UInt64.le_iff_toNat_le.mp (getCommitteeCountPerSlot_le x (getCurrentEpoch x))
  have bound : (max 1 Preset.minimal.MAX_COMMITTEES_PER_SLOT).toNat ≤ 64 := by decide
  have : (getActiveValidatorIndices x (getCurrentEpoch x)).length *
      ((getCommitteeCountPerSlot x (getCurrentEpoch x)).toNat *
        Preset.minimal.SLOTS_PER_EPOCH.toNat) ≤ 8 * (64 * Preset.minimal.SLOTS_PER_EPOCH.toNat) :=
    Nat.mul_le_mul active (Nat.mul_le_mul_right _ (count.trans bound))
  have small : 8 * (64 * Preset.minimal.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by decide
  omega

/-- A committee of the upgraded state holds at most the active validators of its epoch.

Its index must be below the count of committees of a slot. -/
theorem committee_size_le {x : BeaconState Preset.minimal .pq} {slot : Slot}
    {index : CommitteeIndex} {committee : Array ValidatorIndex}
    (below : index < getCommitteeCountPerSlot x (computeEpochAtSlot Preset.minimal slot))
    (found : getBeaconCommittee x slot index = .ok committee) :
    committee.size ≤
      (getActiveValidatorIndices x (computeEpochAtSlot Preset.minimal slot)).length := by
  rw [getBeaconCommittee_eq] at found
  obtain ⟨⟨active, shuffled⟩, shuffleOk, cut⟩ := bind_ok_iff.mp found
  obtain ⟨_, -, -, activeEq⟩ := attesterShuffle_ok shuffleOk
  rw [size_beaconCommitteeOf cut, activeEq, List.size_toArray]
  set n := (getActiveValidatorIndices x (computeEpochAtSlot Preset.minimal slot)).length
  set c := (getCommitteeCountPerSlot x (computeEpochAtSlot Preset.minimal slot)).toNat
  set p := (slot % Preset.minimal.SLOTS_PER_EPOCH).toNat
  have i := UInt64.lt_iff_toNat_lt.mp below
  have pLt : p < Preset.minimal.SLOTS_PER_EPOCH.toNat := toNat_mod_lt (by decide)
  -- The end of the committee's range is at most the whole epoch, so its share is at most `n`.
  have within : p * c + index.toNat + 1 ≤ c * Preset.minimal.SLOTS_PER_EPOCH.toNat := by
    have : p * c + c ≤ c * Preset.minimal.SLOTS_PER_EPOCH.toNat := by
      rw [Nat.mul_comm c, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ pLt
    omega
  have top : n * (p * c + index.toNat + 1) / (c * Preset.minimal.SLOTS_PER_EPOCH.toNat) ≤ n := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (c * _)]
    exact Nat.mul_le_mul_left _ within
  exact (Nat.sub_le _ _).trans top

/-- Every committee of the current epoch has at most the largest size of a committee. -/
theorem committeeSizes_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    ∀ (slot : Slot) (index : CommitteeIndex) committee,
      computeEpochAtSlot Preset.minimal slot = getCurrentEpoch x →
      index < getCommitteeCountPerSlot x (getCurrentEpoch x) →
      getBeaconCommittee x slot index = .ok committee →
        committee.size ≤ Preset.minimal.MAX_VALIDATORS_PER_COMMITTEE.toNat := by
  intro slot index committee epoch below found
  rw [← epoch] at below
  have size := committee_size_le below found
  have active := active_le_after izar ok (computeEpochAtSlot Preset.minimal slot)
  have : 8 ≤ Preset.minimal.MAX_VALIDATORS_PER_COMMITTEE.toNat := by decide
  omega

/-- `heze` has no pending payment: each is empty. -/
theorem heze_payments :
    (BoundaryControl.heze.builderPendingPayments (by decide)).elements =
      Vector.replicate _ BuilderPendingPayment.empty := rfl

@[inherit_doc heze_validators]
theorem heze_payments_eq :
    heze.builderPendingPayments = BoundaryControl.heze.builderPendingPayments :=
  rfl

/-- Each pending payment of the upgraded state is empty, so it weighs nothing. -/
theorem payments_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    ∀ payment ∈ (x.builderPendingPayments (by decide)).elements.toList,
      payment.weight.toNat + budget < 2 ^ 64 := by
  -- The upgrade to Izar computes the payments, and the upgrade to PQ keeps them.
  obtain ⟨-, -, -, paid, -⟩ := upgradeToIzar_builderFields izar rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, written,
    -⟩ := upgradeToPq_carry ok
  generalize mid.builderPendingPayments (by decide) = payments at paid written
  intro payment member
  -- The upgrade keeps each payment with no amount, and every payment of `heze` has none.
  have kept : ∀ i (hi : i < 2 * Preset.minimal.SLOTS_PER_EPOCH.toNat),
      payments.elements[i] = BuilderPendingPayment.empty := by
    intro i hi
    unfold computeBuilderPendingPayments at paid
    obtain ⟨elements, mapped, built⟩ := bind_ok_iff.mp paid
    simp only [pure, Except.pure, Except.ok.injEq] at built
    subst built
    have each := vector_mapM_ok_getElem mapped i hi
    have source : ((removeUnfinalizedPqRegistrations heze).builderPendingPayments
        (by decide)).elements[i] = BuilderPendingPayment.empty := by
      show (heze.builderPendingPayments (by decide)).elements[i] = _
      rw [heze_payments_eq, heze_payments, Vector.getElem_replicate]
    rw [source] at each
    have zero : (BuilderPendingPayment.empty.withdrawal.amount == 0) = true := rfl
    simp only [zero, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at each
    exact each.symm
  have inPayments : payment ∈ payments.elements.toList := by
    rw [← written]; exact member
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem inPayments
  simp only [Vector.length_toList] at hi
  rw [Vector.getElem_toList, kept i hi]
  unfold budget cap
  decide

/-! ## The sizes of the lists of the upgraded state

These lemmas are local to the witness.

They bound the twelve progressive lists of the state, and of the state after its one honest block.

They follow the steps that block takes, and make no claim about `processBlock` in general. -/

/-- The twelve progressive lists of a PQ state count below `2^256`, as `sized_of_counts` asks. -/
def Counts (s : BeaconState Preset.minimal .pq) : Prop :=
  s.validators.data.size < 2 ^ 256 ∧ s.balances.data.size < 2 ^ 256 ∧
    (s.previousEpochParticipation (by decide)).data.size < 2 ^ 256 ∧
    (s.currentEpochParticipation (by decide)).data.size < 2 ^ 256 ∧
    (s.inactivityScores (by decide)).data.size < 2 ^ 256 ∧
    (s.pendingDeposits (by decide)).data.size < 2 ^ 256 ∧
    (s.pendingPartialWithdrawals (by decide)).data.size < 2 ^ 256 ∧
    (s.pendingConsolidations (by decide)).data.size < 2 ^ 256 ∧
    (s.builders (by decide)).data.size < 2 ^ 256 ∧
    (s.builderPendingWithdrawals (by decide)).data.size < 2 ^ 256 ∧
    (s.validatorPreregistrations (by decide)).data.size < 2 ^ 256 ∧
    (s.builderPreregistrations (by decide)).data.size < 2 ^ 256

/-- A state whose lists count below `2^256` is sized. -/
theorem sized_of_counts
    {s : BeaconState Preset.minimal .pq} (counts : Counts s) : Serialization.Ssz.SszType.Sized s :=
  BeaconState.sized_of_counts (by decide) counts

@[inherit_doc heze_validators]
theorem heze_lists :
    (heze.pendingDeposits (by decide)).data.size = 0 ∧
      (heze.pendingPartialWithdrawals (by decide)).data.size = 0 ∧
      (heze.pendingConsolidations (by decide)).data.size = 0 ∧
      (heze.builders (by decide)).data.size = 0 ∧
      (heze.builderPendingWithdrawals (by decide)).data.size = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The upgrade to PQ keeps the preregistration lists and the block hash of the Izar state. -/
theorem preregistrations_kept {config : Config} {pre : BeaconState Preset.minimal .izar}
    {post : BeaconState Preset.minimal .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.validatorPreregistrations (by decide)).data =
        (pre.validatorPreregistrations (by decide)).data ∧
      (post.builderPreregistrations (by decide)).data =
        (pre.builderPreregistrations (by decide)).data ∧
      post.latestBlockHash (by decide) = pre.latestBlockHash (by decide) := by
  obtain ⟨mid, _, midOk, -, rfl⟩ := upgradeToPq_redraw ok
  unfold upgradeToPqLookahead at midOk
  obtain ⟨_, setsOk, midOk⟩ := bind_ok_iff.mp midOk
  obtain ⟨_, -, midOk⟩ := bind_ok_iff.mp midOk
  simp only [pure, Except.pure, Except.ok.injEq] at midOk
  subst midOk
  rw [liftAccessor, mapError_ok_iff] at setsOk
  rw [upgradeAttestingSets_frame setsOk]
  exact ⟨rfl, rfl, rfl⟩

/-- The lists of the upgraded state are small.

It has eight validators, at most 16 builder withdrawals, and every other queue empty. -/
theorem counts_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) : Counts x := by
  have shaped := shaped_after izar ok
  have size : x.validators.data.size = 8 := by
    rw [size_after izar ok]; decide
  have balances : x.balances.data.size = 8 := by rw [shaped.balancesMatch, size]
  obtain ⟨previous, current⟩ := shaped.participationMatches (by decide)
  have scores := shaped.inactivityScoresMatch (by decide)
  -- The upgrade to Izar bounds the lists, and the upgrade to PQ keeps them.
  obtain ⟨-, builders, withdrawals, partials, validatorPre, builderPre⟩ := upgradeToIzar_lists izar
  obtain ⟨-, deposits⟩ := upgradeToIzar_hashAndDeposits izar
  obtain ⟨-, -, -, -, -, -, -, consolidations, -⟩ := upgradeToIzar_carried izar
  obtain ⟨-, -, -, -, -, depositsKept, partialsKept, consolidationsKept, -, -, -, -, -, -, -, -, -,
    -, buildersKept, -, -, -, -, -, -, -, -, -, withdrawalsKept, -⟩ := upgradeToPq_carry ok
  obtain ⟨validatorPreKept, builderPreKept, -⟩ := preregistrations_kept ok
  unfold Counts
  rw [depositsKept, partialsKept, consolidationsKept, buildersKept, withdrawalsKept,
    validatorPreKept, builderPreKept]
  obtain ⟨d, p, c, b, w⟩ := heze_lists
  have spe : Preset.minimal.SLOTS_PER_EPOCH.toNat = 8 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Frame of one attestation step, for the witness: every count is kept.

The step sets flags in place, raises the proposer's balance, and writes the pending payments. -/
theorem counts_processAttestation {s t : BeaconState Preset.minimal .pq}
    {parentSlot : Slot} {attestation : Attestation Preset.minimal .pq}
    (computed : processAttestation BoundaryControl.config .bls s parentSlot attestation = .ok t)
    (counts : Counts s) : Counts t := by
  rw [processAttestation_of_altair (by decide)] at computed
  obtain ⟨-, _, _, _, _, updated, _, proposer, raised, -, -, -, -, -, folded, -, raisedOk,
    written⟩ := processAttestationAltair_reads computed
  -- The flags are set in place, so the list of flags keeps its size.
  have keeps := foldlM_ok_invariant (g := addAttesterFlags s _ _ attestation.data.target.epoch)
    (fun pair : EpochParticipation Preset.minimal .pq × Gwei =>
      pair.1.data.size = (if attestation.data.target.epoch == getCurrentEpoch s then
        s.currentEpochParticipation (by decide)
      else s.previousEpochParticipation (by decide)).data.size)
    (fun pair _ next held step => by
      obtain ⟨first, second⟩ := pair
      obtain ⟨third, fourth⟩ := next
      exact (addAttesterFlags_keeps step).1.trans held) rfl folded
  obtain ⟨inside, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raisedOk
  rw [written]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := counts
  unfold setEpochParticipation at keeps ⊢
  split <;> rename_i current <;> simp only [current, ↓reduceIte] at keeps
  · exact ⟨c1, by simpa [BeaconState.putBalance] using c2,
      by simpa [BeaconState.putBalance] using c3,
      by simpa [BeaconState.putBalance, keeps] using c4, c5, c6, c7, c8, c9, c10, c11, c12⟩
  · exact ⟨c1, by simpa [BeaconState.putBalance] using c2,
      by simpa [BeaconState.putBalance, keeps] using c3, by simpa [BeaconState.putBalance] using c4,
      c5, c6, c7, c8, c9, c10, c11, c12⟩

/-! ## The honest block of the witness -/

/-- No execution request: every list empty. -/
def noRequests : ExecutionRequests Preset.minimal .pq where
  deposits := ⟨#[], fun h => absurd h (by decide)⟩
  withdrawals := ⟨#[], Nat.zero_le _⟩
  consolidations := ⟨#[], Nat.zero_le _⟩
  builderDeposits := fun _ => ⟨#[], by simp⟩
  builderExits := fun _ => ⟨#[], by simp⟩
  validatorPqRegistrations := fun _ => ⟨#[], by simp⟩
  builderPqRegistrations := fun _ => ⟨#[], by simp⟩
  voluntaryExits := fun _ => ⟨#[], by simp⟩
  validatorPreregistrations := fun _ => ⟨#[], by simp⟩
  builderPreregistrations := fun _ => ⟨#[], by simp⟩

/-- The self-built bid of the proposer at a state: no value, on the latest block hash. -/
def selfBid (x : BeaconState Preset.minimal .pq) (parentRoot mix : Bytes32) :
    SignedExecutionPayloadBid Preset.minimal .pq where
  message :=
    { parentBlockHash := x.latestBlockHash (by decide)
      parentBlockRoot := parentRoot
      blockHash := (x.latestBlockHash (by decide)).set 0 ((x.latestBlockHash (by decide))[0] + 1)
      prevRandao := mix
      feeRecipient := Vector.replicate 20 0
      gasLimit := 0
      builderIndex := BUILDER_INDEX_SELF_BUILD
      slot := x.slot
      value := 0
      executionPayment := 0
      blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
      executionRequestsRoot := Vector.replicate 32 0 }
  signature := fun h => absurd h (by decide)
  xmssSignature := fun _ => Vector.replicate _ 0

/-- The honest body that carries a list of attestations. -/
def honestBody (x : BeaconState Preset.minimal .pq) (seed : Bytes32) (parentRoot mix : Bytes32)
    (attestations : List (Attestation Preset.minimal .pq))
    (fits : attestations.length ≤ (parameters Preset.minimal .pq).MAX_ATTESTATIONS.toNat) :
    BeaconBlockBody Preset.minimal .pq where
  randaoReveal := fun h => absurd h (by decide)
  vrfReveal := fun _ => computeVrfProof seed x.slot
  graffiti := Vector.replicate 32 0
  eth1Data := fun h => absurd h (by decide)
  proposerSlashings := ⟨#[], Nat.zero_le _⟩
  attesterSlashings := ⟨#[], Nat.zero_le _⟩
  attestations := ⟨attestations.toArray, by simpa using fits⟩
  deposits := fun h => absurd h (by decide)
  voluntaryExits := fun h => absurd h (by decide)
  syncAggregate := fun h => absurd h.2 (by decide)
  executionPayload := fun h => absurd h.2 (by decide)
  blsToExecutionChanges := fun h => absurd h.2 (by decide)
  blobKzgCommitments := fun h => absurd h.2 (by decide)
  executionRequests := fun h => absurd h.2 (by decide)
  signedExecutionPayloadBid := fun _ => selfBid x parentRoot mix
  payloadAttestations := fun h => absurd h.2 (by decide)
  parentExecutionRequests := fun _ => noRequests


/-- The parent of the upgraded state has no payload: its latest block hash is not its bid's. -/
theorem parent_empty {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    x.latestBlockHash (by decide) ≠ (x.latestExecutionPayloadBid (by decide)).blockHash := by
  have hash : heze.latestBlockHash (by decide) = Vector.replicate 32 9 := rfl
  have bidHash : (heze.latestExecutionPayloadBid (by decide)).blockHash = Vector.replicate 32 1 :=
    rfl
  -- The upgrade to Izar carries the hash and the bid, and the upgrade to PQ keeps them.
  obtain ⟨-, -, hashKept⟩ := preregistrations_kept ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, 
    -, -, -, -, -, -, bidKept⟩ := upgradeToPq_carry ok
  rw [hashKept, bidKept, (upgradeToIzar_hashAndDeposits izar).1,
    (upgradeToIzar_builderFields (merged := removeUnfinalizedPqRegistrations heze) izar
      rfl).2.2.2.2.2,
    hash]
  show Vector.replicate 32 9 ≠ (heze.latestExecutionPayloadBid (by decide)).blockHash
  rw [bidHash]
  decide

/-- **The state after the honest block of the witness is sized.**

Each step keeps the count of each progressive list, from the counts of the upgraded state.

The frames are for this block only. -/
theorem sized_after_block {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) {seed parentRoot mix : Bytes32}
    {attestations : List (Attestation Preset.minimal .pq)}
    {fits : attestations.length ≤ (parameters Preset.minimal .pq).MAX_ATTESTATIONS.toNat}
    {block : BeaconBlock Preset.minimal .pq}
    (body : block.body = honestBody x seed parentRoot mix attestations fits)
    {engine : ExecutionEngine Preset.minimal .pq} {after : BeaconState Preset.minimal .pq}
    (processed : processBlock BoundaryControl.config .bls engine x block = .ok after) :
    Serialization.Ssz.SszType.Sized after := by
  have empty := parent_empty izar ok
  refine sized_of_counts ?_
  simp only [processBlock, show Fork.altair ≤ Fork.pq by decide, ↓reduceDIte, processBlockAltair,
    bind_ok_iff] at processed
  obtain ⟨input, before, operated, operatedOk, final⟩ := processed
  simp only [show ¬Fork.pq < Fork.izar by decide, ↓reduceDIte, pure, Except.pure,
    Except.ok.injEq] at final
  subst final
  -- The steps before the operations.
  simp only [stateBeforeOperations, show Fork.glamsterdam ≤ Fork.pq by decide,
    show Fork.bellatrix ≤ Fork.pq by decide, show ¬Fork.pq < Fork.hegota by decide, ↓reduceDIte,
    bind_ok_iff, pure, Except.pure] at before
  obtain ⟨parented, parentedOk, headed, headedOk, executed, executedOk, randaoed, randaoOk,
    same⟩ := before
  obtain rfl := Except.ok.inj same
  -- The parent payload: the bid builds on the latest block hash, which is not the parent bid's.
  have parentSame : x = parented := by
    unfold processParentExecutionPayload at parentedOk
    rw [body] at parentedOk
    simp only [honestBody, selfBid, ne_eq, empty, not_false_eq_true, ↓reduceIte, bind_ok_iff,
      pure, Except.pure, Except.ok.injEq] at parentedOk
    obtain ⟨_, -, same⟩ := parentedOk
    exact same
  subst parentSame
  -- The header: only the latest block header changes.
  obtain ⟨_, -, rfl⟩ := processBlockHeader_eq headedOk
  -- The withdrawals: the parent is not full, so they change nothing; the bid writes two fields.
  simp only [processBlockExecution, show Fork.glamsterdam ≤ Fork.pq by decide, ↓reduceDIte,
    bind_ok_iff] at executedOk
  obtain ⟨withdrawn, withdrawnOk, bidOk⟩ := executedOk
  unfold processWithdrawals at withdrawnOk
  split at withdrawnOk
  case isFalse notGloas => exact absurd (show Fork.glamsterdam ≤ Fork.pq by decide) notGloas
  have notFull : (x.latestBlockHash (by decide) ==
      (x.latestExecutionPayloadBid (by decide)).blockHash) = false := by
    simpa only [beq_eq_false_iff_ne] using empty
  simp only [isParentBlockFull, Base.vectorBEq_eq_beq, notFull, Bool.false_eq_true, ↓reduceIte,
    pure, Except.pure, Except.ok.injEq] at withdrawnOk
  subst withdrawnOk
  obtain ⟨payments, rfl⟩ := processExecutionPayloadBid_eq bidOk
  -- RANDAO: only the mixes change.
  obtain ⟨run, rfl⟩ := processRandao_eq randaoOk
  -- Up to here every step kept every list, so the counts are those of the upgraded state.
  have start : Counts run.result := by
    have counted := counts_after izar ok
    exact counted
  -- The operations: no slashing, then the attestations, then the orbit check.
  generalize run.result = input at start operatedOk
  unfold processOperations processOperationsGloas at operatedOk
  simp only [show Fork.glamsterdam ≤ Fork.pq by decide, show Fork.pq ≤ Fork.pq by decide,
    ↓reduceDIte, ↓reduceIte, show ¬Fork.pq < Fork.izar by decide, bind_ok_iff] at operatedOk
  obtain ⟨-, -, slashed, slashedOk, attested, attestedOk, attestationsDone, attestationsOk,
    done⟩ := operatedOk
  rw [body] at slashedOk attestedOk attestationsOk
  have noProposer : (honestBody x seed parentRoot mix attestations fits).proposerSlashings.data =
      #[] := rfl
  have noAttester : (honestBody x seed parentRoot mix attestations fits).attesterSlashings.data =
      #[] := rfl
  have listed : (honestBody x seed parentRoot mix attestations fits).attestations.data =
      attestations.toArray := rfl
  rw [noProposer, Array.foldlM_empty] at slashedOk
  rw [noAttester, Array.foldlM_empty] at attestedOk
  rw [listed] at attestationsOk
  obtain rfl := Except.ok.inj slashedOk
  obtain rfl := Except.ok.inj attestedOk
  have counted : Counts attestationsDone := by
    rw [List.foldlM_toArray] at attestationsOk
    exact foldlM_ok_invariant Counts (fun _ _ _ held step => counts_processAttestation step held)
      start attestationsOk
  obtain ⟨_, -, finalOk⟩ := done
  obtain ⟨_, checked, rest⟩ := finalOk
  simp only [pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  exact counted

/-- The withdrawals of the witness's honest block pass.

The parent has no payload, so they keep the state. -/
theorem withdrawals_pass {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) {seed parentRoot mix : Bytes32}
    {attestations : List (Attestation Preset.minimal .pq)}
    {fits : attestations.length ≤ (parameters Preset.minimal .pq).MAX_ATTESTATIONS.toNat}
    {block : BeaconBlock Preset.minimal .pq}
    (body : block.body = honestBody x seed parentRoot mix attestations fits)
    (parented headed : BeaconState Preset.minimal .pq)
    (parentedOk : processParentExecutionPayload BoundaryControl.config .bls x (by decide)
      block.body = .ok parented)
    (headedOk : processBlockHeader parented block = .ok headed) :
    ∃ withdrawn, processWithdrawals headed (by decide)
      (fun before => absurd before (by decide)) = .ok withdrawn := by
  have empty := parent_empty izar ok
  have parentSame : x = parented := by
    unfold processParentExecutionPayload at parentedOk
    rw [body] at parentedOk
    simp only [honestBody, selfBid, ne_eq, empty, not_false_eq_true, ↓reduceIte, bind_ok_iff,
      pure, Except.pure, Except.ok.injEq] at parentedOk
    obtain ⟨_, -, same⟩ := parentedOk
    exact same
  subst parentSame
  obtain ⟨_, -, rfl⟩ := processBlockHeader_eq headedOk
  refine ⟨_, processWithdrawals_of_parentEmpty _ (by decide) ?_⟩
  simpa only [isParentBlockFull, Base.vectorBEq_eq_beq, beq_eq_false_iff_ne] using empty

/-! ## The body of the honest block is sized

At PQ every list type of a body bounds its counts, except the deposit requests.

From Gloas those have no limit, and the honest body leaves them empty. -/

section BodySized

open Serialization.Ssz

/-- Execution requests at PQ whose deposit requests fit a 256-bit count are sized. -/
theorem requests_sized (r : ExecutionRequests Preset.minimal .pq)
    (deposits : r.deposits.data.size < 2 ^ 256) : SszType.Sized r := by
  have fit := Serialization.Ssz.LawfulSszProjection.fits r
  unfold Serialization.Ssz.SszType.Sized SszType.desc SszType.toValue ExecutionRequests.instSszType
    SszType.forkContainer at fit ⊢
  simp only [show Fork.glamsterdam ≤ Fork.pq by decide, ↓reduceIte, SszType.progressiveContainer]
    at fit ⊢
  cases fit with
  | progressiveContainer _ each =>
    refine .progressiveContainer fun pair member => ?_
    by_cases bounded : pair.1.countsBounded = true
    · exact commitmentSized_of_countsBounded bounded (each pair member)
    · have fitted := each pair member
      simp only [SszFields.descs, SszFields.toValues, show Fork.glamsterdam ≤ Fork.pq by decide,
        show Fork.hegota ≤ Fork.pq by decide, show Fork.izar ≤ Fork.pq by decide, ↓reduceIte,
        ↓reduceDIte, List.zip_cons_cons, List.mem_cons] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | member
      rotate_left 10
      · simp at member
      all_goals first
        | (exfalso; apply bounded; dsimp only; decide)
        | (dsimp only at fitted ⊢
           simp only [SszType.desc, SszType.toValue, show Fork.glamsterdam ≤ Fork.pq by decide,
             ↓reduceIte] at fitted ⊢
           refine commitmentSized_progressiveList fitted ?_ (by decide)
           simpa using deposits)

/-- A body at PQ whose parent requests are sized is sized: no other field of it is unbounded. -/
theorem body_sized (body : BeaconBlockBody Preset.minimal .pq)
    (requests : SszType.Sized (body.parentExecutionRequests (by decide))) :
    SszType.Sized body := by
  have fit := Serialization.Ssz.LawfulSszProjection.fits body
  unfold Serialization.Ssz.SszType.Sized SszType.desc SszType.toValue BeaconBlockBody.instSszType
    SszType.forkContainer at fit ⊢
  simp only [show Fork.glamsterdam ≤ Fork.pq by decide, ↓reduceIte, SszType.progressiveContainer]
    at fit ⊢
  cases fit with
  | progressiveContainer _ each =>
    refine .progressiveContainer fun pair member => ?_
    by_cases bounded : pair.1.countsBounded = true
    · exact commitmentSized_of_countsBounded bounded (each pair member)
    · simp only [SszFields.descs, SszFields.toValues, show Fork.glamsterdam ≤ Fork.pq by decide,
        show Fork.izar ≤ Fork.pq by decide, show ¬Fork.pq < Fork.izar by decide,
        show Fork.altair ≤ Fork.pq by decide, show Fork.bellatrix ≤ Fork.pq by decide,
        show Fork.shapella ≤ Fork.pq by decide, show Fork.dencun ≤ Fork.pq by decide,
        show Fork.pectra ≤ Fork.pq by decide,
        show ¬Fork.pq < Fork.hegota by decide, show ¬Fork.pq < Fork.glamsterdam by decide,
        ↓reduceIte, ↓reduceDIte, and_false, List.zip_cons_cons, List.mem_cons] at member
      repeat' rcases member with rfl | member
      all_goals first
        | (exfalso; apply bounded; dsimp only; decide)
        | exact requests

/-- The honest body is sized: its parent requests are empty. -/
theorem honestBody_sized (x : BeaconState Preset.minimal .pq) (seed parentRoot mix : Bytes32)
    (attestations : List (Attestation Preset.minimal .pq))
    (fits : attestations.length ≤ (parameters Preset.minimal .pq).MAX_ATTESTATIONS.toNat) :
    Serialization.Ssz.SszType.Sized (honestBody x seed parentRoot mix attestations fits) :=
  body_sized _ (requests_sized noRequests (by decide))

end BodySized

/-! ## The honest block of the witness is honest -/

/-- The witness's honest block.

It reads the root of the latest header, the root at the slot before, and the mix of the epoch. -/
def honestBlock (x : BeaconState Preset.minimal .pq) (proposer : ValidatorIndex)
    (headerRoot parentRoot mix : Bytes32) (attestations : List (Attestation Preset.minimal .pq))
    (fits : attestations.length ≤ (parameters Preset.minimal .pq).MAX_ATTESTATIONS.toNat) :
    BeaconBlock Preset.minimal .pq :=
  ⟨x.slot, proposer, headerRoot, Vector.replicate 32 0,
    honestBody x (vrfSeed proposer.toNat) parentRoot mix attestations fits⟩

/-- The witness's block is honest at the upgraded state, for the proposer the state names. -/
theorem honestBlock_honest {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) {proposer : ValidatorIndex}
    (proposed : getBeaconProposerIndex x = .ok proposer) (eight : proposer.toNat < 8)
    {headerRoot parentRoot mix : Bytes32}
    (headerOk : Serialization.Ssz.SszType.hashTreeRoot x.latestBlockHeader = .ok headerRoot)
    (parentOk : getBlockRootAtSlot x (x.slot - 1) = .ok parentRoot)
    (mixOk : getRandaoMix x (getCurrentEpoch x) = .ok mix)
    (key : Signatures.SecretKey) (attestations : List (Attestation Preset.minimal .pq))
    (fits : attestations.length ≤ (parameters Preset.minimal .pq).MAX_ATTESTATIONS.toNat) :
    HonestBlock BoundaryControl.config x key
      (honestBlock x proposer headerRoot parentRoot mix attestations fits) := by
  obtain ⟨v, found, -, vrf⟩ := keys_after izar ok eight
  refine {
    slot := rfl
    proposer := proposed
    parent := headerOk
    reveal := fun before => absurd before (by decide)
    vrfReveal := fun _ => ⟨vrfSeed proposer.toNat, ?_, rfl⟩
    eth1 := fun before => absurd before (by decide)
    proposerSlashings := rfl
    attesterSlashings := rfl
    deposits := fun before => absurd before (by decide)
    voluntaryExits := rfl
    changes := rfl
    requests := fun during => absurd during.2 (by decide)
    syncBits := fun during => absurd during.2 (by decide)
    syncSignature := fun during => absurd during.2 (by decide)
    selfBuilt := fun _ => ⟨rfl, rfl, by
      simp only [SignedExecutionPayloadBid.signatureEmpty, honestBlock, honestBody, selfBid,
        show ¬Fork.pq < Fork.izar by decide, ↓reduceDIte, Base.vectorBEq_eq_beq, beq_self_eq_true]⟩
    bidSlot := fun _ => rfl
    bidParentHash := fun _ => .inl rfl
    bidBlockHash := fun _ => ?_
    bidParentRoot := fun _ => parentOk
    bidRandao := fun _ => mixOk
    bidBlobs := fun _ => Nat.zero_le _
    parentRequestsRoot := fun _ same => absurd same ?_
    parentRequests := fun _ => rfl
    payloadAttestations := rfl }
  · show (match x.validators.data[proposer.toNat]? with
      | some validator => validator.vrfRoot
      | none => Validator.zeroKey) = _
    rw [found]
    exact vrf
  · -- The new block hash differs from the latest one in its first byte.
    intro same
    have first := congrArg (fun hash : Vector UInt8 32 => hash[0]) same
    simp [honestBlock, honestBody, selfBid] at first
  · exact parent_empty izar ok

/-- The reads that the honest block takes from the upgraded state succeed. -/
theorem honestBlock_reads {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) :
    (∃ headerRoot, Serialization.Ssz.SszType.hashTreeRoot x.latestBlockHeader = .ok headerRoot) ∧
      (∃ parentRoot, getBlockRootAtSlot x (x.slot - 1) = .ok parentRoot) ∧
      ∃ mix, getRandaoMix x (getCurrentEpoch x) = .ok mix := by
  refine ⟨Serialization.Ssz.SszType.hashTreeRoot_total (BeaconBlockHeader.commitmentSized _),
    ?_, ⟨_, rfl⟩⟩
  have slot := slot_after izar ok
  refine getBlockRootAtSlot_exists ?_ ?_ ?_ (by decide) <;> rw [slot] <;> decide

/-! ## `complete` at the upgraded state -/

/-- **Every list of attestations that fits completes to an honest block of the proposer.**

This is the `complete` field of `ProposalConditions` at the upgraded state.

The body is the honest body, the block is sized, and so is the state after it. -/
theorem complete_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) {proposer : ValidatorIndex}
    (proposed : getBeaconProposerIndex x = .ok proposer) (eight : proposer.toNat < 8)
    (key : ValidatorIndex → Signatures.SecretKey) {budget : Nat} :
    ∀ attestations : List (Attestation Preset.minimal .pq),
      attestations.length ≤ (parameters Preset.minimal .pq).MAX_ATTESTATIONS.toNat →
      ∃ (engine : ExecutionEngine Preset.minimal .pq) (block : BeaconBlock Preset.minimal .pq),
        HonestBlock BoundaryControl.config x (key proposer) block ∧
        block.body.attestations.data.toList = attestations ∧
        (Fork.pq < .glamsterdam → ∀ headed, processBlockHeader x block = .ok headed →
          ∀ bellatrix : .bellatrix ≤ Fork.pq, ∃ executed,
            processBlockExecution BoundaryControl.config .bls engine headed block.body bellatrix =
              .ok executed) ∧
        (∀ (before : Fork.pq < .hegota) (position : Nat)
          (inside : position < (block.body.deposits before).data.size), ∃ leaf,
            Serialization.Ssz.SszType.hashTreeRoot
                (block.body.deposits before).data[position].data = .ok leaf ∧
            Serialization.Ssz.isValidMerkleBranch leaf
              (block.body.deposits before).data[position].proof.toList
              (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
              ((x.eth1DepositIndex before).toNat + position)
              (x.eth1Data before).depositRoot = true) ∧
        (∀ before : Fork.pq < .hegota, x.validators.data.size +
          (block.body.deposits before).data.size ≤ Preset.minimal.VALIDATOR_REGISTRY_LIMIT.toNat) ∧
        (∀ (electra : .pectra ≤ Fork.pq) (before : Fork.pq < .hegota),
          (x.pendingDeposits electra).data.size + (block.body.deposits before).data.size ≤
            Preset.minimal.PENDING_DEPOSITS_LIMIT.toNat) ∧
        (Fork.pq < .pectra → ∀ before : Fork.pq < .hegota,
          budget + (parameters Preset.minimal .pq).MAX_ATTESTATIONS.toNat *
            (x.validators.data.size * (64 * Preset.minimal.baseRewardCeiling) / 448) +
          ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum < 2 ^ 64) ∧
        (.glamsterdam ≤ Fork.pq → Serialization.Ssz.SszType.Sized block.body) ∧
        (∀ (gloas : .glamsterdam ≤ Fork.pq) (parented headed : BeaconState Preset.minimal .pq),
          processParentExecutionPayload BoundaryControl.config .bls x gloas block.body =
              .ok parented →
          processBlockHeader parented block = .ok headed → ∃ withdrawn,
            processWithdrawals headed (Nat.le_trans (by decide) gloas)
              (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn) ∧
        (.glamsterdam ≤ Fork.pq → ∀ after,
          processBlock BoundaryControl.config .bls engine x block = .ok after →
          Serialization.Ssz.SszType.Sized after) := by
  intro attestations fits
  obtain ⟨⟨headerRoot, headerOk⟩, ⟨parentRoot, parentOk⟩, ⟨mix, mixOk⟩⟩ := honestBlock_reads izar ok
  refine ⟨.constant true, honestBlock x proposer headerRoot parentRoot mix attestations fits,
    honestBlock_honest izar ok proposed eight headerOk parentOk mixOk (key proposer) attestations
      fits,
    by simp [honestBlock, honestBody], fun before => absurd before (by decide),
    fun before => absurd before (by decide), fun before => absurd before (by decide),
    fun _ before => absurd before (by decide), fun before => absurd before (by decide),
    fun _ => honestBody_sized _ _ _ _ _ fits,
    fun _ parented headed parentedOk headedOk =>
      withdrawals_pass izar ok (fits := fits) rfl parented headed parentedOk headedOk,
    fun _ _ processed => sized_after_block izar ok (fits := fits) rfl processed⟩

/-! ## The witness

The one premise is on the proposer's key: leanXMSS signs every message at leaf 0 of its key.

That is a random-oracle fact, true with overwhelming probability, which no kernel computation shows.
-/

/-- Every honest block of the upgraded state is sized: its parent requests are empty. -/
theorem honest_sized {x : BeaconState Preset.minimal .pq} {key : Signatures.SecretKey}
    {block : BeaconBlock Preset.minimal .pq}
    (honest : HonestBlock BoundaryControl.config x key block) :
    Serialization.Ssz.SszType.Sized block := by
  refine BeaconBlock.sized_of_body (body_sized _ (requests_sized _ ?_))
  have empty := honest.parentRequests (by decide)
  simp only [ExecutionRequests.isEmpty, Bool.and_eq_true, Array.isEmpty_iff] at empty
  rw [empty.1.1.1.1.1]
  decide

open Classical in
/-- **The witness: `PqProposalConditions` holds at the upgraded state.**

The honest set is the proposer alone and the gap is 0.

The one premise is that leanXMSS signs every message with the proposer's key. -/
theorem pqProposalConditions_after {x : BeaconState Preset.minimal .pq}
    {mid : BeaconState Preset.minimal .izar}
    (izar : upgradeToIzar BoundaryControl.config heze = .ok mid)
    (ok : upgradeToPq BoundaryControl.config mid = .ok x) {proposer : ValidatorIndex}
    (proposed : getBeaconProposerIndex x = .ok proposer) (eight : proposer.toNat < 8)
    (payloadVote : Slot → UInt64) (key : ValidatorIndex → Signatures.SecretKey)
    (signs : ∀ message, ∃ signature,
      xmssSign leaves (xmssSeed proposer.toNat) 0 message = .ok signature) :
    PqProposalConditions BoundaryControl.config {proposer} payloadVote key 0 x := by
  have honestEight : ∀ index ∈ ({proposer} : Finset ValidatorIndex), index.toNat < 8 := by
    intro index member
    rw [Finset.mem_singleton.mp member]
    exact eight
  have conditions : ProposalConditions BoundaryControl.config {proposer} payloadVote key budget 0 0
      x proposer := {
    registered := registered_after izar ok honestEight key
    unslashed := fun v found => unslashed_after izar ok eight (getValidator_eq_ok_iff.mp found)
    holds := withinBudget_after izar ok
    participation := (shaped_after izar ok).participationMatches
    scores := (shaped_after izar ok).inactivityScoresMatch
    votesRoom := fun before => absurd before (by decide)
    syncKeys := fun during => absurd during.2 (by decide)
    slotRoom := slotRoom_after izar ok
    room := room_after izar ok
    payloadVotes := fun _ _ _ before within => (not_in_gap before within).elim
    paymentRoom := fun _ => payments_after izar ok
    shuffleRoom := shuffleRoom_after izar ok
    committeeSizes := committeeSizes_after izar ok
    capacity := by simp
    committeeKeys := fun before => absurd before (by decide)
    slotKeys := fun _ before => absurd before (by decide)
    complete := complete_after izar ok proposed eight key }
  refine ⟨⟨budget, 0, scale, proposer, proposed, Finset.mem_singleton_self _, conditions,
    inTree_after izar ok, baseRewardRoom_after izar ok, sets_after izar ok, (held_after izar ok).1,
    (held_after izar ok).2, orbitScaleFit_after izar ok _, orbitScaleFit_after izar ok _,
    signerRoom, committeeRoom_after izar ok,
    ⟨leaves, xmssSeed proposer.toNat, 0, ?_, fun block honest root => ?_⟩,
    fun _ _ _ _ _ before within => (not_in_gap before within).elim⟩, ?_⟩
  · -- The proposer's registered key is the key of its seed.
    obtain ⟨v, found, xmss, -⟩ := keys_after izar ok eight
    show packBytes (match x.validators.data[proposer.toNat]? with
      | some validator => validator.xmssPubkey
      | none => Validator.zeroKey) = _
    rw [found]
    show packBytes v.xmssPubkey = _
    rw [xmss]
    exact packBytes_xmssKey _
  · -- The signer signs the signing root of the block, which has a value since the block is sized.
    obtain ⟨domain, domained⟩ := getDomain_total BoundaryControl.config x DOMAIN_BEACON_PROPOSER
      (some (computeEpochAtSlot Preset.minimal block.slot))
    have honest' : HonestBlock BoundaryControl.config x (key proposer)
        { block with stateRoot := root } := by
      cases honest
      constructor <;> assumption
    obtain ⟨signingRoot, rooted⟩ := computeSigningRoot_total { block with stateRoot := root }
      (honest_sized honest') domain
    obtain ⟨signature, signed⟩ := signs (pqSigningMessage signingRoot)
    refine ⟨signature, ?_⟩
    simp only [getBlockXmssSignature, xmssSignAtEpoch, domained, rooted, signed, bind,
      Except.bind, Except.mapError]
  · -- No slot is in a gap of 0, so no voter is counted.
    have empty : gapVoters {proposer} 0 x = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro member counted
      simp only [gapVoters, Finset.mem_filter] at counted
      obtain ⟨-, slot, -, -, -, before, within, -⟩ := counted
      exact not_in_gap before within
    rw [empty]
    simp

#print axioms pqProposalConditions_after

end EthLib.Consensus.HonestKeysWitness
