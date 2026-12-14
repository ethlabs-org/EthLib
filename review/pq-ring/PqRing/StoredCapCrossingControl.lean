import PqRing.BoundaryControl
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Assembly

/-!
# Upgrades into PQ break the reserved replay of a slot's upgrades, through a stored cap

Control for the crossing cut of `reservedReplay_upgrades` (pq-orbit-swarm tasks 376 and 391).

It shows that the premise `within : PqUncrossed u.fork v.fork` is needed.

So does `upgradeBalanceReplay_crossing_nonempty`, for `upgradeBalanceReplay_electra_nil`.

The reserve cut bounds a key's capped balance, `min (balance) (cap)`, by the tokens it holds.

From PQ the cap of a compounding key reads bytes 1 and 2 of its credentials, up to 8,192 ETH.

At Heze the cap is 2,048 ETH, so a capped balance can rise across the upgrade with no token.

`hezeStored` is BoundaryControl's Heze state with validator 8 added.

- Validators 0 to 7 are registered and active at the PQ draw cap, 8,192 ETH, already at Heze.
  So every draw of the upgrade accepts the candidate it reads, and the proof evaluates no hash.
- Validator 8 is registered, still to activate at epoch 20, and stores 8,192 increments.
  Its balance is 2,100 ETH and its effective balance 2,048 ETH.

Each key owns its potential in units: 8,192 ETH for validators 0 to 7, 2,048 ETH for 8.

After the upgrade validator 8's capped balance is 2,100 ETH, and it holds 2,048 ETH of units.

The state carries no run premise and is not shown reachable from genesis.

Its effective balances of 8,192 ETH are above the Heze cap, so no Heze run reaches it.
-/

namespace EthLib.Consensus.StoredCapCrossingControl

open Base Uint64 Serialization.Ssz DirectSafety DirectSafety.Apriori.Internal
open BoundaryControl (config member registration prefixRegistration)

/-! ## The state -/

/-- Compounding credentials with 8,192 increments stored in bytes 1 and 2. -/
def storedCapCredentials : Bytes32 :=
  Vector.ofFn fun i => if i.val = 0 then 2 else if i.val = 2 then 0x20 else if i.val < 12 then 0
    else 7

/-- Validator 8: a stored cap of 8,192 ETH, to activate at epoch 20. -/
def pending : Validator :=
  ⟨⟨Vector.replicate 48 40⟩, storedCapCredentials, 2048000000000, false, 0, 20,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

/-- BoundaryControl's Heze state with validator 8, registered, at a balance of 2,100 ETH. -/
def hezeStored : BeaconState Preset.minimal .hegota :=
  { BoundaryControl.heze with
    validators := .ofData #[member 1, member 2, member 3, member 4, member 5, member 6, member 7,
      member 8, pending] (fun h => absurd h (by decide))
    balances := ⟨(Array.replicate 8 8192000000000).push 2100000000000,
      fun h => absurd h (by decide)⟩
    previousEpochParticipation := fun _ => ⟨Array.replicate 9 0, fun h => absurd h (by decide)⟩
    currentEpochParticipation := fun _ => ⟨Array.replicate 9 0, fun h => absurd h (by decide)⟩
    inactivityScores := fun _ => ⟨Array.replicate 9 0, fun h => absurd h (by decide)⟩
    validatorPqRegistrations := fun _ => ⟨#[registration 0, prefixRegistration, registration 2,
      registration 3, registration 4, registration 5, registration 6, registration 7,
      registration 8]⟩ }

/-- `hezeStored` with its fork. -/
def hezeStoredF : ForkedBeaconState Preset.minimal := ⟨.hegota, hezeStored⟩

/-! ## The upgrade succeeds -/

/-- What the upgrade reads of the state after the registration filter.

Validators 0 to 7 are registered, unslashed and active at epochs 10 and 11.

Every validator is at most at the draw cap, and every validator active at epoch 10 or 11 is at it.

No payment is due, and the quorum is computed. -/
def MergedFacts (m : BeaconState Preset.minimal .hegota) : Prop :=
  m.validators.data.size ≤ 32 ∧
    (∀ i < 8, (pqRegisteredIndices m).contains i = true) ∧
    (∀ i < 8, i < m.validators.data.size ∧ (m.validators.data[i]?.all fun v =>
      !v.slashed && isActiveValidator v 10 && isActiveValidator v 11) = true) ∧
    (∀ v ∈ m.validators.data, v.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq) ∧
    (∀ v ∈ m.validators.data, isActiveValidator v 10 = true ∨ isActiveValidator v 11 = true →
      v.effectiveBalance.toNat = drawCap Preset.minimal .pq) ∧
    (∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount = 0) ∧
    (match getBuilderPaymentQuorumThreshold m with | .ok _ => true | .error _ => false) = true

instance (m : BeaconState Preset.minimal .hegota) : Decidable (MergedFacts m) := by
  unfold MergedFacts
  infer_instance

/-- An epoch of 10 plus an offset of at most one is epoch 10 or 11. -/
theorem epoch_offset {e : Epoch} (ten : e = 10) {offset : Nat} (within : offset ≤ 1) :
    e + offset.toUInt64 = 10 ∨ e + offset.toUInt64 = 11 := by
  subst ten
  have cases : offset = 0 ∨ offset = 1 := by omega
  rcases cases with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- A validator active after the upgrade was active before it, at the same epoch.

A registered validator is unchanged, and an unregistered one only exits earlier. -/
theorem active_of_upgraded {delay : Epoch} {m : BeaconState Preset.minimal .hegota}
    {out : Array Validator} (ok : computeValidators delay m = .ok out) (i : Nat)
    (hi : i < m.validators.data.size) (ho : i < out.size) {epoch : Epoch}
    (active : isActiveValidator out[i] epoch = true) :
    isActiveValidator m.validators.data[i] epoch = true := by
  obtain ⟨w, computed, eq⟩ := (computeValidators_spec ok).2 i hi ho
  rw [eq, upgradePqValidator_eq computed] at active
  split at active
  · exact active
  · simp only [isActiveValidator, upgradePqKeys, Bool.and_eq_true] at active ⊢
    obtain ⟨activated, below⟩ := active
    refine ⟨activated, decide_eq_true ?_⟩
    have below := of_decide_eq_true below
    rw [UInt64.min_def] at below
    split at below
    · exact below
    · exact UInt64.lt_trans below (UInt64.not_le.mp ‹_›)

/-- The upgrade from a state at epoch 10 with the decided facts succeeds.

After the filter, the eight registered validators are active at the draw cap.

So the proposer and committee draws end whatever the hashes. -/
theorem upgrade_ok {pre : BeaconState Preset.minimal .hegota} (epoch : getCurrentEpoch pre = 10)
    (cap : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ Preset.minimal.MAX_EFFECTIVE_BALANCE_PQ)
    (finalized : PqFinalizedNotAhead pre)
    (facts : MergedFacts (removeUnfinalizedRegistrations pre)) :
    ∃ post, upgradeToPq config pre = .ok post := by
  refine upgradeToPq_exists_ok_of_lookahead cap minSeedLookahead_pos_minimal
    (by decide) (by rw [epoch]; decide) (by decide) (by rw [epoch]; decide) (by decide)
    (by rw [epoch]; decide) (by decide) (by decide) ?_ finalized
  intro m mergeOk
  rw [mergeOk] at facts
  obtain ⟨small, registered, live, capped, atCap, zero, quorum⟩ := facts
  have epochM : getCurrentEpoch m = getCurrentEpoch pre :=
    removeUnfinalizedRegistrations_epoch mergeOk
  -- Each of the eight validators is active at the epochs that the upgrade draws for.
  have liveAt : ∀ i < 8, ∀ {offset : Nat}, offset ≤ 1 →
      ∃ v, m.validators.data[i]? = some v ∧ v.slashed = false ∧
        isActiveValidator v (getCurrentEpoch pre + offset.toUInt64) = true := by
    intro i lt offset within
    obtain ⟨inside, facts⟩ := live i lt
    rw [Array.getElem?_eq_getElem inside] at facts
    simp only [Option.all_some, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at facts
    obtain ⟨⟨clean, ten⟩, eleven⟩ := facts
    refine ⟨_, Array.getElem?_eq_getElem inside, clean, ?_⟩
    rcases epoch_offset epoch within with same | same <;> rw [same] <;> assumption
  refine ⟨fun payment member nonzero => absurd (zero payment member) nonzero, ?_, ?_, ?_⟩
  · -- The quorum reads the total active balance, which the kernel computes.
    revert quorum
    cases getBuilderPaymentQuorumThreshold m with
    | ok q => exact fun _ => ⟨q, rfl⟩
    | error => simp
  · -- The proposers: every validator is at most at the cap, and validator 0 is active at it.
    intro delay out outOk post postValidators _ offset within
    have size := (computeValidators_spec outOk).1
    have few : post.validators.data.size ≤ 2 ^ 40 := by
      rw [postValidators, size]
      omega
    have keptCap : ∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by
      intro validator member
      rw [postValidators] at member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept outOk i hi ho).2.1]
      exact capped _ (Array.getElem_mem hi)
    obtain ⟨v, found, clean, active⟩ := liveAt 0 (by decide) within
    have upgraded := computeValidators_registered outOk found (registered 0 (by decide))
    have tenOrEleven : isActiveValidator v 10 = true ∨ isActiveValidator v 11 = true := by
      rcases epoch_offset epoch within with same | same <;> rw [same] at active
      · exact .inl active
      · exact .inr active
    refine ⟨few, ProposersDrawEnd.of_atCap (drawFits_presets .pq).2 keptCap
      ⟨upgradePqKeys (upgradePqData m 0) (computeRegisteredValidator m v),
        Array.mem_of_getElem? (postValidators ▸ upgraded), active, fun _ => clean,
        atCap v (Array.mem_of_getElem? found) tenOrEleven⟩ few⟩
  · -- The committees: every slot of the epoch has members, and every active one is at the cap.
    intro post ok offset within
    have wellFormed := upgradeToPqMergedLookahead_attestingSetsWellFormed ok
    obtain ⟨ring, -⟩ := RingHolds.of_upgradeToPqMergedLookahead (by decide) ok
    obtain ⟨-, -, computed, -, -, -, slot, -⟩ := upgradeToPqMergedLookahead_steps ok
    have size := (computeValidators_spec computed).1
    have epochPost : getCurrentEpoch post = getCurrentEpoch pre := by
      rw [← epochM]
      simp only [getCurrentEpoch, slot]
    have offsetLe : offset ≤ 1 := within
    have few : post.validators.data.size ≤ 2 ^ 40 := by
      rw [size]
      omega
    have keptCap : ∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by
      intro validator member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept computed i hi ho).2.1]
      exact capped _ (Array.getElem_mem hi)
    have activeCap : ∀ validator ∈ post.validators.data,
        isActiveValidator validator (getCurrentEpoch pre + offset.toUInt64) = true →
          validator.effectiveBalance.toNat = drawCap Preset.minimal .pq := by
      intro validator member active
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      have before := active_of_upgraded computed i hi ho active
      rw [(computeValidators_kept computed i hi ho).2.1]
      refine atCap _ (Array.getElem_mem hi) ?_
      rcases epoch_offset epoch offsetLe with same | same <;> rw [same] at before
      · exact .inl before
      · exact .inr before
    have live : PqUpgradeLiveAt m (getCurrentEpoch m + offset.toUInt64) := by
      refine ⟨List.range 8, List.nodup_range, by decide, fun i inRange => ?_⟩
      obtain ⟨v, found, clean, active⟩ := liveAt i (List.mem_range.mp inRange) offsetLe
      exact ⟨v, found, registered i (List.mem_range.mp inRange), clean,
        by rw [epochM]; exact active⟩
    have enough := slots_le_active_of_upgradeToPqMergedLookahead (by decide) (by decide) ok
      offsetLe live
    rw [epochM] at enough
    have room : (ptcSize Preset.minimal .pq).toNat * post.validators.data.size < 2 ^ 64 := by
      rw [size]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ small) (by decide)
    have committeeRoom : post.validators.data.size *
        (Preset.minimal.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
        Preset.minimal.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      rw [size]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small))
        (by decide)
    refine ⟨PtcDrawsEnd.of_atCap (drawFits_presets .pq).2 keptCap
      (PtcDrawable.full_of_active_atCap wellFormed.inRange wellFormed.active (by decide) enough
        activeCap) few room wellFormed.nodup wellFormed.inRange,
      wellFormed.nodup, wellFormed.inRange, fun pq => (ring pq _).mpr ?_, few, committeeRoom⟩
    unfold inWindow
    rw [epochPost]
    rcases epoch_offset epoch offsetLe with same | same <;> rw [same, epoch] <;> decide

#print axioms upgrade_ok

/-- The upgrade keeps the slot, so its epoch. -/
theorem epoch_upgraded {pre : BeaconState Preset.minimal .hegota}
    {post : BeaconState Preset.minimal .pq} (ok : upgradeToPq config pre = .ok post) :
    getCurrentEpoch post = getCurrentEpoch pre := by
  obtain ⟨merged, mid', mergedOk, upgraded, rfl⟩ := upgradeToPq_merged ok
  have epoch := removeUnfinalizedRegistrations_epoch mergedOk
  obtain ⟨mid, window, midOk, -, rfl⟩ := upgradeToPqMerged_redraw upgraded
  obtain ⟨-, -, -, -, -, -, slot, -⟩ := upgradeToPqMergedLookahead_steps midOk
  have same : getCurrentEpoch { mid with ptcWindow := fun _ => window } =
      getCurrentEpoch merged := by
    simp only [getCurrentEpoch, slot]
  rw [same, epoch]

/-- The upgrades due at a Heze state at the PQ fork epoch are its upgrade to PQ.

Their replay lists one crossing, from the Heze state to the PQ state, with limits 0. -/
theorem upgrades_crossing (checks : SignatureChecks) {u : ForkedBeaconState Preset.minimal}
    {pre : BeaconState Preset.minimal .hegota} {post : BeaconState Preset.minimal .pq}
    (state : u = ⟨.hegota, pre⟩) (due : upgradeDue config u = true)
    (ok : upgradeToPq config pre = .ok post) :
    processUpgrades config checks u = .ok ⟨.pq, post⟩ ∧
      upgradeBalanceReplay (config := config) (checks := checks) u =
        .ok [⟨.crossing, u, ⟨.pq, post⟩, 0, 0⟩] := by
  subst state
  -- From PQ no upgrade is due.
  have notDue : upgradeDue config (⟨.pq, post⟩ : ForkedBeaconState Preset.minimal) = false := by
    simp [upgradeDue, Config.nextFork]
  have next : upgradeNext config checks ⟨.hegota, pre⟩ =
      .ok ⟨⟨.pq, post⟩, (by decide : Fork.hegota < .pq)⟩ := by
    simp [upgradeNext, ok, bind, Except.bind, pure, Except.pure]
  constructor
  · rw [processUpgrades]
    simp only [due, ↓reduceIte, next, bind, Except.bind]
    rw [processUpgrades]
    simp [notDue, pure, Except.pure]
  · rw [upgradeBalanceReplay]
    simp only [due, ↓reduceIte, next, bind, Except.bind]
    rw [upgradeBalanceReplay]
    simp [notDue, pure, Except.pure]

/-! ## The premises of `reservedReplay_upgrades` hold at `hezeStored` -/

/-- The units of key `i` in Gwei: 8,192 ETH for validators 0 to 7, and 2,048 ETH after. -/
def unitsOf (i : Nat) : Nat := if i < 8 then 8192000000000 else 2048000000000

/-- The units of key `i`. -/
def tokensOf (i : Nat) : Finset TokenOrigin :=
  (Finset.range (unitsOf i)).image (TokenOrigin.initial 0 i)

/-- The units of the first `n` keys. -/
def issuedOf (n : Nat) : Finset TokenOrigin :=
  (Finset.range n).biUnion tokensOf

/-- Each of the first `n` keys owns its units, all at the endpoint.

No key is retired and no original is held. -/
def owned (n : Nat) : Ownership where
  issued := issuedOf n
  owner token := if token ∈ issuedOf n then
    match token with
    | .initial _ i _ => some i
    | _ => none
    else none
  endpoint := issuedOf n
  original _ := 0
  retired := ∅

theorem mem_issuedOf {n : Nat} {token : TokenOrigin} :
    token ∈ issuedOf n ↔ ∃ i < n, ∃ unit < unitsOf i, token = .initial 0 i unit := by
  simp only [issuedOf, tokensOf, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, lt, unit, below, rfl⟩
    exact ⟨i, lt, unit, below, rfl⟩
  · rintro ⟨i, lt, unit, below, rfl⟩
    exact ⟨i, lt, unit, below, rfl⟩

theorem owned_valid (n : Nat) : OwnershipValid (owned n) := by
  refine ⟨fun token some => ?_, Finset.Subset.refl _, fun token member => ?_⟩
  · by_contra absent
    change token ∉ issuedOf n at absent
    simp [owned, absent] at some
  · change token ∈ issuedOf n at member
    obtain ⟨i, -, unit, -, rfl⟩ := mem_issuedOf.mp member
    simp [owned, member]

/-- Each of the first `n` keys holds exactly its units, all at the endpoint. -/
theorem held_owned {n i : Nat} (lt : i < n) :
    (held (owned n) i).card = unitsOf i ∧
      (held (owned n) i ∩ (owned n).endpoint).card = unitsOf i := by
  have same : held (owned n) i = tokensOf i := by
    ext token
    simp only [held, Finset.mem_filter]
    constructor
    · rintro ⟨member, owner⟩
      obtain ⟨j, -, unit, below, rfl⟩ := mem_issuedOf.mp member
      have member' : TokenOrigin.initial 0 j unit ∈ issuedOf n := member
      simp only [owned, member', ↓reduceIte, Option.some.injEq] at owner
      subst owner
      exact Finset.mem_image.mpr ⟨unit, Finset.mem_range.mpr below, rfl⟩
    · intro member
      obtain ⟨unit, below, rfl⟩ := Finset.mem_image.mp member
      have inside : TokenOrigin.initial 0 i unit ∈ issuedOf n :=
        mem_issuedOf.mpr ⟨i, lt, unit, Finset.mem_range.mp below, rfl⟩
      exact ⟨inside, by simp [owned, inside]⟩
  have card : (tokensOf i).card = unitsOf i := by
    rw [tokensOf, Finset.card_image_of_injective _ (fun a b eq => by injection eq),
      Finset.card_range]
  have inter : held (owned n) i ∩ (owned n).endpoint = held (owned n) i :=
    Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
  rw [inter, same]
  exact ⟨card, card⟩

/-- At a Heze state whose keys each have a potential of at most their units, `owned` meets them.

These are the premises of `reservedReplay_upgrades` that read the ownership.

The window starts at the state itself, with no pending consolidation and an empty queue. -/
theorem premises (checks : SignatureChecks) {pre : BeaconState Preset.minimal .hegota} {n : Nat}
    (size : pre.validators.data.size = n)
    (empty : pendingQueue (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) = [])
    (bounded : ∀ i < n,
      potential (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) i ≤ unitsOf i) :
    ReservedFrame (config := config) (checks := checks) ⟨.hegota, pre⟩ 0 (fun _ => 0)
        ⟨.hegota, pre⟩ ⟨.hegota, pre⟩ (getCurrentEpoch pre) (getCurrentEpoch pre) [] (owned n)
        (owned n) ∧
      RetiredActivated pre (owned n).retired ∧
      EndpointCoverAll ⟨.hegota, pre⟩ ⟨.hegota, pre⟩ (owned n) ∧
      FutureEffectiveCover ⟨.hegota, pre⟩ ⟨.hegota, pre⟩ (owned n) := by
  -- Every bound of the cut, the endpoint cover and the future cover is at most the potential.
  have cover : ∀ i v, pre.validators.data[i]? = some v →
      max (effectiveAt (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) i)
          (min (actualBalanceAt (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) i)
            (withdrawalMaxEffectiveBalance Preset.minimal .hegota v).toNat) ≤ unitsOf i ∧
        (held (owned n) i).card = unitsOf i ∧
        (held (owned n) i ∩ (owned n).endpoint).card = unitsOf i := by
    intro i v found
    have lt : i < n := size ▸ (Array.getElem?_eq_some_iff.mp found).1
    have bound := bounded i lt
    simp only [potential, found, Option.map_some, Option.getD_some] at bound
    have effective : effectiveAt (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) i =
        v.effectiveBalance.toNat := by
      simp [effectiveAt, found]
    rw [effective]
    exact ⟨bound, held_owned lt⟩
  have valid := owned_valid n
  have reserve : ReserveCut ⟨.hegota, pre⟩ 0 ⟨.hegota, pre⟩ (getCurrentEpoch pre)
      (([] : List TaggedEntry).map (·.entry)) (owned n) := by
    refine ⟨valid, fun i member => by simp [owned] at member, fun i => ⟨Nat.zero_le _,
      fun _ => rfl⟩, ?_, ?_, ?_, fun c member => by simp at member, ?_, ?_, ?_⟩
    · rintro i - - ⟨v, found, -⟩
      obtain ⟨bound, card, -⟩ := cover i v found
      simp only [potential, found, Option.map_some, Option.getD_some]
      have effective : effectiveAt (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) i =
          v.effectiveBalance.toNat := by
        simp [effectiveAt, found]
      have original : (owned n).original i = 0 := rfl
      rw [original]
      omega
    · intro i initial v _ _ _ _ found _
      obtain ⟨bound, -, card⟩ := cover i v found
      exact Nat.le_trans bound (card ▸ Nat.le_add_left _ _)
    · intro i _ _ _ v found
      obtain ⟨bound, card, -⟩ := cover i v found
      exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) bound) card.ge
    · intro i v found _ _ _ _
      obtain ⟨bound, card, -⟩ := cover i v found
      exact Nat.le_trans bound card.ge
    · intro i _ v initial found _ _ _ _
      obtain ⟨bound, -, card⟩ := cover i v found
      exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) bound)
          (card ▸ Nat.le_add_left _ _),
        Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) bound) (card ▸ Nat.le_add_left _ _)⟩
    · intro i v found _ _
      obtain ⟨bound, -, card⟩ := cover i v found
      exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) bound) (card ▸ Nat.le_add_left _ _)
  have erasure :
      QueueErasure [] (pendingQueue (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal)) :=
    by rw [empty]; rfl
  have assignment : AssignmentCut (fun _ => 0) [] (owned n) := fun _ member => by cases member
  have identity : OwnedFrame (owned n) (owned n) :=
    ⟨valid, valid, rfl, fun _ => Or.inl rfl, Finset.Subset.refl _, rfl, fun _ => Nat.le_refl _⟩
  refine ⟨⟨.nil, UInt64.le_refl _, identity, assignment, assignment, erasure, erasure, reserve,
    reserve⟩, fun i member => by simp [owned] at member, ?_, ?_⟩
  · intro i v found _ _ _
    obtain ⟨bound, -, card⟩ := cover i v found
    exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) bound) (card ▸ Nat.le_add_left _ _)
  · intro i v found _ _ _ _
    obtain ⟨bound, -, card⟩ := cover i v found
    exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) bound) (card ▸ Nat.le_add_left _ _)

/-! ## What a replay of one crossing can hold -/

theorem OwnedFrame.held_subset {before after : Ownership} (frame : OwnedFrame before after)
    (i : Nat) : held after i ⊆ held before i := by
  obtain ⟨-, -, issued, owners, -⟩ := frame
  intro token member
  simp only [held, Finset.mem_filter] at member ⊢
  obtain ⟨inside, owner⟩ := member
  rcases owners token with same | erased
  · exact ⟨issued ▸ inside, same.symm.trans owner⟩
  · rw [erased] at owner
    cases owner

theorem OwnedCredit.held_subset {position : Nat} {e : BalanceEvent Preset.minimal}
    {before after : Ownership} (credit : OwnedCredit position e before after) (i : Nat) :
    held after i ⊆ held before i ∪ (Finset.range (actualBalanceAt e.after i -
      actualBalanceAt e.before i)).image (TokenOrigin.credit position i) := by
  obtain ⟨-, -, minted, -, issued, fresh, -, kept, -⟩ := credit
  intro token member
  simp only [held, Finset.mem_filter] at member
  obtain ⟨inside, owner⟩ := member
  rw [issued] at inside
  rcases Finset.mem_union.mp inside with old | new
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨old, (kept token old).symm.trans owner⟩)
  · obtain ⟨j, unit, rfl, below, -, ownerJ⟩ := fresh _ new
    obtain rfl : j = i := Option.some.inj (ownerJ.symm.trans owner)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨unit, Finset.mem_range.mpr below, rfl⟩)

theorem OwnedCredit.held_card {position : Nat} {e : BalanceEvent Preset.minimal}
    {before after : Ownership} (credit : OwnedCredit position e before after) (i : Nat) :
    (held after i).card ≤
      (held before i).card + (actualBalanceAt e.after i - actualBalanceAt e.before i) := by
  calc (held after i).card
      ≤ (held before i ∪ (Finset.range (actualBalanceAt e.after i -
          actualBalanceAt e.before i)).image (TokenOrigin.credit position i)).card :=
        Finset.card_le_card (OwnedCredit.held_subset credit i)
    _ ≤ (held before i).card + ((Finset.range (actualBalanceAt e.after i -
          actualBalanceAt e.before i)).image (TokenOrigin.credit position i)).card :=
        Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_range _).le) _

/-- Along a replay of one crossing, a key gains at most its balance rise at the crossing.

The originals do not rise and the retired keys stay. -/
theorem held_le_of_replay {x u v : ForkedBeaconState Preset.minimal} {high : Nat}
    {rounding : Nat → Nat} {startEpoch finishEpoch : Epoch}
    {eventPosition paymentPosition callPosition : Nat} {e : BalanceEvent Preset.minimal}
    {queue final : List TaggedEntry} {tagged : List (TaggedEntry × Payment Preset.minimal)}
    {allocations : List OwnedRelease} {calls : List (IndexedDepartureCall Preset.minimal config)}
    {checks : SignatureChecks} {before after : Ownership}
    (replay : ReservedReplay (config := config) (checks := checks) x high rounding u startEpoch
      v finishEpoch eventPosition paymentPosition callPosition [e] queue final tagged allocations
      calls before after)
    (crossing : e.source = .crossing) (i : Nat) :
    (held after i).card ≤
        (held before i).card + (actualBalanceAt e.after i - actualBalanceAt e.before i) ∧
      after.original i ≤ before.original i ∧ after.retired = before.retired := by
  cases replay with
  | cons frame _ event rest =>
    cases rest with
    | nil last =>
      obtain ⟨-, -, first, -⟩ := frame
      obtain ⟨-, -, second, -⟩ := last
      have owned := event.1
      unfold OwnedEvent at owned
      simp only [crossing, reduceCtorEq, ↓reduceIte] at owned
      obtain ⟨-, -, middle⟩ := owned
      have firstHeld := Finset.card_le_card (OwnedFrame.held_subset first i)
      have secondHeld := Finset.card_le_card (OwnedFrame.held_subset second i)
      obtain ⟨-, -, -, -, -, firstRetired, firstOriginal⟩ := first
      obtain ⟨-, -, -, -, -, secondRetired, secondOriginal⟩ := second
      rcases middle with credit | frame
      · have middleHeld := OwnedCredit.held_card credit i
        obtain ⟨-, -, -, -, -, -, -, -, -, middleRetired, middleOriginal⟩ := credit
        refine ⟨by omega, Nat.le_trans (secondOriginal i)
          (Nat.le_trans (middleOriginal i) (firstOriginal i)), ?_⟩
        rw [secondRetired, middleRetired, firstRetired]
      · have middleHeld := Finset.card_le_card (OwnedFrame.held_subset frame i)
        obtain ⟨-, -, -, -, -, middleRetired, middleOriginal⟩ := frame
        refine ⟨by omega, Nat.le_trans (secondOriginal i)
          (Nat.le_trans (middleOriginal i) (firstOriginal i)), ?_⟩
        rw [secondRetired, middleRetired, firstRetired]

/-! ## The stored-cap control -/

/-- What the control reads of the state after the filter.

Validator 8 is registered, is `pending` as it was, and keeps its balance of 2,100 ETH. -/
def PendingFacts (m : BeaconState Preset.minimal .hegota) : Prop :=
  (pqRegisteredIndices m).contains 8 = true ∧ m.validators.data[8]? = some pending ∧
    m.balances.data[8]? = some 2100000000000

instance (m : BeaconState Preset.minimal .hegota) : Decidable (PendingFacts m) := by
  unfold PendingFacts
  infer_instance

theorem facts_hezeStored :
    decide (MergedFacts (removeUnfinalizedRegistrations hezeStored)) = true ∧
      decide (PendingFacts (removeUnfinalizedRegistrations hezeStored)) = true := by
  decide +kernel

theorem upgradeDue_hezeStored : upgradeDue config hezeStoredF = true := by decide +kernel

theorem epoch_hezeStored : getCurrentEpoch hezeStored = 10 := by decide +kernel

theorem upgradeToPq_hezeStored_ok : ∃ post, upgradeToPq config hezeStored = .ok post :=
  upgrade_ok epoch_hezeStored (by decide +kernel) (by unfold PqFinalizedNotAhead; decide +kernel)
    (of_decide_eq_true facts_hezeStored.1)

#print axioms upgradeToPq_hezeStored_ok

/-- The keys of `hezeStored` each have a potential of at most their units. -/
theorem potential_hezeStored : ∀ i < 9, potential hezeStoredF i ≤ unitsOf i := by
  decide +kernel

/-- From PQ the stored bytes of `pending` give it a cap of 8,192 ETH; at Heze it is 2,048 ETH. -/
theorem pending_caps :
    withdrawalMaxEffectiveBalance Preset.minimal .pq pending = 8192000000000 ∧
      withdrawalMaxEffectiveBalance Preset.minimal .hegota pending = 2048000000000 := by
  decide +kernel

/-- After the upgrade validator 8 is `pending` with its PQ key, and keeps its balance. -/
theorem pending_upgraded {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config hezeStored = .ok post) :
    ∃ w, post.validators.data[8]? = some w ∧ w.activationEpoch = 20 ∧
      w.exitEpoch = FAR_FUTURE_EPOCH ∧
      withdrawalMaxEffectiveBalance Preset.minimal .pq w = 8192000000000 ∧
      actualBalanceAt (⟨.pq, post⟩ : ForkedBeaconState Preset.minimal) 8 = 2100000000000 ∧
      actualBalanceAt hezeStoredF 8 = 2100000000000 := by
  obtain ⟨m, -, mergeOk, -, -⟩ := upgradeToPq_merged ok
  have facts : PendingFacts m := mergeOk ▸ of_decide_eq_true facts_hezeStored.2
  obtain ⟨registered, found, balance⟩ := facts
  have upgraded := computeValidators_registered (upgradeToPq_validators ok mergeOk) found
    registered
  refine ⟨_, upgraded, rfl, rfl, pending_caps.1, ?_, by decide +kernel⟩
  simp only [actualBalanceAt, upgradeToPq_balances ok mergeOk, balance, Option.map_some,
    Option.getD_some]
  rfl

/-- On `hezeStored` every premise of `reservedReplay_upgrades` but `within` holds, and it fails.

Validator 8 is still to activate, so the cut bounds its capped balance by the units it holds.

After the upgrade that capped balance is 2,100 ETH, and it holds at most 2,048 ETH. -/
theorem reservedReplay_upgrades_storedCap_fails (checks : SignatureChecks) :
    ∃ (v : ForkedBeaconState Preset.minimal) (crossings : List (BalanceEvent Preset.minimal)),
      processUpgrades config checks hezeStoredF = .ok v ∧ .pectra ≤ hezeStoredF.fork ∧
      ¬ PqUncrossed hezeStoredF.fork v.fork ∧
      upgradeBalanceReplay (config := config) (checks := checks) hezeStoredF = .ok crossings ∧
      ReservedFrame (config := config) (checks := checks) hezeStoredF 0 (fun _ => 0)
        hezeStoredF hezeStoredF (getCurrentEpoch hezeStoredF.state)
        (getCurrentEpoch hezeStoredF.state) [] (owned 9) (owned 9) ∧
      RetiredActivated hezeStoredF.state (owned 9).retired ∧
      EndpointCoverAll hezeStoredF hezeStoredF (owned 9) ∧
      FutureEffectiveCover hezeStoredF hezeStoredF (owned 9) ∧
      ¬ ∃ (queue' : List TaggedEntry) (calls' : List (IndexedDepartureCall Preset.minimal config))
        (owned' : Ownership),
        ReservedReplay (config := config) (checks := checks) hezeStoredF 0 (fun _ => 0)
          hezeStoredF (getCurrentEpoch hezeStoredF.state) v (getCurrentEpoch v.state)
          0 0 0 crossings [] queue' [] [] calls' (owned 9) owned' ∧
        ReservedFrame (config := config) (checks := checks) hezeStoredF 0 (fun _ => 0)
          v v (getCurrentEpoch v.state) (getCurrentEpoch v.state) queue' owned' owned' ∧
        RetiredActivated v.state owned'.retired ∧
        EndpointCoverAll hezeStoredF v owned' ∧ FutureEffectiveCover hezeStoredF v owned' := by
  obtain ⟨post, ok⟩ := upgradeToPq_hezeStored_ok
  obtain ⟨upgrades, replayed⟩ :=
    upgrades_crossing checks (u := hezeStoredF) rfl upgradeDue_hezeStored ok
  obtain ⟨frame, retired, cover, future⟩ := premises (n := 9) checks (pre := hezeStored)
    (by decide +kernel) (by decide +kernel) potential_hezeStored
  refine ⟨_, _, upgrades, by decide, (by decide : ¬ PqUncrossed Fork.hegota Fork.pq), replayed,
    frame, retired, cover, future, ?_⟩
  rintro ⟨queue', calls', owned', replay, frameV, -⟩
  obtain ⟨w, found, activation, exit, cap, after, before⟩ := pending_upgraded ok
  obtain ⟨heldLe, -, -⟩ := held_le_of_replay replay rfl 8
  obtain ⟨-, -, -, -, -, -, -, -, reserveV⟩ := frameV
  obtain ⟨-, -, -, -, -, -, -, inactiveCut, -⟩ := reserveV
  have epoch : getCurrentEpoch post = 10 := (epoch_upgraded ok).trans epoch_hezeStored
  have cut := inactiveCut 8 w found (by unfold NewReference; decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (.inr (.inl ⟨by rw [epoch, activation]; decide, by rw [epoch, exit]; decide⟩))
  have capped : 2100000000000 ≤
      max (effectiveAt (⟨.pq, post⟩ : ForkedBeaconState Preset.minimal) 8)
        (min (actualBalanceAt (⟨.pq, post⟩ : ForkedBeaconState Preset.minimal) 8)
          (withdrawalMaxEffectiveBalance Preset.minimal .pq w).toNat) := by
    rw [after, cap]
    exact Nat.le_trans (by decide) (Nat.le_max_right _ _)
  have held := (held_owned (n := 9) (i := 8) (by decide)).1
  dsimp only at heldLe
  rw [after, before, held] at heldLe
  dsimp only at cut
  rw [show unitsOf 8 = 2048000000000 from rfl] at heldLe
  omega

#print axioms reservedReplay_upgrades_storedCap_fails

/-- On `hezeStored` the replay of the upgrades lists the crossing, so it is not empty.

The upgrades cross into PQ, so `within` fails, and `upgradeBalanceReplay_electra_nil` needs it. -/
theorem upgradeBalanceReplay_crossing_nonempty (checks : SignatureChecks) :
    ∃ (v : ForkedBeaconState Preset.minimal) (crossings : List (BalanceEvent Preset.minimal)),
      processUpgrades config checks hezeStoredF = .ok v ∧ .pectra ≤ hezeStoredF.fork ∧
      ¬ PqUncrossed hezeStoredF.fork v.fork ∧
      upgradeBalanceReplay (config := config) (checks := checks) hezeStoredF = .ok crossings ∧
      crossings ≠ [] := by
  obtain ⟨post, ok⟩ := upgradeToPq_hezeStored_ok
  obtain ⟨upgrades, replayed⟩ :=
    upgrades_crossing checks (u := hezeStoredF) rfl upgradeDue_hezeStored ok
  exact ⟨_, _, upgrades, by decide, (by decide : ¬ PqUncrossed Fork.hegota Fork.pq), replayed,
    List.cons_ne_nil _ _⟩

#print axioms upgradeBalanceReplay_crossing_nonempty

end EthLib.Consensus.StoredCapCrossingControl
