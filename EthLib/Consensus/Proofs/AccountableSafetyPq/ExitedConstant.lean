module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsUnwithdrawn
public import EthLib.Consensus.Proofs.AccountableSafetyPq.AccountableBound
import EthLib.Consensus.Proofs.Transition.DepartureQueue.PreElectra

/-!
# The exited accountable keys at weight 1 in the a priori bound at PQ

Task 488 charges each exited accountable key three times its stake.

In the a priori bound the left quorum state's departures and the exits share the window's churns.

So the bookings pay twice and the key once (pq-orbit-swarm task 490).
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The two drifts at the quorum states -/

/-- A prefix's observed balance charges are at most those of any extension. -/
theorem derivedBalanceCharges_le_append {x u y : ForkedBeaconState preset} (high : Nat)
    (pre : Run config checks x u) (post : Run config checks u y) :
    derivedBalanceCharges high pre ≤ derivedBalanceCharges high (pre.append post) := by
  induction post with
  | nil => exact Nat.le_refl _
  | snoc post step ih =>
    exact ih.trans (derivedBalanceCharges_le_snoc high (pre.append post) step)

/-- **The voting drift at a state of a tail and twice an extra booked set fit the same budget.**

The extra positions are booked on the whole tail by `high + 1`.

None is a voting leaving key's whose charge lands by the state's epoch.

It is `votingMembershipDrift_le_with` at the prefix. -/
theorem votingDrift_le_prefix {g : ForkedBeaconState preset} {fork : Fork} (pq : .pq ≤ fork)
    {x u y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (pre : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (post : Run config checks ⟨fork, u⟩ ⟨fork, y⟩)
    (high : Nat) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (raised : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x horizon) (inHorizon : high + 1 ≤ horizon.toNat)
    (possessed : shared.RegistrationsPossessed)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (within : (getCurrentEpoch u).toNat ≤ high + 1) (acc V : Finset BLSPubkey)
    (extra : Finset ValidatorIndex)
    (chargedExtra : ∀ v ∈ extra, ∃ c ∈ (pre.append post).departureCharges,
      c.index = v.toNat ∧ (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < c.epoch ∧
      c.epoch ≤ high + 1)
    (apartExtra : ∀ v ∈ extra, ∀ c ∈ pre.departureCharges, c.index = v.toNat →
      c.epoch ≤ (getCurrentEpoch u).toNat → ∀ w, u.validators.data[v.toNat]? = some w →
        w.pubkey ∉ votingLeaving acc V ⟨fork, x⟩ ⟨fork, u⟩) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks (pre.append post) extra booked ∧
      votingDrift acc V ⟨fork, x⟩ ⟨fork, u⟩ + 2 * Models.stake booked extra ≤
        coreMembershipBudgetPqNet (config := config) ⟨fork, x⟩ high +
          coreBalanceBudget ⟨fork, x⟩ high + openingRotation ⟨fork, x⟩ +
          2 * pinCarryExcess (config := config) x +
          derivedBalanceCharges high (pre.append post) := by
  have split := votingDrift_le_membership_add acc V pre
  have balanced := coreBalanceLaw shared pre high genesis caps window bands delays withdrawDelay
    twoSlots horizon room inHorizon possessed keys pq within
  have charged := balanceChargesAt_le_derived high pre within
  have mono := derivedBalanceCharges_le_append high pre post
  have clear := noLegacyKeyCollision_append_of_pq shared pre (Nat.le_trans (by decide) pq) keys
  obtain ⟨booked, okE, law⟩ := votingMembershipDrift_le_with window caps raised order fits twoSlots
    genesis pq shared pre post possessed clear high within acc V extra chargedExtra apartExtra
  exact ⟨booked, okE, by omega⟩

/-! ## When an exited key is a boundary key at the left quorum state -/

/-- **A recent key of a PQ state stays active, at a later state, at an epoch of that state's two.**

The key is an FFG voter of the state's current or previous epoch, so active there.

The run from the state keeps that activity, and keys keep their positions. -/
theorem recent_active_later (window : RingWindow preset)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x u a : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (pre : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (post : Run config checks ⟨fork, u⟩ ⟨fork, a⟩) (uniqueU : PubkeysDistinct u)
    (uniqueA : PubkeysDistinct a) {k : BLSPubkey} (recent : k ∈ recentRefKeys u)
    {j : Nat} {w : Validator} (found : a.validators.data[j]? = some w) (keyed : w.pubkey = k) :
    ∃ e : Epoch, (getCurrentEpoch u).toNat ≤ e.toNat + 1 ∧ e ≤ getCurrentEpoch u ∧
      isActiveValidator w e = true := by
  classical
  have sets : AttestingSetsWellFormed u := Run.attestingSetsWellFormed window.seedRoom
    (shared.append pre) (.of_lt (by rw [genesis.phase0]; decide) _)
  -- The key is a voter of the current or the previous epoch at `u`.
  have voter : ∃ e : Epoch, (getCurrentEpoch u).toNat ≤ e.toNat + 1 ∧ e ≤ getCurrentEpoch u ∧
      k ∈ keysAt u (justificationVoters u e) := by
    simp only [recentRefKeys, justificationKeys, Finset.mem_filter, Finset.mem_union] at recent
    rcases recent.1 with current | previous
    · exact ⟨_, by omega, UInt64.le_refl _, current⟩
    · refine ⟨_, ?_, getPreviousEpoch_le u, previous⟩
      have := getPreviousEpoch_toNat u
      omega
  obtain ⟨e, late, early, member⟩ := voter
  have keyMember := member
  simp only [keysAt, List.mem_toFinset, List.mem_filterMap, Option.map_eq_some_iff] at keyMember
  obtain ⟨index, -, vu, foundU, keyU⟩ := keyMember
  have listedU : vu ∈ u.validators.data.toList := by simpa using Array.mem_of_getElem? foundU
  have activeU := active_of_mem_keysAt_voters pq sets.active uniqueU listedU (keyU ▸ member)
  -- The run from `u` keeps that activity.
  have fixed : e ≤ activityFixedEpoch u :=
    UInt64.le_trans early (getCurrentEpoch_le_activityFixedEpoch u)
  have kept := activeKept_of_chainSteps_of_pq post.chainSteps (Nat.le_trans (by decide) pq) e
    fixed index.toNat
  obtain ⟨w', foundA, activeA⟩ := isActiveAt_eq_true_iff.mp
    (kept.trans (isActiveAt_eq_true_iff.mpr ⟨vu, foundU, activeU⟩))
  -- The position keeps its key, and keys at `a` are distinct, so it is `j`.
  obtain ⟨current, atA, sameKey⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps post.chainSteps (.of_izar_le (Nat.le_trans
      (by decide) pq))).1 foundU
  rw [foundA] at atA
  cases atA
  have listedW' : w' ∈ a.validators.data.toList := by simpa using Array.mem_of_getElem? foundA
  have listedW : w ∈ a.validators.data.toList := by simpa using Array.mem_of_getElem? found
  obtain rfl : w' = w := List.inj_on_of_nodup_map uniqueA listedW' listedW
    (sameKey.trans (keyU.trans keyed.symm))
  exact ⟨e, late, early, activeA⟩

/-! ## The exited keys at weight 1 -/

/-- The one-epoch term: two maximal balances and both PQ churns of one epoch.

It pays the exited keys whose bookings the left quorum state's boundary charge spends. -/
def boundaryExitPq (config : Config) (preset : Preset) : Nat :=
  2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat + pinExitChurn config preset +
    pinConsolidationChurn config preset

open Classical in
/-- **The reference stake and twice the exited prices fit both tails' budgets and two terms.**

The exited keys queued at `x` take twice the queued exits.

Those booked on the left tail and free at the left quorum state take the bookings it leaves.

Those the state's boundary charge spends land in one epoch, and take twice `boundaryExitPq`. -/
theorem refStake_add_exited_le {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (room : AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1))
    (upgraded : PqInSharedPrefix x)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    (possessed : shared.RegistrationsPossessed)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys) :
    (Models.stake (effectiveWeight x.state) (refKeys x.state) +
        2 * ∑ k ∈ exitedAccountableKeys shared left right b.state.finalizedCheckpoint.epoch.toNat,
          exitPrice left k ≤
      3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
        2 * (coreMembershipBudgetPqNet (config := config) x
              b.state.finalizedCheckpoint.epoch.toNat +
          coreBalanceBudget x b.state.finalizedCheckpoint.epoch.toNat + openingRotation x +
          2 * pinCarryExcess (config := config) x.state) +
        derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left +
        derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right +
        2 * (boundaryExitPq config preset + pinCarryExcess (config := config) x.state) +
        2 * windowQueuedCoreExitStake x (b.state.finalizedCheckpoint.epoch.toNat -
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  classical
  -- The horizon one epoch past the right finalized epoch does not overflow.
  have valid := Run.invariant genesis.invariant (shared.append right)
  have finalized : b.state.finalizedCheckpoint.epoch ≤ getCurrentEpoch b.state :=
    UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
      (UInt64.le_trans valid.settled (getPreviousEpoch_le b.state)))
  have notFar := getCurrentEpoch_succ_lt_farFuture twoSlots b.state
  have finLe := UInt64.le_iff_toNat_le.mp finalized
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have below : b.state.finalizedCheckpoint.epoch.toNat < FAR_FUTURE_EPOCH.toNat := by omega
  have inHorizon : b.state.finalizedCheckpoint.epoch.toNat + 1 ≤
      (b.state.finalizedCheckpoint.epoch + 1).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  rcases accountable_safety_voting shared left right parameters genesis (fun _ => upgraded)
    possessed enoughA enoughB ordered conflict with
    (⟨uL, preL, postL, VL, uR, preR, postR, VR, splitL, splitR, epochL, epochR, pair⟩ | hashes) |
      collision
  rotate_left
  · exact .inr hashes
  · exact absurd collision keys
  -- Every state of the tails is at PQ.
  obtain ⟨fork, x⟩ := x
  have pq : .pq ≤ fork := upgraded
  obtain ⟨af, a⟩ := a
  obtain ⟨bf, b⟩ := b
  obtain ⟨lf, uL⟩ := uL
  obtain ⟨rf, uR⟩ := uR
  obtain rfl : lf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps preL.chainSteps))).trans
      (fork_eq_pq pq).symm
  obtain rfl : rf = lf :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps preR.chainSteps))).trans
      (fork_eq_pq pq).symm
  obtain rfl : af = rf :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps left.chainSteps))).trans
      (fork_eq_pq pq).symm
  obtain rfl : bf = af :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps right.chainSteps))).trans
      (fork_eq_pq pq).symm
  subst splitL splitR
  set E := b.finalizedCheckpoint.epoch.toNat with hE
  set D := config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat with hD
  set c0 := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat with hc0
  set left := preL.append postL with hleft
  set right := preR.append postR with hright
  set acc := accountableKeys shared left right with hacc
  set X := exitedAccountableKeys shared left right E with hX
  have carryState : pinCarryExcess (config := config) (⟨_, x⟩ : ForkedBeaconState preset).state =
      pinCarryExcess (config := config) x := rfl
  have chargesL : derivedBalanceCharges E left = derivedBalanceCharges E (preL.append postL) := rfl
  have chargesR : derivedBalanceCharges E right = derivedBalanceCharges E (preR.append postR) :=
    rfl
  -- Keys are distinct at `x`, at the left quorum state and at `a`.
  have uniqueX := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed keys
  have uniqueU := Run.pubkeysDistinct_of_noLegacyKeyCollision (shared.append preL) genesis
    (registrationsPossessed_append_of_izar shared preL (Nat.le_trans (by decide) pq) possessed)
    (noLegacyKeyCollision_append_of_pq shared preL (Nat.le_trans (by decide) pq) keys)
  have uniqueA := Run.pubkeysDistinct_of_noLegacyKeyCollision (shared.append left) genesis
    (registrationsPossessed_append_of_izar shared left (Nat.le_trans (by decide) pq) possessed)
    (noLegacyKeyCollision_append_of_pq shared left (Nat.le_trans (by decide) pq) keys)
  have sets := (Run.attestingSetsWellFormed window.seedRoom shared
    (.of_lt (by rw [genesis.phase0]; decide) _)).active
  have nodup := departureCharges_run_indices left
  have izarEpoch := UInt64.le_iff_toNat_le.mp
    (shared.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
  change config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch x).toNat at izarEpoch
  -- Each exited key was queued at `x` or booked on the left tail (`exitedKey_cases`).
  have reference : ∀ k ∈ X, k ∈ refKeys x := fun k member =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1
  have accountable : ∀ k ∈ X, k ∈ acc := fun k member => (Finset.mem_filter.mp member).1
  have each := fun k (member : k ∈ X) => exitedKey_cases window twoSlots delays genesis pq shared
    left sets uniqueX uniqueA below (reference k member) (Finset.mem_filter.mp member).2
  by_cases empty : X = ∅
  · -- With no exited key, this is the pair bound with an empty extra set on each tail.
    obtain ⟨bookedL, -, leftLe⟩ := votingDrift_le_prefix pq shared preL postL E genesis caps raised
      window order fits bands delays withdrawDelay twoSlots room inHorizon possessed keys epochL acc
      VL ∅
      (by simp) (by simp)
    obtain ⟨bookedR, -, rightLe⟩ := votingDrift_le_prefix pq shared preR postR E genesis caps raised
      window order fits bands delays withdrawDelay twoSlots room inHorizon
        possessed keys epochR acc VR ∅
      (by simp) (by simp)
    refine .inl ?_
    rw [empty, Finset.sum_empty]
    simp only [Models.stake, Finset.sum_empty] at leftLe rightLe
    omega
  obtain ⟨k0, inX0⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨-, old0, -⟩ := each k0 inX0
  have : Nonempty Validator := ⟨old0⟩
  have : Nonempty DepartureCharge := ⟨⟨0, 0, 0⟩⟩
  choose! pos old found key cases using each
  -- The booked keys, each with its charge on the left tail.
  let P : BLSPubkey → Prop := fun k => ∃ charge ∈ left.departureCharges,
    charge.index = (pos k).toNat ∧ c0 < charge.epoch ∧ charge.epoch + D ≤ E ∧
      exitPrice left k = charge.amount
  set B := X.filter P with hB
  set Q := X.filter (fun k => ¬ P k) with hQ
  have chargeOf := fun k (member : k ∈ B) => (Finset.mem_filter.mp member).2
  choose! chg chgMember chgIndex chgAfter chgBy chgPrice using chargeOf
  have injective : ∀ S ⊆ X, Set.InjOn pos S := fun S sub k one k' two same => by
    have read := found k' (sub two)
    rw [← same, found k (sub one), Option.some.injEq] at read
    rw [← key k (sub one), ← key k' (sub two), read]
  -- A price booked for a booked key's position is its charge's amount: one charge per position.
  have priceOf : ∀ (S : Finset BLSPubkey), S ⊆ B → ∀ booked : ValidatorIndex → ℕ,
      PinPostBooked config checks left (S.image pos) booked →
      ∑ k ∈ S, exitPrice left k = Models.stake booked (S.image pos) := by
    intro S sub booked priced
    unfold Models.stake
    rw [Finset.sum_image (injective S (sub.trans (Finset.filter_subset _ _)))]
    refine Finset.sum_congr rfl fun k mem => ?_
    obtain ⟨charge, inC, index, amount⟩ := priced (pos k) (Finset.mem_image_of_mem pos mem)
    have same : charge = chg k := List.inj_on_of_nodup_map nodup inC (chgMember k (sub mem))
      (index.trans (chgIndex k (sub mem)).symm)
    rw [chgPrice k (sub mem), ← same, amount]
  -- The booked keys whose bookings the left quorum state's boundary charge spends.
  let L : BLSPubkey → Prop := fun k =>
    k ∈ votingLeaving acc VL ⟨_, x⟩ ⟨_, uL⟩ ∧ (chg k).epoch ≤ (getCurrentEpoch uL).toNat
  set F := B.filter (fun k => ¬ L k) with hF
  set F0 := B.filter L with hF0
  have subF : F ⊆ B := Finset.filter_subset _ _
  have subF0 : F0 ⊆ B := Finset.filter_subset _ _
  -- The left drift with the free bookings as its extra set.
  obtain ⟨bookedL, pricedL, leftLe⟩ := votingDrift_le_prefix pq shared preL postL E genesis caps
    raised window order fits bands delays withdrawDelay twoSlots room inHorizon
      possessed keys epochL acc VL
    (F.image pos)
    (fun v mem => by
      obtain ⟨k, inF, rfl⟩ := Finset.mem_image.mp mem
      have inB := subF inF
      exact ⟨chg k, chgMember k inB, chgIndex k inB, chgAfter k inB, by
        have := chgBy k inB
        omega⟩)
    (fun v mem c inC index due w read inLeaving => by
      obtain ⟨k, inF, rfl⟩ := Finset.mem_image.mp mem
      have inB := subF inF
      -- The position keeps its key from `x` to the left quorum state.
      obtain ⟨current, atU, sameKey⟩ := validators_getElem?_of_validatorKeys_prefix
        (validatorKeys_prefix_and_distinct_of_chainSteps preL.chainSteps (.of_izar_le
          (Nat.le_trans (by decide) pq))).1
        (found k (Finset.mem_filter.mp inB).1)
      rw [read, Option.some.injEq] at atU
      subst atU
      have keyEq : w.pubkey = k := sameKey.trans (key k (Finset.mem_filter.mp inB).1)
      have inFull : c ∈ left.departureCharges := by
        rw [hleft, Run.departureCharges_append]
        exact List.mem_append_left _ inC
      have same : c = chg k := List.inj_on_of_nodup_map nodup inFull (chgMember k inB)
        (index.trans (chgIndex k inB).symm)
      exact (Finset.mem_filter.mp inF).2 ⟨keyEq ▸ inLeaving, same ▸ due⟩)
  obtain ⟨bookedR, -, rightLe⟩ := votingDrift_le_prefix pq shared preR postR E genesis caps raised
    window order fits bands delays withdrawDelay twoSlots room inHorizon
      possessed keys epochR acc VR ∅
    (by simp) (by simp)
  have freeEq := priceOf F subF bookedL pricedL
  -- The spent ones land in the left quorum state's epoch: they were active the epoch before.
  set c' := max c0 ((getCurrentEpoch uL).toNat - 1) with hc'
  have landing : ∀ k ∈ F0, c' < (chg k).epoch ∧ (chg k).epoch ≤ (getCurrentEpoch uL).toNat := by
    intro k inF0
    have inB := subF0 inF0
    obtain ⟨inLeaving, due⟩ := (Finset.mem_filter.mp inF0).2
    refine ⟨?_, due⟩
    by_cases close : (getCurrentEpoch uL).toNat - 1 ≤ c0
    · have := chgAfter k inB
      omega
    -- An accountable leaving key is a boundary key, so it is recent at the quorum state.
    have recent : k ∈ recentRefKeys uL := by
      rcases Finset.mem_union.mp inLeaving with dep | bnd
      · exact absurd (accountable k (Finset.mem_filter.mp inB).1)
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp dep).1).1).2
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp bnd).1).1
    obtain ⟨v, atA, assigned, epochCase⟩ := Run.departure_charge_exit left (chg k)
      (chgMember k inB)
    rw [chgIndex k inB] at atA
    obtain ⟨vk, atAk, -, -, -, -⟩ : ∃ vk, a.validators.data[(pos k).toNat]? = some vk ∧
        True ∧ True ∧ True ∧ True := ⟨v, atA, trivial, trivial, trivial, trivial⟩
    -- The position at `a` holds the key.
    obtain ⟨current, atA', sameKey⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps left.chainSteps (.of_izar_le (Nat.le_trans
        (by decide) pq))).1
      (found k (Finset.mem_filter.mp inB).1)
    rw [atA, Option.some.injEq] at atA'
    subst atA'
    obtain ⟨e, late, early, active⟩ := recent_active_later window genesis pq shared preL postL
      uniqueU uniqueA recent atA (sameKey.trans (key k (Finset.mem_filter.mp inB).1))
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    have activated := UInt64.le_iff_toNat_le.mp active.1
    have exitAfter := UInt64.lt_iff_toNat_lt.mp active.2
    have earlyNat := UInt64.le_iff_toNat_le.mp early
    have roomU := getCurrentEpoch_succ_lt_farFuture twoSlots uL
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have xLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps preL.chainSteps)
    change (getCurrentEpoch x).toNat ≤ (getCurrentEpoch uL).toNat at xLe
    rcases epochCase with exact | ⟨-, unqueued⟩
    · omega
    · exfalso
      rcases unqueued with activationFar | atFork | before
      · rw [activationFar] at activated
        omega
      · rw [atFork] at exitAfter
        omega
      · have := UInt64.lt_iff_toNat_lt.mp before.1
        omega
  obtain ⟨booked0, priced0, -, sum0, bound0⟩ :=
    Run.windowBookings_le_from genesis caps raised pq shared left (pinExitChurn config preset)
      (pinConsolidationChurn config preset)
      (Run.pinChurnRates genesis caps raised order fits pq shared left).1
      (Run.pinChurnRates genesis caps raised order fits pq shared left).2 c' (le_max_left _ _)
      (getCurrentEpoch uL).toNat (F0.image pos) ∅ (Finset.disjoint_empty_right _)
      (fun v mem => by
        rw [Finset.union_empty] at mem
        obtain ⟨k, inF0, rfl⟩ := Finset.mem_image.mp mem
        have inB := subF0 inF0
        obtain ⟨after, due⟩ := landing k inF0
        exact ⟨chg k, chgMember k inB, chgIndex k inB, after, due⟩)
  have spentEq := priceOf F0 subF0 booked0 priced0
  have carry : queueCarryExcess (pinExitChurn config preset) (pinConsolidationChurn config preset)
      x = pinCarryExcess (config := config) x := rfl
  have electra : Fork.pectra ≤ _ := Nat.le_trans (by decide) pq
  have oneExit := Nat.mul_le_mul_right (pinExitChurn config preset)
    (show (getCurrentEpoch uL).toNat + 1 - max (x.earliestExitEpoch electra).toNat (c' + 1) ≤ 1
      by omega)
  have oneConsolidation := Nat.mul_le_mul_right (pinConsolidationChurn config preset)
    (show (getCurrentEpoch uL).toNat + 1 - max (x.earliestConsolidationEpoch electra).toNat
      (c' + 1) ≤ 1 by omega)
  simp only [Finset.union_empty, Models.stake_empty, Nat.add_zero] at sum0 bound0
  -- The keys queued at `x` cost their weight there, within the queued exits.
  have queuedLe : ∑ k ∈ Q, exitPrice left k ≤
      windowQueuedCoreExitStake ⟨_, x⟩ (E - D) := by
    unfold windowQueuedCoreExitStake Models.stake
    refine (Finset.sum_le_sum fun k member => ?_).trans
      (Finset.sum_le_sum_of_subset fun k member => ?_)
    · obtain ⟨inX, notP⟩ := Finset.mem_filter.mp member
      rcases cases k inX with ⟨-, -, price⟩ | booked
      · exact price.le
      · exact absurd booked notP
    · obtain ⟨inX, notP⟩ := Finset.mem_filter.mp member
      rcases cases k inX with ⟨setX, landed, -⟩ | booked
      · refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (reference k inX), old k,
          by simpa using Array.mem_of_getElem? (found k inX), key k inX, setX, by omega⟩
      · exact absurd booked notP
  have splitX : ∑ k ∈ X, exitPrice left k = ∑ k ∈ B, exitPrice left k + ∑ k ∈ Q, exitPrice left k :=
    (Finset.sum_filter_add_sum_filter_not X P (fun k => exitPrice left k)).symm
  have splitB : ∑ k ∈ B, exitPrice left k =
      ∑ k ∈ F0, exitPrice left k + ∑ k ∈ F, exitPrice left k :=
    (Finset.sum_filter_add_sum_filter_not B L (fun k => exitPrice left k)).symm
  have weightX : Models.stake (effectiveWeight (⟨_, x⟩ : ForkedBeaconState preset).state) acc =
      Models.stake (effectiveWeight x) acc := rfl
  have weightRef : Models.stake (effectiveWeight (⟨_, x⟩ : ForkedBeaconState preset).state)
      (refKeys (⟨_, x⟩ : ForkedBeaconState preset).state) =
      Models.stake (effectiveWeight x) (refKeys x) := rfl
  refine .inl ?_
  dsimp only [boundaryExitPq]
  omega

/-! ## The headline at weight 1 -/

/-- **The core total is at most three times the unwithdrawn stake and the exits once, net form.**

The exited keys' booked prices count once, with `x`'s carry, and the exits `x` queued three times.

The bookings that the left quorum state's boundary charge spends add twice the one-epoch term.

The fall to the exit prices counts three times, as in task 488.

The charges are those of `accountable_share_direct_net`. -/
theorem accountable_unwithdrawn_share_one_net {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (room : AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1))
    (upgraded : PqInSharedPrefix x)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state)
          (unwithdrawnAccountableKeys shared left right
            b.state.finalizedCheckpoint.epoch.toNat) +
          directChargesPqNet config x b.state.finalizedCheckpoint.epoch.toNat +
          directObservedPq (config := config) x b.state.finalizedCheckpoint.epoch.toNat left
            right +
          (exitedChurnPq config preset
              (exitedEpochs config x b.state.finalizedCheckpoint.epoch.toNat) +
            pinCarryExcess (config := config) x.state) +
          2 * (boundaryExitPq config preset + pinCarryExcess (config := config) x.state) +
          3 * windowQueuedCoreExitStake x (b.state.finalizedCheckpoint.epoch.toNat -
              config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) +
          3 * exitedFall shared left right b.state.finalizedCheckpoint.epoch.toNat ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  classical
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases refStake_add_exited_le shared left right parameters genesis caps raised window order fits
    bands delays withdrawDelay twoSlots room upgraded enoughA enoughB ordered conflict possessed
    keys with bound | hashes
  rotate_left
  · exact .inl (.inr hashes)
  refine .inl (.inl ?_)
  set E := b.state.finalizedCheckpoint.epoch.toNat with hE
  -- `E` is below the far future, so the exited prices fit both churns (`exitedAccountable_le`).
  have valid := Run.invariant genesis.invariant (shared.append right)
  have finalized : b.state.finalizedCheckpoint.epoch ≤ getCurrentEpoch b.state :=
    UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
      (UInt64.le_trans valid.settled (getPreviousEpoch_le b.state)))
  have below : E < FAR_FUTURE_EPOCH.toNat := by
    have := getCurrentEpoch_succ_lt_farFuture twoSlots b.state
    have := UInt64.le_iff_toNat_le.mp finalized
    omega
  have exits := exitedAccountable_le shared left right genesis caps raised window order fits delays
    twoSlots upgraded possessed keys E below
  -- At `x` the accountable keys weigh at most the unwithdrawn ones, the exit prices and the fall.
  have covered := (Models.stake_mono (w := effectiveWeight x.state)
    (accountableKeys_subset shared left right upgraded E)).trans (Models.stake_union_le _ _)
  have weigh : Models.stake (effectiveWeight x.state) (exitedAccountableKeys shared left right E) ≤
      ∑ k ∈ exitedAccountableKeys shared left right E, exitPrice left k +
        exitedFall shared left right E := by
    unfold Models.stake exitedFall
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => by omega
  -- The total, the entry bank and the reference keys, as in `accountable_share_direct_net`.
  have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed keys
  have totalLe := totalCore_le_refKeys upgraded unique core
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  -- The shared run is past Izar, so Electra's maximum is at most Izar's.
  have maxima := UInt64.le_iff_toNat_le.mp (raised (Nat.le_trans (by decide) upgraded))
  have bank : coreEntryBankAt x ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
    have pq : .pq ≤ x.fork := upgraded
    unfold coreEntryBankAt
    simp only [pq, ↓reduceDIte]
    exact (shared.coreEntryWithin caps genesis raised).le upgraded
  have card := card_refKeys_le (config := config) upgraded
    (shared.attestingSetsSized_of_lt early)
  have cards := Nat.mul_le_mul_left (StakeFall.windowTerm preset) card
  have chargesL := le_max_left (derivedBalanceCharges E left) (derivedBalanceCharges E right)
  have chargesR := le_max_right (derivedBalanceCharges E left) (derivedBalanceCharges E right)
  unfold coreMembershipBudgetPqNet coreBalanceBudget at bound
  unfold directChargesPqNet directObservedPq
  set W := windowEpochs x E
  set nE := E + 2 - openExitEpoch x
  set nC := E + 2 - openConsolidationEpoch x
  have entries : W * (2 * pinExitChurn config preset) =
      2 * (W * pinExitChurn config preset) := by ring
  have exitsMul : nE * (4 * pinExitChurn config preset) =
      4 * (nE * pinExitChurn config preset) := by ring
  have consolidations : nC * (4 * pinConsolidationChurn config preset) =
      4 * (nC * pinConsolidationChurn config preset) := by ring
  omega

/-- **The core total is at most three times the unwithdrawn stake and the exits once.**

It is `accountable_unwithdrawn_share_one_net` with `directChargesPqNet_le`, over any window. -/
theorem accountable_unwithdrawn_share_one {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (room : AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1))
    (upgraded : PqInSharedPrefix x)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state)
          (unwithdrawnAccountableKeys shared left right
            b.state.finalizedCheckpoint.epoch.toNat) +
          directChargesPq config preset (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat) +
          directObservedPq (config := config) x b.state.finalizedCheckpoint.epoch.toNat left
            right +
          (exitedChurnPq config preset
              (exitedEpochs config x b.state.finalizedCheckpoint.epoch.toNat) +
            pinCarryExcess (config := config) x.state) +
          2 * (boundaryExitPq config preset + pinCarryExcess (config := config) x.state) +
          3 * windowQueuedCoreExitStake x (b.state.finalizedCheckpoint.epoch.toNat -
              config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) +
          3 * exitedFall shared left right b.state.finalizedCheckpoint.epoch.toNat ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  have le := directChargesPqNet_le (config := config) x b.state.finalizedCheckpoint.epoch.toNat
  rcases accountable_unwithdrawn_share_one_net shared left right parameters genesis possessed
    caps raised window
    order fits bands delays withdrawDelay twoSlots room upgraded enoughA enoughB ordered
    conflict core with bound | collision
  · rcases bound with net | hashes
    · exact .inl (.inl (by omega))
    · exact .inl (.inr hashes)
  · exact .inr collision

/-! ## Mainnet rows of the exits at weight 1

Each is built from `Config.mainnet` and `Preset.mainnet`, as `unwithdrawnShare_mainnet` is.

The queue at `x`, the carry, the observed terms and `exitedFall` are named terms, set to 0 here. -/

/-- The fixed charges of `accountable_unwithdrawn_share_one` over `W` window epochs. -/
def unwithdrawnOneChargesPq (config : Config) (preset : Preset) (W : Nat) : Nat :=
  unwithdrawnChargesPq config preset 1 W + 2 * boundaryExitPq config preset

/-- The same charges with every churn read at the cap of a ceiling `A`. -/
def unwithdrawnOneChargesPqAt (config : Config) (preset : Preset) (W : Nat) (A : Gwei) : Nat :=
  directChargesPqAt config preset W A +
    (2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      (W - 1 - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
          preset.MAX_SEED_LOOKAHEAD.toNat) *
        (exitCapAt config preset A + consolidationCapAt config preset A)) +
    2 * (2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat + exitCapAt config preset A +
      consolidationCapAt config preset A)

/-- The ceiling of a core of 8,192 ETH members with a 32 ETH orbit. -/
def orbit32CeilingMainnet : Gwei :=
  UInt64.ofNat (maxRingCore + Config.mainnet.ORBIT_SIZE.toNat * (32 * 10 ^ 9))

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**With the exits at weight 1, that ring keeps 24.16% at 860 epochs and 22.98% at 967.**

The rows evaluate the bound's expression, not the accountable stake of any run.

The bound at 860 epochs is above 23.33%. The one at 967 epochs is below it at the PQ churns.

So 23.33% at 967 epochs is a property that this bound does not give at the PQ churns.

With a 32 ETH orbit the ceiling is 58,753,024 ETH and the churns are 1,793 and 896 ETH.

The bound at 967 epochs is then 24.26%.

That row needs a `WindowCeiling` premise on both tails, which this module's theorem does not take.

The one-epoch term is 38,912 ETH at the PQ churns and 38,146 ETH at the ceiling. -/
theorem unwithdrawnOneShare_mainnet :
    2416 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - unwithdrawnOneChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.1) ∧
      10000 * (maxRingCore - unwithdrawnOneChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.1) < 2417 * (3 * maxRingCore) ∧
      7 * (3 * maxRingCore) < 30 * (maxRingCore - unwithdrawnOneChargesPq Config.mainnet
          Preset.mainnet wsWindowsMainnet.1) ∧
      2298 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - unwithdrawnOneChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.2) ∧
      10000 * (maxRingCore - unwithdrawnOneChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.2) < 2299 * (3 * maxRingCore) ∧
      30 * (maxRingCore - unwithdrawnOneChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.2) < 7 * (3 * maxRingCore) ∧
      2426 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - unwithdrawnOneChargesPqAt Config.mainnet Preset.mainnet
          wsWindowsMainnet.2 orbit32CeilingMainnet) ∧
      10000 * (maxRingCore - unwithdrawnOneChargesPqAt Config.mainnet Preset.mainnet
          wsWindowsMainnet.2 orbit32CeilingMainnet) < 2427 * (3 * maxRingCore) ∧
      orbit32CeilingMainnet.toNat = 58753024 * 10 ^ 9 ∧
      exitCapAt Config.mainnet Preset.mainnet orbit32CeilingMainnet = 1793 * 10 ^ 9 ∧
      consolidationCapAt Config.mainnet Preset.mainnet orbit32CeilingMainnet = 896 * 10 ^ 9 ∧
      2 * boundaryExitPq Config.mainnet Preset.mainnet = 38912 * 10 ^ 9 := by
  decide

/-- **Arithmetic at a ceiling that no theorem proves for a run, so not a guarantee.**

The value of the ceiling is proved (`realCoreCeiling`), for 1,048,576 orbit candidates.

**With the stake that has left counted once, the lower bound is 22.14% at 641 epochs.**

The core holds 14,680,064 ETH.

The share is its stake that is accountable and still there to be slashed.

It uses the charges of `accountable_unwithdrawn_share_one`, with the churns at the ceiling.

They leave at least 22.14% of the core at 641 epochs, 17.40% at 860 and 14.88% at 967.

All three are below 23.33%. Each is a gap in what is proved, not a shown failure. -/
theorem realCoreUnwithdrawnOneShare_mainnet :
    (2214 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        unwithdrawnOneChargesPqAt Config.mainnet Preset.mainnet 641
          (realCoreCeiling (2 ^ 20) 641)) ∧
      10000 * (capCoreMainnet -
        unwithdrawnOneChargesPqAt Config.mainnet Preset.mainnet 641
          (realCoreCeiling (2 ^ 20) 641)) <
        2215 * (3 * capCoreMainnet)) ∧
    (1740 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        unwithdrawnOneChargesPqAt Config.mainnet Preset.mainnet 860
          (realCoreCeiling (2 ^ 20) 860)) ∧
      10000 * (capCoreMainnet -
        unwithdrawnOneChargesPqAt Config.mainnet Preset.mainnet 860
          (realCoreCeiling (2 ^ 20) 860)) <
        1741 * (3 * capCoreMainnet)) ∧
    (1488 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
        unwithdrawnOneChargesPqAt Config.mainnet Preset.mainnet 967
          (realCoreCeiling (2 ^ 20) 967)) ∧
      10000 * (capCoreMainnet -
        unwithdrawnOneChargesPqAt Config.mainnet Preset.mainnet 967
          (realCoreCeiling (2 ^ 20) 967)) <
        1489 * (3 * capCoreMainnet)) := by
  rw [realCoreCeiling_eq (A := 27151778484587742) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 28696004371316448) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 29497402420994653) 8 (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- **The rejoin control: with the drift read as its largest state, 3 is forced.**

It models a pop and a later re-admission, not an exit, since an exited key is not seated again.

Weights 1, 1, 1, 2 and 2. The left pops key 0 before its quorum {1, 2, 3} and re-admits it after.

Key 2 exits on the left after its vote. The right drops key 1 before its quorum {0, 2, 4}.

Each state's drift is at most 2, so `7 ≤ 3 · 0 + 2 · 2 + c · 1` needs `c ≥ 3`.

So `accountable_unwithdrawn_share_one` holds for the a priori charges, not for this reading. -/
example :
    let w : ℕ → ℕ := fun k => if k < 3 then 1 else 2
    let V : Finset ℕ := {0, 1, 2, 3, 4}
    let d := fun S : Finset ℕ => Models.stake w (S \ V) + 2 * Models.stake w (V \ S)
    let leftStates : List (Finset ℕ) := [V \ {0}, V, V \ {2}]
    let rightStates : List (Finset ℕ) := [V \ {1}]
    let leftQuorum : Finset ℕ := {1, 2, 3}
    let rightQuorum : Finset ℕ := {0, 2, 4}
    let exited : Finset ℕ := {2}
    let drift := max ((leftStates.map d).foldr max 0) ((rightStates.map d).foldr max 0)
    2 * Models.stake w (V \ {0}) ≤ 3 * Models.stake w leftQuorum ∧
      2 * Models.stake w (V \ {1}) ≤ 3 * Models.stake w rightQuorum ∧
      drift = 2 ∧
      ¬ Models.stake w V ≤ 3 * Models.stake w ((leftQuorum ∩ rightQuorum) \ exited) +
        2 * drift + 2 * Models.stake w exited ∧
      Models.stake w V ≤ 3 * Models.stake w ((leftQuorum ∩ rightQuorum) \ exited) +
        2 * drift + 3 * Models.stake w exited := by
  decide

end EthLib.Consensus.DirectSafety
