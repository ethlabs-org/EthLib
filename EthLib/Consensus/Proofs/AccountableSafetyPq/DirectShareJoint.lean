module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExitsTied
public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsPeriod
public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsSlashable
-- The proofs reuse the private leaving bounds of the membership law.
import all EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExits
import EthLib.Consensus.Proofs.Transition.FinalizedEpoch

/-!
# Proofs: the direct share with the tail's partials inside the departure budget

A tail's partials and bookings share one exit counter (`Run.bookingsPartials_le_jointFrom`).

Here the partials of `x`'s reference keys ride in the membership law's departure term.

The direct share then charges them no separate term: pq-orbit-swarm task 510.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64 Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The weight comparison -/

/-- The penalties of the falls: each reference key's penalties at its first position. -/
noncomputable def fallPenaltiesAt (x : ForkedBeaconState preset)
    (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ refKeys x.state, StakeFall.penalties (keyPosition x.state k) events

/-- The balance charges a tail observes, without the partials of the falls. -/
noncomputable def balanceChargesAtNoPartials {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat :=
  2 * fallPenaltiesAt x (tailEvents tail high) +
    riseChargesAt x u (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesAt x u (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high)

/-- **The observed balance charges weigh each partial of a reference key of `x` twice.**

So the direct reading, which doubles them, charges each such partial 2 · 2 = 4. -/
theorem balanceChargesAt_eq_noPartials {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) :
    balanceChargesAt tail high =
      balanceChargesAtNoPartials tail high +
        2 * partialsOf x (refKeys x.state) (tailEvents tail high) := by
  unfold balanceChargesAt balanceChargesAtNoPartials fallChargesAt fallPenaltiesAt partialsOf
  rw [Finset.sum_add_distrib]
  ring

/-- The largest balance charges without the fall partials that a tail observes, to `high + 1`. -/
noncomputable def derivedBalanceChargesNoPartials {x : ForkedBeaconState preset} (high : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => balanceChargesAtNoPartials (Run.nil : Run config checks x x) high
  | y, .snoc pre step =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (derivedBalanceChargesNoPartials high pre)
        (balanceChargesAtNoPartials (pre.snoc step) high)
    else derivedBalanceChargesNoPartials high pre

/-- The charges at an in-horizon end of a tail are at most the tail's observed charges. -/
theorem balanceChargesAtNoPartials_le_derived {x y : ForkedBeaconState preset} (high : Nat)
    (tail : Run config checks x y) (within : (getCurrentEpoch y.state).toNat ≤ high + 1) :
    balanceChargesAtNoPartials tail high ≤ derivedBalanceChargesNoPartials high tail := by
  cases tail with
  | nil => exact le_rfl
  | snoc pre step =>
    simp only [derivedBalanceChargesNoPartials, within, ite_true]
    exact le_max_right _ _

/-- A step keeps or raises the observed charges without the fall partials. -/
theorem derivedBalanceChargesNoPartials_le_snoc {x m n : ForkedBeaconState preset} (high : Nat)
    (pre : Run config checks x m) (step : Step config checks m n) :
    derivedBalanceChargesNoPartials high pre ≤
      derivedBalanceChargesNoPartials high (pre.snoc step) := by
  simp only [derivedBalanceChargesNoPartials]
  split
  · exact le_max_left _ _
  · exact le_rfl

/-- The observed charges without the fall partials are at most the observed charges. -/
theorem derivedBalanceChargesNoPartials_le {x : ForkedBeaconState preset} (high : Nat) :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      derivedBalanceChargesNoPartials high tail ≤ derivedBalanceCharges high tail
  | _, .nil => by
    simp only [derivedBalanceChargesNoPartials, derivedBalanceCharges]
    rw [balanceChargesAt_eq_noPartials]
    omega
  | y, .snoc pre step => by
    have prior := derivedBalanceChargesNoPartials_le high pre
    have now := balanceChargesAt_eq_noPartials (pre.snoc step) high
    simp only [derivedBalanceChargesNoPartials, derivedBalanceCharges]
    split
    · exact max_le_max prior (by omega)
    · exact prior

/-! ## The opening epoch and the queued partials -/

/-- **The seed lookahead absorbs the opening epoch.**

A window from the first landing epoch to `H ≤ high + 1` counts at most `windowEpochs` epochs.

`RingWindow.seedRoom` gives a lookahead of two epochs or more. -/
theorem openingEpochs_le_windowEpochs (window : RingWindow preset) (x : ForkedBeaconState preset)
    {high H : Nat} (within : H ≤ high + 1) :
    H + 1 - ((getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) ≤
      windowEpochs x high := by
  have seed := window.seedRoom
  unfold windowEpochs
  omega

/-- The partial withdrawals that `x` queues and that are due by epoch `high + 1`.

It is observed at `x`; before Electra there is no queue. -/
def dueQueuedPartials (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  if electra : .pectra ≤ x.fork then
    (((x.state.pendingPartialWithdrawals electra).data.toList.filter
        fun entry => entry.withdrawableEpoch.toNat ≤ high + 1).map (·.amount.toNat)).sum
  else 0

/-- The entries of a list due by an earlier epoch weigh at most those due by a later one. -/
private theorem dueSum_mono (entries : List PendingPartialWithdrawal) {H H' : Nat} (le : H ≤ H') :
    ((entries.filter fun entry => entry.withdrawableEpoch.toNat ≤ H).map (·.amount.toNat)).sum ≤
      ((entries.filter fun entry => entry.withdrawableEpoch.toNat ≤ H').map
        (·.amount.toNat)).sum := by
  induction entries with
  | nil => simp
  | cons entry rest ih =>
    by_cases due : entry.withdrawableEpoch.toNat ≤ H
    · have due' : entry.withdrawableEpoch.toNat ≤ H' := by omega
      simp only [List.filter_cons, decide_eq_true due, decide_eq_true due', ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, decide_eq_false due, Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [List.map_cons, List.sum_cons]
        omega
      · exact ih

/-! ## The membership law with the fall partials inside its departure term -/

open Classical in
/-- **The two booked leaving parts and the partials paid to `x`'s reference keys share one budget.**

The bookings and the partials book one exit counter (`Run.bookingsPartials_le_jointFrom`).

So the partials need no term of their own beyond the queue entries at `x` due by `y`. -/
theorem leavingBookedPartials_le (window : RingWindow preset) (caps : CapOrder preset)
    {fork : Fork} (raised : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    (leaving : Finset BLSPubkey) {high : ℕ} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) :
      ∑ k ∈ (leaving.filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms),
        (minWeight tail k).getD 0 +
      ∑ k ∈ leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                wy.pubkey ∈ heldRefKeys ms), (minWeight tail k).getD 0 +
        partialsOf ⟨fork, x⟩ (refKeys x) events ≤
      (((x.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList.filter
          fun entry => entry.withdrawableEpoch.toNat ≤ (getCurrentEpoch y).toNat).map
            (·.amount.toNat)).sum +
        preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        ((getCurrentEpoch y).toNat + 1 -
          ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) *
          pinExitChurn config preset +
        ((getCurrentEpoch y).toNat -
          ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) *
          pinConsolidationChurn config preset +
        pinCarryExcess (config := config) x := by
  classical
  set HB := (leaving.filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms) with hHB
  set B := leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                wy.pubkey ∈ heldRefKeys ms) with hB
  -- The held bookings: positions charged in the window, keyed into `HB`.
  obtain ⟨post1, charged1, keys1, bound1⟩ := bookedHeld_charged window twoSlots genesis pq
    shared tail possessed clear HB fun k mem => (Finset.mem_filter.mp mem).2
  -- The window bookings: one admitted position for each key of `B`.
  let keyOf : ValidatorIndex → BLSPubkey := fun v =>
    ((y.validators.data[v.toNat]?).map (·.pubkey)).getD default
  have eachB := fun k (mem : k ∈ B) => (Finset.mem_filter.mp mem).2.2
  choose! vOf iOf hiOf entered wy read key charge held using eachB
  let post2 := B.image vOf
  have keyOfV : ∀ k ∈ B, keyOf (vOf k) = k := fun k mem => by
    simp only [keyOf, read k mem, Option.map_some, Option.getD_some, key k mem]
  have imageEq : post2.image keyOf = B := by
    ext k
    simp only [post2, Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨k', mem, rfl⟩, rfl⟩
      rw [keyOfV k' mem]
      exact mem
    · exact fun mem => ⟨vOf k, ⟨k, mem, rfl⟩, keyOfV k mem⟩
  have each2 : ∀ v ∈ post2, ∃ i, ∃ hi : i < long.length,
      v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
      ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = keyOf v ∧
      (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
      ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
        (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
        pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
          w'.exitEpoch = FAR_FUTURE_EPOCH →
          (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
            wy.pubkey ∈ heldRefKeys ms := by
    intro v mem
    obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨c, inC, index, -⟩ := charge k inB
    exact ⟨iOf k, hiOf k inB, entered k inB, wy k inB, read k inB,
      (key k inB).trans (keyOfV k inB).symm, ⟨c, inC, index⟩, held k inB⟩
  have bound2 := admittedBooked_sum_le window genesis pq shared tail
    possessed clear ledgerTail post2
    keyOf each2
  rw [imageEq] at bound2
  -- The two sets are apart: their keys are in `x`'s next core or not.
  have apart : Disjoint post1 post2 := by
    refine disjoint_of_keys keyOf (keys := HB) (keys' := B) (fun v mem => ?_) (fun v mem => ?_)
      (Finset.disjoint_left.mpr fun k inHB inB =>
        (Finset.mem_filter.mp inB).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp inHB).1).2)
    · obtain ⟨w, readW, inHB⟩ := keys1 v mem
      simp only [keyOf, readW, Option.map_some, Option.getD_some]
      exact inHB
    · obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp mem
      rw [keyOfV k inB]
      exact inB
  have charged : ∀ v ∈ post1 ∪ post2, ∃ c ∈ tail.departureCharges, c.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < c.epoch ∧
      c.epoch ≤ (getCurrentEpoch y).toNat := by
    intro v mem
    rcases Finset.mem_union.mp mem with one | two
    · exact charged1 v one
    · obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp two
      exact charge k inB
  -- The partials go to the first positions of `x`'s reference keys, each below `2 ^ 64`.
  have present : ∀ k ∈ refKeys x, ∃ v ∈ x.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member)
  have indexable := (Run.invariant genesis.invariant shared).registryIndexable
  have small : ∀ j ∈ (refKeys x).image (keyPosition x), j < 2 ^ 64 := by
    intro j member
    obtain ⟨k, inK, rfl⟩ := Finset.mem_image.mp member
    exact Nat.lt_of_lt_of_le (keyPosition_lt (present k inK)) indexable
  obtain ⟨booked, okUnion, ineq⟩ :=
    Run.bookingsPartials_le_jointFrom genesis caps raised order fits pq shared tail
      (post1 ∪ post2) charged replayed ((refKeys x).image (keyPosition x)) small
  have le1 := bound1 booked fun v member => okUnion v (Finset.mem_union_left _ member)
  have le2 := bound2 booked fun v member => okUnion v (Finset.mem_union_right _ member)
  have sumEq : Models.stake booked (post1 ∪ post2) =
      Models.stake booked post1 + Models.stake booked post2 := Finset.sum_union apart
  have keyed : partialsOf ⟨fork, x⟩ (refKeys x) events =
      ∑ j ∈ (refKeys x).image (keyPosition x), StakeFall.partials j events :=
    sum_keyPosition_eq (refKeys x) present (StakeFall.partials · events)
  simp only at ineq
  omega

open Classical in
/-- **In a later epoch than `x`, the membership drift and twice the fall partials fit the budget.**

The departure term of `coreMembershipBudgetPq` pays both, with the queue entries due at `x`.

Twice: the fall partials weigh 2 in the balance charges, the departures 2 in the drift. -/
theorem coreMembershipDrift_le_of_later_joint (window : RingWindow preset) (caps : CapOrder preset)
    {fork : Fork} (raised : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    (high : Nat) (within : (getCurrentEpoch y).toNat ≤ high + 1)
    (later : (getCurrentEpoch x).toNat < (getCurrentEpoch y).toNat) :
    coreMembershipDrift tail + 2 * partialsOf ⟨fork, x⟩ (refKeys x) (tailEvents tail high) ≤
      coreMembershipBudgetPq (config := config) ⟨fork, x⟩ high +
        2 * dueQueuedPartials ⟨fork, x⟩ high + openingRotation ⟨fork, x⟩ +
        2 * pinCarryExcess (config := config) x := by
  classical
  set leaving := ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y) ∪
    (recentRefKeys y \ refKeys y) with hl
  have opening := coreMembershipDrift_le_opening window caps raised twoSlots genesis pq shared tail
    possessed clear ledgerTail leaving hl
  have next := nextLeaving_sum_le window caps raised twoSlots genesis pq shared tail later
    ledgerTail leaving hl
  have popped := leavingPopped_le window genesis pq shared tail
    possessed clear ledgerTail leaving hl
  have entries := Run.CoreLedger.entries_le_budget genesis caps raised order fits shared ledgerTail
    high within
  have queued := queued_sum_le tail high ((leaving.filter (· ∈ nextRefKeys x)).filter
      (fun k => ∃ old ∈ x.validators.data.toList, old.pubkey = k ∧
        old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ old.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat))
    (fun k mem =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2)
    (fun k mem => by
      obtain ⟨old, inX, key, set, landed⟩ := (Finset.mem_filter.mp mem).2
      exact ⟨old, inX, key, set, by omega⟩)
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  -- The opening epoch fits the window: `RingWindow.seedRoom`.
  have openLe := openingEpochs_le_windowEpochs window ⟨fork, x⟩ within
  dsimp only at openLe
  have exitW := Nat.mul_le_mul_right (pinExitChurn config preset) openLe
  have consolidationW := Nat.mul_le_mul_right (pinConsolidationChurn config preset)
    (show (getCurrentEpoch y).toNat -
        ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) ≤
      windowEpochs ⟨fork, x⟩ high by
      unfold windowEpochs
      dsimp only
      omega)
  -- The entries due by `y`'s epoch are among those due by `high + 1`.
  have dueLe : (((x.pendingPartialWithdrawals electra).data.toList.filter
      fun entry => entry.withdrawableEpoch.toNat ≤ (getCurrentEpoch y).toNat).map
        (·.amount.toNat)).sum ≤ dueQueuedPartials ⟨fork, x⟩ high := by
    unfold dueQueuedPartials
    simp only [electra, ↓reduceDIte]
    exact dueSum_mono _ within
  -- The bookings and the fall partials share the departure term.
  have booked : ∑ k ∈ (leaving.filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms),
        (minWeight tail k).getD 0 +
      ∑ k ∈ leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                wy.pubkey ∈ heldRefKeys ms), (minWeight tail k).getD 0 +
        partialsOf ⟨fork, x⟩ (refKeys x) (tailEvents tail high) ≤
      dueQueuedPartials ⟨fork, x⟩ high + 2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        windowEpochs ⟨fork, x⟩ high * pinExitChurn config preset +
        windowEpochs ⟨fork, x⟩ high * pinConsolidationChurn config preset +
        pinCarryExcess (config := config) x := by
    cases replay : tail.balanceEvents high with
    | error =>
      -- With no replay the tail pays no partials, and the bookings fit alone.
      have none : partialsOf ⟨fork, x⟩ (refKeys x) (tailEvents tail high) = 0 := by
        simp [partialsOf, tailEvents, replay, StakeFall.partials, Except.toOption]
      have alone := leavingBooked_le_open window caps raised order fits twoSlots genesis pq shared
        tail possessed clear ledgerTail leaving
      have exitOpen := Nat.mul_le_mul_right (pinExitChurn config preset)
        (show (getCurrentEpoch y).toNat + 1 - max (x.earliestExitEpoch electra).toNat
            ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
          windowEpochs ⟨fork, x⟩ high by
          unfold windowEpochs
          dsimp only
          omega)
      have consolidationOpen := Nat.mul_le_mul_right (pinConsolidationChurn config preset)
        (show (getCurrentEpoch y).toNat + 1 - max (x.earliestConsolidationEpoch electra).toNat
            ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
          windowEpochs ⟨fork, x⟩ high by
          unfold windowEpochs
          dsimp only
          omega)
      rw [none]
      omega
    | ok events =>
      have same : tailEvents tail high = events := by simp [tailEvents, replay, Except.toOption]
      rw [same]
      have joint := leavingBookedPartials_le window caps raised order fits twoSlots genesis pq
        shared tail possessed clear ledgerTail leaving replay
      omega
  have distrib : windowEpochs ⟨fork, x⟩ high *
      (pinExitChurn config preset + pinConsolidationChurn config preset) =
      windowEpochs ⟨fork, x⟩ high * pinExitChurn config preset +
        windowEpochs ⟨fork, x⟩ high * pinConsolidationChurn config preset := Nat.mul_add _ _ _
  unfold coreMembershipBudgetPq
  omega

/-- **In `x`'s epoch, the membership drift and twice the fall partials fit the budget.**

No booking lands in `x`'s epoch, so the partials paid are the queue entries due there. -/
theorem coreMembershipDrift_le_of_sameEpoch_joint (window : RingWindow preset)
    (caps : CapOrder preset)
    {fork : Fork} (raised : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    (high : Nat) (within : (getCurrentEpoch y).toNat ≤ high + 1)
    (same : getCurrentEpoch y = getCurrentEpoch x) :
    coreMembershipDrift tail + 2 * partialsOf ⟨fork, x⟩ (refKeys x) (tailEvents tail high) ≤
      coreMembershipBudgetPq (config := config) ⟨fork, x⟩ high +
        2 * dueQueuedPartials ⟨fork, x⟩ high + openingRotation ⟨fork, x⟩ +
        2 * pinCarryExcess (config := config) x := by
  have drift := coreMembershipDrift_le_of_sameEpoch window twoSlots genesis pq shared tail
    possessed clear ledgerTail same
  have entries := Run.CoreLedger.entries_le_budget genesis caps raised order fits shared ledgerTail
    high within
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have seed := window.seedRoom
  have epochs : (getCurrentEpoch y).toNat = (getCurrentEpoch x).toNat := by rw [same]
  have partialsLe : partialsOf ⟨fork, x⟩ (refKeys x) (tailEvents tail high) ≤
      dueQueuedPartials ⟨fork, x⟩ high + preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        pinCarryExcess (config := config) x := by
    cases replay : tail.balanceEvents high with
    | error => simp [partialsOf, tailEvents, replay, StakeFall.partials, Except.toOption]
    | ok events =>
      have sameEvents : tailEvents tail high = events := by
        simp [tailEvents, replay, Except.toOption]
      rw [sameEvents]
      have present : ∀ k ∈ refKeys x, ∃ v ∈ x.validators.data.toList, v.pubkey = k :=
        fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member)
      have indexable := (Run.invariant genesis.invariant shared).registryIndexable
      have small : ∀ j ∈ (refKeys x).image (keyPosition x), j < 2 ^ 64 := by
        intro j member
        obtain ⟨k, inK, rfl⟩ := Finset.mem_image.mp member
        exact Nat.lt_of_lt_of_le (keyPosition_lt (present k inK)) indexable
      -- With no post set, the joint bound prices the partials alone, in no window epoch.
      obtain ⟨booked, -, ineq⟩ :=
        Run.bookingsPartials_le_jointFrom genesis caps raised order fits pq shared tail ∅
          (fun v member => absurd member (Finset.notMem_empty v)) replay
          ((refKeys x).image (keyPosition x)) small
      have keyed : partialsOf ⟨fork, x⟩ (refKeys x) events =
          ∑ j ∈ (refKeys x).image (keyPosition x), StakeFall.partials j events :=
        sum_keyPosition_eq (refKeys x) present (StakeFall.partials · events)
      have dueLe : (((x.pendingPartialWithdrawals electra).data.toList.filter
          fun entry => entry.withdrawableEpoch.toNat ≤ (getCurrentEpoch y).toNat).map
            (·.amount.toNat)).sum ≤ dueQueuedPartials ⟨fork, x⟩ high := by
        unfold dueQueuedPartials
        simp only [electra, ↓reduceDIte]
        exact dueSum_mono _ within
      simp only [Models.stake, Finset.sum_empty, Nat.zero_add] at ineq
      have none1 : (getCurrentEpoch y).toNat + 1 -
          ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) = 0 := by omega
      have none2 : (getCurrentEpoch y).toNat -
          ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) = 0 := by omega
      rw [none1, none2, Nat.zero_mul, Nat.zero_mul] at ineq
      omega
  unfold coreMembershipBudgetPq
  omega

/-- **The per-tail core membership law with the fall partials inside its departure term.**

It is `CoreMembershipLawPq` with twice the partials paid to `x`'s reference keys on the left.

It adds twice the queue entries at `x` due in the window. -/
def CoreMembershipLawPqJoint : Prop := ∀ {g x u : ForkedBeaconState preset}
  (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat),
  Genesis (config := config) (checks := checks) g → CapOrder preset →
  (.izar ≤ x.fork →
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
  RingWindow preset →
  ExitChurnOrder config → RingStakeFits config preset → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  shared.RegistrationsPossessed → ¬ LegacyKeyCollision shared.legacyKeys → PqInSharedPrefix x →
  (getCurrentEpoch u.state).toNat ≤ high + 1 →
    coreMembershipDrift tail + 2 * partialsOf x (refKeys x.state) (tailEvents tail high) ≤
      coreMembershipBudgetPq (config := config) x high + 2 * dueQueuedPartials x high +
        openingRotation x + 2 * pinCarryExcess (config := config) x.state

/-- **The per-tail core membership law holds with the fall partials inside its departure term.** -/
theorem coreMembershipLawPqJoint :
    CoreMembershipLawPqJoint (preset := preset) (config := config) (checks := checks) := by
  intro g x u shared tail high genesis caps raised window order fits twoSlots
    possessed clearShared upgraded within
  obtain ⟨fork, x⟩ := x
  obtain ⟨uf, u⟩ := u
  have pq : .pq ≤ fork := upgraded
  obtain rfl : uf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps))).trans
      (fork_eq_pq pq).symm
  have clear := noLegacyKeyCollision_append_of_pq shared tail (Nat.le_trans (by decide) pq)
    clearShared
  obtain ⟨long, ledgerTail, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised shared tail
  change (getCurrentEpoch u).toNat ≤ high + 1 at within
  have order' := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  change (getCurrentEpoch x).toNat ≤ (getCurrentEpoch u).toNat at order'
  by_cases same : (getCurrentEpoch u).toNat = (getCurrentEpoch x).toNat
  · exact coreMembershipDrift_le_of_sameEpoch_joint window caps raised order fits twoSlots genesis
      pq shared tail possessed clear ledgerTail high within (UInt64.toNat_inj.mp same)
  · exact coreMembershipDrift_le_of_later_joint window caps raised order fits twoSlots genesis pq
      shared tail possessed clear ledgerTail high within (by omega)

/-! ## The drift bound and the direct share with the fall partials inside the departure term -/

/-- A tail's observed drift fits the budgets, the opening, the carry and its partial-free charges.

Twice the queue entries at `x` due in the window pay the partials that `x` queued. -/
theorem derivedDrift_le_coreDriftJoint {balance : ForkedBeaconState preset → Nat → Nat}
    -- The core balance law holds for the balance budget `balance`.
    (balances : CoreBalanceLaw (config := config) (checks := checks) balance)
    -- A shared run goes from `g` to `x`.
    {g x y : ForkedBeaconState preset} (shared : Run config checks g x)
    -- A tail goes from `x` to `y`, and the window ends at epoch `high + 1`.
    (tail : Run config checks x y) (high : Nat)
    -- The state `g` is a genesis state, and the preset orders its effective-balance caps.
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The ring window holds, and the configuration orders its churn constants.
    (ring : RingWindow preset) (order : ExitChurnOrder config)
    -- A full core and a full orbit at the Izar maximum fit `2 * 10^17` Gwei.
    (fits : RingStakeFits config preset)
    -- The increment is positive and within the upward band, and the delays fit the upgrade.
    (bands : preset.IncrementWithinUpwardBand) (delays : config.UpgradeDelayFits)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {horizon : Epoch}
    -- The registry of `x` leaves room up to the horizon, and the window ends by the horizon.
    (room : AnchorRegistryRoom preset x.state horizon) (inHorizon : high + 1 ≤ horizon.toNat)
    -- The registrations of the shared run are held by the owners of their keys.
    (possessed : shared.RegistrationsPossessed)
    -- No two keys of the shared run derive one legacy key at the upgrade to Izar.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- The state `x` is at Izar or later.
    (upgraded : PqInSharedPrefix x)
    -- The current epoch of `x` is at most `high + 1`.
    (start : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    -- The tail's drift is at most the membership budget and twice the due partials that `x` queued.
    derivedDrift high tail ≤
      coreMembershipBudgetPq (config := config) x high + 2 * dueQueuedPartials x high +
        -- Then the balance budget, the opening, twice the carry and the charges without partials.
        balance x high + openingRotation x + 2 * pinCarryExcess (config := config) x.state +
        derivedBalanceChargesNoPartials high tail := by
  refine derivedDrift_le_of_prefixes high start
    (fun pre => coreMembershipBudgetPq (config := config) x high + 2 * dueQueuedPartials x high +
      balance x high + openingRotation x + 2 * pinCarryExcess (config := config) x.state +
      derivedBalanceChargesNoPartials high pre)
    (fun pre step _ =>
      Nat.add_le_add_left (derivedBalanceChargesNoPartials_le_snoc high pre step) _)
    (fun pre _ within => ?_) tail
  -- The fall partials leave the balance charges and ride in the membership law's departure term.
  have split := stateDrift_le_coreMembershipDrift_add pre
  have member := coreMembershipLawPqJoint (config := config) shared pre high genesis caps raised
    ring order fits twoSlots possessed keys upgraded within
  have balanced := balances shared pre high genesis caps ring bands delays withdrawDelay twoSlots
    horizon room inHorizon possessed keys upgraded within
  have weights := balanceChargesAt_eq_noPartials pre high
  have charged := balanceChargesAtNoPartials_le_derived high pre within
  omega

/-- **Direct accountable safety from PQ with the fall partials inside the departure term.**

It is `accountableDriftBoundPq` with the observed charges less the partials of `x`'s reference keys.

Those partials ride in the departure term, with twice the entries at `x` due by `fin(b) + 1`. -/
theorem accountableDriftBoundPqJoint {g x a b : ForkedBeaconState preset}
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
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    (Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * (coreMembershipBudgetPq (config := config) x
              b.state.finalizedCheckpoint.epoch.toNat +
            2 * dueQueuedPartials x b.state.finalizedCheckpoint.epoch.toNat +
            coreBalanceBudget x b.state.finalizedCheckpoint.epoch.toNat) +
          2 * openingRotation x + 4 * pinCarryExcess (config := config) x.state +
          2 * max (derivedBalanceChargesNoPartials b.state.finalizedCheckpoint.epoch.toNat left)
            (derivedBalanceChargesNoPartials b.state.finalizedCheckpoint.epoch.toNat right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  -- A collision of the prefix's legacy keys is the bound's last alternative.
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountable_safety shared left right parameters genesis (fun _ => upgraded) possessed
    enoughA enoughB ordered conflict with evidence | collision
  · rcases evidence with bound | hashes
    · -- The horizon `fin(b) + 1` does not overflow: `fin(b)` is at most `b`'s current epoch.
      have finLe := UInt64.le_iff_toNat_le.mp
        ((shared.append right).finalized_le_currentEpoch genesis.invariant)
      have notFar := getCurrentEpoch_succ_lt_farFuture twoSlots b.state
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      have inHorizon : b.state.finalizedCheckpoint.epoch.toNat + 1 ≤
          (b.state.finalizedCheckpoint.epoch + 1).toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      have onLeft := derivedDrift_le_coreDriftJoint coreBalanceLaw shared left _ genesis caps raised
        window order fits bands delays withdrawDelay twoSlots room inHorizon
          possessed keys upgraded start
      have onRight := derivedDrift_le_coreDriftJoint coreBalanceLaw shared right _ genesis caps
        raised window order fits bands delays withdrawDelay twoSlots room inHorizon
          possessed keys upgraded start
      have chargesLe := le_max_left
        (derivedBalanceChargesNoPartials b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedBalanceChargesNoPartials b.state.finalizedCheckpoint.epoch.toNat right)
      have chargesRe := le_max_right
        (derivedBalanceChargesNoPartials b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedBalanceChargesNoPartials b.state.finalizedCheckpoint.epoch.toNat right)
      exact .inl (.inl (by omega))
    · exact .inl (.inr hashes)
  · exact .inr collision

/-- The observed terms of the direct reading with the fall partials inside the departure term.

They are `directObservedPq`'s, with the observed charges less the partials of `x`'s reference keys.

They add four times the queue entries at `x` due by `high + 1`, an observed term at `x`. -/
noncomputable def directObservedPqJoint (x : ForkedBeaconState preset) (high : Nat)
    {a b : ForkedBeaconState preset} (left : Run config checks x a)
    (right : Run config checks x b) : Nat :=
  4 * windowQueuedCoreExitStake x high + 2 * openingRotation x +
    4 * pinCarryExcess (config := config) x.state + 4 * openingDeficit x +
    4 * openingSweepExcess x +
    4 * dueQueuedPartials x high +
    2 * max (derivedBalanceChargesNoPartials high left)
      (derivedBalanceChargesNoPartials high right) +
    slashedRefStake x.state

/-- **The core total is at most three times the accountable stake and the direct charges.**

It is `accountable_share_direct` with the fall partials inside `directChargesPq`'s departure term.

The shared run checks state transitions, not fork choice.

It can include pre-Izar blocks with attester slashings.

The specification rejects such blocks during the EIP-8560 pause.

The partials weigh 2 · 2 = 4 there and 2 · 2 = 4 as fall charges, so they take no separate term. -/
theorem accountable_share_direct_joint {g x a b : ForkedBeaconState preset}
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
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          directChargesPq config preset (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat) +
          directObservedPqJoint (config := config) x b.state.finalizedCheckpoint.epoch.toNat left
            right ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountableDriftBoundPqJoint (config := config) (checks := checks) shared left right
    parameters genesis possessed
      caps raised window order fits bands delays withdrawDelay twoSlots room upgraded
    start enoughA enoughB ordered conflict with bound | collision
  · rcases bound with drift | hashes
    · refine .inl (.inl ?_)
      have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed.applied
        keys
      have totalLe := totalCore_le_refKeys upgraded unique core
      have early : g.fork < .pq := by rw [genesis.phase0]; decide
      -- The shared run is past Izar, so Electra's maximum is at most Izar's.
      have maxima := UInt64.le_iff_toNat_le.mp (raised (Nat.le_trans (by decide) upgraded))
      -- The entry bank is at most three maximal balances from genesis.
      have bank : coreEntryBankAt x ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        have pq : .pq ≤ x.fork := upgraded
        unfold coreEntryBankAt
        simp only [pq, ↓reduceDIte]
        exact (shared.coreEntryWithin caps genesis raised).le upgraded
      -- The core holds at most `CORE_SIZE` reference keys.
      have card := card_refKeys_le (config := config) upgraded
        (shared.attestingSetsSized_of_lt early)
      have cards := Nat.mul_le_mul_left (StakeFall.windowTerm preset) card
      unfold coreMembershipBudgetPq coreBalanceBudget at drift
      unfold directChargesPq directObservedPqJoint
      set W := windowEpochs x b.state.finalizedCheckpoint.epoch.toNat
      have rates : W * (6 * pinExitChurn config preset + 4 * pinConsolidationChurn config preset) =
          6 * (W * pinExitChurn config preset) + 4 * (W * pinConsolidationChurn config preset) := by
        ring
      have pair : W * (pinExitChurn config preset + pinConsolidationChurn config preset) =
          W * pinExitChurn config preset + W * pinConsolidationChurn config preset := by ring
      omega
    · exact .inl (.inr hashes)
  · exact .inr collision


/-! ## The charges by headroom without the fall partials, and their mainnet headline -/

/-- The balance charges by headroom, without the partials of the falls. -/
noncomputable def balanceChargesCapNoPartials {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat :=
  2 * fallPenaltiesAt x (tailEvents tail high) +
    riseChargesCap x u (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesCap x u (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high)

/-- **The charges by headroom weigh each partial of a reference key of `x` twice.** -/
theorem balanceChargesCap_eq_noPartials {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) :
    balanceChargesCap tail high =
      balanceChargesCapNoPartials tail high +
        2 * partialsOf x (refKeys x.state) (tailEvents tail high) := by
  unfold balanceChargesCap balanceChargesCapNoPartials fallChargesAt fallPenaltiesAt partialsOf
  rw [Finset.sum_add_distrib]
  ring

/-- The largest charges by headroom without the fall partials that a tail observes. -/
noncomputable def derivedBalanceChargesCapNoPartials {x : ForkedBeaconState preset}
    (high : Nat) : {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => balanceChargesCapNoPartials (Run.nil : Run config checks x x) high
  | y, .snoc pre step =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (derivedBalanceChargesCapNoPartials high pre)
        (balanceChargesCapNoPartials (pre.snoc step) high)
    else derivedBalanceChargesCapNoPartials high pre

/-- The charges at an in-horizon end of a tail are at most the tail's observed charges. -/
theorem balanceChargesCapNoPartials_le_derived {x y : ForkedBeaconState preset} (high : Nat)
    (tail : Run config checks x y) (within : (getCurrentEpoch y.state).toNat ≤ high + 1) :
    balanceChargesCapNoPartials tail high ≤ derivedBalanceChargesCapNoPartials high tail := by
  cases tail with
  | nil => exact le_rfl
  | snoc pre step =>
    simp only [derivedBalanceChargesCapNoPartials, within, ite_true]
    exact le_max_right _ _

/-- A step keeps or raises the observed charges by headroom without the fall partials. -/
theorem derivedBalanceChargesCapNoPartials_le_snoc {x m n : ForkedBeaconState preset}
    (high : Nat) (pre : Run config checks x m) (step : Step config checks m n) :
    derivedBalanceChargesCapNoPartials high pre ≤
      derivedBalanceChargesCapNoPartials high (pre.snoc step) := by
  simp only [derivedBalanceChargesCapNoPartials]
  split
  · exact le_max_left _ _
  · exact le_rfl

/-- **The observed charges are at most any bound on every in-horizon prefix.** -/
theorem derivedBalanceChargesCapNoPartials_le_of_prefixes {x : ForkedBeaconState preset}
    (high B : Nat) :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      (getCurrentEpoch x.state).toNat ≤ high + 1 →
      (∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
        (rest : Run config checks u y), tail = pre.append rest →
          (getCurrentEpoch u.state).toNat ≤ high + 1 → balanceChargesCapNoPartials pre high ≤ B) →
      derivedBalanceChargesCapNoPartials high tail ≤ B
  | _, .nil, start, each => each .nil .nil rfl start
  | _, .snoc pre step, start, each => by
    have prior := derivedBalanceChargesCapNoPartials_le_of_prefixes high B pre start
      fun p r same within => each p (r.snoc step) (by rw [same]; rfl) within
    simp only [derivedBalanceChargesCapNoPartials]
    split
    · exact max_le prior (each (pre.snoc step) .nil rfl ‹_›)
    · exact prior

-- Keep the pricing inputs symbolic while composing the bounds, as `balanceChargesCap_le_row` does.
--
-- Specialize afterward to keep closed mainnet arithmetic out of the composition's conversion.
private theorem balanceChargesCapNoPartials_le_row
    {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (scored : ScoresAtMost 0 x) {T U R S : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (referenceKeys : (refKeys x.state).card ≤ R)
    (recentKeys : (recentRefKeys u.state).card ≤ S)
    (noSlashing : (newlySlashed x u).card = 0)
    (noRecentPartials : partialsOf u (recentRefKeys u.state) events = 0)
    (noHeadroom : headroomOf x u (recentRefKeys u.state) = 0)
    (noDeficit : deficitOf x u (recentRefKeys u.state) = 0)
    {n L : Nat} (epochs : epochAt u - epochAt x ≤ n) (leaks : tail.leakEpochs ≤ L)
    (F : Nat → Nat)
    (flagValue : ∀ K, F K =
      flagPenaltyPrice preset (K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T +
        (U - 1) * flagPenaltyPrice preset
          (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T) :
    balanceChargesCapNoPartials tail high ≤
      2 * leakPenaltySum preset config (F R)
        (R * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
      3 * (leakPenaltySum preset config (F S)
        (S * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
        S * StakeFall.windowTerm preset) := by
  have main := Run.balanceChargesCap_le_priced genesis history tail pq caps raised lookahead delay
    recovers short replayed scored positive floor uplift
  -- The fall partials leave the charge: they are the split's second term.
  have split := balanceChargesCap_eq_noPartials tail high
  have same : tailEvents tail high = events := by simp [tailEvents, replayed, Except.toOption]
  rw [same] at split
  have priced : ∀ K M : Nat, K ≤ M →
      keysPenaltyPrice tail K T U 0 ≤
        leakPenaltySum preset config (F M)
          (M * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L := by
    intro K M few
    have weight := Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat few
    have mono := tail.leakPenaltyPrice_mono 0
      (Nat.add_le_add_right (flagPenaltyPrice_mono (preset := preset) T weight)
        ((U - 1) * flagPenaltyPrice preset
          (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T)) weight
    have bounded := tail.leakPenaltyPrice_le (F M)
      (M * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 leaks
    have longer : leakPenaltySum preset config (F M)
        (M * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 (epochAt u - epochAt x) L ≤
      leakPenaltySum preset config (F M)
        (M * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L :=
      Finset.sum_le_sum_of_subset (Finset.range_mono epochs)
    rw [flagValue M] at bounded longer ⊢
    exact mono.trans (bounded.trans longer)
  have falls := priced _ _ referenceKeys
  have rises := priced _ _ recentKeys
  have windows := Nat.mul_le_mul_right (StakeFall.windowTerm preset) recentKeys
  simp only [noSlashing, noRecentPartials, noHeadroom, noDeficit, Nat.zero_mul,
    Nat.add_zero] at main
  -- Twice the fall partials leave both sides; what stays is the rest of the headline's price.
  omega

/-- **The tail's mainnet row bounds its charges by headroom without the fall partials.**

It is `Run.balanceChargesCap_le_mainnet` with no hypothesis on the fall partials.

They ride in the direct share's departure term instead (`coreMembershipLawPqJoint`).

`noDeficit` includes the sweep excess at `x` from Izar (`deficitOf`). -/
theorem Run.balanceChargesCapNoPartials_le_mainnet
    {g x u : ForkedBeaconState Preset.mainnet}
    (genesis : Genesis Config.mainnet checks g) (history : Run Config.mainnet checks g x)
    (tail : Run Config.mainnet checks x u) (pq : .pq ≤ x.fork)
    (short : (getCurrentEpoch u.state).toNat +
        (Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent Preset.mainnet)}
    (replayed : tail.balanceEvents high = .ok events)
    (scored : ScoresAtMost 0 x)
    (floor : ∀ {m : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x m)
      (rest : Run Config.mainnet checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal Config.mainnet m.state = .ok total →
        34000000 * 10 ^ 9 ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x m)
      (rest : Run Config.mainnet checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ 10 * set.orbit.data.size)
    (referenceKeys : (refKeys x.state).card ≤ 7168)
    (recentKeys : (recentRefKeys u.state).card ≤ 14336)
    (noSlashing : (newlySlashed x u).card = 0)
    (noRecentPartials : partialsOf u (recentRefKeys u.state) events = 0)
    (noHeadroom : headroomOf x u (recentRefKeys u.state) = 0)
    (noDeficit : deficitOf x u (recentRefKeys u.state) = 0)
    {n L : Nat} (epochs : epochAt u - epochAt x ≤ n) (leaks : tail.leakEpochs ≤ L) :
    balanceChargesCapNoPartials tail high ≤ tailChargesRowMainnet 10 n L :=
  balanceChargesCapNoPartials_le_row genesis history tail pq CapOrder.mainnet (fun _ => by decide)
    (by decide) (by decide) (by decide) short replayed scored (by decide) floor uplift
    referenceKeys recentKeys noSlashing noRecentPartials noHeadroom noDeficit
    epochs leaks (flagRowMainnet 10) (fun _ => rfl)

/-! ## The direct share with the fall partials inside the departure term, by headroom -/

/-- A tail's observed drift fits the budgets, the opening, the carry and its partial-free charges.

The balance charges are read by headroom, through `coreBalanceLawCap`.

Twice the queue entries at `x` due in the window pay the partials that `x` queued. -/
theorem derivedDrift_le_coreDriftJointCap {balance : ForkedBeaconState preset → Nat → Nat}
    -- The core balance law by headroom holds for the balance budget `balance`.
    (balances : CoreBalanceLawCap (config := config) checks balance)
    -- A shared run goes from `g` to `x`.
    {g x y : ForkedBeaconState preset} (shared : Run config checks g x)
    -- A tail goes from `x` to `y`, and the window ends at epoch `high + 1`.
    (tail : Run config checks x y) (high : Nat)
    -- The state `g` is a genesis state, and the preset orders its effective-balance caps.
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The ring window holds, and the configuration orders its churn constants.
    (ring : RingWindow preset) (order : ExitChurnOrder config)
    -- A full core and a full orbit at the Izar maximum fit `2 * 10^17` Gwei.
    (fits : RingStakeFits config preset)
    -- The increment is positive and within the upward band, and the delays fit the upgrade.
    (bands : preset.IncrementWithinUpwardBand) (delays : config.UpgradeDelayFits)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {horizon : Epoch}
    -- The registry of `x` leaves room up to the horizon, and the window ends by the horizon.
    (room : AnchorRegistryRoom preset x.state horizon) (inHorizon : high + 1 ≤ horizon.toNat)
    -- The registrations of the shared run are held by the owners of their keys.
    (possessed : shared.RegistrationsPossessed)
    -- No two keys of the shared run derive one legacy key at the upgrade to Izar.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- The state `x` is at Izar or later.
    (upgraded : PqInSharedPrefix x)
    -- The current epoch of `x` is at most `high + 1`.
    (start : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    -- The tail's drift is at most the membership budget and twice the due partials that `x` queued.
    derivedDrift high tail ≤
      coreMembershipBudgetPq (config := config) x high + 2 * dueQueuedPartials x high +
        -- Then the balance budget, the opening, twice the carry and the charges without partials.
        balance x high + openingRotation x + 2 * pinCarryExcess (config := config) x.state +
        derivedBalanceChargesCapNoPartials high tail := by
  refine derivedDrift_le_of_prefixes high start
    (fun pre => coreMembershipBudgetPq (config := config) x high + 2 * dueQueuedPartials x high +
      balance x high + openingRotation x + 2 * pinCarryExcess (config := config) x.state +
      derivedBalanceChargesCapNoPartials high pre)
    (fun pre step _ =>
      Nat.add_le_add_left (derivedBalanceChargesCapNoPartials_le_snoc high pre step) _)
    (fun pre _ within => ?_) tail
  -- The fall partials leave the balance charges and ride in the membership law's departure term.
  have split := stateDrift_le_coreMembershipDrift_add pre
  have member := coreMembershipLawPqJoint (config := config) shared pre high genesis caps raised
    ring order fits twoSlots possessed keys upgraded within
  have balanced := balances shared pre high genesis caps ring bands delays withdrawDelay twoSlots
    horizon room inHorizon possessed keys upgraded within
  have weights := balanceChargesCap_eq_noPartials pre high
  have charged := balanceChargesCapNoPartials_le_derived high pre within
  omega

/-- **Direct accountable safety with the fall partials inside the departure term, by headroom.**

It is `accountableDriftBoundPqJoint` with the charges read by headroom (`coreBalanceLawCap`).

Those partials ride in the departure term, with twice the entries at `x` due by `fin(b) + 1`. -/
theorem accountableDriftBoundPqJointCap {g x a b : ForkedBeaconState preset}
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
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    (Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * (coreMembershipBudgetPq (config := config) x
              b.state.finalizedCheckpoint.epoch.toNat +
            2 * dueQueuedPartials x b.state.finalizedCheckpoint.epoch.toNat +
            coreBalanceBudget x b.state.finalizedCheckpoint.epoch.toNat) +
          2 * openingRotation x + 4 * pinCarryExcess (config := config) x.state +
          2 * max (derivedBalanceChargesCapNoPartials b.state.finalizedCheckpoint.epoch.toNat left)
            (derivedBalanceChargesCapNoPartials b.state.finalizedCheckpoint.epoch.toNat right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  -- A collision of the prefix's legacy keys is the bound's last alternative.
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountable_safety shared left right parameters genesis (fun _ => upgraded) possessed
    enoughA enoughB ordered conflict with evidence | collision
  · rcases evidence with bound | hashes
    · -- The horizon `fin(b) + 1` does not overflow: `fin(b)` is at most `b`'s current epoch.
      have finLe := UInt64.le_iff_toNat_le.mp
        ((shared.append right).finalized_le_currentEpoch genesis.invariant)
      have notFar := getCurrentEpoch_succ_lt_farFuture twoSlots b.state
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      have inHorizon : b.state.finalizedCheckpoint.epoch.toNat + 1 ≤
          (b.state.finalizedCheckpoint.epoch + 1).toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      have onLeft := derivedDrift_le_coreDriftJointCap coreBalanceLawCap shared left _ genesis
        caps raised window order fits bands delays withdrawDelay twoSlots room inHorizon
          possessed keys upgraded
        start
      have onRight := derivedDrift_le_coreDriftJointCap coreBalanceLawCap shared right _ genesis
        caps raised window order fits bands delays withdrawDelay twoSlots room inHorizon
          possessed keys upgraded
        start
      have chargesLe := le_max_left
        (derivedBalanceChargesCapNoPartials b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedBalanceChargesCapNoPartials b.state.finalizedCheckpoint.epoch.toNat right)
      have chargesRe := le_max_right
        (derivedBalanceChargesCapNoPartials b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedBalanceChargesCapNoPartials b.state.finalizedCheckpoint.epoch.toNat right)
      exact .inl (.inl (by omega))
    · exact .inl (.inr hashes)
  · exact .inr collision

/-- The observed terms of the direct reading with the fall partials inside the departure term.

They are `directObservedPqJoint`'s, with the charges read by headroom.

They add four times the queue entries at `x` due by `high + 1`, an observed term at `x`. -/
noncomputable def directObservedPqJointCap (x : ForkedBeaconState preset) (high : Nat)
    {a b : ForkedBeaconState preset} (left : Run config checks x a)
    (right : Run config checks x b) : Nat :=
  4 * windowQueuedCoreExitStake x high + 2 * openingRotation x +
    4 * pinCarryExcess (config := config) x.state + 4 * openingDeficit x +
    4 * openingSweepExcess x +
    4 * dueQueuedPartials x high +
    2 * max (derivedBalanceChargesCapNoPartials high left)
      (derivedBalanceChargesCapNoPartials high right) +
    slashedRefStake x.state

/-- **The core total is at most three times the accountable stake and the direct charges.**

It is `accountable_share_direct_joint` with the charges read by headroom.

As there, the shared run can include pre-Izar blocks with attester slashings.

The specification's fork choice rejects such blocks during the EIP-8560 pause.

The W = 860 row bounds only its tail charge; its six opening observations at `x` stay. -/
theorem accountable_share_direct_jointCap {g x a b : ForkedBeaconState preset}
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
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          directChargesPq config preset (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat) +
          directObservedPqJointCap (config := config) x b.state.finalizedCheckpoint.epoch.toNat left
            right ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountableDriftBoundPqJointCap (config := config) (checks := checks) shared left right
    parameters genesis possessed
      caps raised window order fits bands delays withdrawDelay twoSlots room upgraded
    start enoughA enoughB ordered conflict with bound | collision
  · rcases bound with drift | hashes
    · refine .inl (.inl ?_)
      have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed.applied
        keys
      have totalLe := totalCore_le_refKeys upgraded unique core
      have early : g.fork < .pq := by rw [genesis.phase0]; decide
      -- The shared run is past Izar, so Electra's maximum is at most Izar's.
      have maxima := UInt64.le_iff_toNat_le.mp (raised (Nat.le_trans (by decide) upgraded))
      -- The entry bank is at most three maximal balances from genesis.
      have bank : coreEntryBankAt x ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        have pq : .pq ≤ x.fork := upgraded
        unfold coreEntryBankAt
        simp only [pq, ↓reduceDIte]
        exact (shared.coreEntryWithin caps genesis raised).le upgraded
      -- The core holds at most `CORE_SIZE` reference keys.
      have card := card_refKeys_le (config := config) upgraded
        (shared.attestingSetsSized_of_lt early)
      have cards := Nat.mul_le_mul_left (StakeFall.windowTerm preset) card
      unfold coreMembershipBudgetPq coreBalanceBudget at drift
      unfold directChargesPq directObservedPqJointCap
      set W := windowEpochs x b.state.finalizedCheckpoint.epoch.toNat
      have rates : W * (6 * pinExitChurn config preset + 4 * pinConsolidationChurn config preset) =
          6 * (W * pinExitChurn config preset) + 4 * (W * pinConsolidationChurn config preset) := by
        ring
      have pair : W * (pinExitChurn config preset + pinConsolidationChurn config preset) =
          W * pinExitChurn config preset + W * pinConsolidationChurn config preset := by ring
      omega
    · exact .inl (.inr hashes)
  · exact .inr collision


/-! ## The capped W = 860 row with the fall partials priced -/

/-- The labels of the mainnet row at a tail, over at most `n` epochs with no leak epoch.

They are `Run.balanceChargesCapNoPartials_le_mainnet`'s hypotheses with `L = 0`.

Observed at 0 at the end: the rises' partials, headroom and deficit, absent keys' headroom too.

From Izar the deficit includes the sweep excess at `x` (`deficitOf`), so that is 0 as well. -/
def TailRowLabelsMainnet {g x u : ForkedBeaconState Preset.mainnet}
    (_history : Run Config.mainnet checks g x) (tail : Run Config.mainnet checks x u)
    (high n : Nat) : Prop :=
  (getCurrentEpoch u.state).toNat + (Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat ∧
    ScoresAtMost 0 x ∧
    (∀ {m : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x m)
      (rest : Run Config.mainnet checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal Config.mainnet m.state = .ok total →
        34000000 * 10 ^ 9 ≤ total.toNat) ∧
    (∀ {m : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x m)
      (rest : Run Config.mainnet checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ 10 * set.orbit.data.size) ∧
    (refKeys x.state).card ≤ 7168 ∧ (recentRefKeys u.state).card ≤ 14336 ∧
    (newlySlashed x u).card = 0 ∧
    epochAt u - epochAt x ≤ n ∧ tail.leakEpochs = 0 ∧
    ∃ events, tail.balanceEvents high = .ok events ∧
      partialsOf u (recentRefKeys u.state) events = 0 ∧
      headroomOf x u (recentRefKeys u.state) = 0 ∧
      deficitOf x u (recentRefKeys u.state) = 0

/-- **Under the row's labels at each in-horizon prefix, a tail's partial-free charges fit the row.**

It is `Run.balanceChargesCapNoPartials_le_mainnet` at each prefix. -/
theorem derivedBalanceChargesCapNoPartials_le_mainnet {g x y : ForkedBeaconState Preset.mainnet}
    (genesis : Genesis Config.mainnet checks g) (history : Run Config.mainnet checks g x)
    (pq : .pq ≤ x.fork) (tail : Run Config.mainnet checks x y) (high n : Nat)
    (start : (getCurrentEpoch x.state).toNat ≤ high + 1)
    (labels : ∀ {u : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x u)
      (rest : Run Config.mainnet checks u y), tail = pre.append rest →
        (getCurrentEpoch u.state).toNat ≤ high + 1 → TailRowLabelsMainnet history pre high n) :
    derivedBalanceChargesCapNoPartials high tail ≤ tailChargesRowMainnet 10 n 0 := by
  refine derivedBalanceChargesCapNoPartials_le_of_prefixes high _ tail start ?_
  intro u pre rest split within
  obtain ⟨short, scored, floor, uplift, referenceKeys, recentKeys, noSlashing, epochs, noLeak,
    events, replayed, noRecentPartials, noHeadroom, noDeficit⟩ := labels pre rest split within
  exact Run.balanceChargesCapNoPartials_le_mainnet genesis history pre pq short replayed scored
    floor uplift referenceKeys recentKeys noSlashing noRecentPartials noHeadroom noDeficit epochs
    (Nat.le_of_eq noLeak)

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The W = 860 row with the fall partials priced: twice the row fits the room.**

Twice `tailChargesRowMainnet 10 860 0` is 453,053.178261880 ETH, within the room at W = 860.

`tailChargesRow_mainnet` and `fullPeriodRoom_mainnet` decide both sides. -/
theorem directShareJointCapRow_mainnet :
    2 * tailChargesRowMainnet 10 860 0 = 453053178261880 ∧
      10 * (2 * tailChargesRowMainnet 10 860 0) ≤
        3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.1 := by
  obtain ⟨-, exact, -, -, -, -⟩ := tailChargesRow_mainnet
  obtain ⟨room, -⟩ := fullPeriodRoom_mainnet
  refine ⟨exact, ?_⟩
  rw [exact]
  exact Nat.le_trans (by decide) room

/-- **The direct share by headroom, with the fall partials priced and the row's labels.**

Take the row's labels at every in-horizon prefix of both tails, over at most `n` epochs.

Twice the larger tail charge is then at most twice the row; the opening observations stay. -/
theorem directObservedPqJointCap_le_row {g x a b : ForkedBeaconState Preset.mainnet}
    (genesis : Genesis Config.mainnet checks g) (history : Run Config.mainnet checks g x)
    (pq : .pq ≤ x.fork) (left : Run Config.mainnet checks x a)
    (right : Run Config.mainnet checks x b) (high n : Nat)
    (start : (getCurrentEpoch x.state).toNat ≤ high + 1)
    (leftLabels : ∀ {u : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x u)
      (rest : Run Config.mainnet checks u a), left = pre.append rest →
        (getCurrentEpoch u.state).toNat ≤ high + 1 → TailRowLabelsMainnet history pre high n)
    (rightLabels : ∀ {u : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x u)
      (rest : Run Config.mainnet checks u b), right = pre.append rest →
        (getCurrentEpoch u.state).toNat ≤ high + 1 → TailRowLabelsMainnet history pre high n) :
    directObservedPqJointCap (config := Config.mainnet) x high left right ≤
      4 * windowQueuedCoreExitStake x high + 2 * openingRotation x +
        4 * pinCarryExcess (config := Config.mainnet) x.state + 4 * openingDeficit x +
    4 * openingSweepExcess x +
        4 * dueQueuedPartials x high + 2 * tailChargesRowMainnet 10 n 0 +
        slashedRefStake x.state := by
  have l := derivedBalanceChargesCapNoPartials_le_mainnet genesis history pq left high n start
    leftLabels
  have r := derivedBalanceChargesCapNoPartials_le_mainnet genesis history pq right high n start
    rightLabels
  have both := max_le l r
  unfold directObservedPqJointCap
  omega

end EthLib.Consensus.DirectSafety
