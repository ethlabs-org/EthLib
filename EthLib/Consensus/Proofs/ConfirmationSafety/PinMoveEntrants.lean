module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveMember
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCoreLedger
import EthLib.Consensus.Proofs.AccountableSafetyPq.CapRise
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinSlashCharge
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBridgeBound
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ActiveKeptPq
-- The private fact that a validator active in the window counts as active.
import all EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveOrbit

/-!
# What the validators that enter a core can move

The core updates of the window pay for each entrant from the budget `entryBudget`.

So the entrants are few, and their stake stays small.

`entrants_total` bounds the rises and the falls of all entrants of one branch.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety DirectSafety.Apriori.Internal StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-- **What the votes of any validators earn and miss, by a bound on their stake.** -/
theorem votes_total (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y)
    (short : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch state).toNat + 1)
    (S : Finset ℕ) (inside : ∀ j ∈ S, j < fin.validators.data.size)
    (active : S ⊆ pinWindowActive state fin) {E : ℕ}
    (staked : ∀ {k : ForkedBeaconState preset} (head : Run config checks ⟨.pq, fin⟩ k)
      (rest : Run config checks k y), run = head.append rest →
        getCurrentEpoch k.state < getCurrentEpoch y.state →
        ∑ j ∈ S, effectiveAt k j ≤ E) :
    ∑ j ∈ S, runSum (stepEarned j) run ≤
        (pinVoteMoves config (Nat.le_refl _) state fin (pinDepth state fin - 1) E).1 ∧
      ∑ j ∈ S, runSum (stepMissed j) run ≤
        (pinVoteMoves config (Nat.le_refl _) state fin (pinDepth state fin - 1) E).2 := by
  have call := setup.call
  have depth : pinDepth state fin - 1 =
      (getCurrentEpoch state).toNat + 1 - (getCurrentEpoch fin).toNat := by
    unfold pinDepth
    omega
  set U := pinTopScale config (Nat.le_refl _) state fin
  set floor := pinFloor config (Nat.le_refl _) state fin
  have one : 1 ≤ U := Nat.le_max_left _ _
  have votes := votes_run setup run S inside
    (b := (pinWindowActive state fin).sup (pinScore (Nat.le_refl _) fin))
    (E := E) (O := E) (T := max 1 floor) (U := U) (n := pinDepth state fin - 1) (by omega)
    (fun j member altair s found => by
      have own : s.toNat = pinScore (Nat.le_refl _) fin j := by simp [pinScore, found]
      rw [own]
      exact Finset.le_sup (f := pinScore (Nat.le_refl _) fin) (active member))
    (by omega) fun {k} head rest joined lt => by
      have ltNat := UInt64.lt_iff_toNat_lt.mp lt
      have early : (getCurrentEpoch k.state).toNat ≤ (getCurrentEpoch state).toNat := by omega
      refine ⟨staked head rest joined lt, fun total based => ?_, fun late set read =>
        .inr ⟨?_, fun seats =>
        uplift_le_topScale setup head early late (.inl rfl) read seats⟩⟩
      · exact Nat.max_le.mpr ⟨(active_le_total setup.bands.1 (Setup.pq head) based ∅ nofun).1,
          floor_le_total setup head early based⟩
      · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (staked head rest joined lt)
        split
        · exact eligibleWeight_le _ _
        · exact Nat.zero_le _
  obtain ⟨earned, missed⟩ := votes
  obtain ⟨rewards, penalties⟩ := flagPrice_le (preset := preset) E floor U one
  rw [rewards] at earned
  rw [penalties] at missed
  have ends : (getCurrentEpoch y.state).toNat - (getCurrentEpoch fin).toNat ≤
      pinDepth state fin - 1 := by omega
  exact ⟨earned.trans (Nat.mul_le_mul_right _ ends), missed.trans (Nat.mul_le_mul_right _ ends)⟩

/-- Each admitted validator has a price at an update, and the prices add up to the spend. -/
private theorem admitted_prices (pq : .pq ≤ Fork.pq) (updates : List (BeaconState preset .pq)) :
    ∃ price : ValidatorIndex → ℕ,
      ∑ v ∈ coreAdmittedSet config pq updates, price v ≤ coreAdmittedSum config pq updates ∧
      ∀ v ∈ coreAdmittedSet config pq updates, ∃ u ∈ updates,
        v ∈ updateWritten config pq u \ updateRead pq u ∧ price v = balanceAt u v.toNat := by
  classical
  induction updates with
  | nil => exact ⟨fun _ => 0, by simp [coreAdmittedSet], fun v member => by
      simp [coreAdmittedSet] at member⟩
  | cons u rest ih =>
    obtain ⟨price, small, named⟩ := ih
    set here := updateWritten config pq u \ updateRead pq u with hereEq
    refine ⟨fun v => if v ∈ here then balanceAt u v.toNat else price v, ?_, fun v member => ?_⟩
    · have union : coreAdmittedSet config pq (u :: rest) =
          here ∪ (coreAdmittedSet config pq rest \ here) := by
        rw [Finset.union_sdiff_self_eq_union]
        rfl
      rw [union, Finset.sum_union Finset.disjoint_sdiff]
      have first : ∑ v ∈ here, (if v ∈ here then balanceAt u v.toNat else price v) =
          coreAdmittedAt config pq u := by
        unfold coreAdmittedAt Models.stake
        exact Finset.sum_congr rfl fun v member => by
          rw [ite_eq_left member, effectiveBalanceNat_eq_balanceAt]
      have second : ∑ v ∈ coreAdmittedSet config pq rest \ here,
          (if v ∈ here then balanceAt u v.toNat else price v) ≤ coreAdmittedSum config pq rest := by
        rw [Finset.sum_congr rfl fun v member => ite_eq_right (Finset.mem_sdiff.mp member).2]
        exact (Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans small
      rw [first]
      simp only [coreAdmittedSum, List.map_cons, List.sum_cons] at second ⊢
      exact Nat.add_le_add_left second _
    · by_cases inside : v ∈ here
      · exact ⟨u, .head _, inside, ite_eq_left inside⟩
      · have later : v ∈ coreAdmittedSet config pq rest := by
          rcases Finset.mem_union.mp member with now | later
          · exact absurd now inside
          · exact later
        obtain ⟨w, listed, admitted, same⟩ := named v later
        exact ⟨w, .tail _ listed, admitted, (ite_eq_right inside).trans same⟩

/-- What an entrant shows at `fin`, and at the end of the slot that admits it. -/
private structure Entrant (config : Config) (checks : SignatureChecks)
    (state fin : BeaconState preset .pq) {x : BeaconState preset .pq}
    (part : Run config checks ⟨.pq, fin⟩ ⟨.pq, x⟩) (i price : ℕ) : Prop where
  active : i ∈ pinWindowActive state fin
  clean : ∃ v, fin.validators.data[i]? = some v ∧ v.slashed = false
  present : Present config ⟨.pq, fin⟩ i ((getCurrentEpoch state).toNat + 1)
  priced : ∃ (z : BeaconState preset .pq) (head : Run config checks ⟨.pq, fin⟩ ⟨.pq, z⟩)
    (rest : Run config checks ⟨.pq, z⟩ ⟨.pq, x⟩), part = head.append rest ∧
      price = effectiveAt ⟨.pq, z⟩ i

/-- Each core update that a run from `fin` makes before the call's epoch reads at most `churn`. -/
def LimitsWithin (config : Config) (checks : SignatureChecks) (state fin : BeaconState preset .pq)
    (churn : ℕ) : Prop :=
  ∀ ⦃x mid u : BeaconState preset .pq⦄ (run : Run config checks ⟨.pq, fin⟩ ⟨.pq, x⟩),
    Run.UpdateAt run mid u → Nonempty (Run config checks ⟨.pq, fin⟩ ⟨.pq, mid⟩) →
      (getCurrentEpoch mid).toNat + 1 ≤ (getCurrentEpoch state).toNat →
        coreEntryLimitAt config u ≤ churn

/-- The largest churn of the configuration bounds the churn of every update. -/
theorem limitsWithin_pinCoreChurn (setup : Setup history state) :
    LimitsWithin config checks state fin (pinCoreChurn config preset) := by
  rintro x mid u run ⟨slotRun, next, computed, -, -, epochOk, head, updated⟩ ⟨toMid⟩ -
  rw [pinCoreChurn_eq_coreEntryChurnCap]
  unfold coreEntryLimitAt
  split
  · rename_i limit read
    exact runCoreChurnWithin_of_run setup.caps (Nat.le_refl _) setup.genesis
      (fun _ => setup.order) (history.append toMid) u
      ⟨mid, slotRun, next, ⟨.nil⟩, Nat.le_add_right _ _, epochOk, head, updated⟩ limit read
  · exact Nat.zero_le _

/-- The entrants of a run from `fin`, with their prices.

`own` are validators that the caller prices in another way, so they are left out. -/
private theorem entrants (setup : Setup history state) {churn : ℕ}
    (limited : LimitsWithin config checks state fin churn) (own : Finset ValidatorIndex)
    {x : BeaconState preset .pq} (part : Run config checks ⟨.pq, fin⟩ ⟨.pq, x⟩)
    (early : (getCurrentEpoch x).toNat ≤ (getCurrentEpoch state).toNat) :
    ∃ (E : Finset ValidatorIndex) (price : ValidatorIndex → ℕ),
      (∀ v ∈ heldCoreSets x (Nat.le_refl _),
        v ∈ heldCoreSets fin (Nat.le_refl _) ∨ v ∈ own ∨ v ∈ E) ∧
      -- A member of the next core that is not in the previous one was admitted by an update.
      ((getCurrentEpoch fin).toNat + 2 ≤ (getCurrentEpoch x).toNat →
        ∀ v ∈ coreSetAt x (Nat.le_refl _) (getCurrentEpoch x + 1),
          v ∉ coreSetAt x (Nat.le_refl _) (getPreviousEpoch x) → v ∈ own ∨ v ∈ E) ∧
      (∀ v ∈ E, v ∉ own ∧ Entrant config checks state fin part v.toNat (price v)) ∧
      ∑ v ∈ E, price v ≤ entryBudget (Nat.le_refl _) fin (pinDepth state fin - 1) churn := by
  classical
  have positive := setup.positive
  have shallow := setup.shallow
  have seed := setup.seedReach
  have fx := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps part.chainSteps)
  dsimp only at fx
  obtain ⟨updates, ledger, -, -⟩ := Run.coreLedger_of_genesis setup.caps setup.window.lookahead
    setup.window.three (Nat.le_refl _) setup.genesis (fun _ => setup.order) history part
  obtain ⟨price, small, named⟩ := admitted_prices (config := config) (Nat.le_refl _) updates
  refine ⟨coreAdmittedSet config (Nat.le_refl _) updates \ own, price,
    fun v held => ?_, fun late v inNext outPrevious => ?_, fun v member => ?_, ?_⟩
  · by_cases old : v ∈ heldCoreSets fin (Nat.le_refl _)
    · exact .inl old
    by_cases mine : v ∈ own
    · exact .inr (.inl mine)
    refine .inr (.inr (Finset.mem_sdiff.mpr ⟨?_, mine⟩))
    rw [PinSlashCharge.heldCoreSets_eq_heldCores _ (by omega)] at held
    rcases ledger.covered v held with before | ⟨u, listed, admitted⟩
    · rw [← PinSlashCharge.heldCoreSets_eq_heldCores _ positive] at before
      exact absurd before old
    · exact mem_coreAdmittedSet listed admitted
  · by_cases mine : v ∈ own
    · exact .inl mine
    refine .inr (Finset.mem_sdiff.mpr ⟨?_, mine⟩)
    have length := ledger.length
    obtain ⟨n, count⟩ : ∃ n, updates.length = n + 2 := ⟨updates.length - 2, by omega⟩
    have one : n < updates.length := by omega
    have two : n + 1 < updates.length := by omega
    -- The last update but one reads the previous epoch's core, which `x` still holds.
    have first : updateRead (Nat.le_refl _) updates[n] =
        coreSetAt x (Nat.le_refl _) (getPreviousEpoch x) := by
      obtain ⟨mid, input, midEpoch, -⟩ := ledger.onRun n one
      obtain ⟨epochU, sets, -, -, ⟨toLast⟩⟩ := input.facts (Nat.le_refl _)
      have epochN := ledger.epochAt n one
      have midNat := congrArg UInt64.toNat midEpoch
      have previous := getPreviousEpoch_toNat x
      have same : getCurrentEpoch updates[n] + 1 = getPreviousEpoch x := UInt64.toNat_inj.mp (by
        have := (getCurrentEpoch x).toNat_lt
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        omega)
      rw [coreSetAt_kept setup.window (Nat.le_refl _) toLast (hi := (getCurrentEpoch x).toNat)
        (fun E low high => by omega) (Nat.le_refl _), ← same]
      exact heldCore_congr (sets _)
    have second : updateRead (Nat.le_refl _) updates[n + 1] =
        updateWritten config (Nat.le_refl _) updates[n] := by
      rw [ledger.readAt (n + 1) two]
      simp [chainRead, List.getElem?_eq_getElem one]
    have third : coreSetAt x (Nat.le_refl _) (getCurrentEpoch x + 1) =
        updateWritten config (Nat.le_refl _) updates[n + 1] := by
      rw [coreSetAt_eq_heldCore, ledger.lastNext, count]
      simp [chainRead, List.getElem?_eq_getElem two]
    rw [← first] at outPrevious
    rw [third] at inNext
    by_cases between : v ∈ updateWritten config (Nat.le_refl _) updates[n]
    · exact mem_coreAdmittedSet (List.getElem_mem one)
        (Finset.mem_sdiff.mpr ⟨between, outPrevious⟩)
    · exact mem_coreAdmittedSet (List.getElem_mem two)
        (Finset.mem_sdiff.mpr ⟨inNext, second ▸ between⟩)
  · obtain ⟨admitted, outside⟩ := Finset.mem_sdiff.mp member
    refine ⟨outside, ?_⟩
    obtain ⟨u, listed, here, priceEq⟩ := named v admitted
    obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp listed
    obtain ⟨mid, input, midEpoch, ⟨toMid⟩⟩ := ledger.onRun j bound
    have epochJ := ledger.epochAt j bound
    have length := ledger.length
    obtain ⟨epochU, -, activity, flags, -⟩ := input.facts (Nat.le_refl _)
    obtain ⟨after, head, rest, joined, -, moved⟩ := input.balanceAt_sub_eq (Nat.le_refl _)
    obtain ⟨_, _, _, _, _, _, _, updated⟩ := input
    have computed := EpochStage.action_cases.mp updated
    simp only [EpochStage.Edge, show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte]
      at computed
    obtain ⟨room, written⟩ := PinBridge.written_live setup.window.lookahead computed
    obtain ⟨w, read, live, clean, -⟩ := written v here
    have epochNat : (getCurrentEpoch updates[j] + 2).toNat =
        (getCurrentEpoch updates[j]).toNat + 2 := by
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt room]
    have midNat := congrArg UInt64.toNat midEpoch
    -- It is active two epochs after the update, and `fin` fixes that already.
    have atU : isActiveAt updates[j] (getCurrentEpoch updates[j] + 2) v.toNat = true :=
      isActiveAt_eq_true_iff.mpr ⟨w, read, live⟩
    rw [activity _ (by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, epochNat]; omega)] at atU
    have atFin : isActiveAt fin (getCurrentEpoch updates[j] + 2) v.toNat = true := by
      have kept := activeKept_of_chainSteps_of_pq toMid.chainSteps
        (show Fork.izar ≤ Fork.pq by decide) (getCurrentEpoch updates[j] + 2) (by
          rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, epochNat]
          dsimp only
          omega) v.toNat
      rw [← kept]
      exact atU
    have start : (getCurrentEpoch updates[j]).toNat + 1 ≤ (getCurrentEpoch x).toNat := by omega
    refine ⟨window_of_active setup (t := getCurrentEpoch updates[j] + 2) (by omega) (by omega)
      atFin, ?_, present_of_active setup (t := getCurrentEpoch updates[j] + 2) (by omega)
        (by omega) atFin, after, head, rest, joined, ?_⟩
    · obtain ⟨o, found, -⟩ := isActiveAt_eq_true_iff.mp atFin
      refine ⟨o, found, ?_⟩
      cases marked : o.slashed with
      | false => rfl
      | true =>
        obtain ⟨p, foundM, flagM⟩ := toMid.slashedPersistence v.toNat o found marked
        have foundM : mid.validators.data[v.toNat]? = some p := foundM
        have same := flags v.toNat
        simp [slashedFlagAt, read, clean, foundM, flagM] at same
    · have path := head.effectiveAt_sub_eq_keyEnd (Nat.le_refl _) v.toNat
      have same := moved v.toNat
      have base : (balanceAt fin v.toNat : ℤ) = effectiveAt ⟨.pq, fin⟩ v.toNat := rfl
      rw [priceEq]
      omega
  · refine (Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans (small.trans ?_)
    have popped := ledger.popped
    have length := ledger.length
    have limits : coreEntryLimitSum config updates ≤ updates.length * churn := by
      refine (List.sum_le_length_nsmul _ churn fun limit member => ?_).trans (by simp)
      obtain ⟨u, listed, rfl⟩ := List.mem_map.mp member
      obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp listed
      obtain ⟨mid, input, midEpoch, toMid⟩ := ledger.onRun j bound
      have midNat := congrArg UInt64.toNat midEpoch
      have epochJ := ledger.epochAt j bound
      exact limited part input toMid (by omega)
    unfold entryBudget
    have count : updates.length ≤ pinDepth state fin - 1 - 1 := by
      unfold pinDepth
      omega
    have churns := Nat.mul_le_mul_right churn count
    omega

/-- **All entrants of a branch, against `entrantMoves`.**

`part` is the closed run or a start of it, and it ends no later than the call's epoch.

Each entrant's rises are its share `up` and its shared credits.

Its falls are its share `down` and its slashing debits.

`fin` shows it unslashed, and it can't withdraw in the window.

`own` are validators that the caller prices in another way, and the outside terms skip `skip`. -/
theorem entrants_total (setup : Setup history state) (estimated : Estimated config state fin)
    -- Each core update of the window reads a churn of at most `churn`.
    {churn : ℕ} (limited : LimitsWithin config checks state fin churn)
    -- The outside terms skip only validators of `own`.
    {own skip : Finset ValidatorIndex} (skipped : skip ⊆ own)
    -- The window has at least two epoch ends.
    (several : 2 ≤ pinDepth state fin - 1) {m y : BeaconState preset .pq}
    -- A run from `fin` leads to `m`, and the next slot step ends an epoch at `y`.
    (pre : Run config checks ⟨.pq, fin⟩ ⟨.pq, m⟩)
    -- That step is a slot step.
    (ok : advanceSlotAcross config checks ⟨.pq, m⟩ = .ok ⟨.pq, y⟩)
    -- The run is at `m` no later than the call's epoch.
    (early : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch state).toNat)
    -- It ends at most one epoch after the call's.
    (short : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch state).toNat + 1)
    -- The step ends an epoch.
    (cross : getCurrentEpoch m < getCurrentEpoch y) {x : BeaconState preset .pq}
    -- The run passes `x`.
    (part : Run config checks ⟨.pq, fin⟩ ⟨.pq, x⟩) (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, y⟩)
    -- Its two parts join to the closed run.
    (split : pre.snoc (.slot ok) = part.append tail)
    -- `x` is no later than the call's epoch.
    (inWindow : (getCurrentEpoch x).toNat ≤ (getCurrentEpoch state).toNat) :
    -- There are entrants with shares.
    ∃ (E : Finset ValidatorIndex) (up down : ValidatorIndex → ℕ),
      -- They cover the cores of `x`, up to the cores of `fin` and `own`.
      (∀ v ∈ heldCoreSets x (Nat.le_refl _),
        v ∈ heldCoreSets fin (Nat.le_refl _) ∨ v ∈ own ∨ v ∈ E) ∧
      -- They cover each member that came back after the previous epoch.
      ((getCurrentEpoch fin).toNat + 2 ≤ (getCurrentEpoch x).toNat →
        ∀ v ∈ coreSetAt x (Nat.le_refl _) (getCurrentEpoch x + 1),
          v ∉ coreSetAt x (Nat.le_refl _) (getPreviousEpoch x) → v ∈ own ∨ v ∈ E) ∧
      -- Each is unslashed and present, and its shares cover its moves.
      (∀ v ∈ E, (∃ o, fin.validators.data[v.toNat]? = some o ∧ o.slashed = false) ∧
        Present config ⟨.pq, fin⟩ v.toNat ((getCurrentEpoch state).toNat + 1) ∧
        (pre.snoc (.slot ok)).keyEndRise v.toNat ≤
          up v + runSum (stepShared v.toNat) (pre.snoc (.slot ok)) ∧
        (pre.snoc (.slot ok)).keyEndFall v.toNat ≤
          down v + runSum (stepDebit v.toNat) (pre.snoc (.slot ok))) ∧
      -- The shares are within `entrantMoves`.
      ∑ v ∈ E, up v ≤
        (entrantMoves config (Nat.le_refl _) state fin (pinDepth state fin - 1) churn skip).1 ∧
      -- So are the falls.
      ∑ v ∈ E, down v ≤
        (entrantMoves config (Nat.le_refl _) state fin (pinDepth state fin - 1) churn skip).2 := by
  classical
  obtain ⟨E, price, cover, returns, facts, spend⟩ := entrants setup limited own part inWindow
  have shallow := setup.shallow
  have call := setup.call
  have depth : pinDepth state fin - 1 =
      (getCurrentEpoch state).toNat + 1 - (getCurrentEpoch fin).toNat := by
    unfold pinDepth
    omega
  set r := pre.snoc (Step.slot (checks := checks) ok)
  set ends := pinDepth state fin - 1
  set inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  set S := E.image UInt64.toNat with SEq
  have ofS : ∀ i ∈ S, ∃ v ∈ E, v.toNat = i := fun i member => Finset.mem_image.mp member
  have inside : ∀ i ∈ S, i < fin.validators.data.size := fun i member => by
    obtain ⟨v, listed, rfl⟩ := ofS i member
    obtain ⟨o, found, -⟩ := (facts v listed).2.clean
    exact (Array.getElem?_eq_some_iff.mp found).1
  have present : ∀ i ∈ S, Present config ⟨.pq, fin⟩ i (getCurrentEpoch y).toNat :=
    fun i member => by
      obtain ⟨v, listed, rfl⟩ := ofS i member
      obtain ⟨t, fixed, active, late⟩ := (facts v listed).2.present
      exact ⟨t, fixed, active, by omega⟩
  -- The gaps of each entrant are terms of `outsideRise` and `outsideFall`.
  set above : ℕ → ℕ := fun i => pinReachedBalance fin i - balanceAt fin i - preset.upwardBand
  set below : ℕ → ℕ := fun i => min (pinDueByCall state fin i +
    (balanceAt fin i - actualBalanceAt ⟨.pq, fin⟩ i - preset.downwardBand))
      (ends * capAt ⟨.pq, fin⟩ i)
  have outside : S ⊆ (pinWindowActive state fin).filter
      fun i => UInt64.ofNat i ∉ skip := fun i member => by
    obtain ⟨v, listed, rfl⟩ := ofS i member
    exact Finset.mem_filter.mpr ⟨(facts v listed).2.active, by
      rw [UInt64.ofNat_toNat]; exact fun inSkip => (facts v listed).1 (skipped inSkip)⟩
  have aboves : ∑ i ∈ S, above i ≤ outsideRise state fin skip :=
    Finset.sum_le_sum_of_subset outside
  have belows : ∑ i ∈ S, below i ≤ outsideFall state fin skip :=
    Finset.sum_le_sum_of_subset outside
  -- The entrants are few.
  have count : S.card ≤ entrantCount config (Nat.le_refl _) state fin ends churn := by
    rw [SEq, Finset.card_image_of_injective _ fun _ _ same => UInt64.toNat_inj.mp same]
    unfold entrantCount
    dsimp only
    set clean := (pinWindowActive state fin).filter fun i =>
      (fin.validators.data[i]?).any fun v => !v.slashed
    set low := pinLowBalance config (Nat.le_refl _) state fin
      (pinFloor config (Nat.le_refl _) state fin)
    have member : ∀ v ∈ E, v.toNat ∈ clean := fun v listed => by
      obtain ⟨-, active, ⟨o, found, unslashed⟩, -⟩ := facts v listed
      exact Finset.mem_filter.mpr ⟨active, by simp [found, unslashed]⟩
    have sized : ∀ F ⊆ E, F.card = (F.image UInt64.toNat).card := fun F _ =>
      (Finset.card_image_of_injective F (f := UInt64.toNat)
        fun _ _ same => UInt64.toNat_inj.mp same).symm
    have costs : ∀ v ∈ E, low v.toNat ≤ price v := fun v listed => by
      obtain ⟨-, -, ⟨o, found, unslashed⟩, here, z, head, rest, joined, priced⟩ := facts v listed
      have zEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
      dsimp only at zEpoch
      rw [priced]
      exact low_of_present setup head found unslashed here (by dsimp only; omega)
        (T := pinFloor config (Nat.le_refl _) state fin) fun {k} first _ lt total based =>
          floor_le_total setup first (by
            have := UInt64.lt_iff_toNat_lt.mp lt
            dsimp only at this
            omega) based
    refine Finset.le_inf' _ _ fun b _ => ?_
    split
    · rw [sized E (Finset.Subset.refl _)]
      refine Finset.card_le_card fun i listed => ?_
      obtain ⟨v, inE, rfl⟩ := Finset.mem_image.mp listed
      exact member v inE
    · -- The entrants with a small bound count one by one, and the budget pays for the others.
      rename_i some
      rw [← Finset.card_filter_add_card_filter_not (s := E) (fun v => low v.toNat < b)]
      refine Nat.add_le_add ?_ ?_
      · rw [sized _ (Finset.filter_subset _ _)]
        refine Finset.card_le_card fun i listed => ?_
        obtain ⟨v, inE, rfl⟩ := Finset.mem_image.mp listed
        obtain ⟨inE, small⟩ := Finset.mem_filter.mp inE
        exact Finset.mem_filter.mpr ⟨member v inE, small⟩
      · refine (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero some)).mpr (le_trans ?_ spend)
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine (Finset.sum_le_sum fun v listed => ?_).trans
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        obtain ⟨inE, large⟩ := Finset.mem_filter.mp listed
        exact (Nat.not_lt.mp large).trans (costs v inE)
  -- One entrant's own moves, at the largest balance.
  set one := pinVoteMoves config (Nat.le_refl _) state fin ends
    preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  have largest : ∀ {k : ForkedBeaconState preset} (_ : Run config checks ⟨.pq, fin⟩ k) (i : ℕ),
      effectiveAt k i ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := fun {k} head i => by
    unfold effectiveAt
    cases found : k.state.validators.data[i]? with
    | none => simp
    | some v =>
      have le := (history.append head).effectiveBalance_capped setup.genesis setup.caps
        (fun _ => setup.order) v (Array.mem_of_getElem? found)
      rw [capMaxAt_of_pq (Setup.pq head)] at le
      simpa using UInt64.le_iff_toNat_le.mp le
  have single : ∀ i ∈ S, runSum (stepEarned i) r ≤ one.1 ∧ runSum (stepMissed i) r ≤ one.2 :=
    fun i member => by
      have votes := votes_total setup r short {i} (by simpa using inside i member)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (outside member)).1)
        (E := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) fun head _ _ _ => by
          simpa using largest head i
      simpa only [Finset.sum_singleton] using votes
  -- The shared credits of the entrants.
  have shared : ∑ i ∈ S, runSum (stepShared i) r ≤
      pinPaid config (Nat.le_refl _) state fin ends +
        pinSlashingRise config (Nat.le_refl _) state fin ends + pinLandingMass state fin := by
    refine shared_total setup estimated pre ok early short S inside
      (fun i member {k} head rest v found => ?_) fun i member =>
        not_charged setup (present i member)
    have kEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
    dsimp only at kEpoch
    obtain ⟨w, read, later⟩ := (present i member).withdrawable setup.genesis history head
      (Nat.le_refl _) setup.delays setup.twoSlots kEpoch
    obtain rfl := Option.some.inj (found.symm.trans read)
    exact UInt64.lt_iff_toNat_lt.mp later
  have capped : ∀ i ∈ S, effectiveAt ⟨.pq, fin⟩ i ≤ capAt ⟨.pq, fin⟩ i :=
    fun i member => setup.effective_le_cap .nil (inside i member)
  -- The stake of the entrants stays within `entrantStake` at each state of the run.
  set largestPenalty := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
    (parameters preset .pq).MIN_SLASHING_PENALTY_QUOTIENT.toNat
  have stakeOf : ∀ v ∈ E, ∀ {k : ForkedBeaconState preset} (head : Run config checks ⟨.pq, fin⟩ k)
      (rest : Run config checks k ⟨.pq, y⟩), r = head.append rest →
      effectiveAt k v.toNat ≤ price v + (above v.toNat + below v.toNat) +
        runSum (stepShared v.toNat) r +
        (one.1 + one.2 + inc + preset.upwardBand + preset.downwardBand + largestPenalty) := by
    intro v listed k head rest joined
    have member : v.toNat ∈ S := Finset.mem_image_of_mem _ listed
    obtain ⟨-, active, ⟨o, found, clean⟩, here, z, first, last, joinedZ, priced⟩ := facts v listed
    have own := (single v.toNat member).1
    have missed := (single v.toNat member).2
    have reach := (effective_le_reached head (inside _ member)).1
    have earnedEq : ∀ {q : ForkedBeaconState preset} (run : Run config checks ⟨.pq, fin⟩ q),
        runSum (stepGain v.toNat) run ≤ runSum (stepEarned v.toNat) run := fun run =>
      runSum_le (stepGain v.toNat) (stepEarned v.toNat)
        (fun _ step => (stepEarned_eq v.toNat step).ge) run
    have gained := earnedEq head
    have parts := runSum_append (stepEarned v.toNat) head rest
    have sharedParts := runSum_append (stepShared v.toNat) head rest
    rw [← joined] at parts sharedParts
    -- The price is at least the first balance less what the entrant lost until then.
    have zEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps last.chainSteps)
    dsimp only at zEpoch
    obtain ⟨n, b, g1, l1, s1, q1, d1, t1, g', l', s', q', d', t', path, -, -, -, -, -, -, losses,
      -, -, debits, -⟩ := followed setup.genesis history first (Nat.le_refl _) setup.delays
        setup.twoSlots (inside _ member) here (by dsimp only; omega)
        (setup.within _ ⟨first⟩ (by dsimp only; omega))
    have low := (path.low setup.bands.1 (capped _ member)).2
    have lossParts := runSum_add (stepMissed v.toNat) (stepPaid v.toNat) (stepLoss v.toNat)
      (stepMissed_add_stepPaid v.toNat) first
    have paid := paid_le_due setup first (by dsimp only; omega) (setup.small (inside _ member))
    have whole : r = first.append (last.append tail) := by
      rw [split, joinedZ, Run.append_assoc]
    have missedParts := runSum_append (stepMissed v.toNat) first (last.append tail)
    rw [← whole] at missedParts
    have taken := (debit_unslashed setup first (by dsimp only; omega) found clean).1
    have debit : runSum (stepDebit v.toNat) first ≤ largestPenalty := by
      refine taken.trans ?_
      split
      · exact Nat.div_le_div_right (capAt_le_izar setup.genesis history setup.caps setup.order
          (show Fork.izar ≤ Fork.pq by decide) v.toNat)
      · exact Nat.zero_le _
    have balance : balanceAt fin v.toNat = effectiveAt ⟨.pq, fin⟩ v.toNat := rfl
    have cap := capped _ member
    have increment : inc = preset.EFFECTIVE_BALANCE_INCREMENT.toNat := rfl
    have most := setup.effective_le_cap head (inside _ member)
    have once : capAt ⟨.pq, fin⟩ v.toNat ≤ ends * capAt ⟨.pq, fin⟩ v.toNat :=
      Nat.le_mul_of_pos_left _ (by omega)
    simp only [above, below]
    rw [priced]
    omega
  have total : ∀ {k : ForkedBeaconState preset} (head : Run config checks ⟨.pq, fin⟩ k)
      (rest : Run config checks k ⟨.pq, y⟩), r = head.append rest →
      ∑ i ∈ S, effectiveAt k i ≤ entrantStake config (Nat.le_refl _) state fin ends churn skip := by
    intro k head rest joined
    have each := Finset.sum_le_sum fun v (listed : v ∈ E) => stakeOf v listed head rest joined
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at each
    rw [sum_toNat_image E (fun i => effectiveAt k i), sum_toNat_image E above,
      sum_toNat_image E below,
      sum_toNat_image E (fun i => runSum (stepShared i) r), ← SEq] at each
    have few : E.card ≤ entrantCount config (Nat.le_refl _) state fin ends churn := by
      rw [← Finset.card_image_of_injective E (f := UInt64.toNat)
        fun _ _ same => UInt64.toNat_inj.mp same]
      exact count
    have many := Nat.mul_le_mul_right (one.1 + one.2 + inc + preset.upwardBand +
      preset.downwardBand + largestPenalty) few
    have stake : entrantStake config (Nat.le_refl _) state fin ends churn skip =
        entryBudget (Nat.le_refl _) fin ends churn +
          pinPaid config (Nat.le_refl _) state fin ends +
          pinSlashingRise config (Nat.le_refl _) state fin ends + pinLandingMass state fin +
          outsideRise state fin skip +
          outsideFall state fin skip +
          entrantCount config (Nat.le_refl _) state fin ends churn * (one.1 + one.2 + inc +
            preset.upwardBand + preset.downwardBand + largestPenalty) := rfl
    rw [stake]
    simp only [Nat.mul_add] at many ⊢
    omega
  -- The votes of all entrants, at that stake.
  have votes : ∑ j ∈ S, runSum (stepEarned j) r ≤
        (pinVoteMoves config (Nat.le_refl _) state fin ends
          (entrantStake config (Nat.le_refl _) state fin ends churn skip)).1 ∧
      ∑ j ∈ S, runSum (stepMissed j) r ≤
        (pinVoteMoves config (Nat.le_refl _) state fin ends
          (entrantStake config (Nat.le_refl _) state fin ends churn skip)).2 :=
    votes_total setup r short S inside
      (fun i member => (Finset.mem_filter.mp (outside member)).1) fun head rest joined _ =>
      total head rest joined
  have moves : entrantMoves config (Nat.le_refl _) state fin ends churn skip =
      ((pinVoteMoves config (Nat.le_refl _) state fin ends
          (entrantStake config (Nat.le_refl _) state fin ends churn skip)).1 +
          entrantCount config (Nat.le_refl _) state fin ends churn *
            (ends * inc + preset.upwardBand) + outsideRise state fin skip,
        (pinVoteMoves config (Nat.le_refl _) state fin ends
          (entrantStake config (Nat.le_refl _) state fin ends churn skip)).2 +
          entrantCount config (Nat.le_refl _) state fin ends churn *
            (ends * inc + preset.downwardBand) + outsideFall state fin skip) := by
    unfold entrantMoves
    rw [ite_eq_right (by omega)]
  refine ⟨E, fun v => runSum (stepEarned v.toNat) r + (ends * inc + preset.upwardBand) +
      above v.toNat, fun v => runSum (stepMissed v.toNat) r + (ends * inc + preset.downwardBand) +
      below v.toNat, cover, returns, fun v listed => ?_, ?_, ?_⟩
  · have member : v.toNat ∈ S := Finset.mem_image_of_mem _ listed
    obtain ⟨rises, falls, most⟩ : r.keyEndRise v.toNat ≤
          (pinReachedBalance fin v.toNat - balanceAt fin v.toNat) +
            runSum (stepEarned v.toNat) r + runSum (stepShared v.toNat) r + ends * inc ∧
        r.keyEndFall v.toNat ≤
          (balanceAt fin v.toNat - actualBalanceAt ⟨.pq, fin⟩ v.toNat) +
            runSum (stepMissed v.toNat) r + pinDueByCall state fin v.toNat +
              runSum (stepDebit v.toNat) r + ends * inc ∧
        r.keyEndFall v.toNat ≤ ends * capAt ⟨.pq, fin⟩ v.toNat :=
      entrant_moves setup pre ok early short cross (inside _ member) (present _ member)
    simp only [above, below]
    exact ⟨(facts v listed).2.clean, (facts v listed).2.present, by omega, by omega⟩
  · refine (le_of_eq (sum_toNat_image E fun i =>
      runSum (stepEarned i) r + (ends * inc + preset.upwardBand) + above i)).trans ?_
    rw [moves, ← SEq]
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have many := Nat.mul_le_mul_right (ends * inc + preset.upwardBand) count
    have earned := votes.1
    simp only [Nat.mul_add] at many ⊢
    omega
  · refine (le_of_eq (sum_toNat_image E fun i =>
      runSum (stepMissed i) r + (ends * inc + preset.downwardBand) + below i)).trans ?_
    rw [moves, ← SEq]
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have many := Nat.mul_le_mul_right (ends * inc + preset.downwardBand) count
    have missed := votes.2
    simp only [Nat.mul_add] at many ⊢
    omega

end EthLib.Consensus.PinMove
