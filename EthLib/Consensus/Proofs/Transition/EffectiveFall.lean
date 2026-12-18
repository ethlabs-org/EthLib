module

public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.PartialWithdrawalQueue
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.InactivityLeakTrace
import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances
import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.IneligibleRewardsPq
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.Totality.UpgradePqRun
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import EthLib.Base.Proofs.Nat
import Batteries.Data.UInt

/-!
# The fall of an effective balance over the end of an epoch

A voter that is never slashed loses effective balance only at the end of an epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The fall that an update of effective balances allows -/

/-- How far an effective balance can fall when the update reads a balance of at least `low`. -/
private def fallGap (inc down effective low : ℕ) : ℕ :=
  if effective ≤ low + down then 0 else effective - (low - low % inc)

/-- The allowed fall shrinks as the balance read grows. -/
private theorem fallGap_anti (inc down effective : ℕ) {low high : ℕ} (le : low ≤ high) :
    fallGap inc down effective high ≤ fallGap inc down effective low := by
  have := rounded_mono inc le
  unfold fallGap
  split <;> split <;> omega

/-- Take a rise of the effective balance funded by the balance.

It keeps the fall from the old value within an allowed fall.

That is the fall allowed below the balance read before the rise. -/
private theorem fallGap_raise {inc down e1 e2 r bd b2 res : ℕ}
    (up : e1 ≤ e2) (fund : e2 + bd ≤ e1 + b2) (low : r ≤ bd)
    (fall : e2 ≤ res + fallGap inc down e2 b2) : e1 ≤ res + fallGap inc down e1 r := by
  have floorMono := rounded_mono inc (show r ≤ b2 by omega)
  have floorLe := Nat.sub_le b2 (b2 % inc)
  have floorR := Nat.sub_le r (r % inc)
  unfold fallGap at fall ⊢
  split at fall <;> split <;> omega

/-- Lowering the balance read by `c` raises the allowed fall by a bounded amount.

The rise is less than `c`, an increment and the downward band together. -/
private theorem fallGap_sub {inc : ℕ} (positive : 0 < inc) (down effective low c : ℕ) :
    fallGap inc down effective (low - c) ≤
      fallGap inc down effective low + c + inc + down - 1 := by
  have one := Nat.mod_lt (low - c) positive
  have two := Nat.mod_le low inc
  have three := rounded_mono inc (Nat.sub_le low c)
  have four := Nat.mod_add_div low inc
  have five := Nat.mod_add_div (low - c) inc
  -- The two rounded values differ by less than `c` plus an increment.
  have close : low - low % inc ≤ (low - c) - (low - c) % inc + c + inc - 1 := by
    have := Nat.mod_lt low positive
    omega
  unfold fallGap
  split <;> split <;> omega

/-- An update of one effective balance within its largest lowers it by at most the allowed fall.

The fall is read below the balance that the update reads. -/
private theorem updatedEffectiveBalance_fall {largest balance effective result : Gwei}
    (bands : preset.IncrementWithinUpwardBand) (capped : effective ≤ largest)
    (computed : updatedEffectiveBalance preset largest balance effective = .ok result) :
    effective.toNat ≤ result.toNat +
      fallGap preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand effective.toNat
        balance.toNat := by
  have cap := UInt64.le_iff_toNat_le.mp capped
  have increment := bands.1
  have band := bands.2
  rcases updatedEffectiveBalance_split computed with ⟨rfl, -, -⟩ | ⟨rfl, crossed⟩
  · exact Nat.le_add_right _ _
  · have value : (min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) largest).toNat =
        min (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
          largest.toNat := by
      rw [UInt64.toNat_min, toNat_rounded]
    rw [value]
    have remainder := Nat.mod_lt balance.toNat increment
    have remainderLe := Nat.mod_le balance.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    unfold fallGap
    generalize balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = r at *
    split <;> omega

/-! ## The epoch transition of a voter -/

/-- What a validator keeps when its effective balance may rise with its balance.

It keeps every other field and a rise bounded by its gain in balance.

It also keeps a value within its largest effective balance. -/
private def RaiseFunded {f : Fork} (j : ℕ) (s t : BeaconState preset f) : Prop :=
  ∀ v, s.validators.data[j]? = some v → ∃ w, t.validators.data[j]? = some w ∧
    w = { v with effectiveBalance := w.effectiveBalance } ∧
    (v.effectiveBalance.toNat ≤ (getMaxEffectiveBalance preset v).toNat →
      v.effectiveBalance.toNat ≤ w.effectiveBalance.toNat) ∧
    w.effectiveBalance.toNat ≤
      max v.effectiveBalance.toNat (getMaxEffectiveBalance preset v).toNat ∧
    w.effectiveBalance.toNat + actualBalanceAt ⟨f, s⟩ j ≤
      v.effectiveBalance.toNat + actualBalanceAt ⟨f, t⟩ j

/-- A step that keeps the validator and does not lower its balance funds every raise. -/
private theorem raiseFunded_of_view {f : Fork} {j : ℕ} {s t : BeaconState preset f}
    (view : t.validators.data[j]? = s.validators.data[j]?)
    (balance : actualBalanceAt ⟨f, s⟩ j ≤ actualBalanceAt ⟨f, t⟩ j) : RaiseFunded j s t :=
  fun v found => ⟨v, by rw [view]; exact found, rfl, fun _ => Nat.le_refl _,
    Nat.le_max_left _ _, by omega⟩

private theorem RaiseFunded.trans {f : Fork} {j : ℕ} {a b c : BeaconState preset f}
    (one : RaiseFunded j a b) (two : RaiseFunded j b c) : RaiseFunded j a c := by
  intro v found
  obtain ⟨u, atU, sameU, upU, capU, fundU⟩ := one v found
  obtain ⟨w, atW, sameW, upW, capW, fundW⟩ := two u atU
  have maxSame : getMaxEffectiveBalance preset u = getMaxEffectiveBalance preset v := by
    rw [sameU]; rfl
  rw [maxSame] at upW capW
  -- Within its largest value the effective balance stays there, so it only rises.
  refine ⟨w, atW, by rw [sameW, sameU], fun low => ?_, ?_, by omega⟩
  · have := upU low
    have : u.effectiveBalance.toNat ≤ (getMaxEffectiveBalance preset v).toNat := by omega
    have := upW this
    omega
  · omega

/-- A credit to a target funds every raise it makes. -/
private theorem raiseFunded_credit {f : Fork} {j : ℕ} {s u : BeaconState preset f}
    {target : ValidatorIndex} {amount : Gwei}
    (credit : increaseBalance s target amount = .ok u) : RaiseFunded j s u := by
  have validators := increaseBalance_validators credit
  have balance := actualBalanceAt_increaseBalance credit j
  exact raiseFunded_of_view (by rw [validators]) (by rw [balance]; omega)

/-- From Electra the pending consolidations are one pass over the queue.

From Electra that pass is followed by a write of the queue only. -/
private theorem pendingConsolidations_result {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingConsolidations s electra = .ok t) :
    ∃ result, passPendingConsolidations (getCurrentEpoch s + 1) s
        (s.pendingConsolidations electra).data.toList = .ok result ∧
      t.validators = result.1.validators ∧ t.balances = result.1.balances := by
  simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  rename_i next nextOk
  have added := liftAccessor_ok.mp nextOk
  rw [liftArith, mapError_ok_iff, Base.Uint64.addChecked_ok_iff] at added
  obtain rfl := UInt64.toNat_inj.mp (added.2.trans (Base.Uint64.toNat_add_of_lt added.1).symm)
  split at ok
  · cases ok
  rename_i result passed
  cases ok
  exact ⟨result, passed, rfl, rfl⟩

/-- A pass of the consolidations funds every raise of a validator that cannot yet leave.

Each consolidation from it finds it not yet withdrawable, so it is never a source that pays. -/
private theorem passConsolidations_raiseFunded {f : Fork} {next : Epoch} {j : ℕ} :
    ∀ {list : List PendingConsolidation} {s : BeaconState preset f} {result},
      passPendingConsolidations next s list = .ok result →
      (∀ c ∈ list, c.sourceIndex.toNat = j → ∀ w,
        s.validators.data[j]? = some w → next < w.withdrawableEpoch) →
      RaiseFunded j s result.1
  | [], _, _, computed, _ => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact raiseFunded_of_view rfl (Nat.le_refl _)
  | consolidation :: rest, s, result, computed, waiting => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source sourceOk
    have sourceRead := getValidator_eq_ok_iff.mp (liftAccessor_ok.mp sourceOk)
    have restWaiting : ∀ {t : BeaconState preset f},
        t.validators.data[j]?.map (·.withdrawableEpoch) =
          s.validators.data[j]?.map (·.withdrawableEpoch) →
        ∀ c ∈ rest, c.sourceIndex.toNat = j → ∀ w,
          t.validators.data[j]? = some w → next < w.withdrawableEpoch := by
      intro t same c member here w read
      cases atS : s.validators.data[j]? with
      | none => rw [read, atS] at same; cases same
      | some v =>
        rw [read, atS, Option.map_some, Option.map_some, Option.some.injEq] at same
        rw [same]
        exact waiting c (List.mem_cons_of_mem _ member) here v atS
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      have restStep := passConsolidations_raiseFunded recur (restWaiting rfl)
      exact restStep
    split at computed
    · cases computed
      exact raiseFunded_of_view rfl (Nat.le_refl _)
    rename_i notSlashed due
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    -- The source is not this validator, which still waits.
    have other : consolidation.sourceIndex.toNat ≠ j := by
      intro here
      have waits := waiting consolidation List.mem_cons_self here source
        (by rw [← here]; exact sourceRead)
      exact due waits
    have lower := liftAccessor_ok.mp loweredOk
    have firstStep : RaiseFunded j s lowered :=
      raiseFunded_of_view (by rw [decreaseBalance_validators lower])
        (by rw [actualBalanceAt_decreaseBalance lower j]; simp [other])
    have creditOk := liftAccessor_ok.mp raisedOk
    have creditView : raised.validators.data[j]?.map (·.withdrawableEpoch) =
        s.validators.data[j]?.map (·.withdrawableEpoch) := by
      rw [increaseBalance_validators creditOk, decreaseBalance_validators lower]
    split at computed
    · cases computed
    rename_i recur
    cases computed
    have creditStep := raiseFunded_credit (j := j) creditOk
    have restStep := passConsolidations_raiseFunded recur (restWaiting creditView)
    exact firstStep.trans (creditStep.trans restStep)

/-- A pass of the consolidations moves balances only, and keeps the registry. -/
private theorem passConsolidations_validators {f : Fork} {next : Epoch} :
    ∀ {list : List PendingConsolidation} {s : BeaconState preset f} {result},
      passPendingConsolidations next s list = .ok result → result.1.validators = s.validators
  | [], _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  | consolidation :: rest, s, result, computed => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      have kept := passConsolidations_validators recur
      exact kept
    split at computed
    · cases computed
      rfl
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    rw [passConsolidations_validators recur,
      increaseBalance_validators (liftAccessor_ok.mp raisedOk),
      decreaseBalance_validators (liftAccessor_ok.mp loweredOk)]

/-- Take an epoch transition from a registry within its limit.

Take a validator that exits after its epoch and is not slashed.

Its balance is within its largest effective balance.

Its effective balance falls by at most the fall allowed below its balance after the rewards pass.

Every later step of the transition up to the update keeps or raises that balance. -/
private theorem epoch_fall {f : Fork} {c t : BeaconState preset f}
    (within : c.RegistryWithinLimit) (bands : preset.IncrementWithinUpwardBand)
    (ok : processEpoch config checks c = .ok t) (holds : PendingConsolidationInvariant config c)
    (matched : BalancesMatch c) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : ℕ} {old : Validator} (found : c.validators.data[i]? = some old)
    (exits : getCurrentEpoch c < old.exitEpoch) (unslashed : old.slashed = false)
    (capped : old.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f old) :
    ∃ justified scored rewarded : BeaconState preset f,
      processJustificationAndFinalization c = .ok justified ∧
      EpochStage.Edge config checks .inactivity justified scored ∧
      processRewardsAndPenalties config scored = .ok rewarded ∧
      old.effectiveBalance.toNat ≤ effectiveAt ⟨f, t⟩ i +
        fallGap preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand
          old.effectiveBalance.toNat (actualBalanceAt ⟨f, rewarded⟩ i) := by
  obtain ⟨run⟩ := (processEpoch_trace ok).through_payments
  match run with
  | { justified, justifiedOk, scored, scoredOk, rewarded, rewardedOk,
      registered, registeredOk, slashed, slashedOk, reset, resetOk, deposited, depositedOk,
      consolidated, consolidatedOk, paid, paidOk, settled, settledOk := between, updated,
      updatedOk, laterOk := trace, .. } => ?_
  have justifiedEdge := EpochStage.action_cases.mp justifiedOk
  have scoredEdge := EpochStage.action_cases.mp scoredOk
  have rewardedEq : processRewardsAndPenalties config scored = .ok rewarded :=
    EpochStage.action_cases.mp rewardedOk
  have registeredEq : processRegistryUpdates config rewarded = .ok registered :=
    EpochStage.action_cases.mp registeredOk
  have slashedEq : processSlashings registered = .ok slashed :=
    EpochStage.action_cases.mp slashedOk
  have updatedEq : processEffectiveBalanceUpdates settled = .ok updated :=
    EpochStage.action_cases.mp updatedOk
  have justifiedEq : processJustificationAndFinalization c = .ok justified := justifiedEdge
  refine ⟨justified, scored, rewarded, justifiedEq, scoredEdge, rewardedEq, ?_⟩
  -- Justification, the scores and the rewards keep the registry and the slot.
  have justifiedSame := justifiedEdge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have scoredSame := scoredEdge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have rewardedFrame := processRewardsAndPenalties_frame rewardedEq
  have rewardedValidators : rewarded.validators = c.validators :=
    (congrArg BeaconState.validators rewardedFrame).trans (scoredSame.1.trans justifiedSame.1)
  have rewardedSlot : rewarded.slot = c.slot :=
    (congrArg BeaconState.slot rewardedFrame).trans
      (scoredSame.2.2.2.2.trans justifiedSame.2.2.2.2)
  -- The registry updates keep the validator, its flag and the balances.
  obtain ⟨registryKept, -⟩ := processRegistryUpdates_kept registeredEq
  have foundRewarded : rewarded.validators.data[i]? = some old := by
    rw [rewardedValidators]
    exact found
  obtain ⟨atRegistered, foundRegistered, sameRegistered⟩ :=
    registryKept i old foundRewarded
  have insideRegistered : i < registered.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp foundRegistered).1
  -- The slashings charge only slashed validators, and read a registry within its limit.
  have withinRegistered : registered.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit at within ⊢
    rw [(sameSizes_processRegistryUpdates registeredEq).1, rewardedValidators]
    exact within
  have slashedFrame := processSlashings_frame slashedEq
  have slashedBalance : slashed.balances.data[i]? = registered.balances.data[i]? := by
    have notDue : ∀ epoch, ¬ SlashingPenaltyDue preset epoch atRegistered := fun _ due => by
      have charged := due.1
      rw [sameRegistered.2.2.2, unslashed] at charged
      exact Bool.false_ne_true charged
    by_cases electra : .pectra ≤ f
    · obtain ⟨_, _, _, _, each⟩ :=
        processSlashings_balances_of_electra electra withinRegistered.indexable slashedEq
      obtain ⟨charged, atCharged, balanceEq⟩ := (each i).1 insideRegistered
      rw [foundRegistered, Option.some.injEq] at atCharged
      subst atCharged
      rw [balanceEq]
      simp [notDue]
    · obtain ⟨_, _, _, _, each⟩ :=
        processSlashings_balances_of_lt_electra (Nat.lt_of_not_le electra) slashedEq
      obtain ⟨charged, atCharged, balanceEq⟩ := (each i).1 insideRegistered
      rw [foundRegistered, Option.some.injEq] at atCharged
      subst atCharged
      rw [balanceEq]
      simp [notDue]
  have resetSame := (EpochStage.action_cases.mp resetOk).records
    ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  -- The deposits only raise balances.
  have insideReset : i < reset.validators.data.size := by
    rw [resetSame.1, congrArg BeaconState.validators slashedFrame]
    exact insideRegistered
  have depositedStep : ValidatorsKept reset deposited ∧ BalanceNotLowered i reset deposited ∧
      deposited.pendingConsolidations = reset.pendingConsolidations ∧
      deposited.slot = reset.slot := by
    have edge := EpochStage.action_cases.mp depositedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · obtain ⟨one, two, three⟩ := processPendingDepositsAtFork_balanceNotLowered edge insideReset
      exact ⟨one, two, three,
        (mutatorEpochFrameLaws.processPendingDepositsAtFork edge).toFrame.slot⟩
    · subst edge
      exact ⟨ValidatorsKept.refl _, BalanceNotLowered.refl i _, rfl, rfl⟩
  have depositedSlot : deposited.slot = c.slot :=
    depositedStep.2.2.2.trans <| resetSame.2.2.2.2.trans <|
      (congrArg BeaconState.slot slashedFrame).trans <|
      (frame_processRegistryUpdates registeredEq).slot.trans rewardedSlot
  -- The validator keeps its effective balance, flag and credentials up to the update.
  have consolidatedEdge := EpochStage.action_cases.mp consolidatedOk
  have settledSame : settled.validators = consolidated.validators ∧
      settled.balances = consolidated.balances := by
    have edge := EpochStage.action_cases.mp paidOk
    have later := sameBalancesRegistryScores_between between
    exact ⟨later.2.1.trans (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩),
      later.1.trans (edge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩)⟩
  have keptAll : ValidatorsKept rewarded deposited :=
    registryKept.trans <|
      (ValidatorsKept.of_eq (congrArg BeaconState.validators slashedFrame)).trans <|
      (ValidatorsKept.of_eq resetSame.1).trans depositedStep.1
  obtain ⟨kept, atKept, sameKept⟩ := keptAll i old foundRewarded
  have tailSame : t.validators = updated.validators := (EpochTrace.records (by decide) trace).1
  -- The stages up to the deposits keep the queue of consolidations, and each assigned exit.
  have queueSame : deposited.pendingConsolidations = c.pendingConsolidations :=
    depositedStep.2.2.1.trans <|
      ((EpochStage.action_cases.mp resetOk).samePendingQueue nofun).trans <|
      ((EpochStage.action_cases.mp slashedOk).samePendingQueue nofun).trans <|
      ((EpochStage.action_cases.mp registeredOk).samePendingQueue nofun).trans <|
      ((EpochStage.action_cases.mp rewardedOk).samePendingQueue nofun).trans <|
      (scoredEdge.samePendingQueue nofun).trans (justifiedEdge.samePendingQueue nofun)
  have finite : FiniteExitLifecycle c deposited :=
    justifiedEdge.finiteExitLifecycle.trans <| scoredEdge.finiteExitLifecycle.trans <|
      (EpochStage.action_cases.mp rewardedOk).finiteExitLifecycle.trans <|
      (EpochStage.action_cases.mp registeredOk).finiteExitLifecycle.trans <|
      (EpochStage.action_cases.mp slashedOk).finiteExitLifecycle.trans <|
      (EpochStage.action_cases.mp resetOk).finiteExitLifecycle.trans
        (EpochStage.action_cases.mp depositedOk).finiteExitLifecycle
  -- The consolidations do not take from the validator.
  -- The consolidations neither take from the validator nor raise it beyond what they credit it.
  have consolidatedPair : BalanceNotLowered i deposited consolidated ∧
      RaiseFunded i deposited consolidated ∧
      consolidated.validators = deposited.validators := by
    have edge := consolidatedEdge
    simp only [EpochStage.Edge] at edge
    split at edge
    · rename_i electra
      obtain ⟨result, passed, validators, balances⟩ := pendingConsolidations_result edge
      have waiting : ∀ cons ∈ (deposited.pendingConsolidations electra).data.toList,
          cons.sourceIndex.toNat = i → ∀ w, deposited.validators.data[i]? = some w →
            getCurrentEpoch deposited + 1 < w.withdrawableEpoch := by
        intro cons member same w read
        -- The invariant puts the source's exit after its activation, with the delay.
        have invariant : PendingConsolidationInvariant config deposited := by
          have one := justifiedEdge.pendingConsolidationInvariant holds
          have two := scoredEdge.pendingConsolidationInvariant one
          have three := (EpochStage.action_cases.mp rewardedOk).pendingConsolidationInvariant two
          have four := (EpochStage.action_cases.mp registeredOk).pendingConsolidationInvariant
            three
          have five := (EpochStage.action_cases.mp slashedOk).pendingConsolidationInvariant four
          have six := (EpochStage.action_cases.mp resetOk).pendingConsolidationInvariant five
          exact (EpochStage.action_cases.mp depositedOk).pendingConsolidationInvariant six
        obtain ⟨w', read', -, ordered, assigned⟩ := (invariant electra).2 cons member
        rw [same, read, Option.some.injEq] at read'
        subst w'
        rw [atKept, Option.some.injEq] at read
        subst w
        -- The source was already queued at the start, so its exit was assigned there.
        --
        -- Every stage keeps that exit, and the validator exits after the epoch.
        have memberC : cons ∈ (c.pendingConsolidations electra).data.toList := by
          rw [← queueSame]; exact member
        obtain ⟨v0, read0, -, -, assigned0⟩ := (holds electra).2 cons memberC
        rw [same, found, Option.some.injEq] at read0
        subst v0
        obtain ⟨later', atLater', life⟩ := finite.validators i old found assigned0
        rw [atKept, Option.some.injEq] at atLater'
        subst later'
        have exitSame := life.exitEpoch assigned0
        have exitLt := UInt64.lt_iff_toNat_lt.mp exits
        rw [← exitSame] at exitLt
        have depositedEpoch : getCurrentEpoch deposited = getCurrentEpoch c := by
          simp only [getCurrentEpoch, depositedSlot]
        rw [depositedEpoch]
        refine UInt64.lt_iff_toNat_lt.mpr ?_
        have bound := kept.exitEpoch.toNat_lt
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨fun earlier atEarlier => ?_, fun v found => ?_,
        validators.trans (passConsolidations_validators passed)⟩
      · obtain ⟨later, atLater, low⟩ :=
          passPendingConsolidations_balanceNotLowered_of_waiting passed waiting earlier atEarlier
        exact ⟨later, by rw [balances]; exact atLater, low⟩
      · obtain ⟨w, atW, rest⟩ := passConsolidations_raiseFunded passed waiting v found
        refine ⟨w, by rw [validators]; exact atW, ?_⟩
        simpa only [actualBalanceAt, balances] using rest
    · subst edge
      exact ⟨BalanceNotLowered.refl i _, raiseFunded_of_view rfl (Nat.le_refl _), rfl⟩
  have consolidatedStep := consolidatedPair.1
  obtain ⟨raisedKept, atConsolidated, sameRaised, -, -, fundRaised⟩ :=
    consolidatedPair.2.1 kept atKept
  have atSettled : settled.validators.data[i]? = some raisedKept := by
    rw [settledSame.1]
    exact atConsolidated
  -- The balance after the rewards reaches the update, no lower.
  have notLowered : BalanceNotLowered i rewarded settled :=
    (BalanceNotLowered.of_balances (processRegistryUpdates_balances registeredEq) i).trans <|
      BalanceNotLowered.trans (fun earlier atEarlier => ⟨earlier,
        by rw [slashedBalance]; exact atEarlier, UInt64.le_refl _⟩ :
          BalanceNotLowered i registered slashed) <|
      (BalanceNotLowered.of_balances resetSame.2.1 i).trans <| depositedStep.2.1.trans <|
      consolidatedStep.trans (BalanceNotLowered.of_balances settledSame.2 i)
  have notLoweredDeposited : BalanceNotLowered i rewarded deposited :=
    (BalanceNotLowered.of_balances (processRegistryUpdates_balances registeredEq) i).trans <|
      BalanceNotLowered.trans (fun earlier atEarlier => ⟨earlier,
        by rw [slashedBalance]; exact atEarlier, UInt64.le_refl _⟩ :
          BalanceNotLowered i registered slashed) <|
      (BalanceNotLowered.of_balances resetSame.2.1 i).trans depositedStep.2.1
  -- Every state of the transition has one balance for each validator.
  have settledMatch : BalancesMatch settled := by
    have scoredMatch : BalancesMatch scored := by
      unfold BalancesMatch at matched ⊢
      rw [scoredSame.1, scoredSame.2.1, justifiedSame.1, justifiedSame.2.1]
      exact matched
    have resetMatch : BalancesMatch reset := by
      have one := (frame_processSlashings slashedEq).balancesMatch <|
        (frame_processRegistryUpdates registeredEq).balancesMatch <|
        (frame_processRewardsAndPenalties rewardedEq).balancesMatch scoredMatch
      unfold BalancesMatch at one ⊢
      rw [resetSame.1, resetSame.2.1]
      exact one
    have depositedMatch : BalancesMatch deposited := by
      have edge := EpochStage.action_cases.mp depositedOk
      simp only [EpochStage.Edge] at edge
      split at edge
      · exact (mutatorEpochFrameLaws.processPendingDepositsAtFork edge).toFrame.balancesMatch
          resetMatch
      · subst edge; exact resetMatch
    have consolidatedMatch : BalancesMatch consolidated := by
      have edge := consolidatedEdge
      simp only [EpochStage.Edge] at edge
      split at edge
      · exact (frame_processPendingConsolidations edge).balancesMatch depositedMatch
      · subst edge; exact depositedMatch
    unfold BalancesMatch at consolidatedMatch ⊢
    rw [settledSame.1, settledSame.2]
    exact consolidatedMatch
  obtain ⟨settledBalance, owned⟩ : ∃ b, settled.balances.data[i]? = some b :=
    ⟨_, Array.getElem?_eq_getElem (by
      unfold BalancesMatch at settledMatch
      rw [settledMatch]
      exact (Array.getElem?_eq_some_iff.mp atSettled).1)⟩
  obtain ⟨cap, effective, capCases, -, atUpdated, effectiveOk⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq_cap updatedEq atSettled owned
  -- The consolidations move balances only, so the validator is the one kept before them.
  have raisedSame : raisedKept = kept := by
    rw [consolidatedPair.2.2, atKept, Option.some.injEq] at atConsolidated
    exact atConsolidated.symm
  have rise : old.effectiveBalance.toNat ≤ raisedKept.effectiveBalance.toNat := by
    rw [raisedSame, sameKept.2.1]
  have raisedCapped : raisedKept.effectiveBalance.toNat ≤
      (withdrawalMaxEffectiveBalance preset f raisedKept).toNat := by
    have credentials : raisedKept.withdrawalCredentials = old.withdrawalCredentials := by
      rw [sameRaised]; exact sameKept.2.2.1
    rw [withdrawalMaxEffectiveBalance_of_credentials credentials, raisedSame, sameKept.2.1]
    exact UInt64.le_iff_toNat_le.mp capped
  -- The cap of the update is the largest effective balance, or from PQ a frozen one.
  have sweepCapped : raisedKept.effectiveBalance ≤ cap := by
    rcases capCases with frozen | largestCap
    · rw [frozen]
      exact UInt64.le_refl _
    · rw [largestCap]
      exact UInt64.le_iff_toNat_le.mpr raisedCapped
  have fall := updatedEffectiveBalance_fall bands sweepCapped effectiveOk
  have effectiveT : effectiveAt ⟨f, t⟩ i = effective.toNat := by
    simp [effectiveAt, tailSame, atUpdated]
  have low : actualBalanceAt ⟨f, rewarded⟩ i ≤ settledBalance.toNat := by
    cases atRewarded : rewarded.balances.data[i]? with
    | none => simp [actualBalanceAt, atRewarded]
    | some earlier =>
      obtain ⟨later, atLater, le⟩ := notLowered earlier atRewarded
      rw [owned, Option.some.injEq] at atLater
      subst later
      simpa [actualBalanceAt, atRewarded] using UInt64.le_iff_toNat_le.mp le
  -- The balance after the rewards reaches the consolidations, no lower.
  have lowDeposited : actualBalanceAt ⟨f, rewarded⟩ i ≤ actualBalanceAt ⟨f, deposited⟩ i := by
    cases atRewarded : rewarded.balances.data[i]? with
    | none => simp [actualBalanceAt, atRewarded]
    | some earlier =>
      obtain ⟨later, atLater, le⟩ := notLoweredDeposited earlier atRewarded
      simpa [actualBalanceAt, atRewarded, atLater] using UInt64.le_iff_toNat_le.mp le
  have settledActual : actualBalanceAt ⟨f, consolidated⟩ i = settledBalance.toNat := by
    simp [actualBalanceAt, ← settledSame.2, owned]
  rw [sameKept.2.1, settledActual] at fundRaised
  rw [effectiveT]
  exact fallGap_raise rise fundRaised lowDeposited fall

/-- The effective balance that position `i` loses at a slot whose upgrades cross into Izar.

It is the read after the slot's own transition, less the read after the upgrades (always 0).

The upgrade to Izar rewrites the registry.

It is always 0 (`Run.mergeLoss_eq_zero_always`).

The rewrite keeps every effective balance, and the upgrade to PQ carries them.

It reads the slot's actual `advanceSlot` output, and is 0 at every other step. -/
noncomputable def Step.mergeLoss {u w : ForkedBeaconState preset}
    (step : Step config checks u w) (i : ℕ) : ℕ :=
  match step with
  | .slot _ =>
    if u.fork < .izar ∧ .izar ≤ w.fork then
      match advanceSlot config checks u.state with
      | .ok a => effectiveAt ⟨u.fork, a⟩ i - effectiveAt w i
      | .error _ => 0
    else 0
  | .block _ _ _ _ => 0

/-- The upgrade losses of position `i` over the steps of a run. -/
noncomputable def Run.mergeLoss {x y : ForkedBeaconState preset} :
    Run config checks x y → ℕ → ℕ
  | .nil, _ => 0
  | .snoc pre step, i => pre.mergeLoss i + step.mergeLoss i

theorem Run.mergeLoss_append {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (tail : Run config checks m y) (i : ℕ) :
    (pre.append tail).mergeLoss i = pre.mergeLoss i + tail.mergeLoss i := by
  induction tail with
  | nil => rfl
  | snoc _ step ih =>
    change (_ : Run config checks _ _).mergeLoss i + step.mergeLoss i = _
    rw [ih, Run.mergeLoss, Nat.add_assoc]

/-- The upgrade to Izar succeeds only with a nonzero `SLOTS_PER_EPOCH`: it divides the slot by it.
-/
private theorem slots_of_upgradeToIzar {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    preset.SLOTS_PER_EPOCH ≠ 0 := by
  intro zero
  simp [upgradeToIzar, liftAccessor, liftArith, divChecked, zero, bind, Except.bind,
    Except.mapError] at ok

/-- From a Heze state with no validator registration, the upgrade to Izar fails.

No validator is registered, so the draws of the upgrade have no candidate. -/
private theorem upgradeToIzar_ne_ok_of_empty {pre : BeaconState preset .hegota}
    (empty : (pre.validatorPqRegistrations (by decide)).data = #[])
    (post : BeaconState preset .izar) : upgradeToIzar config pre ≠ .ok post := fun ok => by
  refine upgradeToIzar_ne_ok_of_no_candidate (slots_of_upgradeToIzar ok) ?_ post ok
  intro m filtered i v _ registered
  have none : ∀ h, (m.validatorPqRegistrations h).data = #[] := by
    intro h
    apply Array.eq_empty_iff_forall_not_mem.mpr
    intro r member
    have old := removeUnfinalizedPqRegistrations_registrations filtered r member
    rw [empty] at old
    simp at old
  unfold pqRegisteredIndices getValidatorPqRegistrations at registered
  rw [none, Array.filter_empty] at registered
  exact absurd registered (by simp [Std.TreeSet.contains_emptyc])

/-- An upgrade into Heze starts with no validator registration. -/
private theorem upgradeNext_heze_empty {s : ForkedBeaconState preset}
    {next : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (ok : upgradeNext config checks s = .ok next) (heze : next.val.fork = .hegota) :
    ∀ h, (next.val.state.validatorPqRegistrations h).data = #[] := by
  obtain ⟨fork, state⟩ := s
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  all_goals first
    | (obtain ⟨_, upgraded, rfl⟩ := ok
       first
        | (obtain rfl := upgradeToHeze_ok_iff.mp upgraded; intro _; rfl)
        | (dsimp only at heze; exact absurd heze (by decide)))

/-- From a Heze state with no validator registration, no upgrades of a slot reach Izar. -/
private theorem processUpgrades_not_izar_of_empty {x t : ForkedBeaconState preset}
    (heze : x.fork = .hegota) (empty : ∀ h, (x.state.validatorPqRegistrations h).data = #[])
    (ok : processUpgrades config checks x = .ok t) : t.fork < .izar := by
  obtain ⟨fork, state⟩ := x
  dsimp only at heze empty
  subst heze
  rw [processUpgrades] at ok
  split at ok
  · obtain ⟨next, nextOk, -⟩ := bind_ok_iff.mp ok
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
    obtain ⟨_, upgraded, -⟩ := nextOk
    exact absurd upgraded (upgradeToIzar_ne_ok_of_empty (empty _) _)
  · cases ok
    exact (by decide : Fork.hegota < Fork.izar)

/-- Upgrades from before Heze never reach Izar in one slot.

They pass through the upgrade to Heze, which starts with no registration. -/
theorem processUpgrades_not_izar_of_lt {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (early : s.fork < .hegota) :
    t.fork < .izar := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    by_cases heze : next.val.fork = .hegota
    · exact processUpgrades_not_izar_of_empty heze (upgradeNext_heze_empty nextOk heze) rest
    · by_cases late : Fork.izar ≤ next.val.fork
      · -- Only the upgrade from Heze reaches Izar, and only the one from Izar reaches PQ.
        by_cases pq : Fork.pq ≤ next.val.fork
        · obtain ⟨_, _, start, -⟩ := upgradeNext_toPq nextOk pq
          rw [start] at early
          exact absurd early (by decide : ¬ Fork.izar < Fork.hegota)
        · have izar : next.val.fork = .izar := by
            revert late pq
            generalize next.val.fork = f
            cases f <;> decide
          obtain ⟨_, _, start, -⟩ := upgradeNext_toIzar nextOk izar
          rw [start] at early
          exact absurd early (by decide : ¬ Fork.hegota < Fork.hegota)
      · have below : next.val.fork < .hegota := by
          revert heze late
          generalize next.val.fork = f
          cases f <;> decide
        exact ih next rest below
  | case2 s notDue =>
    cases ok
    exact Nat.lt_trans early (by decide)

/-- Upgrades from before Heze never reach PQ in one slot (`processUpgrades_not_izar_of_lt`). -/
theorem processUpgrades_not_pq_of_lt {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (early : s.fork < .hegota) : t.fork < .pq :=
  Nat.lt_trans (processUpgrades_not_izar_of_lt ok early) (by decide)

/-- A step that reaches Izar from before Izar starts at Heze.

From an earlier fork its upgrades run the upgrade to Heze first, which leaves no registration.

The upgrade to Izar then has no candidate and fails (`processUpgrades_not_izar_of_lt`). -/
theorem Step.hegota_le_of_izar {u w : ForkedBeaconState preset} (step : Step config checks u w)
    (early : u.fork < .izar) (izar : .izar ≤ w.fork) : .hegota ≤ u.fork := by
  cases step with
  | block engine signed due ok => exact absurd izar (Nat.not_le_of_lt early)
  | slot ok =>
    obtain ⟨advanced, _, upgrades⟩ := bind_ok_iff.mp ok
    refine Nat.le_of_not_lt fun before => ?_
    exact absurd izar (Nat.not_le_of_lt
      (processUpgrades_not_izar_of_lt (s := ⟨u.fork, advanced⟩) upgrades before))

/-- A step that reaches PQ from before PQ starts at Heze or Izar (`Step.hegota_le_of_izar`). -/
theorem Step.hegota_le_of_pq {u w : ForkedBeaconState preset} (step : Step config checks u w)
    (_early : u.fork < .pq) (pq : .pq ≤ w.fork) : .hegota ≤ u.fork := by
  by_cases izar : .izar ≤ u.fork
  · exact Nat.le_trans (by decide) izar
  · exact step.hegota_le_of_izar (Nat.lt_of_not_le izar) (Nat.le_trans (by decide) pq)

/-- From Izar the upgrades of a slot keep each effective balance: the upgrade to PQ carries them. -/
theorem processUpgrades_effectiveAt_of_izar {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (izar : s.fork = .izar) (i : Nat) :
    effectiveAt t i = effectiveAt s i := by
  obtain ⟨fork, state⟩ := s
  dsimp only at izar
  subst izar
  rw [processUpgrades] at ok
  split at ok
  · obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have later : Fork.izar < next.val.fork := next.property
    have pq : Fork.pq ≤ next.val.fork := by
      revert later
      generalize next.val.fork = f
      cases f <;> decide
    rw [processUpgrades_eq_of_pq pq rest]
    obtain ⟨_, upgraded, start, reached, upgradedOk⟩ := upgradeNext_toPq nextOk pq
    cases start
    rw [reached]
    simp [effectiveAt, (upgradeToPq_carry upgradedOk).1]
  · cases ok
    rfl

/-- From Heze, the upgrades of a slot keep every effective balance.

The upgrade to Izar keeps them, and the upgrade to PQ carries them. -/
theorem processUpgrades_effectiveAt_of_heze {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (heze : s.fork = .hegota) (i : Nat) :
    effectiveAt t i = effectiveAt s i := by
  obtain ⟨fork, state⟩ := s
  dsimp only at heze
  subst heze
  rw [processUpgrades] at ok
  split at ok
  · obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
    obtain ⟨_, upgraded, rfl⟩ := nextOk
    rw [processUpgrades_effectiveAt_of_izar rest rfl i]
    exact upgradeToIzar_effectiveBalance upgraded i
  · cases ok
    rfl

/-- No step loses effective balance at upgrades that cross into Izar.

A crossing starts at Heze, and the upgrades to Izar and to PQ keep every effective balance.

From an earlier fork the upgrade to Heze leaves no registration, so the upgrade to Izar fails. -/
theorem Step.mergeLoss_eq_zero {u w : ForkedBeaconState preset} (step : Step config checks u w)
    (i : ℕ) : step.mergeLoss i = 0 := by
  have heze : u.fork < .izar → .izar ≤ w.fork → u.fork = .hegota := fun early izar => by
    have low := step.hegota_le_of_izar early izar
    revert low early
    generalize u.fork = f
    cases f <;> decide
  cases step with
  | block engine signed due ok => rfl
  | slot ok =>
    simp only [Step.mergeLoss]
    split
    · rename_i crossed
      split
      · rename_i advanced advancedOk
        obtain ⟨next, nextAdvanced, upgraded⟩ := bind_ok_iff.mp ok
        rw [advancedOk] at nextAdvanced
        cases nextAdvanced
        rw [processUpgrades_effectiveAt_of_heze upgraded (heze crossed.1 crossed.2) i,
          Nat.sub_self]
      · rfl
    · rfl

/-- A run that ends before PQ has no upgrade loss. -/
theorem Run.mergeLoss_eq_zero {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (early : y.fork < .pq) (i : ℕ) : run.mergeLoss i = 0 := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    simp only [Run.mergeLoss, ih (Nat.lt_of_le_of_lt step.chainStep.fork_le early),
      step.mergeLoss_eq_zero, Nat.add_zero]

/-- A run that starts at PQ has no upgrade loss. -/
theorem Run.mergeLoss_eq_zero_of_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (_late : .pq ≤ x.fork) (i : ℕ) : run.mergeLoss i = 0 := by
  induction run with
  | nil => rfl
  | snoc pre step ih => simp only [Run.mergeLoss, ih, step.mergeLoss_eq_zero, Nat.add_zero]

/-- A run that keeps its fork has no upgrade loss. -/
theorem Run.mergeLoss_eq_zero_of_fork_eq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (same : x.fork = y.fork) (i : ℕ) : run.mergeLoss i = 0 := by
  by_cases early : y.fork < .pq
  · exact run.mergeLoss_eq_zero early i
  · exact run.mergeLoss_eq_zero_of_pq (same ▸ Nat.le_of_not_lt early) i

/-- No run loses effective balance at its upgrades. -/
theorem Run.mergeLoss_eq_zero_always {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (i : ℕ) : run.mergeLoss i = 0 := by
  induction run with
  | nil => rfl
  | snoc pre step ih => simp only [Run.mergeLoss, ih, step.mergeLoss_eq_zero, Nat.add_zero]

/-- Take a validator that exits after an epoch and is not slashed, in a bounded registry.

A slot that ends that epoch lowers its effective balance by at most one fall.

That fall is the one allowed below its balance after the rewards pass.

The upgrades after the transition keep the effective balance of a validator that was activated. -/
private theorem crossing_fall {z z' : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok z') (within : z.state.RegistryWithinLimit)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (bands : preset.IncrementWithinUpwardBand)
    (holds : PendingConsolidationInvariant config z.state) (matched : BalancesMatch z.state)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : ℕ} {old : Validator} (found : z.state.validators.data[i]? = some old)
    (exits : getCurrentEpoch z.state < old.exitEpoch)
    -- Before PQ the upgrades read whether it was activated.
    (activated : z.fork < .pq → old.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (unslashed : old.slashed = false)
    (capped : old.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset z.fork old) :
    ∃ cached justified scored rewarded : BeaconState preset z.fork,
      processSlot z.state = .ok cached ∧
      processJustificationAndFinalization cached = .ok justified ∧
      EpochStage.Edge config checks .inactivity justified scored ∧
      processRewardsAndPenalties config scored = .ok rewarded ∧
      old.effectiveBalance.toNat ≤ effectiveAt z' i +
        (Step.slot ok : Step config checks z z').mergeLoss i +
        fallGap preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand
          old.effectiveBalance.toNat (actualBalanceAt ⟨z.fork, rewarded⟩ i) := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advancedOk
  have slotAfter : z'.state.slot = run.next := by
    rw [processUpgrades_slot upgraded, advancedEq]
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, epochedOk⟩ | ⟨inside, _⟩ := epochIfLast_cases run.epochedOk
  swap
  · have same := nextSlot_epoch_of_inside run.next_toNat inside
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slotAfter] at next
    omega
  -- The slot runs the epoch transition from the cached state, which keeps the registry.
  have cachedSame : run.cached.validators = z.state.validators ∧
      run.cached.balances = z.state.balances ∧ run.cached.slot = z.state.slot ∧
      run.cached.pendingConsolidations = z.state.pendingConsolidations := by
    rw [cachedEq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have cachedHolds : PendingConsolidationInvariant config run.cached := by
    rw [cachedEq]; exact holds
  have cachedMatch : BalancesMatch run.cached := by
    rw [cachedEq]; exact matched
  have cachedFound : run.cached.validators.data[i]? = some old := by
    rw [cachedSame.1]; exact found
  have cachedExits : getCurrentEpoch run.cached < old.exitEpoch := by
    rw [cachedEq]; exact exits
  have cachedWithin : run.cached.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit at within ⊢
    rw [cachedSame.1]
    exact within
  obtain ⟨justified, scored, rewarded, justifiedOk, scoredOk, rewardedOk, fall⟩ :=
    epoch_fall cachedWithin bands epochedOk cachedHolds cachedMatch delay cachedFound
      cachedExits unslashed capped
  refine ⟨run.cached, justified, scored, rewarded, run.cachedOk, justifiedOk, scoredOk,
    rewardedOk, ?_⟩
  -- Before Izar the slot keeps the activation.
  --
  -- Before Izar the upgrades keep the effective balance unless they cross into Izar.
  --
  -- When they cross into Izar, the upgrade loss (`mergeLoss`, always 0) is charged.
  --
  -- From Izar the only upgrade is the one to PQ, which carries the registry.
  have upgradedLe : effectiveAt ⟨z.fork, advanced⟩ i ≤
      effectiveAt z' i + (Step.slot ok : Step config checks z z').mergeLoss i := by
    by_cases early : z.fork < .izar
    · by_cases crossed : Fork.izar ≤ z'.fork
      · simp only [Step.mergeLoss, early, crossed, and_self, ↓reduceIte, advancedOk]
        omega
      obtain ⟨a, aRead, life⟩ :=
        (registryLifecycle_advanceSlot (Nat.lt_trans early (by decide)) advancedOk).validators i
          old found
      rw [balanceDrift_upgrades_active upgraded i a aRead
        (by
          rw [life.activationEpoch (activated (Nat.lt_trans early (by decide)))]
          exact activated (Nat.lt_trans early (by decide)))]
      exact Nat.le_add_right _ _
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_right _ _)
    by_cases izarEq : z.fork = .izar
    · exact (processUpgrades_effectiveAt_of_izar upgraded izarEq i).symm
    · have pq : .pq ≤ z.fork := by
        have late := Nat.le_of_not_lt early
        revert izarEq late
        generalize z.fork = f
        cases f <;> decide
      rw [processUpgrades_eq_of_pq (forked := ⟨z.fork, advanced⟩) pq upgraded]
  rw [advancedEq] at upgradedLe
  -- The slot's result is its epoch transition's output, read by `fall`.
  have epoched : effectiveAt ⟨z.fork, run.result⟩ i = effectiveAt ⟨z.fork, run.epoched⟩ i := rfl
  omega

/-! ## The floor of a balance under the withdrawals of a block -/

/-- The state that the withdrawals of a block start from.

From Gloas the payload of the parent runs first, then the header. -/
private def withdrawalState {f : Fork} (before : BeaconState preset f)
    (block : BeaconBlock preset f) : Except TransitionError (BeaconState preset f) := do
  let parented ← (if gloas : .glamsterdam ≤ f then
      processParentExecutionPayload config checks before gloas block.body else pure before)
  processBlockHeader parented block

/-- The read of the queued partial withdrawals of a payload, from Electra.

It gives what they pay and how many entries of the queue they read.

From Gloas they follow the queued builder withdrawals, and an empty parent reads nothing. -/
def queueRead {f : Fork} (s : BeaconState preset f) (electra : .pectra ≤ f) :
    Except TransitionError (Array Withdrawal × ℕ) :=
  if gloas : .glamsterdam ≤ f then
    if isParentBlockFull s gloas then do
      let (builders, index, _) ← getBuilderWithdrawals s gloas
        (s.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[]
      let (partials, _, count) ← getPendingPartialWithdrawals s electra index builders
      pure (partials, count)
    else pure (#[], 0)
  else do
    let (partials, _, count) ← getPendingPartialWithdrawals s electra
      (s.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[]
    pure (partials, count)

/-- What the queued partial withdrawals of a payload pay a validator. -/
def queuePaidAt {f : Fork} (s : BeaconState preset f) (electra : .pectra ≤ f)
    (v : ValidatorIndex) : ℕ :=
  (((queueRead s electra).map fun read => withdrawnFrom read.1 v).toOption).getD 0

/-- What the queued partial withdrawals of a payload pay a validator, at any fork.

Before Electra there is no queue, so they pay nothing. -/
def queuePaidOf {f : Fork} (s : BeaconState preset f) (v : ValidatorIndex) : ℕ :=
  if electra : .pectra ≤ f then queuePaidAt s electra v else 0

/-- The queued partial withdrawals of a payload pay a validator only above the activation balance.

They pay only a validator whose effective balance is at least that balance.

The withdrawals before them must pay it nothing. -/
private theorem partials_floor {f : Fork} {s : BeaconState preset f} {electra : .pectra ≤ f}
    {start : WithdrawalIndex} {prior partials : Array Withdrawal} {next : WithdrawalIndex}
    {count : ℕ}
    (computed : getPendingPartialWithdrawals s electra start prior = .ok (partials, next, count))
    {v : ValidatorIndex} {val : Validator} (clear : withdrawnFrom prior v = 0)
    (found : s.validators.data[v.toNat]? = some val)
    {balance : Gwei} (read : s.balances.data[v.toNat]? = some balance)
    (paid : 0 < withdrawnFrom partials v) :
    withdrawnFrom partials v + preset.MIN_ACTIVATION_BALANCE.toNat ≤ balance.toNat ∧
      preset.MIN_ACTIVATION_BALANCE ≤ val.effectiveBalance := by
  have pays := getPendingPartialWithdrawals_pays computed
  have prefixes : ∀ j ≤ partials.size, withdrawnFrom (partials.extract 0 j) v = 0 ∨
      (withdrawnFrom (partials.extract 0 j) v + preset.MIN_ACTIVATION_BALANCE.toNat ≤
        balance.toNat ∧ preset.MIN_ACTIVATION_BALANCE ≤ val.effectiveBalance) := by
    intro j
    induction j with
    | zero => intro _; left; simp [withdrawnFrom]
    | succ j ih =>
      intro small
      have earlier := ih (by omega)
      rw [Array.extract_succ_right (by omega) (by omega), withdrawnFrom_push]
      split
      · rename_i named
        obtain ⟨pending, -, validator, left, -, index, validatorOk, leftOk, eligible, amount⟩ :=
          pays j (by omega)
        rw [named] at index
        rw [← index] at validatorOk leftOk
        rw [getValidator_eq_ok_iff, found, Option.some.injEq] at validatorOk
        subst validator
        obtain ⟨balance', read', sum⟩ := getBalanceAfterWithdrawals_ok leftOk
        rw [read, Option.some.injEq] at read'
        subst balance'
        simp only [withdrawnFrom_append, clear, Nat.zero_add] at sum
        simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at eligible
        have amountLe :
            partials[j].amount.toNat ≤ left.toNat - preset.MIN_ACTIVATION_BALANCE.toNat := by
          rw [amount, UInt64.toNat_min,
            UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt eligible.2)]
          exact Nat.min_le_left _ _
        have above := UInt64.lt_iff_toNat_lt.mp eligible.2
        right
        exact ⟨by omega, eligible.1.2⟩
      · simpa using earlier
  rcases prefixes partials.size (Nat.le_refl _) with zero | holds
  · rw [Array.extract_eq_self_of_le (Nat.le_refl _)] at zero
    omega
  · rw [Array.extract_eq_self_of_le (Nat.le_refl _)] at holds
    exact holds

/-- An index that names no builder is paid nothing by either builder list of a payload.

Those are the queued builder withdrawals and the sweep of builders. -/
private theorem builders_unflagged_zero {f : Fork} {s : BeaconState preset f}
    {gloas : .glamsterdam ≤ f} {start start' : WithdrawalIndex}
    {prior prior' builders swept : Array Withdrawal} {next next' : WithdrawalIndex} {c c' : ℕ}
    (buildersOk : getBuilderWithdrawals s gloas start prior = .ok (builders, next, c))
    (sweptOk : getBuildersSweepWithdrawals s gloas start' prior' = .ok (swept, next', c'))
    {v : ValidatorIndex} (unflagged : isBuilderIndex v = false) :
    withdrawnFrom builders v = 0 ∧ withdrawnFrom swept v = 0 := by
  refine ⟨withdrawnFrom_eq_zero fun w member same => ?_,
    withdrawnFrom_eq_zero fun w member same => ?_⟩
  · obtain ⟨pending, -, named, -, -⟩ := getBuilderWithdrawals_pays buildersOk w member
    have flag := isBuilderIndex_convertBuilderIndexToValidatorIndex pending.builderIndex
    rw [← named, same, unflagged] at flag
    exact Bool.false_ne_true flag
  · obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
    obtain ⟨index, -, -, named, -⟩ := getBuildersSweepWithdrawals_pays sweptOk k inside
    have flag := isBuilderIndex_convertBuilderIndexToValidatorIndex index
    rw [← named, same, unflagged] at flag
    exact Bool.false_ne_true flag

/-- Take a validator that cannot withdraw in full, in a registry within its limit.

Take an amount `L` within its effective balance or within its largest effective balance.

The withdrawals of a payload leave it at least the smaller of its balance and `L`.

From that, subtract what the queued partial withdrawals pay it.

The sweep pays only what lies above the largest effective balance, which is then its own. -/
private theorem withdrawals_floor {f : Fork} {s t : BeaconState preset f}
    {capella : .shapella ≤ f} {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    (within : s.RegistryWithinLimit)
    (computed : processWithdrawals s capella payload = .ok t)
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    (later : getCurrentEpoch s < val.withdrawableEpoch) (L : ℕ)
    (limit : L ≤ val.effectiveBalance.toNat ∨
      L ≤ (withdrawalMaxEffectiveBalance preset f val).toNat) :
    min (actualBalanceAt ⟨f, s⟩ v.toNat) L ≤
      actualBalanceAt ⟨f, t⟩ v.toNat +
        min (queuePaidOf s v)
          -- That amount is capped at `L` above the activation balance.
          (L - preset.MIN_ACTIVATION_BALANCE.toNat) := by
  -- From Gloas an empty parent pays no withdrawals.
  by_cases skipped : ∃ gloas : .glamsterdam ≤ f, isParentBlockFull s gloas = false
  · obtain ⟨gloas, empty⟩ := skipped
    rw [processWithdrawals_of_parentEmpty payload gloas empty, Except.ok.injEq] at computed
    subst computed
    exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
  have full : ∀ gloas : .glamsterdam ≤ f, isParentBlockFull s gloas = true := fun gloas => by
    cases parent : isParentBlockFull s gloas
    · exact absurd ⟨gloas, parent⟩ skipped
    · rfl
  obtain ⟨expected, expectedOk⟩ : ∃ expected, getExpectedWithdrawals s capella = .ok expected := by
    by_cases gloas : .glamsterdam ≤ f
    · obtain ⟨expected, expectedOk, -, -⟩ := processWithdrawals_recorded gloas (full gloas) computed
      exact ⟨expected, expectedOk⟩
    · obtain ⟨expected, expectedOk, -, -⟩ :=
        processWithdrawals_expected (Nat.lt_of_not_le gloas) computed
      exact ⟨expected, expectedOk⟩
  obtain ⟨builders, partials, buildersSweep, sweep, index1, index2, index3, index4, count1,
    count2, count3, count4, split, -, buildersOk, buildersEmpty, partialsOk, partialsEmpty,
    buildersSweepOk,
    buildersSweepEmpty, sweepOk⟩ := getExpectedWithdrawals_parts expectedOk
  -- The read of the queue is the part of the expected withdrawals that follows the builders.
  have paidEq : queuePaidOf s v = withdrawnFrom partials v := by
    by_cases electra : .pectra ≤ f
    swap
    · obtain ⟨rfl, -⟩ := partialsEmpty (Nat.lt_of_not_le electra)
      simp [queuePaidOf, electra, withdrawnFrom]
    simp only [queuePaidOf, electra, ↓reduceDIte]
    have readOk : queueRead s electra = .ok (partials, count2) := by
      unfold queueRead
      by_cases gloas : .glamsterdam ≤ f
      · simp only [gloas, ↓reduceDIte, full gloas, ↓reduceIte, buildersOk gloas,
          partialsOk electra, bind, Except.bind, pure, Except.pure]
      · obtain ⟨rfl, rfl⟩ := buildersEmpty (Nat.lt_of_not_le gloas)
        simp only [gloas, ↓reduceDIte, partialsOk electra, bind, Except.bind, pure, Except.pure]
    simp only [queuePaidAt, readOk, Except.map, Except.toOption, Option.getD_some]
  rw [paidEq]
  -- From Gloas an index that names a builder keeps its balance.
  by_cases flagged : .glamsterdam ≤ f ∧ isBuilderIndex v = true
  · obtain ⟨gloas, flag⟩ := flagged
    obtain ⟨found', foundOk, appliedOk, -⟩ :=
      processWithdrawals_recorded gloas (full gloas) computed
    obtain ⟨applied, applyOk, balances, -⟩ := applyExpectedWithdrawals_balances appliedOk
    unfold applyWithdrawals at applyOk
    rw [← Array.foldlM_toList] at applyOk
    have same : actualBalanceAt ⟨f, t⟩ v.toNat = actualBalanceAt ⟨f, s⟩ v.toNat := by
      -- A withdrawal for that index debits the builder, and any other names another index.
      simp only [actualBalanceAt, balances, applyWithdrawals_unnamed (index := v.toNat) _ _ _
        applyOk fun _ _ named => ⟨gloas, UInt64.toNat_inj.mp named ▸ flag⟩]
    rw [same]
    exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
  have named : f < .glamsterdam ∨ isBuilderIndex v = false := by
    by_cases gloas : .glamsterdam ≤ f
    · exact .inr (by simpa [gloas] using flagged)
    · exact .inl (Nat.lt_of_not_le gloas)
  have zeros : withdrawnFrom builders v = 0 ∧ withdrawnFrom buildersSweep v = 0 := by
    by_cases gloas : .glamsterdam ≤ f
    · exact builders_unflagged_zero (buildersOk gloas) (buildersSweepOk gloas)
        (by simpa [gloas] using flagged)
    · obtain ⟨rfl, -⟩ := buildersEmpty (Nat.lt_of_not_le gloas)
      obtain ⟨rfl, -⟩ := buildersSweepEmpty (Nat.lt_of_not_le gloas)
      simp [withdrawnFrom]
  cases read : s.balances.data[v.toNat]? with
  | none => simp [actualBalanceAt, read]
  | some balance =>
    obtain ⟨bounded, lowered⟩ :=
      processWithdrawals_balance_of_notBuilder computed expectedOk full named read
    have after : actualBalanceAt ⟨f, t⟩ v.toNat =
        balance.toNat - withdrawnFrom expected.withdrawals v := by
      simp only [actualBalanceAt]
      cases h : t.balances.data[v.toNat]? <;> rw [h] at lowered <;> simp_all
    have before : actualBalanceAt ⟨f, s⟩ v.toNat = balance.toNat := by
      simp [actualBalanceAt, read]
    rw [after, before]
    rw [split] at bounded ⊢
    simp only [withdrawnFrom_append, zeros.1, zeros.2, Nat.zero_add, Nat.add_zero] at bounded ⊢
    by_cases swept : ∃ k, ∃ inside : k < sweep.size, sweep[k].validatorIndex = v
    · -- The sweep pays the validator its excess, down to its largest effective balance.
      --
      -- Here, that largest effective balance is its effective balance.
      obtain ⟨k, inside, named⟩ := swept
      obtain ⟨pays, distinct⟩ := getValidatorsSweepWithdrawals_pays within sweepOk
      obtain ⟨validator, left, validatorOk, leftOk, kind⟩ := pays k inside
      have total := withdrawnFrom_split distinct inside
      rw [named] at validatorOk leftOk total
      rw [getValidator_eq_ok_iff, found, Option.some.injEq] at validatorOk
      subst validator
      obtain ⟨balance', read', sum⟩ := getBalanceAfterWithdrawals_ok leftOk
      rw [read, Option.some.injEq] at read'
      subst balance'
      simp only [withdrawnFrom_append, zeros.1, zeros.2, Nat.zero_add, Nat.add_zero] at sum
      rcases kind with ⟨full, -⟩ | ⟨-, cap, sweepCap, -, capped, excess, amount⟩
      · simp only [isFullyWithdrawableValidator, Bool.and_eq_true, decide_eq_true_eq] at full
        exact absurd full.1.2 (UInt64.not_le.mpr later)
      · -- The sweep takes what lies above its cap, which is its effective balance.
        rw [amount, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt excess)] at total
        have above := UInt64.lt_iff_toNat_lt.mp excess
        have capLe : L ≤ cap.toNat := by
          rcases limit with low | low
          · rwa [← capped]
          · have same : cap = sweepMaxEffectiveBalance preset f val := sweepCap
            rwa [same]
        omega
    · -- Otherwise only the queued partial withdrawals pay it.
      have zero : withdrawnFrom sweep v = 0 := withdrawnFrom_eq_zero fun w member same => by
        obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
        exact swept ⟨k, inside, same⟩
      rw [zero] at bounded ⊢
      by_cases positive : 0 < withdrawnFrom partials v
      · by_cases electra : .pectra ≤ f
        swap
        · obtain ⟨rfl, -⟩ := partialsEmpty (Nat.lt_of_not_le electra)
          simp [withdrawnFrom] at positive
        obtain ⟨floor, effective⟩ :=
          partials_floor (partialsOk electra) zeros.1 found read positive
        have := UInt64.le_iff_toNat_le.mp effective
        omega
      · omega

/-- The execution part of a block keeps the withdrawals' floor.

The registry it starts from must be within its limit. -/
theorem processBlockExecution_floor {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {body : BeaconBlockBody preset f}
    {bellatrix : .bellatrix ≤ f} (within : s.RegistryWithinLimit)
    (computed : processBlockExecution config checks engine s body bellatrix = .ok t)
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    (later : getCurrentEpoch s < val.withdrawableEpoch) (L : ℕ)
    (limit : L ≤ val.effectiveBalance.toNat ∨
      L ≤ (withdrawalMaxEffectiveBalance preset f val).toNat) :
    min (actualBalanceAt ⟨f, s⟩ v.toNat) L ≤
      actualBalanceAt ⟨f, t⟩ v.toNat +
        min (queuePaidOf s v) (L - preset.MIN_ACTIVATION_BALANCE.toNat) := by
  obtain ⟨run, rfl⟩ := processBlockExecution_ok computed
  -- Before Capella no withdrawals run.
  have floor : min (actualBalanceAt ⟨f, s⟩ v.toNat) L ≤
      actualBalanceAt ⟨f, run.withdrawn⟩ v.toNat +
        min (queuePaidOf s v) (L - preset.MIN_ACTIVATION_BALANCE.toNat) := by
    by_cases capella : .shapella ≤ f
    · exact withdrawals_floor within (run.withdrawnOk capella) found later L limit
    · rw [run.withdrawnBefore (Nat.lt_of_not_le capella)]
      omega
  -- The fields written after the withdrawals keep the balances.
  simpa [actualBalanceAt] using floor

/-! ## The sync aggregate of a block -/

/-- A member index that a key reads names the validator that holds that key. -/
private theorem validatorIndexOfPubkey_key {f : Fork} {s : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {member : ValidatorIndex}
    (computed : validatorIndexOfPubkey s key = .ok member) {index : Nat} {validator : Validator}
    (found : s.validators.data[index]? = some validator) (named : member.toNat = index) :
    validator.pubkey = key := by
  unfold validatorIndexOfPubkey at computed
  split at computed
  · rename_i position located
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff] at computed
    obtain ⟨there, keyed⟩ := Array.findIdx?_eq_some_iff_getElem.mp located
    rw [(Uint64.ofNatChecked_ok_iff.mp computed).2] at named
    subst named
    rw [Array.getElem?_eq_getElem there, Option.some.injEq] at found
    subst found
    exact beq_iff_eq.mp keyed.1
  · cases computed

/-- Members read from a committee's keys name a validator at most as often as its key appears. -/
private theorem members_count_le {f : Fork} {s : BeaconState preset f} {index : Nat}
    {validator : Validator} (found : s.validators.data[index]? = some validator) :
    ∀ {keys : List Cryptography.Bls.BLSPubkey} {members : List ValidatorIndex},
      keys.mapM (validatorIndexOfPubkey s) = .ok members →
      (members.filter (·.toNat = index)).length ≤
        (keys.filter fun key => validator.pubkey == key).length
  | [], members, computed => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | key :: keys, members, computed => by
    simp only [List.mapM_cons, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨member, memberOk, rest, restOk, rfl⟩ := computed
    have tail := members_count_le found restOk
    simp only [List.filter_cons]
    by_cases named : member.toNat = index
    · have keyed := validatorIndexOfPubkey_key memberOk found named
      subst keyed
      simp only [named, decide_true, ↓reduceIte, beq_self_eq_true, List.length_cons]
      omega
    · by_cases keyed : (validator.pubkey == key) = true <;> simp [named, keyed] <;> omega

/-- Applying the sync rewards and penalties lowers a balance by at most one reward per member.

Only the members that name its position count. -/
private theorem syncFold_floor {j : Nat} {reward proposerReward : Nat} {chosen : ValidatorIndex} :
    ∀ (members : List (ValidatorIndex × Bool)) (balance : Nat),
      balance ≤ members.foldl (fun balance member =>
          if member.2 then balance + (if member.1.toNat = j then reward else 0) +
            (if chosen.toNat = j then proposerReward else 0)
          else if member.1.toNat = j then balance - reward else balance) balance +
        (members.filter (·.1.toNat = j)).length * reward
  | [], balance => by simp
  | member :: members, balance => by
    rw [List.foldl_cons, List.filter_cons]
    have rest := syncFold_floor (j := j) (reward := reward) (proposerReward := proposerReward)
      (chosen := chosen) members (if member.2 then
      balance + (if member.1.toNat = j then reward else 0) +
        (if chosen.toNat = j then proposerReward else 0)
      else if member.1.toNat = j then balance - reward else balance)
    by_cases named : member.1.toNat = j <;> by_cases signed : member.2 <;>
      simp only [named, signed, ↓reduceIte, decide_true, decide_false, List.length_cons,
        Bool.false_eq_true] at rest ⊢ <;>
      first
      | (rw [Nat.add_mul, Nat.one_mul]; omega)
      | omega

/-- From Altair, the sync aggregate lowers the balance of a validator by a bounded amount.

That amount is at most the participant reward for each of its seats in the current committee. -/
private theorem syncAggregate_floor {f : Fork} {s t : BeaconState preset f}
    {altair : .altair ≤ f ∧ f < .izar} {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks s altair aggregate = .ok t)
    {index : Nat} {validator : Validator} (found : s.validators.data[index]? = some validator) :
    ∃ reward : Gwei, syncParticipantReward s = .ok reward ∧
      actualBalanceAt ⟨f, s⟩ index ≤ actualBalanceAt ⟨f, t⟩ index +
        ((s.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          validator.pubkey == key).length * reward.toNat := by
  obtain ⟨reward, proposerReward, members, chosen, rewardOk, -, membersOk, -, balances⟩ :=
    processSyncAggregate_balance computed
  refine ⟨reward, rewardOk, ?_⟩
  cases atIndex : s.balances.data[index]? with
  | none => simp [actualBalanceAt, atIndex]
  | some earlier =>
    obtain ⟨final, atFinal, value⟩ := balances index earlier atIndex
    simp only [actualBalanceAt, atIndex, atFinal, Option.map_some, Option.getD_some, value]
    refine (syncFold_floor (j := index) (reward := reward.toNat)
      (proposerReward := proposerReward.toNat) (chosen := chosen)
      (members.zip aggregate.syncCommitteeBits.bits.toArray).toList earlier.toNat).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    have onList : (s.currentSyncCommittee altair).value.pubkeys.toArray.toList.mapM
        (validatorIndexOfPubkey s) = .ok members.toList := by
      rw [← Array.toList_mapM, membersOk]
      rfl
    have counted := members_count_le found onList
    have prefixed : ((members.zip aggregate.syncCommitteeBits.bits.toArray).toList.map
        Prod.fst).Sublist members.toList := by
      rw [Array.toList_zip]
      exact (map_fst_zip_prefix _ _).sublist
    have sub := (prefixed.filter (·.toNat = index)).length_le
    rw [List.filter_map, List.length_map] at sub
    exact sub.trans counted

/-! ## The floor of a balance under a block -/

/-- What the queued partial withdrawals of a block pay a validator, from Electra.

They are read at the state that the withdrawals start from, as the execution part reads them. -/
private def blockQueuePaid {f : Fork} (before : BeaconState preset f)
    (block : BeaconBlock preset f) (v : ValidatorIndex) : ℕ :=
  if electra : .pectra ≤ f then
    (((withdrawalState (config := config) (checks := checks) before block).map
      fun headed => queuePaidAt headed electra v).toOption).getD 0
  else 0

/-- No epoch is later than the far future. -/
private theorem le_farFuture (epoch : Epoch) : epoch ≤ FAR_FUTURE_EPOCH := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have small := epoch.toNat_lt
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- From Electra, a compounding validator's own cap is at least the activation balance.

It is `MAX_EFFECTIVE_BALANCE_ELECTRA`, which PQ keeps. -/
private theorem min_le_withdrawalMax_of_compounding {f : Fork} (caps : CapOrder preset)
    (electra : .pectra ≤ f) {w : Validator}
    (compounding : hasCompoundingWithdrawalCredential w = true) :
    preset.MIN_ACTIVATION_BALANCE ≤ withdrawalMaxEffectiveBalance preset f w := by
  unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
  simp only [compounding, electra, ↓reduceIte]
  exact caps.compounding

/-- `processParentExecutionPayload_floor`, given that the record after the payload cannot withdraw.

That is, it cannot withdraw in full in the epoch. -/
theorem processParentExecutionPayload_floor_of_later {f : Fork} {s parented : BeaconState preset f}
    {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f} (caps : CapOrder preset)
    (computed : processParentExecutionPayload config checks s gloas body = .ok parented)
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    (capped : val.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f val)
    (laterAt : ∀ wp, parented.validators.data[v.toNat]? = some wp →
      getCurrentEpoch s < wp.withdrawableEpoch) :
    ∃ wp, parented.validators.data[v.toNat]? = some wp ∧
      -- Its record keeps its effective balance.
      wp.effectiveBalance = val.effectiveBalance ∧
      -- It still cannot withdraw in full when a later state of the epoch has it exiting later.
      getCurrentEpoch s < wp.withdrawableEpoch ∧
      -- Its record stays within its own largest effective balance.
      wp.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f wp ∧
      min (actualBalanceAt ⟨f, s⟩ v.toNat) val.effectiveBalance.toNat ≤
        actualBalanceAt ⟨f, parented⟩ v.toNat := by
  have electra : .pectra ≤ f := Nat.le_trans (by decide) gloas
  obtain ⟨conv, ledger, -⟩ := BlockLedger.ledger_processParentExecutionPayload computed
  obtain ⟨kept, size⟩ := effectiveKept_parentPayload computed
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨wp, foundP⟩ : ∃ wp, parented.validators.data[v.toNat]? = some wp :=
    ⟨_, Array.getElem?_eq_getElem (by rw [size]; exact inside)⟩
  have effP : wp.effectiveBalance = val.effectiveBalance := by
    have same := kept v.toNat inside
    simp only [effectiveAt, foundP, found, Option.map_some, Option.getD_some] at same
    exact UInt64.toNat_inj.mp same
  have laterP := laterAt wp foundP
  by_cases converted : v ∈ conv
  · -- A converted validator did not compound, so its cap was the activation balance.
    --
    -- So its effective balance is within the activation balance.
    have fresh := ledger.fresh v converted val found
    obtain ⟨wp', foundP', switched⟩ := ledger.switched v converted
    rw [foundP, Option.some.injEq] at foundP'
    subst wp'
    have lowered := ledger.lowered v converted (Finset.notMem_empty v)
    have small : val.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
      simpa [withdrawalMaxEffectiveBalance, electra, getMaxEffectiveBalance, fresh] using capped
    refine ⟨wp, foundP, effP, laterP, ?_, ?_⟩
    · rw [effP]
      exact UInt64.le_trans small (min_le_withdrawalMax_of_compounding caps electra switched)
    · have := UInt64.le_iff_toNat_le.mp small
      simp only [Pi.zero_apply, Nat.add_zero] at lowered
      omega
  · have down := ledger.down v (Finset.notMem_empty v) converted
    obtain ⟨wp', foundP', sameCredential, -⟩ := ledger.kept v val converted found
    rw [foundP, Option.some.injEq] at foundP'
    subst wp'
    refine ⟨wp, foundP, effP, laterP, ?_, ?_⟩
    · -- The payload lowers no cap.
      obtain ⟨wp', foundP', raised⟩ :=
        Internal.withdrawalMaxEffectiveBalance_processParentExecutionPayload caps computed v.toNat
          val found
      rw [foundP, Option.some.injEq] at foundP'
      subst wp'
      rw [effP]
      exact UInt64.le_trans capped raised
    · simp only [Pi.zero_apply, Nat.add_zero] at down
      omega

/-- From Gloas, take a validator within its largest effective balance that cannot withdraw in full.

The payload of the parent leaves it at least the smaller of its balance and its effective balance.
-/
theorem processParentExecutionPayload_floor {f : Fork} {s parented t : BeaconState preset f}
    {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f} (caps : CapOrder preset)
    (ordered : ExitsOrdered s)
    (computed : processParentExecutionPayload config checks s gloas body = .ok parented)
    (life : RegistryLifecycle parented t)
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    (later : getCurrentEpoch s < val.withdrawableEpoch)
    (capped : val.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f val)
    (exiting : ∀ w, t.validators.data[v.toNat]? = some w → getCurrentEpoch s < w.exitEpoch) :
    ∃ wp, parented.validators.data[v.toNat]? = some wp ∧
      -- Its record keeps its effective balance.
      wp.effectiveBalance = val.effectiveBalance ∧
      -- It still cannot withdraw in full when a later state of the epoch has it exiting later.
      getCurrentEpoch s < wp.withdrawableEpoch ∧
      -- Its record stays within its own largest effective balance.
      wp.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f wp ∧
      min (actualBalanceAt ⟨f, s⟩ v.toNat) val.effectiveBalance.toNat ≤
        actualBalanceAt ⟨f, parented⟩ v.toNat := by
  refine processParentExecutionPayload_floor_of_later caps computed found capped
    fun wp foundP => ?_
  -- The record exits after the epoch, and withdraws no earlier than it exits.
  have exitP : getCurrentEpoch s < wp.exitEpoch := by
    by_cases far : wp.exitEpoch = FAR_FUTURE_EPOCH
    · rw [far]
      exact UInt64.lt_of_lt_of_le later (le_farFuture _)
    · obtain ⟨wt, foundT, lifeT⟩ := life.validators v.toNat wp foundP
      rw [← lifeT.exitEpoch far]
      exact exiting wt foundT
  have laterP := UInt64.lt_of_lt_of_le exitP
    ((frame_processParentExecutionPayload computed).exitsOrdered ordered wp
      (Array.mem_of_getElem? foundP))
  exact laterP

/-- From Gloas, the payload of the parent leaves a validator at least the smaller of two amounts.

They are its balance and any amount `L` within its largest effective balance.

A switch to compounding credentials lowers a balance only to the activation balance.

That is the largest effective balance of a validator that did not compound before. -/
theorem processParentExecutionPayload_capFloor {f : Fork} {s parented : BeaconState preset f}
    {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    (computed : processParentExecutionPayload config checks s gloas body = .ok parented)
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    {L : ℕ} (limit : L ≤ (withdrawalMaxEffectiveBalance preset f val).toNat) :
    min (actualBalanceAt ⟨f, s⟩ v.toNat) L ≤ actualBalanceAt ⟨f, parented⟩ v.toNat := by
  have electra : .pectra ≤ f := Nat.le_trans (by decide) gloas
  obtain ⟨conv, ledger, -⟩ := BlockLedger.ledger_processParentExecutionPayload computed
  by_cases converted : v ∈ conv
  · have fresh := ledger.fresh v converted val found
    have lowered := ledger.lowered v converted (Finset.notMem_empty v)
    have small : withdrawalMaxEffectiveBalance preset f val = preset.MIN_ACTIVATION_BALANCE := by
      simp [withdrawalMaxEffectiveBalance, electra, getMaxEffectiveBalance, fresh]
    rw [small] at limit
    simp only [Pi.zero_apply, Nat.add_zero] at lowered
    omega
  · have down := ledger.down v (Finset.notMem_empty v) converted
    simp only [Pi.zero_apply, Nat.add_zero] at down
    omega

/-- A validator unslashed at the end of a step was unslashed before it. -/
private theorem unslashed_before {x y : ForkedBeaconState preset}
    (persists : SlashedPersistence x.state y.state) {i : ℕ}
    (clear : ∀ w, y.state.validators.data[i]? = some w → w.slashed = false) :
    ∀ w, x.state.validators.data[i]? = some w → w.slashed = false := by
  intro w read
  cases flag : w.slashed
  · rfl
  · obtain ⟨w', read', marked⟩ := persists i w read flag
    rw [clear w' read'] at marked
    cases marked

/-- A balance read through a relation that keeps it from falling does not fall. -/
private theorem actualBalanceAt_le_of_rises {f : Fork} {s t : BeaconState preset f} {i : ℕ}
    (rises : BalanceRises i s t) : actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i := by
  cases read : s.balances.data[i]? with
  | none => simp [actualBalanceAt, read]
  | some earlier =>
    obtain ⟨later, read', le⟩ := rises earlier read
    simpa [actualBalanceAt, read, read'] using UInt64.le_iff_toNat_le.mp le

/-- Before Electra, the operations of a block keep the balance of a validator that stays unslashed.

The validator must be in the registry before them.

Before Electra, no operation lowers a balance but a slashing, and a deposit only raises one. -/
private theorem operations_floor_of_lt_electra {fork : Fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot} (early : fork < .pectra)
    (computed : processOperations config checks s body parentSlot = .ok t)
    {v : ValidatorIndex} (inside : v.toNat < s.validators.data.size)
    (unslashed : ∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false) :
    actualBalanceAt ⟨fork, s⟩ v.toNat ≤ actualBalanceAt ⟨fork, t⟩ v.toNat := by
  -- Each step forms a frame, and keeps the balance of a member that ends it unslashed.
  let R (u u' : BeaconState preset fork) : Prop := Frame u u' ∧
    (v.toNat < u.validators.data.size →
      (∀ w, u'.validators.data[v.toNat]? = some w → w.slashed = false) →
      actualBalanceAt ⟨fork, u⟩ v.toNat ≤ actualBalanceAt ⟨fork, u'⟩ v.toNat)
  have refl : ∀ u, R u u := fun u => ⟨Frame.refl u, fun _ _ => Nat.le_refl _⟩
  have trans : ∀ {u u' u''}, R u u' → R u' u'' → R u u'' := by
    intro u u' u'' one two
    refine ⟨one.1.trans two.1, fun member clear => ?_⟩
    have middle := unslashed_before (x := ⟨fork, u'⟩) (y := ⟨fork, u''⟩)
      (SlashedPersistence.of_frame two.1) clear
    exact (one.2 member middle).trans
      (two.2 (Nat.lt_of_lt_of_le member one.1.registryGrows) clear)
  -- A step that charges only validators it slashes keeps the balance of the others.
  have charged : ∀ {u u' : BeaconState preset fork} {sync other slash : ValidatorIndex → ℕ},
      Frame u u' → BlockLedger.Ledger u u' ∅ ∅ sync other slash → sync v = 0 →
      (slash v ≠ 0 → ∃ later, u'.validators.data[v.toNat]? = some later ∧ later.slashed = true) →
      R u u' := by
    intro u u' sync other slash frame ledger noSync marked
    refine ⟨frame, fun _ clear => ?_⟩
    have down := ledger.down v (Finset.notMem_empty v) (Finset.notMem_empty v)
    by_cases zero : slash v = 0
    · omega
    · obtain ⟨later, found, flag⟩ := marked zero
      rw [clear later found] at flag
      cases flag
  obtain ⟨attested, first, last⟩ := processOperations_parts_of R R refl
    (fun one two => trans one two)
    (fun {u u'} {slashing} ok => by
      obtain ⟨proposer, slashed, validator, -, -, -, ⟨later, found, flag⟩, ledger, -⟩ :=
        BlockLedger.ledger_processProposerSlashing ok
      refine charged (frame_processProposerSlashing ok).toFrame ledger rfl fun positive => ?_
      by_cases same : v = slashed
      · exact ⟨later, same ▸ found, flag⟩
      · simp [same] at positive)
    (fun {u u'} {slashing} ok => by
      obtain ⟨proposer, slashed, -, marks, -, ledger⟩ :=
        BlockLedger.ledger_processAttesterSlashing ok
      refine charged (frame_processAttesterSlashing ok).toFrame ledger rfl fun positive => ?_
      by_cases member : v ∈ slashed
      · obtain ⟨-, later, -, -, found, flag⟩ := marks v member
        exact ⟨later, found, flag⟩
      · simp [member] at positive)
    (fun ok => ⟨frame_processAttestation ok,
      fun _ _ => actualBalanceAt_le_of_rises (balanceRises_processAttestation ok v.toNat)⟩)
    refl (fun one two => trans one two)
    (fun ok => ⟨(frame_processDeposit ok).toFrame,
      fun member _ => actualBalanceAt_le_of_rises (balanceRises_processDeposit ok member)⟩)
    (fun ok => charged (frame_processVoluntaryExit ok).toFrame
      (BlockLedger.ledger_processVoluntaryExit ok) rfl fun positive => (positive rfl).elim)
    (fun ok => ⟨(frame_processBlsToExecutionChange ok).toFrame, fun _ _ => by
      rw [processBlsToExecutionChange_frame ok]
      exact Nat.le_refl _⟩)
    (fun {_ _ _ electra} _ => absurd electra.1 (Nat.not_le_of_lt early))
    computed
  exact (trans first last).2 inside unslashed

/-- Take a validator that cannot withdraw in full.

A block leaves it at least the smaller of its balance and its effective balance, less two amounts.
-/
private theorem block_floor {f : Fork}
    {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    {block : BeaconBlock preset f}
    (caps : CapOrder preset)
    -- The registry after the block must be within its limit.
    (within : t.RegistryWithinLimit) (matched : BalancesMatch s) (ordered : ExitsOrdered s)
    (computed : processBlock config checks engine s block = .ok t)
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    (later : getCurrentEpoch s < val.withdrawableEpoch)
    -- Its effective balance is within its largest.
    (capped : val.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f val)
    -- It exits after the epoch.
    (exiting : ∀ w, t.validators.data[v.toNat]? = some w → getCurrentEpoch s < w.exitEpoch)
    -- It stays unslashed.
    (unslashed : ∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false) :
    min (actualBalanceAt ⟨f, s⟩ v.toNat) val.effectiveBalance.toNat ≤
      actualBalanceAt ⟨f, t⟩ v.toNat +
        -- From Altair, the first amount is its seats times the sync participant reward.
        --
        -- That reward is read after the block.
        (if altair : .altair ≤ f ∧ f < .izar then syncSeats t altair.1 v.toNat *
          ((syncParticipantReward t).toOption.getD 0).toNat else 0) +
        -- The second is what the queued partial withdrawals pay it.
        min (blockQueuePaid (config := config) (checks := checks) s block v)
          -- That second amount is capped at its effective balance above the activation balance.
          (val.effectiveBalance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
  obtain ⟨_, last, started, operatedOk, -, synced⟩ := processBlock_operationsInput computed
  have startedFrame := frame_operationsInput started
  obtain ⟨run, rfl⟩ := started.exists_run
  -- Before Gloas no parent payload runs, so the state after it is the state itself.
  have paidOk : (if gloas : .glamsterdam ≤ f then
      processParentExecutionPayload config checks s gloas block.body
    else pure s) = .ok run.parented := by
    split
    · exact run.parentedOk _
    · rename_i gloas
      rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      rfl
  have stateOk :
      withdrawalState (config := config) (checks := checks) s block = .ok run.headed := by
    simp only [withdrawalState, paidOk, bind, Except.bind, run.headedOk]
  -- The sync aggregate, from Altair, keeps the registry.
  have syncedValidators : t.validators = last.validators := by
    split at synced
    · obtain ⟨_, syncedEq⟩ := processSyncAggregate_eq synced
      rw [syncedEq]
    · simp only [pure, Except.pure, Except.ok.injEq] at synced
      rw [synced]
  -- The header keeps the registry, the balances and the slot.
  obtain ⟨_, _, headedEq⟩ := processBlockHeader_eq run.headedOk
  -- The RANDAO reveal and the vote keep the registry and the balances.
  obtain ⟨_, revealedEq⟩ := processRandao_eq run.revealedOk
  have inputSame : run.result.validators = run.executed.validators ∧
      run.result.balances = run.executed.balances := by
    by_cases early : f < .hegota
    · obtain ⟨-, -, votedEq⟩ := processEth1Data_eq (run.votedOk early)
      exact ⟨(congrArg BeaconState.validators votedEq).trans (by rw [revealedEq]),
        (congrArg BeaconState.balances votedEq).trans (by rw [revealedEq])⟩
    · rw [StateBeforeOperationsRun.result, run.votedSkipped (Nat.le_of_not_lt early), revealedEq]
      exact ⟨rfl, rfl⟩
  -- From Bellatrix the execution part keeps the registry, and before it nothing runs.
  have executedValidators : run.executed.validators = run.headed.validators := by
    by_cases bellatrix : .bellatrix ≤ f
    · exact processBlockExecution_validators (run.executedOk bellatrix)
    · rw [run.executedBefore (Nat.lt_of_not_le bellatrix)]
  have inputValidators : run.result.validators = run.parented.validators := by
    rw [inputSame.1, executedValidators, headedEq]
  -- After the payload of the parent, the registry lives on to the end of the block.
  have lifeTail : RegistryLifecycle run.parented t :=
    (RegistryLifecycle.of_data (congrArg (·.data) inputValidators)).trans <|
      (registryLifecycle_processOperations operatedOk).trans
        (RegistryLifecycle.of_data (by rw [syncedValidators]))
  -- The payload of the parent keeps the floor and the record of the validator.
  obtain ⟨wp, foundP, effP, laterP, cappedP, floorP, sizeP, slotP⟩ : ∃ wp,
      run.parented.validators.data[v.toNat]? = some wp ∧
      wp.effectiveBalance = val.effectiveBalance ∧
      getCurrentEpoch s < wp.withdrawableEpoch ∧
      wp.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset f wp ∧
      min (actualBalanceAt ⟨f, s⟩ v.toNat) val.effectiveBalance.toNat ≤
        actualBalanceAt ⟨f, run.parented⟩ v.toNat ∧
      run.parented.validators.data.size = s.validators.data.size ∧
      run.parented.slot = s.slot := by
    by_cases gloas : .glamsterdam ≤ f
    · have paid := run.parentedOk gloas
      obtain ⟨wp, rest⟩ := processParentExecutionPayload_floor caps ordered paid lifeTail found
        later capped exiting
      exact ⟨wp, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2,
        (effectiveKept_parentPayload paid).2, (frame_processParentExecutionPayload paid).slot⟩
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact ⟨val, found, rfl, later, capped, Nat.min_le_left _ _, rfl, rfl⟩
  -- The withdrawals start from a registry within its limit.
  have headedWithin : run.headed.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit at within ⊢
    rw [headedEq]
    exact (Nat.le_of_eq sizeP).trans
      ((frame_processBlock computed).registryGrows.trans within)
  have headedFound : run.headed.validators.data[v.toNat]? = some wp := by
    rw [headedEq]; exact foundP
  have headedLater : getCurrentEpoch run.headed < wp.withdrawableEpoch := by
    have same : getCurrentEpoch run.headed = getCurrentEpoch s := by
      rw [headedEq]
      simp only [getCurrentEpoch, slotP]
    rw [same]; exact laterP
  have headedBalance :
      actualBalanceAt ⟨f, run.headed⟩ v.toNat =
        actualBalanceAt ⟨f, run.parented⟩ v.toNat := by
    exact (congrArg (fun st => actualBalanceAt ⟨f, st⟩ v.toNat) headedEq).trans rfl
  -- The execution part pays the withdrawals.
  have executionFloor :
      min (actualBalanceAt ⟨f, run.headed⟩ v.toNat) wp.effectiveBalance.toNat ≤
        actualBalanceAt ⟨f, run.executed⟩ v.toNat +
          min (queuePaidOf run.headed v)
            (wp.effectiveBalance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
    by_cases bellatrix : .bellatrix ≤ f
    · exact processBlockExecution_floor headedWithin (run.executedOk bellatrix) headedFound
        headedLater _ (.inl (Nat.le_refl _))
    · rw [run.executedBefore (Nat.lt_of_not_le bellatrix)]
      omega
  have queue : blockQueuePaid (config := config) (checks := checks) s block v =
      queuePaidOf run.headed v := by
    by_cases electra : .pectra ≤ f
    · simp only [blockQueuePaid, queuePaidOf, electra, ↓reduceDIte, stateOk, Except.map,
        Except.toOption, Option.getD_some]
    · simp only [blockQueuePaid, queuePaidOf, electra, ↓reduceDIte]
  have inputFound : run.result.validators.data[v.toNat]? = some wp := by
    rw [inputValidators]; exact foundP
  -- The operations keep the floor, and the sync aggregate takes at most the seats.
  have lastClear : ∀ w, last.validators.data[v.toNat]? = some w → w.slashed = false := by
    intro w read
    exact unslashed w (by rw [syncedValidators]; exact read)
  have operationsFloor :
      min (actualBalanceAt ⟨f, run.result⟩ v.toNat) wp.effectiveBalance.toNat ≤
        actualBalanceAt ⟨f, last⟩ v.toNat := by
    by_cases electra : .pectra ≤ f
    · exact processOperations_floor electra (startedFrame.balancesMatch matched) operatedOk
        inputFound cappedP lastClear
    · exact (Nat.min_le_left _ _).trans (operations_floor_of_lt_electra
        (Nat.lt_of_not_le electra) operatedOk (Array.getElem?_eq_some_iff.mp inputFound).1
        lastClear)
  have syncFloor : actualBalanceAt ⟨f, last⟩ v.toNat ≤ actualBalanceAt ⟨f, t⟩ v.toNat +
      (if altair : .altair ≤ f ∧ f < .izar then syncSeats t altair.1 v.toNat *
        ((syncParticipantReward t).toOption.getD 0).toNat else 0) := by
    split at synced
    · rename_i altair
      obtain ⟨_, syncedEq⟩ := processSyncAggregate_eq synced
      obtain ⟨w, lastFound, samePubkey⟩ := validators_getElem?_of_validatorKeys_prefix
        (frame_processOperations operatedOk).pubkeysPrefix inputFound
      obtain ⟨reward, rewardOk, floor⟩ := syncAggregate_floor synced lastFound
      have seats : syncSeats t altair.1 v.toNat =
          ((last.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
            w.pubkey == key).length := by
        subst syncedEq
        simp only [syncSeats, lastFound, Option.any_some, altair.2, ↓reduceDIte]
      have rewardValue : reward.toNat = ((syncParticipantReward t).toOption.getD 0).toNat := by
        have same : syncParticipantReward t = syncParticipantReward last := by
          rw [syncedEq]
          rfl
        simp only [same, rewardOk, Except.toOption, Option.getD_some]
      simp only [altair, seats, ← rewardValue]
      exact floor
    · rename_i altair
      simp only [pure, Except.pure, Except.ok.injEq] at synced
      subst synced
      simp only [altair, ↓reduceDIte, Nat.add_zero, Nat.le_refl]
  rw [queue]
  have inputBalance : actualBalanceAt ⟨f, run.result⟩ v.toNat =
      actualBalanceAt ⟨f, run.executed⟩ v.toNat := by
    simp only [actualBalanceAt, inputSame.2]
  rw [inputBalance, effP] at operationsFloor
  rw [headedBalance, effP] at executionFloor
  omega

/-! ## The queue of pending partial withdrawals inside one epoch

Payments consume entries from the front of the queue.

Each consumed entry pays at most its amount, and only after its withdrawable epoch.

A withdrawal request appends an entry that is withdrawable only after the current epoch.

So the blocks of one epoch pay a validator at most the entries of the queue at the epoch's start.

Of those, only the entries due by then count.
-/

/-- Starting the exit of a validator keeps the queue. -/
private theorem partialsSame_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    PartialsSame state after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact PartialsSame.refl _
  refine PartialsSame.trans ?_ (.of_frame fun e => departureQueues_setValidator e set)
  unfold exitQueue at queue
  split at queue
  · -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
    exact fun _ => rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
    obtain ⟨_, _, rfl, _⟩ := queue
    exact PartialsSame.refl _

/-! ### Slots keep the queue of pending partial withdrawals

From Electra, only two steps of a block write the queue of pending partial withdrawals.

A withdrawal request appends an entry, and the withdrawals of the payload remove the paid ones.

No step of a slot or of an epoch writes it.
-/

section Partials

variable {fork : Fork} {state after : BeaconState preset fork}

/-- Keeping the queue satisfies the laws of the epoch steps. -/
private theorem partialsEpochFrameLaws : EpochFrameLaws (@PartialsSame preset fork) where
  refl := PartialsSame.refl
  trans := PartialsSame.trans
  setValidatorAt := fun set _ _ _ _ _ => .of_frame fun e => departureQueues_setValidatorAt e set
  increaseBalance := fun computed => .of_frame fun e => departureQueues_increase e computed
  decreaseBalance := fun computed => .of_frame fun e => departureQueues_decrease e computed
  initiateValidatorExit := partialsSame_initiateValidatorExit
  addValidatorToRegistry := fun computed _ =>
    .of_frame fun e => addValidator_departureQueues e computed
  bookConsolidation _ _ _ _ _ _ _ _ _ := fun _ => rfl
  -- From PQ, the core entry balance and the attesting sets are writes of their own.
  coreEntryBalance _ _ := fun _ => rfl
  attestingSets _ _ := fun _ => rfl
  eth1DataVotes _ _ := fun _ => rfl
  inactivityScores _ _ := fun _ => rfl
  slashings _ _ := fun _ => rfl
  randaoMixes _ _ := fun _ => rfl
  historicalRoots _ _ := fun _ => rfl
  historicalSummaries _ _ := fun _ => rfl
  participationRecords _ := fun _ => rfl
  pendingDeposits _ _ _ := fun _ => rfl
  pendingConsolidations _ _ := fun _ => rfl
  syncCommittees _ _ _ := fun _ => rfl
  proposerLookahead _ _ := fun _ => rfl
  ptcWindow _ _ := fun _ => rfl
  preregistrationExpiry _ _ := fun _ => rfl

/-- From Altair, the epoch transition keeps the queue. -/
private theorem partialsSame_processEpoch (altair : .altair ≤ fork)
    (computed : processEpoch config checks state = .ok after) : PartialsSame state after := by
  rw [processEpoch_of_altair altair] at computed
  obtain ⟨justified, rooted, justifiedOk, head, tail⟩ :=
    partialsEpochFrameLaws.processEpochAltair_rotationSplit
      (fun _ ok => by rw [processBuilderPendingPayments_eq ok]; exact fun _ => rfl) computed
  exact (PartialsSame.of_frame fun e => justification_departureQueues e justifiedOk).trans <|
    head.trans <|
    (show PartialsSame rooted (processParticipationFlagUpdates rooted altair) from
      fun _ => rfl).trans tail

/-- One slot keeps the queue: it caches roots, and at the end of an epoch runs the transition. -/
private theorem partialsSame_advanceSlot (altair : .altair ≤ fork)
    (computed : advanceSlot config checks state = .ok after) : PartialsSame state after := by
  intro electra
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · rw [cachedEq] at epochedOk
    exact partialsSame_processEpoch altair epochedOk electra
  · rw [AdvanceSlotRun.result, same, cachedEq]

/-- From Altair, advancing to a later slot keeps the queue of pending partial withdrawals. -/
theorem processSlots_pendingPartialWithdrawals (altair : .altair ≤ fork) {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) : PartialsSame state after := by
  simp only [Consensus.processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  generalize slot.toNat - state.slot.toNat = count at advanced
  induction count generalizing state with
  | zero =>
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at advanced
    subst advanced
    exact PartialsSame.refl _
  | succ count step =>
    simp only [advanceSlots, bind_ok_iff] at advanced
    obtain ⟨next, nextOk, rest⟩ := advanced
    exact (partialsSame_advanceSlot altair nextOk).trans (step rest)

end Partials

private theorem getPendingPartialWithdrawals_loop_ledger {fork : Fork}
    {state : BeaconState preset fork} {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat} :
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : Array Withdrawal × WithdrawalIndex × Nat},
    getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed =
      .ok result →
    ∃ (count : ℕ) (pay : ℕ → ℕ), result.2.2 = processed + count ∧ count ≤ queue.length ∧
      (∀ k, count ≤ k → pay k = 0) ∧
      (∀ k < count, ∃ w, queue[k]? = some w ∧ pay k ≤ w.amount.toNat ∧
        (0 < pay k → w.withdrawableEpoch ≤ epoch)) ∧
      ∀ v, withdrawnFrom result.1 v = withdrawnFrom withdrawals v +
          ∑ k ∈ Finset.range count,
            if queue[k]?.map (·.validatorIndex) = some v then pay k else 0
  | [], _, _, _, _, computed => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨0, fun _ => 0, rfl, Nat.zero_le _, fun _ _ => rfl,
      fun _ small => absurd small (by omega), fun _ => by simp⟩
  | pending :: rest, withdrawals, next, processed, _, computed => by
    simp only [getPendingPartialWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨0, fun _ => 0, rfl, Nat.zero_le _, fun _ _ => rfl,
        fun _ small => absurd small (by omega), fun _ => by simp⟩
    rename_i ready
    have due : pending.withdrawableEpoch ≤ epoch := by
      simp only [not_or, Nat.not_le] at ready
      exact UInt64.not_lt.mp ready.1
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, left, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      obtain ⟨count, pay, counted, bounded, beyond, entries, sums⟩ :=
        getPendingPartialWithdrawals_loop_ledger rest _ _ _ loopOk
      refine ⟨count + 1, fun k => k.casesOn
        (min (left - preset.MIN_ACTIVATION_BALANCE) pending.amount).toNat pay,
        by omega, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · intro k large
        cases k with
        | zero => omega
        | succ k => exact beyond k (by omega)
      · intro k small
        cases k with
        | zero => exact ⟨pending, rfl, UInt64.le_iff_toNat_le.mp Std.min_le_right, fun _ => due⟩
        | succ k => exact entries k (by omega)
      · intro v
        rw [sums v, Finset.sum_range_succ', withdrawnFrom_push]
        by_cases named : pending.validatorIndex = v
        · simp [named]
          omega
        · simp [named]
    · obtain ⟨count, pay, counted, bounded, beyond, entries, sums⟩ :=
        getPendingPartialWithdrawals_loop_ledger rest _ _ _ computed
      refine ⟨count + 1, fun k => k.casesOn 0 pay, by omega,
        by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · intro k large
        cases k with
        | zero => rfl
        | succ k => exact beyond k (by omega)
      · intro k small
        cases k with
        | zero => exact ⟨pending, rfl, Nat.zero_le _, fun positive => absurd positive (by simp)⟩
        | succ k => exact entries k (by omega)
      · intro v
        rw [sums v, Finset.sum_range_succ']
        simp

private theorem getPendingPartialWithdrawals_ledger {fork : Fork}
    {state : BeaconState preset fork} {electra : .pectra ≤ fork} {start : WithdrawalIndex}
    {prior partials : Array Withdrawal} {next : WithdrawalIndex} {count : ℕ}
    (computed : getPendingPartialWithdrawals state electra start prior =
      .ok (partials, next, count)) :
    ∃ pay : ℕ → ℕ, count ≤ (state.pendingPartialWithdrawals electra).data.toList.length ∧
      (∀ k, count ≤ k → pay k = 0) ∧
      (∀ k < count, ∃ w, (state.pendingPartialWithdrawals electra).data.toList[k]? = some w ∧
        pay k ≤ w.amount.toNat ∧ (0 < pay k → w.withdrawableEpoch ≤ getCurrentEpoch state)) ∧
      ∀ v, withdrawnFrom partials v = ∑ k ∈ (Finset.range count).filter (fun k =>
          (state.pendingPartialWithdrawals electra).data.toList[k]?.map (·.validatorIndex) =
            some v), pay k := by
  unfold getPendingPartialWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, _, _, loopOk⟩ := computed
  obtain ⟨found, pay, counted, bounded, beyond, entries, sums⟩ :=
    getPendingPartialWithdrawals_loop_ledger _ _ _ _ loopOk
  simp only [Nat.zero_add] at counted
  subst counted
  refine ⟨pay, bounded, beyond, entries, fun v => ?_⟩
  rw [sums v, Finset.sum_filter]
  simp [withdrawnFrom]

private def QueueAppend {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, ∃ added : List PendingPartialWithdrawal,
    (t.pendingPartialWithdrawals electra).data.toList =
      (s.pendingPartialWithdrawals electra).data.toList ++ added ∧
    ∀ w ∈ added, getCurrentEpoch s < w.withdrawableEpoch

private theorem QueueAppend.of_same {fork : Fork} {s t : BeaconState preset fork}
    (same : PartialsSame s t) : QueueAppend s t := fun electra =>
  ⟨[], by rw [same electra, List.append_nil], by simp⟩

private theorem QueueAppend.trans {fork : Fork} {s t u : BeaconState preset fork}
    (one : QueueAppend s t) (two : QueueAppend t u)
    (epoch : getCurrentEpoch s ≤ getCurrentEpoch t) :
    QueueAppend s u := by
  intro electra
  obtain ⟨a, first, lateA⟩ := one electra
  obtain ⟨b, second, lateB⟩ := two electra
  refine ⟨a ++ b, by rw [second, first, List.append_assoc], ?_⟩
  intro w member
  rcases List.mem_append.mp member with member | member
  · exact lateA w member
  · exact UInt64.lt_of_le_of_lt epoch (lateB w member)

private theorem QueueAppend.foldlM {fork : Fork} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (appends : ∀ s a t, step s a = .ok t → QueueAppend s t)
    (slots : ∀ s a t, step s a = .ok t → t.slot = s.slot)
    {items : List α} {s t : BeaconState preset fork}
    (ok : items.foldlM step s = .ok t) : QueueAppend s t := by
  have both := foldlM_ok_rel (fun a b => QueueAppend a b ∧ b.slot = a.slot)
    (fun _ => ⟨.of_same (PartialsSame.refl _), rfl⟩)
    (fun one two => ⟨one.1.trans two.1 (by
        simp only [getCurrentEpoch, one.2]; exact UInt64.le_refl _), two.2.trans one.2⟩)
    (fun a item b ok => ⟨appends a item b ok, slots a item b ok⟩) ok
  exact both.1

private theorem partialWithdrawal_queueAppend {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    QueueAppend s t := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨balance, _, kept, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨⟨queued, epoch⟩, called, withdrawable, delayed, pending, appended, rfl⟩ := ok
    have queue : queued.pendingPartialWithdrawals electra =
        s.pendingPartialWithdrawals electra := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps called
      rfl
    have late : getCurrentEpoch s < withdrawable := by
      have placed := (computeExitEpochAndUpdateChurn_first called).1
      have sum := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp delayed)).2
      dsimp only at sum
      simp only [UInt64.lt_iff_toNat_lt]
      omega
    intro electra'
    refine ⟨[⟨index, min (balance - kept) amount, withdrawable⟩], ?_, ?_⟩
    · simp only [appendWithinLimit_data appended, Array.toList_push, queue]
    · intro w member
      obtain rfl := List.mem_singleton.mp member
      exact late
  · cases ok
    exact .of_same (PartialsSame.refl s)

private theorem withdrawalRequest_queueAppend {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : QueueAppend s t := by
  rcases withdrawalRequest_cases ok with same | ⟨index, _, _, exited⟩ |
    ⟨index, v, owed, _, withdrawn⟩
  · subst t
    exact .of_same (PartialsSame.refl s)
  · exact .of_same (partialsSame_initiateValidatorExit exited)
  · exact partialWithdrawal_queueAppend withdrawn

private theorem slashValidator_partialsSame {fork : Fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) : PartialsSame s t := by
  intro electra
  obtain ⟨exited, exitedOk, frame⟩ := slashValidator_departureQueues electra ok
  exact (pendingPartialWithdrawals_eq_of_queues (congrArg (·.2.2.2.2) frame)).trans
    (partialsSame_initiateValidatorExit exitedOk electra)

private theorem proposerSlashing_partialsSame {fork : Fork} {s t : BeaconState preset fork}
    {slashing : ProposerSlashing fork}
    (ok : processProposerSlashing config checks s slashing = .ok t) : PartialsSame s t := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact slashValidator_partialsSame slashed

private theorem attesterSlashing_partialsSame {fork : Fork} {s t : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks s slashing = .ok t) : PartialsSame s t := by
  have foldedOk := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_slashIfSlashable_rel PartialsSame PartialsSame.refl .trans
    (fun _ _ slashed => slashValidator_partialsSame slashed) foldedOk

private theorem consolidationRequest_partialsSame {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) : PartialsSame s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, -, switched⟩ | ⟨_, _, _, _, -, queued⟩
  · exact PartialsSame.refl _
  · exact .of_frame fun e => switchToCompounding_departureQueues e switched
  · intro e
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
    rw [ConsolidationRun.result, written]
    rfl

private theorem executionRequests_queueAppend {fork : Fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) : QueueAppend s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨deposited, deposits, withdrawn, withdrawals, consolidations⟩ := ok
  have first : PartialsSame s deposited := by
    exact PartialsSame.foldlM (fun _ _ _ called =>
      .of_frame fun e => depositRequest_departureQueues e called) deposits
  have second := QueueAppend.foldlM
    (fun _ _ _ called => withdrawalRequest_queueAppend called)
    (fun _ _ _ called => (frame_processWithdrawalRequest called).slot) withdrawals
  have third := PartialsSame.foldlM
    (fun _ _ _ called => consolidationRequest_partialsSame called) consolidations
  have slot := (BlockFrame.foldlM
    (fun _ _ _ called => frame_processDepositRequest called) deposits).slot
  have withdrawnSlot := (BlockFrame.foldlM
    (fun _ _ _ called => frame_processWithdrawalRequest called) withdrawals).slot
  exact ((QueueAppend.of_same first).trans second (by
    simp only [getCurrentEpoch, slot]; exact UInt64.le_refl _)).trans
    (.of_same third) (by
      simp only [getCurrentEpoch, withdrawnSlot, slot]; exact UInt64.le_refl _)

private theorem operations_queueAppend {fork : Fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (ok : processOperations config checks s body parentSlot = .ok t) : QueueAppend s t := by
  let step := fun a b : BeaconState preset fork => QueueAppend a b ∧ b.slot = a.slot
  have same {a b : BeaconState preset fork} (kept : PartialsSame a b) (slot : b.slot = a.slot) :
      step a b := ⟨.of_same kept, slot⟩
  have chain {a b c : BeaconState preset fork} (one : step a b) (two : step b c) :
      step a c := ⟨one.1.trans two.1 (by
        simp only [getCurrentEpoch, one.2]; exact UInt64.le_refl _), two.2.trans one.2⟩
  obtain ⟨proposed, slashed, attested, proposers, slashings, attestations, rest⟩ :=
    processOperations_folds_of step (fun a => same (.refl a) rfl) chain
      (fun called => same (.of_frame fun e => deposit_departureQueues e called)
        (frame_processDeposit called).slot)
      (fun called => same (partialsSame_initiateValidatorExit
        (processVoluntaryExit_initiates called)) (frame_processVoluntaryExit called).slot)
      (fun called => same (.of_frame fun e => credentials_departureQueues e called)
        (frame_processBlsToExecutionChange called).slot)
      (fun called => ⟨executionRequests_queueAppend called,
        (frame_processExecutionRequests called).slot⟩) ok
  have first := PartialsSame.foldlM
    (fun _ _ _ called => proposerSlashing_partialsSame called) proposers
  have second := PartialsSame.foldlM
    (fun _ _ _ called => attesterSlashing_partialsSame called) slashings
  have third := PartialsSame.foldlM
    (fun _ _ _ called => .of_frame fun e => attestation_departureQueues e called)
    attestations
  exact (chain (same (first.trans (second.trans third))
    (((Frame.foldlM (fun _ _ _ called => frame_processAttestation called) attestations).slot).trans
      (((BlockFrame.foldlM (fun _ _ _ called => frame_processAttesterSlashing called)
        slashings).slot).trans
        (BlockFrame.foldlM (fun _ _ _ called => frame_processProposerSlashing called)
          proposers).slot))) rest).1

/-- A step that keeps the queue keeps what was appended to it. -/
private theorem QueueAppend.trans_same {fork : Fork} {s t u : BeaconState preset fork}
    (one : QueueAppend s t) (two : PartialsSame t u) : QueueAppend s u := fun electra =>
  let ⟨added, appended, late⟩ := one electra
  ⟨added, by rw [two electra]; exact appended, late⟩

/-- From Izar, the preregistrations and the exit requests of a parent keep the queue. -/
private theorem partialsSame_parentPq {fork : Fork}
    {exited preregistered builderPreregistered requested : BeaconState preset fork}
    {izar : .izar ≤ fork} {requests : ExecutionRequests preset fork}
    (preregisteredOk : (requests.validatorPreregistrations izar).data.toList.foldlM
      (processValidatorPreregistrationRequest · izar ·) exited = .ok preregistered)
    (builderPreregisteredOk : (requests.builderPreregistrations izar).data.toList.foldlM
      (processBuilderPreregistrationRequest · izar ·) preregistered = .ok builderPreregistered)
    (requestedOk : (requests.voluntaryExits izar).data.toList.foldlM
      (processVoluntaryExitRequest config · izar ·) builderPreregistered = .ok requested) :
    PartialsSame exited requested := by
  have first : PartialsSame exited preregistered :=
    PartialsSame.foldlM (fun _ _ _ called => by
      obtain ⟨_, rfl⟩ := processValidatorPreregistrationRequest_eq called
      exact PartialsSame.refl _) preregisteredOk
  have second := PartialsSame.foldlM (fun _ _ _ called => by
    obtain ⟨_, rfl⟩ := processBuilderPreregistrationRequest_eq called
    exact PartialsSame.refl _) builderPreregisteredOk
  refine first.trans (second.trans (PartialsSame.foldlM (fun _ _ _ called => ?_) requestedOk))
  rcases processVoluntaryExitRequest_cases called with rfl | ⟨_, exit⟩
  · exact PartialsSame.refl _
  · exact partialsSame_initiateValidatorExit exit

/-- The requests of a full parent through its builder exits keep the slot.

They append only entries not yet withdrawable. -/
private theorem parent_queueAppend_requests {fork : Fork}
    {s settled deposited withdrawn consolidated builderDeposited exited :
      BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {requests : ExecutionRequests preset fork}
    (settledOk : settleParentPayment s gloas = .ok settled)
    (depositsOk : requests.deposits.data.toList.foldlM
      (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited)
    (withdrawalsOk : requests.withdrawals.data.toList.foldlM
      (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
      .ok withdrawn)
    (consolidationsOk : requests.consolidations.data.toList.foldlM
      (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
      .ok consolidated)
    (buildersOk : (requests.builderDeposits gloas).data.toList.foldlM
      (processBuilderDepositRequest config checks · gloas ·) consolidated = .ok builderDeposited)
    (exitsOk : (requests.builderExits gloas).data.toList.foldlM
      (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited) :
    QueueAppend s exited := by
  have settledEq := settleParentPayment_eq settledOk
  have settledSame : PartialsSame s settled := fun _ => by rw [settledEq]
  have settledSlot : settled.slot = s.slot := by rw [settledEq]
  have deposits := PartialsSame.foldlM (fun _ _ _ called =>
    .of_frame fun e => depositRequest_departureQueues e called) depositsOk
  have depositedSlot := (BlockFrame.foldlM
    (fun _ _ _ called => frame_processDepositRequest called) depositsOk).slot
  have withdrawals := QueueAppend.foldlM
    (fun _ _ _ called => withdrawalRequest_queueAppend called)
    (fun _ _ _ called => (frame_processWithdrawalRequest called).slot) withdrawalsOk
  have consolidations := PartialsSame.foldlM
    (fun _ _ _ called => consolidationRequest_partialsSame called) consolidationsOk
  have builders : PartialsSame consolidated builderDeposited :=
    PartialsSame.foldlM (fun _ _ _ called => by
      obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders called
      exact PartialsSame.refl _) buildersOk
  have exits : PartialsSame builderDeposited exited :=
    PartialsSame.foldlM (fun _ _ _ called => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders called
      exact PartialsSame.refl _) exitsOk
  have withdrawnSlot := (BlockFrame.foldlM
    (fun _ _ _ called => frame_processWithdrawalRequest called) withdrawalsOk).slot
  exact ((QueueAppend.of_same (settledSame.trans deposits)).trans withdrawals (by
    simp only [getCurrentEpoch, depositedSlot, settledSlot]; exact UInt64.le_refl _)).trans
    (.of_same (consolidations.trans (builders.trans exits))) (by
      simp only [getCurrentEpoch, withdrawnSlot, depositedSlot, settledSlot]
      exact UInt64.le_refl _)

/-- From Gloas, the payload of the parent appends to the queue only entries not yet withdrawable.

Its withdrawal requests append them, and its other steps keep the queue.

From PQ these include the preregistrations and the exit requests.

Those exit a validator or keep the state. -/
private theorem parent_queueAppend {fork : Fork} {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    QueueAppend s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, -, settled, deposited, withdrawn, consolidated, builderDeposited, exited, _, _, bits,
      settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, -, rfl⟩ |
    ⟨-, pq, applied⟩
  · exact .of_same (PartialsSame.refl _)
  · exact (parent_queueAppend_requests settledOk depositsOk withdrawalsOk consolidationsOk
      buildersOk exitsOk).trans_same fun _ => rfl
  · obtain ⟨settled, deposited, withdrawn, consolidated, builderDeposited, exited, preregistered,
      _, requested, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk,
      exitsOk, preregisteredOk, builderPreregisteredOk, requestedOk, -, rfl⟩ :=
      applyParentExecutionPayload_ok_of_pq pq applied
    exact (parent_queueAppend_requests settledOk depositsOk withdrawalsOk consolidationsOk
      buildersOk exitsOk).trans_same
      ((partialsSame_parentPq preregisteredOk builderPreregisteredOk requestedOk).trans
        fun _ => rfl)

/-- From Electra, the queue of a block over the state that its withdrawals start from.

That state appends to the queue only entries not yet withdrawable.

The read of the queue there takes its first entries, and the block then drops them.

The operations append only entries not yet withdrawable. -/
private theorem block_partialLedger {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) :
    ∃ (headed : BeaconState preset fork) (partials : Array Withdrawal) (count : ℕ)
      (parentNew new : List PendingPartialWithdrawal),
      withdrawalState (config := config) (checks := checks) s block = .ok headed ∧
      getCurrentEpoch headed = getCurrentEpoch s ∧
      (headed.pendingPartialWithdrawals electra).data.toList =
        (s.pendingPartialWithdrawals electra).data.toList ++ parentNew ∧
      (∀ w ∈ parentNew, getCurrentEpoch s < w.withdrawableEpoch) ∧
      queueRead headed electra = .ok (partials, count) ∧
      (t.pendingPartialWithdrawals electra).data.toList =
        (headed.pendingPartialWithdrawals electra).data.toList.drop count ++ new ∧
      ∀ w ∈ new, getCurrentEpoch s < w.withdrawableEpoch := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  obtain ⟨_, operated, started, operatedOk, -, synced⟩ := processBlock_operationsInput ok
  have slot := (frame_operationsInput started).slot
  obtain ⟨run, rfl⟩ := started.exists_run
  -- Before Gloas no parent payload runs, so the state after it is the state itself.
  have paid : (if gloas : .glamsterdam ≤ fork then
      processParentExecutionPayload config checks s gloas block.body
    else pure s) = .ok run.parented := by
    split
    · exact run.parentedOk _
    · rename_i gloas
      rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      rfl
  have headedOk := run.headedOk
  have executedOk := run.executedOk bellatrix
  have revealedOk := run.revealedOk
  have stateOk :
      withdrawalState (config := config) (checks := checks) s block = .ok run.headed := by
    simp only [withdrawalState, paid, bind, Except.bind, headedOk]
  -- The payload of the parent appends entries not yet withdrawable, and keeps the slot.
  obtain ⟨parentAppend, parentSlot⟩ :
      QueueAppend s run.parented ∧ run.parented.slot = s.slot := by
    by_cases gloas : .glamsterdam ≤ fork
    · have paidOk := run.parentedOk gloas
      exact ⟨parent_queueAppend paidOk, (frame_processParentExecutionPayload paidOk).slot⟩
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact ⟨.of_same (PartialsSame.refl _), rfl⟩
  obtain ⟨parentNew, parentQueue, parentLate⟩ := parentAppend electra
  obtain ⟨_, _, headedEq⟩ := processBlockHeader_eq headedOk
  have headedQueue : (run.headed.pendingPartialWithdrawals electra).data.toList =
      (s.pendingPartialWithdrawals electra).data.toList ++ parentNew := by
    rw [headedEq]
    exact parentQueue
  have headedEpoch : getCurrentEpoch run.headed = getCurrentEpoch s := by
    rw [headedEq]
    simp only [getCurrentEpoch, parentSlot]
  -- The withdrawals read the queue by the fullness of the parent, and drop what they read.
  obtain ⟨partials, count, readOk, executedQueue⟩ : ∃ partials count,
      queueRead run.headed electra = .ok (partials, count) ∧
      (run.executed.pendingPartialWithdrawals electra).data.toList =
        (run.headed.pendingPartialWithdrawals electra).data.toList.drop count := by
    rcases blockExecution_departureQueues electra executedOk with
      ⟨full, expected, expectedOk, executedFrame⟩ | ⟨gloas, empty, executedFrame⟩
    · obtain ⟨prior, partials, start, next, partialsOk, read⟩ :=
        getExpectedWithdrawals_partials electra expectedOk
      refine ⟨partials, expected.processedPartialWithdrawalsCount.toNat, ?_, ?_⟩
      · unfold queueRead
        rcases read with ⟨early, rfl, rfl⟩ | ⟨gloas, count, builtOk⟩
        · simp only [show ¬ Fork.glamsterdam ≤ fork from Nat.not_le_of_lt early, ↓reduceDIte,
            partialsOk, bind, Except.bind, pure, Except.pure]
        · simp only [gloas, ↓reduceDIte, full gloas, ↓reduceIte, builtOk, partialsOk, bind,
            Except.bind, pure, Except.pure]
      · rw [← updatePendingPartialWithdrawals_toList run.headed electra]
        exact congrArg (·.2.2.2.2.toList) executedFrame
    · refine ⟨#[], 0, ?_, ?_⟩
      · simp only [queueRead, gloas, ↓reduceDIte, empty, Bool.false_eq_true, ↓reduceIte, pure,
          Except.pure]
      · rw [List.drop_zero]
        exact congrArg (·.2.2.2.2.toList) executedFrame
  -- The RANDAO reveal and the vote keep the queue.
  have votedQueue : run.result.pendingPartialWithdrawals electra =
      run.executed.pendingPartialWithdrawals electra := by
    obtain ⟨_, revealedEq⟩ := processRandao_eq revealedOk
    by_cases early : fork < .hegota
    · obtain ⟨-, -, votedEq⟩ := processEth1Data_eq (run.votedOk early)
      exact (congrArg (fun u => u.pendingPartialWithdrawals electra) votedEq).trans
        (by rw [revealedEq])
    · rw [StateBeforeOperationsRun.result, run.votedSkipped (Nat.le_of_not_lt early), revealedEq]
  obtain ⟨new, queue, late⟩ := operations_queueAppend operatedOk electra
  -- From PQ the block has no sync aggregate, and before it the aggregate keeps the queue.
  have syncedQueue : t.pendingPartialWithdrawals electra =
      operated.pendingPartialWithdrawals electra := by
    split at synced
    · obtain ⟨_, syncedEq⟩ := processSyncAggregate_eq synced
      rw [syncedEq]
    · cases synced
      rfl
  refine ⟨run.headed, partials, count, parentNew, new, stateOk, headedEpoch, headedQueue,
    parentLate, readOk, ?_, ?_⟩
  · rw [syncedQueue, ← executedQueue, ← votedQueue]
    exact queue
  · simpa only [getCurrentEpoch, slot] using late

/-- The read of the queue pays from its first entries.

It pays each at most its amount, and only when it is withdrawable by the epoch. -/
private theorem queueRead_ledger {fork : Fork} {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {partials : Array Withdrawal} {count : ℕ}
    (computed : queueRead state electra = .ok (partials, count)) :
    ∃ pay : ℕ → ℕ, count ≤ (state.pendingPartialWithdrawals electra).data.toList.length ∧
      (∀ k, count ≤ k → pay k = 0) ∧
      (∀ k < count, ∃ w, (state.pendingPartialWithdrawals electra).data.toList[k]? = some w ∧
        pay k ≤ w.amount.toNat ∧ (0 < pay k → w.withdrawableEpoch ≤ getCurrentEpoch state)) ∧
      ∀ v, withdrawnFrom partials v = ∑ k ∈ (Finset.range count).filter (fun k =>
          (state.pendingPartialWithdrawals electra).data.toList[k]?.map (·.validatorIndex) =
            some v), pay k := by
  unfold queueRead at computed
  split at computed
  · split at computed
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨⟨builders, index, _⟩, -, ⟨partials', next, count'⟩, read, same⟩ := computed
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact getPendingPartialWithdrawals_ledger read
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      exact ⟨fun _ => 0, Nat.zero_le _, fun _ _ => rfl,
        fun _ small => absurd small (Nat.not_lt_zero _), fun v => by simp [withdrawnFrom]⟩
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨⟨partials', next, count'⟩, read, same⟩ := computed
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact getPendingPartialWithdrawals_ledger read

private theorem sum_filter_map_eq_sum_range {α : Type} (p : α → Bool) (f : α → ℕ) :
    ∀ l : List α, ((l.filter p).map f).sum =
      ∑ j ∈ Finset.range l.length, ((l[j]?.filter p).map f).getD 0
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      ← sum_filter_map_eq_sum_range p f l]
    cases passes : p a
    · simp [passes, Option.filter_some]
    · simp [passes, Option.filter_some]
      omega


/-- What the queued partial withdrawals of one step pay a validator. -/
private def stepQueuePaid {x y : ForkedBeaconState preset} :
    Step config checks x y → ValidatorIndex → ℕ
  | .block (before := before) _ signed _ _, v =>
    blockQueuePaid (config := config) (checks := checks) before signed.message v
  | .slot _, _ => 0

/-- What the queued partial withdrawals of a run pay a validator. -/
private def runQueuePaid {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ValidatorIndex → ℕ
  | _, .nil, _ => 0
  | _, .snoc pre step, v => runQueuePaid pre v + stepQueuePaid step v

/-- Inside one epoch from Electra, take a run.

The queue of its last state is the queue of its first state, less a prefix. -/
private theorem run_partialLedger {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (electra : .pectra ≤ x.fork) :
    ∀ electra' : .pectra ≤ y.fork,
    ∃ (appended : List PendingPartialWithdrawal) (consumed : ℕ) (paid : ℕ → ℕ),
      let ledger := (x.state.pendingPartialWithdrawals electra).data.toList ++ appended
      consumed ≤ ledger.length ∧
      (y.state.pendingPartialWithdrawals electra').data.toList = ledger.drop consumed ∧
      -- Entries that are not yet withdrawable may be appended to it.
      (∀ a ∈ appended, getCurrentEpoch x.state < a.withdrawableEpoch) ∧
      -- The run pays each validator only from the consumed prefix.
      (∀ j, consumed ≤ j → paid j = 0) ∧
      -- The run pays at most the amount of each entry.
      --
      -- It pays only from entries withdrawable by the epoch.
      (∀ j < consumed, ∃ w, ledger[j]? = some w ∧ paid j ≤ w.amount.toNat ∧
        (0 < paid j → w.withdrawableEpoch ≤ getCurrentEpoch x.state)) ∧
      ∀ v, runQueuePaid tail v = ∑ j ∈ (Finset.range consumed).filter
        (fun j => ledger[j]?.map (·.validatorIndex) = some v), paid j := by
  refine Run.induction_of_same_epoch
    (motive := fun w r => getCurrentEpoch w.state = getCurrentEpoch x.state →
      ∀ electra' : .pectra ≤ w.fork,
      ∃ (appended : List PendingPartialWithdrawal) (consumed : ℕ) (paid : ℕ → ℕ),
        let ledger := (x.state.pendingPartialWithdrawals electra).data.toList ++ appended
        consumed ≤ ledger.length ∧
        (w.state.pendingPartialWithdrawals electra').data.toList = ledger.drop consumed ∧
        (∀ a ∈ appended, getCurrentEpoch x.state < a.withdrawableEpoch) ∧
        (∀ j, consumed ≤ j → paid j = 0) ∧
        (∀ j < consumed, ∃ w, ledger[j]? = some w ∧ paid j ≤ w.amount.toNat ∧
          (0 < paid j → w.withdrawableEpoch ≤ getCurrentEpoch x.state)) ∧
        ∀ v, runQueuePaid r v = ∑ j ∈ (Finset.range consumed).filter
          (fun j => ledger[j]?.map (·.validatorIndex) = some v), paid j)
    ?_ ?_ ?_ tail same same
  · intro _ _
    refine ⟨[], 0, fun _ => 0, ?_⟩
    simp [runQueuePaid]
  · intro f s t engine signed due ok pre ih epochT electraT
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    have epochS : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epochT]
      simp only [getCurrentEpoch, processBlock_slot processed]
    obtain ⟨appended, consumed, paid, bounded, queue, charged, beyond, entries, sums⟩ :=
      ih epochS electraT
    obtain ⟨headed, partials, count, parentNew, new, stateOk, headedEpoch, extendedQueue,
      parentLate, readOk, stepQueue, late⟩ := block_partialLedger electraT processed
    obtain ⟨pay, counted, stepBeyond, stepEntries, stepSums⟩ := queueRead_ledger readOk
    have paidBlock : ∀ v, stepQueuePaid (Step.block engine signed due ok) v =
        withdrawnFrom partials v := by
      intro v
      simp only [stepQueuePaid, blockQueuePaid, electraT, ↓reduceDIte, stateOk, queuePaidAt,
        readOk, Except.map, Except.toOption, Option.getD_some]
    rw [headedEpoch] at stepEntries
    generalize ledgerDef : (x.state.pendingPartialWithdrawals electra).data.toList ++
      appended = ledger at bounded queue entries sums
    -- The entries that the parent appends extend the ledger, after the consumed prefix.
    have queueL : (headed.pendingPartialWithdrawals electraT).data.toList =
        (ledger ++ parentNew).drop consumed := by
      rw [extendedQueue, queue, List.drop_append_of_le_length bounded]
    have boundedL : consumed ≤ (ledger ++ parentNew).length := by
      rw [List.length_append]
      omega
    have entriesL : ∀ j < consumed, ∃ w, (ledger ++ parentNew)[j]? = some w ∧
        paid j ≤ w.amount.toNat ∧
          (0 < paid j → w.withdrawableEpoch ≤ getCurrentEpoch x.state) := by
      intro j small
      obtain ⟨w, found, rest⟩ := entries j small
      exact ⟨w, (List.getElem?_append_left (by omega)).trans found, rest⟩
    have sumsL : ∀ v, runQueuePaid pre v = ∑ j ∈ Finset.range consumed,
        if (ledger ++ parentNew)[j]?.map (·.validatorIndex) = some v then paid j else 0 := by
      intro v
      rw [sums v, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j member => ?_
      rw [List.getElem?_append_left (by have := Finset.mem_range.mp member; omega)]
    have extended : (x.state.pendingPartialWithdrawals electra).data.toList ++
        (appended ++ parentNew ++ new) = ledger ++ parentNew ++ new := by
      rw [← ledgerDef]
      simp only [List.append_assoc]
    clear entries sums queue
    generalize ledgerL : ledger ++ parentNew = L at queueL boundedL entriesL sumsL extended
    have middleLength : (headed.pendingPartialWithdrawals electraT).data.toList.length =
        L.length - consumed := by rw [queueL, List.length_drop]
    have within : consumed + count ≤ L.length := by omega
    refine ⟨appended ++ parentNew ++ new, consumed + count,
      fun j => if j < consumed then paid j else pay (j - consumed), ?_⟩
    have prefixAt : ∀ j < L.length, (L ++ new)[j]? = L[j]? :=
      fun j small => List.getElem?_append_left small
    intro ledger'
    simp only [ledger', extended]
    refine ⟨by simp only [List.length_append]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stepQueue, queueL, List.drop_drop, List.drop_append_of_le_length within]
    · intro a member
      rcases List.mem_append.mp member with member | member
      · rcases List.mem_append.mp member with member | member
        · exact charged a member
        · exact epochS ▸ parentLate a member
      · exact epochS ▸ late a member
    · intro j large
      have notOld : ¬ j < consumed := by omega
      simp only [notOld, ↓reduceIte]
      exact stepBeyond _ (by omega)
    · intro j small
      by_cases old : j < consumed
      · obtain ⟨w, found, bound, due⟩ := entriesL j old
        refine ⟨w, (prefixAt j (by omega)).trans found, by simpa [old] using bound, ?_⟩
        intro positive
        simp only [old, ↓reduceIte] at positive
        exact due positive
      · obtain ⟨w, found, bound, due⟩ := stepEntries (j - consumed) (by omega)
        refine ⟨w, ?_, by simpa [old] using bound, ?_⟩
        · rw [prefixAt j (by omega), ← found, queueL, List.getElem?_drop]
          congr 1
          omega
        · intro positive
          simp only [old, ↓reduceIte] at positive
          exact epochS ▸ due positive
    · intro v
      simp only [runQueuePaid, sumsL v, paidBlock v, stepSums v, Finset.sum_filter,
        Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun j member => ?_
        have small := Finset.mem_range.mp member
        simp [small, prefixAt j (by omega)]
      · refine Finset.sum_congr rfl fun k member => ?_
        have small := Finset.mem_range.mp member
        rw [prefixAt (consumed + k) (by omega), queueL, List.getElem?_drop]
        simp
  · intro middle last cached next pre ok lastEq cachedOk epochNext ih epochLast electraLast
    subst lastEq
    have epochMiddle : getCurrentEpoch middle.state = getCurrentEpoch x.state :=
      epochNext.symm.trans epochLast
    obtain ⟨appended, consumed, paid, bounded, queue, charged, beyond, entries, sums⟩ :=
      ih epochMiddle electraLast
    obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
    refine ⟨appended, consumed, paid, bounded, ?_, charged, beyond, entries, fun v => ?_⟩
    · rw [← queue, cachedEq]
    · simp only [runQueuePaid, stepQueuePaid, Nat.add_zero]
      exact sums v

/-- Inside one epoch from Electra, take a run and a validator.

The run pays the validator from the queue at most its entries in the run's first queue.

Only the entries withdrawable by the epoch count. -/
private theorem runQueuePaid_le {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (electra : .pectra ≤ x.fork)
    (electra' : .pectra ≤ y.fork) (v : ValidatorIndex) :
    runQueuePaid tail v ≤
      (((x.state.pendingPartialWithdrawals electra).data.toList.filter fun w =>
        w.validatorIndex.toNat = v.toNat ∧ w.withdrawableEpoch ≤ getCurrentEpoch x.state).map
          (·.amount.toNat)).sum := by
  obtain ⟨appended, consumed, paid, -, -, charged, -, entries, sums⟩ :=
    run_partialLedger tail same electra electra'
  generalize getCurrentEpoch x.state = epoch at *
  generalize queueDef : (x.state.pendingPartialWithdrawals electra).data.toList = queue at *
  let due (j : ℕ) := ((queue[j]?.filter fun w =>
    w.validatorIndex.toNat = v.toNat ∧ w.withdrawableEpoch ≤ epoch).map (·.amount.toNat)).getD 0
  have bound : ∀ j ∈ Finset.range consumed,
      (if (queue ++ appended)[j]?.map (·.validatorIndex) = some v then paid j else 0) ≤
        if j < queue.length then due j else 0 := by
    intro j member
    obtain ⟨w, found, cap, paidDue⟩ := entries j (Finset.mem_range.mp member)
    by_cases positive : 0 < paid j
    swap
    · have zero : paid j = 0 := by omega
      simp [zero]
    have withdrawable := paidDue positive
    by_cases old : j < queue.length
    · have read : queue[j]? = some w := by rwa [List.getElem?_append_left old] at found
      simp only [found, read, Option.map_some, Option.some.injEq, old, ↓reduceIte, due,
        Option.filter_some]
      by_cases named : w.validatorIndex = v
      · simp [named, withdrawable, cap]
      · simp [named]
    · exfalso
      rw [List.getElem?_append_right (by omega)] at found
      have late := charged w (List.mem_of_getElem? found)
      exact absurd withdrawable (UInt64.not_le.mpr late)
  rw [sums v, Finset.sum_filter, sum_filter_map_eq_sum_range]
  calc _ ≤ ∑ j ∈ Finset.range consumed, if j < queue.length then due j else 0 :=
      Finset.sum_le_sum bound
    _ ≤ ∑ j ∈ Finset.range queue.length, due j := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (by intro j member; exact Finset.mem_range.mpr (Finset.mem_filter.mp member).2)
        (by intros; exact Nat.zero_le _)

/-- From Electra, the read of the queue pays at most the partial withdrawals of one sweep. -/
private theorem queueRead_size {f : Fork} {s : BeaconState preset f} {electra : .pectra ≤ f}
    {partials : Array Withdrawal} {count : ℕ}
    (computed : queueRead s electra = .ok (partials, count)) :
    partials.size ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat := by
  unfold queueRead at computed
  split at computed
  · split at computed
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨⟨builders, index, _⟩, -, ⟨partials', next, count'⟩, read, same⟩ := computed
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact getPendingPartialWithdrawals_size_le read
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      exact Nat.zero_le _
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨⟨partials', next, count'⟩, read, same⟩ := computed
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact getPendingPartialWithdrawals_size_le read

/-- The queued partial withdrawals of one block pay at most the validators that one sweep may pay.
-/
private theorem blockQueuePaid_support {fork : Fork} (before : BeaconState preset fork)
    (block : BeaconBlock preset fork) :
    ∃ indices : Finset ValidatorIndex,
      indices.card ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
      ∀ v, blockQueuePaid (config := config) (checks := checks) before block v ≠ 0 →
        v ∈ indices := by
  by_cases electra : .pectra ≤ fork
  · cases stateOk : withdrawalState (config := config) (checks := checks) before block with
    | error =>
      exact ⟨∅, by simp, fun v paid => by
        simp [blockQueuePaid, electra, stateOk, Except.map, Except.toOption] at paid⟩
    | ok headed =>
      cases readOk : queueRead headed electra with
      | error =>
        exact ⟨∅, by simp, fun v paid => by
          simp [blockQueuePaid, electra, stateOk, queuePaidAt, readOk, Except.map,
            Except.toOption] at paid⟩
      | ok result =>
        obtain ⟨partials, count⟩ := result
        refine ⟨(partials.toList.map (·.validatorIndex)).toFinset, ?_, fun v paid => ?_⟩
        · refine (List.toFinset_card_le _).trans ?_
          simp only [List.length_map, Array.length_toList]
          exact queueRead_size readOk
        · simp only [blockQueuePaid, electra, dite_true, stateOk, queuePaidAt, readOk,
            Except.map, Except.toOption, Option.getD_some, withdrawnFrom] at paid
          obtain ⟨amount, inside, positive⟩ := List.exists_mem_ne_zero_of_sum_ne_zero paid
          obtain ⟨w, kept, rfl⟩ := List.mem_map.mp inside
          obtain ⟨present, named⟩ := List.mem_filter.mp kept
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, present, by simpa using named⟩)
  · exact ⟨∅, by simp, fun v paid => by simp [blockQueuePaid, electra] at paid⟩

/-- Inside one epoch, take a run with at most one block.

From the queue, it pays at most as many validators as one sweep may pay.

A run without blocks pays nothing from the queue. -/
private theorem owed_card {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (single : run.blockCount ≤ 1) :
    (∃ owed : Finset ValidatorIndex,
      owed.card ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
      ∀ v, runQueuePaid run v ≠ 0 → v ∈ owed) ∧
    (run.blockCount = 0 → ∀ v, runQueuePaid run v = 0) := by
  refine Run.induction_of_same_epoch
    (motive := fun _ r => r.blockCount ≤ 1 →
      (∃ owed : Finset ValidatorIndex,
        owed.card ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
        ∀ v, runQueuePaid r v ≠ 0 → v ∈ owed) ∧
      (r.blockCount = 0 → ∀ v, runQueuePaid r v = 0))
    ?_ ?_ ?_ run same single
  · exact fun _ => ⟨⟨∅, by simp, fun v paid => by simp [runQueuePaid] at paid⟩,
      fun _ _ => rfl⟩
  · intro f s t engine signed due ok pre ih count
    have none : pre.blockCount = 0 := by simp [Run.blockCount] at count; omega
    have zero := (ih (by omega)).2 none
    obtain ⟨indices, card, covers⟩ := blockQueuePaid_support s signed.message
    refine ⟨⟨indices, card, fun v paid => covers v ?_⟩, fun blocks => by
      simp [Run.blockCount] at blocks⟩
    simpa [runQueuePaid, zero v, stepQueuePaid] using paid
  · intro _ _ _ _ pre ok _ _ _ ih count
    obtain ⟨⟨owed, card, covers⟩, zero⟩ := ih (by simpa [Run.blockCount] using count)
    refine ⟨⟨owed, card, fun v paid => covers v (by
      simpa [runQueuePaid, stepQueuePaid] using paid)⟩, fun none v => ?_⟩
    simpa [runQueuePaid, stepQueuePaid] using zero (by simpa [Run.blockCount] using none) v

/-! ## The floor of a balance over the blocks of one epoch -/

/-- Take a run inside one epoch, to a registry within its limit.

Each of its blocks keeps the floor of a validator with a sync amount `S`.

Then the balance falls below the smaller of its start and a reference by at most a sum. -/
private theorem run_floor {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (within : y.state.RegistryWithinLimit)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    {v : ValidatorIndex} {EB S : ℕ}
    (unslashed : ∀ w, y.state.validators.data[v.toNat]? = some w → w.slashed = false)
    (step : ∀ {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
      {signed : SignedBeaconBlock preset f},
      applySignedBlock config checks engine s signed true = .ok t →
      Run config checks x ⟨f, s⟩ → Run config checks x ⟨f, t⟩ → t.RegistryWithinLimit →
      getCurrentEpoch s = getCurrentEpoch x.state →
      (∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false) →
      min (actualBalanceAt ⟨f, s⟩ v.toNat) EB ≤ actualBalanceAt ⟨f, t⟩ v.toNat + S +
        min (blockQueuePaid (config := config) (checks := checks) s signed.message v)
          (EB - preset.MIN_ACTIVATION_BALANCE.toNat)) :
    -- The sum adds those sync amounts and the queued payments.
    ∃ extra : ℕ, min (actualBalanceAt x v.toNat) EB ≤
        actualBalanceAt y v.toNat + tail.blockCount * S + extra ∧
      extra ≤ runQueuePaid tail v ∧
      -- With one block, the queued payments count only up to a cap.
      --
      -- That cap is the reference above the activation balance.
      (tail.blockCount ≤ 1 →
        extra ≤ min (runQueuePaid tail v) (EB - preset.MIN_ACTIVATION_BALANCE.toNat)) := by
  refine Run.induction_of_same_epoch
    (motive := fun w r => w.state.RegistryWithinLimit →
      getCurrentEpoch w.state = getCurrentEpoch x.state →
      (∀ u, w.state.validators.data[v.toNat]? = some u → u.slashed = false) →
      ∃ extra : ℕ, min (actualBalanceAt x v.toNat) EB ≤
          actualBalanceAt w v.toNat + r.blockCount * S + extra ∧
        extra ≤ runQueuePaid r v ∧
        (r.blockCount ≤ 1 →
          extra ≤ min (runQueuePaid r v) (EB - preset.MIN_ACTIVATION_BALANCE.toNat)))
    ?_ ?_ ?_ tail same within same unslashed
  · intro _ _ _
    exact ⟨0, by simp [Run.blockCount], Nat.zero_le _, fun _ => Nat.zero_le _⟩
  · intro f s t engine signed due ok pre ih withinT epochT clearT
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    have epochS : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epochT]
      simp only [getCurrentEpoch, processBlock_slot processed]
    have clearS := unslashed_before (Step.block engine signed due ok).slashedPersistence clearT
    have withinS : s.RegistryWithinLimit :=
      Nat.le_trans (frame_processBlock processed).registryGrows withinT
    obtain ⟨extra, floor, paid, single⟩ := ih withinS epochS clearS
    have blockFloor := step ok pre (pre.snoc (.block engine signed due ok)) withinT epochS clearT
    refine ⟨extra + min (blockQueuePaid (config := config) (checks := checks) s signed.message v)
      (EB - preset.MIN_ACTIVATION_BALANCE.toNat), ?_, ?_, ?_⟩
    · simp only [Run.blockCount, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [runQueuePaid, stepQueuePaid]
      have := Nat.min_le_left
        (blockQueuePaid (config := config) (checks := checks) s signed.message v)
        (EB - preset.MIN_ACTIVATION_BALANCE.toNat)
      omega
    · intro count
      simp only [Run.blockCount] at count
      have none : pre.blockCount = 0 := by omega
      have zero := (owed_card pre epochS (by omega)).2 none v
      have extraZero : extra = 0 := by
        have := single (by omega)
        rw [zero] at this
        omega
      simp only [runQueuePaid, stepQueuePaid, zero, Nat.zero_add, extraZero]
      exact Nat.le_refl _
  · intro middle last cached next pre ok lastEq cachedOk epochNext ih withinLast epochLast
      clearLast
    have clearMiddle := unslashed_before (Step.slot ok).slashedPersistence clearLast
    have withinMiddle : middle.state.RegistryWithinLimit :=
      Nat.le_trans (registryGrows_of_chainSteps (Run.nil.snoc (.slot ok)).chainSteps) withinLast
    subst lastEq
    obtain ⟨extra, floor, paid, single⟩ :=
      ih withinMiddle (epochNext.symm.trans epochLast) clearMiddle
    obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
    refine ⟨extra, ?_, ?_, ?_⟩
    · simpa [Run.blockCount, actualBalanceAt, cachedEq] using floor
    · simpa [runQueuePaid, stepQueuePaid] using paid
    · intro count
      simpa [runQueuePaid, stepQueuePaid] using single (by simpa [Run.blockCount] using count)

/-! ## What every reachable state keeps -/

/-- Every state of a run from genesis keeps the invariant of the transition. -/
private theorem reach_invariant {g x : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (run : Run config checks g x) :
    Invariant x.state :=
  run.invariant genesis.invariant

/-- Justification and finalization keep the registry, the balances, the slot and the scores. -/
private theorem justification_same {f : Fork} {s t : BeaconState preset f}
    (ok : processJustificationAndFinalization s = .ok t) :
    t.validators = s.validators ∧ t.balances = s.balances ∧ t.slot = s.slot ∧
      t.inactivityScores = s.inactivityScores := by
  obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok ok
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
    exact ⟨by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest]⟩

/-- Inside one epoch, a run keeps each inactivity score of its first state. -/
private theorem scores_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) {i : ℕ}
    (inside : i < x.state.validators.data.size) (ax : .altair ≤ x.fork) (ay : .altair ≤ y.fork) :
    (y.state.inactivityScores ay).data[i]? = (x.state.inactivityScores ax).data[i]? :=
  Run.induction_of_same_epoch
    (motive := fun w _ => ∀ aw : .altair ≤ w.fork,
      (w.state.inactivityScores aw).data[i]? = (x.state.inactivityScores ax).data[i]?)
    (fun _ => rfl)
    (fun _ _ _ ok pre ih aw => by
      have grows := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      rw [scoreKept_processBlock blockRun.processedOk grows aw]
      exact ih aw)
    (fun _ _ lastEq cachedOk _ ih aw => by
      subst lastEq
      obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
      subst cachedEq
      exact ih aw)
    tail same ay

/-- Inside one epoch, a run keeps the finalized checkpoint of its first state. -/
private theorem finalized_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    y.state.finalizedCheckpoint = x.state.finalizedCheckpoint :=
  Run.induction_of_same_epoch
    (motive := fun w _ => w.state.finalizedCheckpoint = x.state.finalizedCheckpoint)
    rfl
    (fun _ _ _ ok _ ih => by
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      exact (frame_processBlock run.processedOk).finalized.trans ih)
    (fun _ _ lastEq cachedOk _ ih => by
      subst lastEq
      obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
      subst cachedEq
      exact ih)
    tail same

/-- Before Electra, a run inside one epoch pays nothing from a queue of partial withdrawals. -/
private theorem runQueuePaid_of_lt_electra {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (early : ¬ .pectra ≤ y.fork)
    (v : ValidatorIndex) : runQueuePaid tail v = 0 :=
  Run.induction_of_same_epoch
    (motive := fun w r => ¬ .pectra ≤ w.fork → runQueuePaid r v = 0)
    (fun _ => rfl)
    (fun _ _ _ _ _ ih early => by
      simp only [runQueuePaid, stepQueuePaid, blockQueuePaid, early, ↓reduceDIte, Nat.add_zero]
      exact ih early)
    (fun _ _ lastEq _ _ ih early => by
      subst lastEq
      simp only [runQueuePaid, stepQueuePaid, Nat.add_zero]
      exact ih early)
    tail same early

/-- Before Altair, the rewards pass lowers a balance by at most three base rewards and a charge.

The base reward is any bound on each successful read of it at the validator.

The charge is zero outside a leak of inactivity.

In a leak it is at most four base rewards and a share of the effective balance.

That share is the finality delay over the inactivity penalty quotient. -/
private theorem rewards_fall_of_lt_altair {f : Fork} {s after : BeaconState preset f}
    (before : f < .altair) (within : s.RegistryWithinLimit)
    (computed : processRewardsAndPenalties config s = .ok after)
    (j : ℕ) (inside : j < s.validators.data.size)
    {base : ℕ} (based : ∀ total reward, getTotalActiveBalance s = .ok total →
      getBaseReward s total j.toUInt64 = .ok reward → reward.toNat ≤ base) :
    ∃ charge : ℕ, ((s.balances.data[j]?).map (·.toNat)).getD 0 ≤
        ((after.balances.data[j]?).map (·.toNat)).getD 0 + 3 * base + charge ∧
      (charge = 0 ∨ ∃ delay, getFinalityDelay s = .ok delay ∧
        preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay ∧
        charge ≤ 4 * base + s.validators.data[j].effectiveBalance.toNat * delay.toNat /
          (parameters preset f).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact ⟨0, by omega, .inl rfl⟩
  obtain ⟨rewards, penalties, deltasOk, each⟩ :=
    processRewardsAndPenalties_balances_of_lt_altair before genesis computed
  obtain ⟨balance, found, -, afterRead⟩ := (each j).1 inside
  obtain ⟨⟨sourceRewards, sourcePenalties⟩, ⟨targetRewards, targetPenalties⟩,
    ⟨headRewards, headPenalties⟩, inclusion, ⟨inactivityRewards, inactivityPenalties⟩, sourceOk,
    targetOk, headOk, inclusionOk, inactivityOk, sums⟩ := getAttestationDeltas_getD before deltasOk
  have penaltySum := (sums j inside).2
  dsimp only at penaltySum
  -- Each kind of vote charges at most one base reward.
  have component : ∀ {attestations : Array (PendingAttestation preset)}
      {rewards penalties : Array Gwei},
      getAttestationComponentDeltas s attestations = .ok (rewards, penalties) →
      (penalties.getD j 0).toNat ≤ base := by
    intro attestations rewards penalties ok
    obtain ⟨total, attesters, attesting, totalOk, -, -, facts⟩ :=
      getAttestationComponentDeltas_getD within.indexable ok
    obtain ⟨eligible, -, no, yes⟩ := facts j inside
    cases eligible with
    | false => simp [(no rfl).2]
    | true =>
      obtain ⟨reward, rewardOk, present, absent⟩ := yes rfl
      by_cases member : j.toUInt64 ∈ attesters
      · obtain ⟨-, -, -, zero⟩ := present member
        simp [zero]
      · rw [(absent member).2]
        exact based total reward totalOk rewardOk
  have sourceLe : (sourcePenalties.getD j 0).toNat ≤ base := by
    simp only [getSourceDeltas, bind_ok_iff] at sourceOk
    obtain ⟨_, _, ok⟩ := sourceOk
    exact component ok
  have targetLe : (targetPenalties.getD j 0).toNat ≤ base := by
    simp only [getTargetDeltas, bind_ok_iff] at targetOk
    obtain ⟨_, _, ok⟩ := targetOk
    exact component ok
  have headLe : (headPenalties.getD j 0).toNat ≤ base := by
    simp only [getHeadDeltas, bind_ok_iff] at headOk
    obtain ⟨_, _, ok⟩ := headOk
    exact component ok
  -- The balance after the pass is the old balance plus the reward, less the penalty.
  have afterValue : ((after.balances.data[j]?).map (·.toNat)).getD 0 =
      (balance + rewards.getD j 0).toNat - (penalties.getD j 0).toNat := by
    simp [afterRead, toNat_saturatingSub]
  have raised : balance.toNat ≤ (balance + rewards.getD j 0).toNat := by
    have fits := ((each j).1 inside)
    obtain ⟨balance', found', fits', -⟩ := fits
    rw [found, Option.some.injEq] at found'
    subst balance'
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits']
    omega
  have before' : ((s.balances.data[j]?).map (·.toNat)).getD 0 = balance.toNat := by
    simp [found]
  refine ⟨(inactivityPenalties.getD j 0).toNat, ?_, ?_⟩
  · rw [before', afterValue]
    omega
  -- The inactivity penalty is zero outside a leak.
  obtain ⟨-, leak, leakOk, calm, leaking⟩ :=
    getInactivityPenaltyDeltas_getD_of_lt_altair before within.indexable inactivityOk
  cases leak with
  | false => exact .inl (by rw [calm rfl j]; rfl)
  | true =>
    obtain ⟨attestations, attesters, total, delay, -, -, totalOk, delayOk, entries⟩ := leaking rfl
    obtain ⟨eligible, -, no, yes⟩ := entries j inside
    cases eligible with
    | false => exact .inl (by rw [no rfl]; rfl)
    | true =>
      obtain ⟨reward, rewardOk, value⟩ := yes rfl
      have rewardLe := based total reward totalOk rewardOk
      have long : preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay := by
        simp only [isInInactivityLeak, delayOk, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq, decide_eq_true_eq] at leakOk
        exact leakOk
      refine .inr ⟨delay, delayOk, long, ?_⟩
      have four : BASE_REWARDS_PER_EPOCH.toNat = 4 := rfl
      rw [value, four]
      have fewer : 4 * reward.toNat - reward.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat ≤
          4 * base := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 4 rewardLe)
      by_cases member : j.toUInt64 ∈ attesters
      · simp only [member, ↓reduceIte, Nat.add_zero]
        exact fewer.trans (Nat.le_add_right _ _)
      · simp only [member, ↓reduceIte]
        exact Nat.add_le_add_right fewer _

/-- The arithmetic that closes the fall of a credited voter. -/
private theorem fall_credit_arith {EB after gRewarded gTrue gSub gLow c credit q down inc nS : ℕ}
    (fallZ : EB ≤ after + gRewarded) (gapTrue : gRewarded ≤ gTrue) (one : gTrue ≤ gSub)
    (two : gSub ≤ gLow + c + inc + down - 1) (hc : min credit (down + q + nS) = c) :
    EB - after ≤ gLow + (inc + 2 * down + nS + min credit q) := by
  omega

/-! ## The fall of a voter -/

/-- Within one epoch, every state keeps the activity of that epoch, at every fork.

Only blocks change the registry within an epoch, and a block keeps activity. -/
private theorem run_activeKept_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    ActiveKept (getCurrentEpoch x.state) x.state y.state := by
  refine Run.induction_of_same_epoch (fun z _ => getCurrentEpoch z.state = getCurrentEpoch x.state →
      ActiveKept (getCurrentEpoch x.state) x.state z.state)
    (fun _ => ActiveKept.refl _ _) ?_ ?_ tail same same
  · intro _ s t _ _ _ ok _ prior epoch
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have slot := (frame_processBlock run.processedOk).slot
    have before : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epoch]; simp only [getCurrentEpoch, slot]
    exact (prior before).trans ((activeKept_processBlock run.processedOk).mono
      (before ▸ getCurrentEpoch_le_activityFixedEpoch s))
  · intro _ _ _ _ _ _ lastEq cachedOk kept prior epoch
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior (kept.symm.trans epoch)

/-- Within one epoch, no validator's own cap falls.

Only blocks change the registry within an epoch, and a block lowers no cap. -/
private theorem run_capRises (caps : CapOrder preset) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    ∀ (i : ℕ) (v : Validator), x.state.validators.data[i]? = some v → ∃ w,
      y.state.validators.data[i]? = some w ∧
        withdrawalMaxEffectiveBalance preset x.fork v ≤
          withdrawalMaxEffectiveBalance preset y.fork w := by
  refine Run.induction_of_same_epoch (fun z _ => ∀ (i : ℕ) (v : Validator),
      x.state.validators.data[i]? = some v → ∃ w, z.state.validators.data[i]? = some w ∧
        withdrawalMaxEffectiveBalance preset x.fork v ≤
          withdrawalMaxEffectiveBalance preset z.fork w)
    (fun _ v found => ⟨v, found, UInt64.le_refl _⟩) ?_ ?_ tail same
  · intro _ _ _ _ _ _ ok _ prior i v found
    obtain ⟨u, atU, le⟩ := prior i v found
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨w, atW, le'⟩ :=
      Internal.withdrawalMaxEffectiveBalance_processBlock caps run.processedOk i u atU
    exact ⟨w, atW, UInt64.le_trans le le'⟩
  · intro _ _ _ _ _ _ lastEq cachedOk _ prior
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior

/-- The fall of a riser's effective balance over the end of an epoch, if it is never slashed.

It is `effectiveFall_le_of_scales`'s bound for keys active at some epoch that `R` fixes.

A pending key is such a riser. -/
theorem effectiveFall_le_of_scales_risers
    -- The epoch starts at `R`, right after its epoch transition.
    --
    -- A boundary run of at most one block leads to `T`, the block state of the target.
    --
    -- One branch leads from `T` to the call's state `P`, inside the epoch.
    --
    -- Another branch leads from `T` to `y` in the next epoch.
    {g R T P y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (boundary : Run config checks R T) (tailP : Run config checks T P)
    (tailS : Run config checks T y) (caps : CapOrder preset)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Izar, the upgrade delays fit.
    (delays : .izar ≤ R.fork → config.UpgradeDelayFits)
    -- From PQ, the seed lookahead keeps each attesting-set member in the registry.
    (lookahead : .pq ≤ R.fork →
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- From PQ, `max 1 (scale i)` bounds the orbit scaling of member `i`'s rewards at the epoch end.
    {scale : ValidatorIndex → ℕ}
    (orbit : ∀ (pq : .pq ≤ P.fork) set, getAttestingSet P.state pq (getPreviousEpoch P.state) =
      .ok set → ∀ i ∈ set.orbit.data,
        set.orbitCandidateCount.toNat ≤ max 1 (scale i) * set.orbit.data.size)
    -- The hysteresis holds at `R`.
    --
    -- The registry at `y` is within its limit.
    (hysteresis : Hysteresis R.state) (within : y.state.RegistryWithinLimit)
    (boundaryEpoch : getCurrentEpoch T.state = getCurrentEpoch R.state)
    (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    (single : boundary.blockCount ≤ 1) {m n : ℕ} (counted : boundary.blockCount + m ≤ n)
    (credit : ValidatorIndex → ℕ)
    -- The risers: each is active at `P` at some epoch from `P`'s on, up to the fixed epoch.
    (riser : ℕ → Bool)
    (risers : ∀ i, riser i = true → ∃ ep, getCurrentEpoch P.state ≤ ep ∧
      ep ≤ activityFixedEpoch R.state ∧ isActiveAt P.state ep i = true) :
    -- Every read is at `P`, except the queue of partial withdrawals, which is read at `T`.
    let state := P.state
    let epoch := getCurrentEpoch state
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let slots := preset.SLOTS_PER_EPOCH.toNat
    let p := parameters preset P.fork
    let validator (i : ℕ) := state.validators.data[i]?
    let effective (i : ℕ) := balanceAt state i
    let actual (i : ℕ) := ((state.balances.data[i]?).map (·.toNat)).getD 0
    let totalGwei := (getBaseRewardTotal config state).toOption.getD 0
    let base (i : ℕ) := ((getBaseReward state totalGwei (UInt64.ofNat i)).toOption.getD 0).toNat
    let seatReward := if .altair ≤ P.fork then ((syncParticipantReward state).toOption.getD 0).toNat
      else 0
    let seats (i : ℕ) := if altair : .altair ≤ P.fork ∧ P.fork < .izar then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    let sync (i : ℕ) := seats i * seatReward
    let score (i : ℕ) := if altair : .altair ≤ P.fork then
        (((state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0
    let delay := ((getFinalityDelay state).toOption.getD 0).toNat
    let inactivity (i : ℕ) := if .altair ≤ P.fork then
        effective i * (score i + config.INACTIVITY_SCORE_BIAS.toNat) /
          (config.INACTIVITY_SCORE_BIAS.toNat * p.INACTIVITY_PENALTY_QUOTIENT.toNat)
      else if preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY.toNat < delay then
        4 * base i + effective i * delay / p.INACTIVITY_PENALTY_QUOTIENT.toNat
      else 0
    -- From PQ the orbit scales the base penalty of validator `i` by at most `max 1 (scale i)`.
    let penalty (i : ℕ) :=
      (if .pq ≤ P.fork then base i * max 1 (scale (UInt64.ofNat i))
        else if .altair ≤ P.fork then base i else 3 * base i) + inactivity i + slots * sync i
    let syncP (i : ℕ) := n * sync i
    let partials (i : ℕ) := if electra : .pectra ≤ T.fork then
        (((T.state.pendingPartialWithdrawals electra).data.toList.filter fun w =>
          w.validatorIndex.toNat = i ∧ w.withdrawableEpoch ≤ epoch).map (·.amount.toNat)).sum
      else 0
    -- The update of an effective balance lowers it only when it crosses the downward band.
    --
    -- That update reads the balance after the rewards pass.
    let fall (i : ℕ) :=
      -- From the call's state to that pass, the balance falls by at most the sum of three amounts.
      --
      -- The first two are the sync penalties and the queued partial withdrawals that are due.
      --
      -- The third is the penalties of that pass.
      --
      -- The withdrawal sweep pays only the excess above the largest effective balance.
      --
      -- So the bound reads the smaller of the balance and the effective balance.
      let low := min (actual i - syncP i) (effective i) - (partials i + penalty i)
      if effective i ≤ low + preset.downwardBand then 0 else effective i - (low - low % inc)
    -- From Electra an effective balance reaches `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    let maskCap := if .pectra ≤ P.fork then
        preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
          (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - preset.MIN_ACTIVATION_BALANCE.toNat)
      else 0
    -- A validator's own largest effective balance, read at `R`.
    let capR (i : ℕ) := ((R.state.validators.data[i]?).map fun w =>
        (withdrawalMaxEffectiveBalance preset R.fork w).toNat).getD 0
    (∀ v : ValidatorIndex,
      actualBalanceAt P v.toNat ≤ actualBalanceAt T v.toNat + m * sync v.toNat + credit v) →
    -- A queued amount is what the boundary block's queued payments took from a voter.
    --
    -- It is capped at its effective balance above the activation balance.
    ∃ (below : ValidatorIndex → ℕ) (owed : Finset ValidatorIndex),
      -- Those amounts add up to at most what one sweep can pay below the largest effective balance.
      (∀ v, v ∉ owed → below v = 0) ∧ ∑ v ∈ owed, below v ≤ maskCap ∧
      ∀ v : ValidatorIndex, riser v.toNat = true →
        ((y.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false →
        -- Take a voter whose balance on the branch of `P` rose by at most its sync rewards.
        effective v.toNat - effectiveAt y v.toNat ≤ fall v.toNat +
          -- Take a voter credited more on that branch.
          --
          -- It falls by at most one increment, two downward bands, its sync amount and a term.
          --
          -- That term is the smaller of its credit and a queued amount.
          (if credit v = 0 then 0
           else inc + 2 * preset.downwardBand + syncP v.toNat + min (credit v) (below v)) +
          -- From PQ an effective balance can exceed the voter's own cap.
          --
          -- The update then clamps it to that cap.
          --
          -- A voter above its cap at `R` may fall by its whole effective balance.
          (if .pq ≤ P.fork ∧ capR v.toNat < effective v.toNat then effective v.toNat else 0) := by
  intro state epoch inc slots p validator effective actual totalGwei
    base seatReward seats sync score delay inactivity penalty syncP partials fall
    maskCap capR creditBound
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := withdrawDelay
  -- The branch of `y` leaves the epoch at one slot.
  have nextT : (getCurrentEpoch y.state).toNat = (getCurrentEpoch T.state).toNat + 1 := by
    rw [boundaryEpoch]; exact next
  obtain ⟨z, z', toZ, edge, fromZ', split, zEpochN, z'EpochN⟩ :=
    tailS.cross_split (getCurrentEpoch T.state).toNat (Nat.le_refl _) (by omega)
  have zEpoch : getCurrentEpoch z.state = getCurrentEpoch T.state := UInt64.toNat_inj.mp zEpochN
  have z'Epoch : getCurrentEpoch z'.state = getCurrentEpoch y.state :=
    UInt64.toNat_inj.mp (z'EpochN.trans nextT.symm)
  -- The slot that leaves the epoch is one step of the branch, so its upgrade loss is charged.
  have edgeLoss : ∀ i, (Step.slot edge : Step config checks z z').mergeLoss i ≤
      tailS.mergeLoss i := fun i => by
    rw [split, Run.mergeLoss_append, Run.mergeLoss]
    omega
  -- The forks inside the epoch.
  have RT : T.fork = R.fork := Run.fork_eq_of_same_epoch boundary boundaryEpoch
  have PT : P.fork = T.fork :=
    Run.fork_eq_of_same_epoch tailP (callEpoch.trans boundaryEpoch.symm)
  have ZT : z.fork = T.fork := Run.fork_eq_of_same_epoch toZ zEpoch
  -- The registries on the branch of `y` are within the limit.
  have withinT : T.state.RegistryWithinLimit :=
    Nat.le_trans (registryGrows_of_chainSteps tailS.chainSteps) within
  have withinZ : z.state.RegistryWithinLimit :=
    Nat.le_trans (registryGrows_of_chainSteps (Run.nil.snoc (.slot edge)).chainSteps)
      (Nat.le_trans (registryGrows_of_chainSteps fromZ'.chainSteps) within)
  -- What every state of the epoch reads like the state `R`.
  have readsAt : ∀ {w : ForkedBeaconState preset} (run : Run config checks R w),
      getCurrentEpoch w.state = getCurrentEpoch R.state →
      (w.fork = R.fork ∧ validatorKeys R.state <+: validatorKeys w.state ∧
        ∀ (altair : .altair ≤ w.fork ∧ w.fork < .izar)
          (altair' : .altair ≤ R.fork ∧ R.fork < .izar),
          (w.state.currentSyncCommittee altair).value.pubkeys.toList =
            (R.state.currentSyncCommittee altair').value.pubkeys.toList) ∧
      EffectiveKept R.state w.state ∧
      R.state.validators.data.size ≤ w.state.validators.data.size ∧
      ∀ i, isActiveAt w.state (getCurrentEpoch R.state) i =
        isActiveAt R.state (getCurrentEpoch R.state) i :=
    fun run same => ⟨⟨Run.fork_eq_of_same_epoch run same,
        (validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps
          (by rw [Run.fork_eq_of_same_epoch run same]; exact .refl _)).1,
        fun altair altair' => Run.currentSyncCommittee_eq_of_same_epoch run same altair
          altair'⟩,
      run.effectiveKept_of_same_epoch same, (registryGrows_of_chainSteps run.chainSteps),
      fun i => run_activeKept_of_same_epoch run same _ (UInt64.le_refl _) i⟩
  obtain ⟨⟨-, keysP, committeeP⟩, keptP, growsP, -⟩ :=
    readsAt (boundary.append tailP) callEpoch
  -- Every state of the epoch reads the activity of `R` up to the fixed epoch.
  have fixedAt : ∀ {w : ForkedBeaconState preset} (run : Run config checks R w),
      getCurrentEpoch w.state = getCurrentEpoch R.state →
      ActiveKept (activityFixedEpoch R.state) R.state w.state := fun run same => by
    by_cases early : R.fork < .izar
    · exact activeKept_of_chainSteps_of_beforePq run.chainSteps
        (by rw [Run.fork_eq_of_same_epoch run same]; exact early)
    · exact activeKept_of_chainSteps_of_pq run.chainSteps (Nat.le_of_not_lt early)
  -- Each member of `R`'s attesting sets names one of its validators.
  have inRangeR : AttestingSetsInRange R.state := by
    by_cases pq : Fork.pq ≤ R.fork
    · exact (Run.attestingSetsWellFormed (lookahead pq) history
        (.of_lt (by rw [genesis.phase0]; decide) _)).inRange
    · exact .of_lt (Nat.lt_of_not_le pq) _
  -- Every state of the epoch reads the total of `R`, errors included.
  have totalAt : ∀ {w : ForkedBeaconState preset} (run : Run config checks R w),
      getCurrentEpoch w.state = getCurrentEpoch R.state →
      getTotalActiveBalance w.state = getTotalActiveBalance R.state :=
    fun run same => run.totalActive_of_same_epoch same inRangeR
  have totalP : getTotalActiveBalance state = getTotalActiveBalance R.state :=
    totalAt (boundary.append tailP) callEpoch
  -- Every state of the epoch reads the base reward total of `R`, errors included.
  have baseTotalAt : ∀ {w : ForkedBeaconState preset} (run : Run config checks R w),
      getCurrentEpoch w.state = getCurrentEpoch R.state →
      getBaseRewardTotal config w.state = getBaseRewardTotal config R.state :=
    fun run same => run.baseRewardTotal_of_same_epoch same
  -- The validators that the boundary block pays from the queue.
  obtain ⟨⟨owed, owedCard, covers⟩, -⟩ := owed_card boundary boundaryEpoch single
  refine ⟨fun v => min (runQueuePaid boundary v)
    (effective v.toNat - preset.MIN_ACTIVATION_BALANCE.toNat), owed, ?_, ?_, ?_⟩
  · intro v absent
    have zero : runQueuePaid boundary v = 0 := by
      by_contra paid
      exact absent (covers v paid)
    simp [zero]
  · by_cases electra : .pectra ≤ P.fork
    swap
    · -- Before Electra there is no queue, so the boundary block pays nothing from it.
      have zero : ∀ v, runQueuePaid boundary v = 0 :=
        runQueuePaid_of_lt_electra boundary boundaryEpoch (by rw [← PT]; exact electra)
      simp [zero]
    let top := preset.MAX_EFFECTIVE_BALANCE_ELECTRA
    have each : ∀ v ∈ owed, min (runQueuePaid boundary v)
        (effective v.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) ≤
        top.toNat - preset.MIN_ACTIVATION_BALANCE.toNat := by
      intro v _
      refine (Nat.min_le_right _ _).trans (Nat.sub_le_sub_right ?_ _)
      cases read : P.state.validators.data[v.toNat]? with
      | none => simp [effective, balanceAt, state, read]
      | some val =>
        have capped := ((history.append boundary).append tailP).effectiveBalance_capped genesis
          caps val (Array.mem_of_getElem? read)
        -- The largest cap of the fork is `top`.
        have topLe : capMaxAt preset P.fork ≤ top := by
          simp only [capMaxAt, top, electra, ↓reduceIte]
          exact UInt64.le_refl _
        have := UInt64.le_iff_toNat_le.mp (UInt64.le_trans capped topLe)
        simpa [effective, balanceAt, state, read] using this
    calc _ ≤ ∑ v ∈ owed, (top.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) :=
          Finset.sum_le_sum each
      _ = owed.card * (top.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by simp
      _ ≤ maskCap := by
        simp only [maskCap, electra, ↓reduceIte]
        exact Nat.mul_le_mul_right _ owedCard
  · intro v riserV clearY
    -- The validator is not slashed at `y`, so at no state before it.
    have clearAtY : ∀ w, y.state.validators.data[v.toNat]? = some w → w.slashed = false := by
      intro w read
      simpa [read] using clearY
    have clearZ' := unslashed_before fromZ'.slashedPersistence clearAtY
    have clearZ := unslashed_before (Step.slot edge).slashedPersistence clearZ'
    have clearT := unslashed_before tailS.slashedPersistence clearAtY
    -- The validator at `R`, active at its riser epoch, which is not before the epoch.
    obtain ⟨ep, epLow, epHigh, activeEpP⟩ := risers v.toNat riserV
    have epR : getCurrentEpoch R.state ≤ ep := by rw [← callEpoch]; exact epLow
    have activeR : isActiveAt R.state ep v.toNat = true := by
      rw [← fixedAt (boundary.append tailP) callEpoch ep epHigh v.toNat]
      exact activeEpP
    obtain ⟨valR, foundR, isActiveR⟩ := isActiveAt_eq_true_iff.mp activeR
    have insideR := (Array.getElem?_eq_some_iff.mp foundR).1
    have effEq : effective v.toNat = valR.effectiveBalance.toNat := by
      show effectiveAt P v.toNat = _
      rw [keptP v.toNat insideR]
      simp [effectiveAt, foundR]
    -- A voter above its own cap at `R` is charged its whole effective balance.
    by_cases over : .pq ≤ P.fork ∧ capR v.toNat < effective v.toNat
    · simp only [over, and_self, ↓reduceIte]
      omega
    simp only [over, ↓reduceIte, Nat.add_zero]
    -- Otherwise it is within its own cap at `R`, and so at every later state of the epoch.
    have cappedR : valR.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset R.fork valR := by
      by_cases pq : .pq ≤ P.fork
      · have le : effective v.toNat ≤ capR v.toNat := Nat.le_of_not_lt fun lt => over ⟨pq, lt⟩
        simp only [capR, foundR, Option.map_some, Option.getD_some] at le
        exact UInt64.le_iff_toNat_le.mpr (effEq ▸ le)
      · exact history.effectiveBalance_capped_of_lt_pq genesis caps
          (by rw [← RT, ← PT]; exact Nat.lt_of_not_le pq) valR (Array.mem_of_getElem? foundR)
    have cappedAt : ∀ {w : ForkedBeaconState preset} (toW : Run config checks R w),
        getCurrentEpoch w.state = getCurrentEpoch R.state → ∀ val,
        w.state.validators.data[v.toNat]? = some val →
        val.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset w.fork val := by
      intro w toW wEpoch val found
      obtain ⟨-, keptW, -, -⟩ := readsAt toW wEpoch
      obtain ⟨u, foundU, raised⟩ := run_capRises caps toW wEpoch v.toNat valR foundR
      rw [found, Option.some.injEq] at foundU
      subst u
      have effW := keptW v.toNat insideR
      simp only [effectiveAt, found, foundR, Option.map_some, Option.getD_some] at effW
      rw [UInt64.toNat_inj.mp effW]
      exact UInt64.le_trans cappedR raised
    generalize hEB : valR.effectiveBalance.toNat = EB at effEq
    -- The downward band at `R`.
    have invR := reach_invariant genesis history
    obtain ⟨balR, readR⟩ : ∃ b, R.state.balances.data[v.toNat]? = some b :=
      ⟨_, Array.getElem?_eq_getElem (by rw [invR.balancesMatch]; exact insideR)⟩
    have hysR := hysteresis.down v.toNat valR balR foundR readR
    have actualR : actualBalanceAt R v.toNat = balR.toNat := by
      simp [actualBalanceAt, readR]
    rw [hEB] at hysR
    -- The sync amount of the validator, read at any state of the epoch.
    have syncAt : ∀ {w : ForkedBeaconState preset} (toW : Run config checks R w)
        (wEpoch : getCurrentEpoch w.state = getCurrentEpoch R.state)
        (altairW : .altair ≤ w.fork ∧ w.fork < .izar),
        syncSeats w.state altairW.1 v.toNat *
          ((syncParticipantReward w.state).toOption.getD 0).toNat = sync v.toNat := by
      intro w toW wEpoch altairW
      obtain ⟨⟨fEq, keysW, committeeW⟩, keptW, growsW, activeW⟩ := readsAt toW wEpoch
      have altairR : .altair ≤ R.fork ∧ R.fork < .izar := fEq ▸ altairW
      have altairP : .altair ≤ P.fork ∧ P.fork < .izar := by rw [PT, RT]; exact altairR
      have seatsSame : syncSeats w.state altairW.1 v.toNat = seats v.toNat := by
        refine (seats_eq (b := state) altairW altairP ?_ ?_).trans ?_
        · rw [committeeW altairW altairR, committeeP altairP altairR]
        · obtain ⟨u, readW, keyW⟩ := validators_getElem?_of_validatorKeys_prefix keysW foundR
          obtain ⟨u', readP, keyP⟩ := validators_getElem?_of_validatorKeys_prefix keysP foundR
          simp only [state, readW, readP, Option.map_some, keyW, keyP]
        · -- Before PQ the seats of `P` are those that `seats` counts.
          simp only [seats, altairP, syncSeats, ↓reduceDIte]
          rfl
      have rewardSame : ((syncParticipantReward w.state).toOption.getD 0).toNat = seatReward := by
        have same : syncParticipantReward w.state = syncParticipantReward state := by
          have wBefore : ¬ Fork.pq ≤ w.fork := Nat.not_le_of_lt (Nat.lt_trans altairW.2 (by decide))
          have pBefore : ¬ Fork.pq ≤ P.fork := Nat.not_le_of_lt (Nat.lt_trans altairP.2 (by decide))
          simp only [syncParticipantReward, ite_eq_right wBefore, ite_eq_right pBefore,
            totalAt toW wEpoch, totalP]
        simp only [seatReward, altairP, ↓reduceIte, same]
      rw [seatsSame, rewardSame]
    -- Each block of the epoch keeps the floor of the balance.
    have stepFloor : ∀ {X : ForkedBeaconState preset} (histX : Run config checks g X)
        (fromR : Run config checks R X), getCurrentEpoch X.state = getCurrentEpoch R.state →
        ∀ {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
          {signed : SignedBeaconBlock preset f},
          applySignedBlock config checks engine s signed true = .ok t →
          Run config checks X ⟨f, s⟩ → Run config checks X ⟨f, t⟩ → t.RegistryWithinLimit →
          getCurrentEpoch s = getCurrentEpoch X.state →
          (∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false) →
          min (actualBalanceAt ⟨f, s⟩ v.toNat) EB ≤ actualBalanceAt ⟨f, t⟩ v.toNat +
            sync v.toNat + min (blockQueuePaid (config := config) (checks := checks) s
              signed.message v)
              (EB - preset.MIN_ACTIVATION_BALANCE.toNat) := by
      intro X histX fromR XEpoch f s t engine signed ok pre post withinT sEpoch clearAfter
      have toS := fromR.append pre
      have sEpochR : getCurrentEpoch s = getCurrentEpoch R.state := sEpoch.trans XEpoch
      have fEq : f = R.fork := Run.fork_eq_of_same_epoch toS sEpochR
      obtain ⟨-, keptS, -, -⟩ := readsAt toS sEpochR
      have activeAtS : isActiveAt s ep v.toNat = true := by
        rw [show isActiveAt s ep v.toNat = isActiveAt R.state ep v.toNat from
          fixedAt toS sEpochR ep epHigh v.toNat]
        exact activeR
      obtain ⟨valS, foundS, isActiveS⟩ := isActiveAt_eq_true_iff.mp activeAtS
      have effS : valS.effectiveBalance.toNat = EB := by
        have := keptS v.toNat insideR
        simp only [effectiveAt, foundS, foundR, Option.map_some, Option.getD_some] at this
        rw [this, hEB]
      have invS := reach_invariant genesis (histX.append pre)
      have later : getCurrentEpoch s < valS.withdrawableEpoch := by
        have ordered := invS.exitsOrdered valS (Array.mem_of_getElem? foundS)
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActiveS
        rw [sEpochR]
        exact UInt64.lt_of_le_of_lt epR (UInt64.lt_of_lt_of_le isActiveS.2 ordered)
      have capS := cappedAt toS sEpochR valS foundS
      have tEpoch : getCurrentEpoch t = getCurrentEpoch R.state := by
        rw [← sEpochR]
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        simp only [getCurrentEpoch, processBlock_slot blockRun.processedOk]
      -- The validator stays active at the end of the block, so it exits after the epoch.
      have exiting : ∀ w, t.validators.data[v.toNat]? = some w →
          getCurrentEpoch s < w.exitEpoch := by
        intro w read
        obtain ⟨w', read', isActiveT⟩ := isActiveAt_eq_true_iff.mp
          ((fixedAt (fromR.append post) tEpoch ep epHigh v.toNat).trans activeR)
        rw [read, Option.some.injEq] at read'
        subst w'
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActiveT
        rw [sEpochR]
        exact UInt64.lt_of_le_of_lt epR isActiveT.2
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have floor := block_floor (s := s) caps withinT
        invS.balancesMatch invS.exitsOrdered blockRun.processedOk foundS later capS exiting
        clearAfter
      rw [effS] at floor
      -- From Altair the sync amount is the one read at `P`, and before it there is none.
      split at floor
      · rename_i altairF
        rw [syncAt (fromR.append post) tEpoch altairF] at floor
        exact floor
      · omega
    -- The boundary run, with at most one block.
    obtain ⟨extraRT, floorRT, -, belowRT⟩ := run_floor boundary withinT boundaryEpoch clearT
      (stepFloor history .nil rfl)
    have belowBound := belowRT single
    -- The blocks of the branch of `y` inside the epoch.
    have histT := history.append boundary
    obtain ⟨extraTZ, floorTZ, paidTZ, -⟩ := run_floor toZ withinZ zEpoch clearZ
      (stepFloor histT boundary boundaryEpoch)
    -- Those blocks pay at most the partial withdrawals queued at `T` and due by the epoch.
    have queueTZ : runQueuePaid toZ v ≤ partials v.toNat := by
      by_cases electraT : .pectra ≤ T.fork
      swap
      · rw [runQueuePaid_of_lt_electra toZ zEpoch (by rw [ZT]; exact electraT) v]
        exact Nat.zero_le _
      have bound := runQueuePaid_le toZ zEpoch electraT (ZT ▸ electraT) v
      simp only [partials, electraT, dite_true, epoch, state, callEpoch, ← boundaryEpoch]
      exact bound
    -- The blocks of the epoch fit its slots.
    have blocksTZ : toZ.blockCount ≤ slots := by
      have slotsPos : 0 < slots := by
        by_contra zero
        have zero : slots = 0 := by omega
        have epochY := getCurrentEpoch_toNat y.state
        have epochR := getCurrentEpoch_toNat R.state
        simp only [slots] at zero
        rw [zero, Nat.div_zero] at epochY epochR
        omega
      simpa only [zEpoch, Nat.add_sub_cancel_left, Nat.one_mul] using
        toZ.blockCount_le_epochs slotsPos
    -- The validator at the last state of the epoch on the branch of `y`.
    have zEpochR : getCurrentEpoch z.state = getCurrentEpoch R.state := zEpoch.trans boundaryEpoch
    obtain ⟨-, keptZ, growsZ, -⟩ := readsAt (boundary.append toZ) zEpochR
    have activeZ : isActiveAt z.state ep v.toNat = true := by
      rw [fixedAt (boundary.append toZ) zEpochR ep epHigh v.toNat]
      exact activeR
    obtain ⟨valZ, foundZ, isActiveZ⟩ := isActiveAt_eq_true_iff.mp activeZ
    have activatedZ : z.fork < .pq → valZ.activationEpoch ≠ FAR_FUTURE_EPOCH :=
      fun _ => Internal.assigned_of_active isActiveZ
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActiveZ
    have exitsZ : getCurrentEpoch z.state < valZ.exitEpoch := by
      rw [zEpochR]; exact UInt64.lt_of_le_of_lt epR isActiveZ.2
    have insideZ := (Array.getElem?_eq_some_iff.mp foundZ).1
    have effZ : valZ.effectiveBalance.toNat = EB := by
      have := keptZ v.toNat insideR
      simp only [effectiveAt, foundZ, foundR, Option.map_some, Option.getD_some] at this
      rw [this, hEB]
    have histZ := histT.append toZ
    have invZ := reach_invariant genesis histZ
    have capZ := cappedAt (boundary.append toZ) zEpochR valZ foundZ
    have nextZ : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1 := by
      rw [z'Epoch, zEpochR]; exact next
    have holdsZ : PendingConsolidationInvariant config z.state :=
      fun electra => Run.pendingConsolidation_invariant histZ genesis electra delayPos
        fun pq => delays (by rw [← RT, ← ZT]; exact pq)
    obtain ⟨cached, justified, scored, rewarded, cachedOk, justifiedOk, scoredOk, rewardedOk,
      fallZ⟩ := crossing_fall edge withinZ nextZ bands holdsZ invZ.balancesMatch delayPos
        foundZ exitsZ activatedZ (clearZ valZ foundZ) capZ
    rw [effZ] at fallZ
    have edgeV := edgeLoss v.toNat
    -- The effective balance stays through the next epoch.
    have insideZ' : v.toNat < z'.state.validators.data.size :=
      Nat.lt_of_lt_of_le insideZ
        (registryGrows_of_chainSteps (Run.nil.snoc (.slot edge)).chainSteps)
    have yEff : effectiveAt y v.toNat = effectiveAt z' v.toNat :=
      fromZ'.effectiveKept_of_same_epoch z'Epoch.symm v.toNat insideZ'
    -- The state that the rewards read is the last state of the epoch, after justification.
    obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
    have justifiedSame := justification_same justifiedOk
    have Jvalidators : justified.validators = z.state.validators := by
      rw [justifiedSame.1, cachedEq]
    have Jbalances : justified.balances = z.state.balances := by
      rw [justifiedSame.2.1, cachedEq]
    have Jslot : justified.slot = z.state.slot := by
      rw [justifiedSame.2.2.1, cachedEq]
    have JEpoch : getCurrentEpoch justified = getCurrentEpoch R.state := by
      rw [← zEpochR]
      simp only [getCurrentEpoch, Jslot]
    have insideJ : v.toNat < justified.validators.data.size := by rw [Jvalidators]; exact insideZ
    have effJ : ((justified.validators.data[v.toNat]?).map (·.effectiveBalance.toNat)).getD 0 =
        EB := by
      rw [Jvalidators, foundZ]
      exact effZ
    have balJ : ((justified.balances.data[v.toNat]?).map (·.toNat)).getD 0 =
        actualBalanceAt z v.toNat := by
      simp only [actualBalanceAt, Jbalances]
    have effV : effective v.toNat = EB := effEq
    -- The rewards take at most the penalty of the voter, without the sync penalties.
    have penaltyBound : actualBalanceAt z v.toNat ≤ actualBalanceAt ⟨z.fork, rewarded⟩ v.toNat +
        ((if .pq ≤ P.fork then base v.toNat * max 1 (scale (UInt64.ofNat v.toNat))
          else if .altair ≤ P.fork then base v.toNat else 3 * base v.toNat) +
          inactivity v.toNat) := by
      -- A base reward read at the epoch end is the one read at `P`.
      -- The justified state reads the registry and the epoch of `z`.
      have totalJ : getBaseRewardTotal config justified = getBaseRewardTotal config state := by
        have same : getBaseRewardTotal config justified = getBaseRewardTotal config z.state :=
          getBaseRewardTotal_congr Jvalidators (JEpoch.trans zEpochR.symm)
        rw [same, baseTotalAt (boundary.append toZ) zEpochR,
          ← baseTotalAt (boundary.append tailP) callEpoch]
      have baseRead : ∀ t reward, getBaseRewardTotal config justified = .ok t →
          getBaseReward justified t v.toNat.toUInt64 = .ok reward →
            reward.toNat ≤ base v.toNat := by
        intro t reward tOk read
        have small : v.toNat.toUInt64 = v := by
          rw [Nat.toUInt64_eq, UInt64.ofNat_toNat]
        rw [small] at read
        have insideP := Nat.lt_of_lt_of_le insideR growsP
        have mapEq : (justified.validators.data[v.toNat]?).map (·.effectiveBalance) =
            (state.validators.data[v.toNat]?).map (·.effectiveBalance) := by
          have one : ((state.validators.data[v.toNat]?).map (·.effectiveBalance.toNat)).getD 0 =
              EB := effEq
          rw [Jvalidators, foundZ, Array.getElem?_eq_getElem insideP]
          rw [Array.getElem?_eq_getElem insideP] at one
          simp only [Option.map_some, Option.getD_some] at one ⊢
          exact congrArg some (UInt64.toNat_inj.mp (effZ.trans one.symm))
        have altairEq : Fork.altair ≤ z.fork ↔ Fork.altair ≤ P.fork := by rw [ZT, PT]
        rw [← getBaseReward_congr (a := state) insideP mapEq.symm altairEq.symm] at read
        rw [totalJ] at tOk
        simp only [base, totalGwei, tOk, read, Except.toOption, Option.getD_some, le_refl,
          UInt64.ofNat_toNat]
      have withinJ : justified.RegistryWithinLimit := by
        unfold BeaconState.RegistryWithinLimit
        rw [Jvalidators]
        exact withinZ
      have quotient : (parameters preset z.fork).INACTIVITY_PENALTY_QUOTIENT.toNat =
          p.INACTIVITY_PENALTY_QUOTIENT.toNat := by
        simp only [p]
        rw [ZT, PT]
      by_cases altairP : .altair ≤ P.fork
      · -- From Altair, the penalty reads the inactivity score, kept through the epoch.
        have altairZ : .altair ≤ z.fork := by rw [ZT, ← PT]; exact altairP
        have altairT : .altair ≤ T.fork := by rw [← ZT]; exact altairZ
        have scoredEq : processInactivityUpdates config justified altairZ = .ok scored := by
          simpa only [EpochStage.Edge, altairZ, ↓reduceDIte] using scoredOk
        -- From PQ the orbit scales the base penalty by at most the voter's own factor.
        --
        -- Before PQ it scales it by one.
        have bound : ((justified.balances.data[v.toNat]?).map (·.toNat)).getD 0 ≤
            ((rewarded.balances.data[v.toNat]?).map (·.toNat)).getD 0 +
              (if .pq ≤ P.fork then base v.toNat * max 1 (scale (UInt64.ofNat v.toNat))
                else base v.toNat) +
              ((justified.validators.data[v.toNat]?).map (·.effectiveBalance.toNat)).getD 0 *
                  ((((justified.inactivityScores altairZ).data[v.toNat]?).map (·.toNat)).getD 0 +
                    config.INACTIVITY_SCORE_BIAS.toNat) /
                (config.INACTIVITY_SCORE_BIAS.toNat *
                  (parameters preset z.fork).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
          by_cases pqP : .pq ≤ P.fork
          swap
          · have earlyZ : z.fork < .pq := by rw [ZT, ← PT]; exact Nat.lt_of_not_le pqP
            have bound := (processRewardsAndPenalties_balance_le_of_inactivityUpdates_of_lt_pq
              altairZ earlyZ withinJ scoredEq rewardedOk v.toNat insideJ
              (base := base v.toNat) baseRead).2
            simpa only [pqP, ↓reduceIte] using bound
          have pqZ : .pq ≤ z.fork := by rw [ZT, ← PT]; exact pqP
          have pqT : .pq ≤ T.fork := by rw [← ZT]; exact pqZ
          -- The run keeps the attesting sets well formed up to `z`.
          have wellFormedZ : AttestingSetsWellFormed z.state :=
            Run.attestingSetsWellFormed (lookahead (by rw [← RT, ← ZT]; exact pqZ)) histZ
              (.of_lt (by rw [genesis.phase0]; decide) _)
          -- The rewards read the sets of `z`, and its previous epoch.
          have setsJ : SetsKept z.state justified :=
            (show SetsKept z.state cached by rw [cachedEq]; exact SetsKept.of_eq).trans
              (setsKept_processJustificationAndFinalization justifiedOk)
          have prevJ : getPreviousEpoch justified = getPreviousEpoch z.state := by
            unfold getPreviousEpoch getCurrentEpoch
            rw [Jslot]
          have readZ : ∀ (pq : .pq ≤ z.fork) set,
              getAttestingSet justified pq (getPreviousEpoch justified) = .ok set →
              getAttestingSet z.state pq (getPreviousEpoch z.state) = .ok set := by
            intro pq set read
            rwa [setsJ.getAttestingSet_eq, prevJ] at read
          -- The sets of `z` are those of `P`, through `T`, in the same epoch.
          have prevZP : getPreviousEpoch z.state = getPreviousEpoch state := by
            unfold getPreviousEpoch
            rw [zEpochR, callEpoch]
          have readP : ∀ (pq : .pq ≤ z.fork) set,
              getAttestingSet z.state pq (getPreviousEpoch z.state) = .ok set →
              getAttestingSet state pqP (getPreviousEpoch state) = .ok set := by
            intro pq set read
            rw [Run.setsKept_of_same_epoch toZ zEpoch pqT pq, prevZP] at read
            rw [Run.setsKept_of_same_epoch tailP (callEpoch.trans boundaryEpoch.symm) pqT pqP]
            exact read
          have bound := (processRewardsAndPenalties_balance_le_of_inactivityUpdates altairZ
            withinJ
            (fun pq set read index member w found => by
              have active := wellFormedZ.active pq _ set (readZ pq set read) index member w
                (by rw [← Jvalidators]; exact found)
              rwa [prevJ])
            scoredEq rewardedOk v.toNat insideJ (scale := scale (UInt64.ofNat v.toNat))
            (fun pq set read hit => by
              obtain ⟨nodup, -⟩ := wellFormedZ.orbit pq (readZ pq set read)
              -- An orbit entry names the voter, so the voter's own factor fits the orbit.
              obtain ⟨index, member, named⟩ := List.countP_pos_iff.mp hit
              have same : index = v := UInt64.toNat_inj.mp (beq_iff_eq.mp named)
              rw [same, Array.mem_toList_iff] at member
              have scaled := orbit pqP set (readP pq set (readZ pq set read)) v member
              rw [UInt64.ofNat_toNat]
              -- No repeats: at most one orbit entry names the voter.
              have once : set.orbit.data.toList.countP (·.toNat == v.toNat) ≤ 1 := by
                refine Nat.le_trans ?_ (List.nodup_iff_count_le_one.mp nodup v)
                refine List.countP_mono_left fun index _ named => ?_
                rw [beq_iff_eq] at named
                obtain rfl := UInt64.toNat_inj.mp named
                simp
              exact ⟨by omega, scaled⟩)
            (base := base v.toNat) baseRead).2
          simpa only [pqP, pqZ, ↓reduceIte] using bound
        rw [effJ, balJ] at bound
        have scoreJ :
            (((justified.inactivityScores altairZ).data[v.toNat]?).map (·.toNat)).getD 0 =
              score v.toNat := by
          have insideT :=
            Nat.lt_of_lt_of_le insideR (registryGrows_of_chainSteps boundary.chainSteps)
          have zScore := scores_of_same_epoch toZ zEpoch insideT altairT altairZ
          have pScore := scores_of_same_epoch tailP (callEpoch.trans boundaryEpoch.symm)
            insideT altairT altairP
          simp only [score, altairP, dite_true, state]
          rw [justifiedSame.2.2.2, pScore, ← zScore, cachedEq]
        rw [scoreJ] at bound
        simp only [inactivity, altairP, ↓reduceIte, effV, p]
        rw [quotient] at bound
        simp only [actualBalanceAt, p, Nat.add_assoc] at bound ⊢
        exact bound
      · -- Before Altair, no score is updated, and the rewards read the justified state.
        have altairZ : ¬ .altair ≤ z.fork := by rw [ZT, ← PT]; exact altairP
        have scoredEq : justified = scored := by
          simpa only [EpochStage.Edge, altairZ, ↓reduceDIte] using scoredOk
        subst scoredEq
        -- Before PQ the base reward total is the total active balance.
        have earlyZ : z.fork < .pq := Nat.lt_trans (Nat.lt_of_not_le altairZ) (by decide)
        obtain ⟨charge, bound, chargeCases⟩ := rewards_fall_of_lt_altair
          (Nat.lt_of_not_le altairZ) withinJ rewardedOk v.toNat insideJ
          (fun t reward tOk => baseRead t reward
            (by rw [getBaseRewardTotal_of_lt_pq earlyZ]; exact tOk))
        rw [balJ] at bound
        have pick : (if .pq ≤ P.fork then base v.toNat * max 1 (scale (UInt64.ofNat v.toNat))
          else if .altair ≤ P.fork then base v.toNat else 3 * base v.toNat) =
            3 * base v.toNat := by
          simp only [show ¬ Fork.pq ≤ P.fork from fun pq => altairP (Nat.le_trans (by decide) pq),
            altairP, ↓reduceIte]
        rw [pick]
        rcases chargeCases with zero | ⟨delayJ, delayOk, long, chargeLe⟩
        · subst zero
          simp only [actualBalanceAt] at bound ⊢
          omega
        -- The finalized epoch at the end of the epoch is at least the one read at `P`.
        have finalizedP : state.finalizedCheckpoint = T.state.finalizedCheckpoint :=
          finalized_of_same_epoch tailP (callEpoch.trans boundaryEpoch.symm)
        have finalizedZ : z.state.finalizedCheckpoint = T.state.finalizedCheckpoint :=
          finalized_of_same_epoch toZ zEpoch
        have orderedZ := invZ.ordered
        unfold CheckpointsOrdered at orderedZ
        have finalizedJ : state.finalizedCheckpoint.epoch.toNat ≤
            justified.finalizedCheckpoint.epoch.toNat := by
          rw [finalizedP, ← finalizedZ]
          have cachedSame : cached.finalizedCheckpoint = z.state.finalizedCheckpoint ∧
              cached.previousJustifiedCheckpoint = z.state.previousJustifiedCheckpoint ∧
              cached.currentJustifiedCheckpoint = z.state.currentJustifiedCheckpoint := by
            rw [cachedEq]
            exact ⟨rfl, rfl, rfl⟩
          have one := UInt64.le_iff_toNat_le.mp orderedZ.1
          have two := UInt64.le_iff_toNat_le.mp orderedZ.2
          rcases processJustificationAndFinalization_ok justifiedOk with same | ⟨_, _, _, weighed⟩
          · rw [same, cachedSame.1]
          · obtain ⟨-, -, moved, -⟩ := weighJustificationAndFinalization_checkpoints weighed
            rcases moved with moved | moved | moved <;>
              simp only [moved, cachedSame.1, cachedSame.2.1, cachedSame.2.2] <;> omega
        -- The previous epoch is the same, so the delay read at `P` is at least that one.
        have previousSame :
            (getPreviousEpoch justified).toNat = (getPreviousEpoch state).toNat := by
          rw [getPreviousEpoch_toNat, getPreviousEpoch_toNat, JEpoch, ← callEpoch]
        obtain ⟨settled, delayValue⟩ := getFinalityDelay_ok_iff.mp delayOk
        have delayP : getFinalityDelay state =
            .ok (getPreviousEpoch state - state.finalizedCheckpoint.epoch) := by
          refine getFinalityDelay_ok_iff.mpr ⟨by omega, ?_⟩
          exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
        have delayLe : delayJ.toNat ≤ delay := by
          simp only [delay, delayP, Except.toOption, Option.getD_some,
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show
              state.finalizedCheckpoint.epoch.toNat ≤ (getPreviousEpoch state).toNat by omega))]
          omega
        have longP : preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY.toNat < delay :=
          Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp long) delayLe
        have effectiveJ : justified.validators.data[v.toNat].effectiveBalance.toNat = EB := by
          have read := effJ
          rw [Array.getElem?_eq_getElem insideJ] at read
          simpa using read
        rw [effectiveJ, quotient] at chargeLe
        have scaled : EB * delayJ.toNat / p.INACTIVITY_PENALTY_QUOTIENT.toNat ≤
            EB * delay / p.INACTIVITY_PENALTY_QUOTIENT.toNat :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ delayLe)
        simp only [inactivity, altairP, ↓reduceIte, longP, effV]
        simp only [actualBalanceAt] at bound ⊢
        omega
    -- Put the bounds together.
    have fallEq : fall v.toNat = fallGap preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        preset.downwardBand (effective v.toNat)
        (min (actual v.toNat - syncP v.toNat) (effective v.toNat) -
          (partials v.toNat + penalty v.toNat)) := rfl
    have penaltyEq : penalty v.toNat =
        ((if .pq ≤ P.fork then base v.toNat * max 1 (scale (UInt64.ofNat v.toNat))
          else if .altair ≤ P.fork then base v.toNat else 3 * base v.toNat) + inactivity v.toNat) +
          slots * sync v.toNat := rfl
    have syncPEq : syncP v.toNat = n * sync v.toNat := rfl
    have actualEq : actual v.toNat = actualBalanceAt P v.toNat := rfl
    have creditV := creditBound v
    rw [fallEq, syncPEq, actualEq, penaltyEq]
    -- Read the voter's effective balance at `y` together with the upgrade loss.
    have fallY : EB ≤ (effectiveAt y v.toNat + tailS.mergeLoss v.toNat) +
        fallGap preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand EB
          (actualBalanceAt ⟨z.fork, rewarded⟩ v.toNat) := by
      rw [yEff]; omega
    -- The upgrade loss is 0 (`Run.mergeLoss_eq_zero_always`).
    have regroup : ∀ a b c d : ℕ, a - (b + tailS.mergeLoss v.toNat) ≤ c + d → a - b ≤ c + d := by
      intro a b c d h
      rwa [tailS.mergeLoss_eq_zero_always, Nat.add_zero] at h
    apply regroup
    clear fallZ
    generalize effectiveAt y v.toNat + tailS.mergeLoss v.toNat = afterY at fallY ⊢
    have fallZ := fallY
    rw [effV]
    have tzProduct := Nat.mul_le_mul_right (sync v.toNat) blocksTZ
    have rtProduct : boundary.blockCount * sync v.toNat + m * sync v.toNat ≤ n * sync v.toNat := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ counted
    have increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := bands.1
    -- From Altair the base penalty is at most one base reward, and before it at most three.
    generalize (if .pq ≤ P.fork then base v.toNat * max 1 (scale (UInt64.ofNat v.toNat))
          else if .altair ≤ P.fork then base v.toNat else 3 * base v.toNat) = pv at penaltyBound ⊢
    -- The balance after the rewards is at least the balance that the fall reads, lowered.
    generalize hLow : min (actualBalanceAt T v.toNat) EB - (partials v.toNat +
      ((pv + inactivity v.toNat) + slots * sync v.toNat)) = lowTrue
    have rewardedLow : lowTrue ≤ actualBalanceAt ⟨z.fork, rewarded⟩ v.toNat := by omega
    have gapTrue :=
      fallGap_anti preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand EB rewardedLow
    generalize hlow : min (actualBalanceAt P v.toNat - n * sync v.toNat) EB -
      (partials v.toNat + ((pv + inactivity v.toNat) + slots * sync v.toNat)) = low
    by_cases zero : credit v = 0
    · -- Without other credits, the balance read at `T` covers the one that the fall reads.
      simp only [zero, ↓reduceIte, add_zero]
      have covered : low ≤ lowTrue := by omega
      have := fallGap_anti preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand EB covered
      omega
    · -- With them, the downward band at `R` bounds what they can hide.
      simp only [zero, ↓reduceIte]
      generalize hc : min (credit v) (preset.downwardBand +
        min (runQueuePaid boundary v) (EB - preset.MIN_ACTIVATION_BALANCE.toNat) +
          n * sync v.toNat) = c
      have covered : low - c ≤ lowTrue := by omega
      have one :=
        fallGap_anti preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand EB covered
      have two := fallGap_sub increment preset.downwardBand EB low c
      exact fall_credit_arith fallZ gapTrue one two (by simpa only [effV] using hc)

/-- From PQ, a validator that exits after an epoch and is not slashed falls at its end by one fall.

That fall is read at the last state `z` of the epoch.

It is its balance less any penalty `pen` at least its own there.

It is `effectiveFall_le_of_scales_risers`'s bound with the call's state at `z`.

So no queue enters. -/
theorem effectiveFall_at_crossing_of_pq {g z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g z)
    (ok : advanceSlotAcross config checks z = .ok z') (pq : .pq ≤ z.fork)
    (within : z.state.RegistryWithinLimit)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- `max 1 (scale i)` bounds the orbit scaling of member `i`'s penalty at the epoch end.
    {scale : ValidatorIndex → ℕ}
    (orbit : ∀ set, getAttestingSet z.state pq (getPreviousEpoch z.state) = .ok set →
      ∀ i ∈ set.orbit.data, set.orbitCandidateCount.toNat ≤ max 1 (scale i) * set.orbit.data.size)
    {v : ValidatorIndex} {old : Validator} (found : z.state.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch z.state < old.exitEpoch) (unslashed : old.slashed = false)
    (capped : old.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset z.fork old) (pen : ℕ) :
    let state := z.state
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let effective := old.effectiveBalance.toNat
    let total := (getBaseRewardTotal config state).toOption.getD 0
    let base := ((getBaseReward state total (UInt64.ofNat v.toNat)).toOption.getD 0).toNat
    let score := if altair : .altair ≤ z.fork then
        (((state.inactivityScores altair).data[v.toNat]?).map (·.toNat)).getD 0 else 0
    let inactivity := effective * (score + config.INACTIVITY_SCORE_BIAS.toNat) /
      (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset z.fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    let low := actualBalanceAt z v.toNat - pen
    base * max 1 (scale (UInt64.ofNat v.toNat)) + inactivity ≤ pen →
    effective ≤ effectiveAt z' v.toNat +
      (if effective ≤ low + preset.downwardBand then 0 else effective - (low - low % inc)) := by
  intro state inc effective total base score inactivity low penLe
  have altairZ : .altair ≤ z.fork := Nat.le_trans (by decide) pq
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := withdrawDelay
  have inv := reach_invariant genesis history
  have holds : PendingConsolidationInvariant config z.state :=
    fun electra => Run.pendingConsolidation_invariant history genesis electra delayPos
      fun _ => delays
  obtain ⟨cached, justified, scored, rewarded, cachedOk, justifiedOk, scoredOk, rewardedOk,
    fallZ⟩ := crossing_fall ok within next bands holds inv.balancesMatch delayPos found exits
      (fun early => absurd pq (Nat.not_le_of_lt early)) unslashed capped
  have mergeZero : (Step.slot ok : Step config checks z z').mergeLoss v.toNat = 0 := by
    have zero := Run.mergeLoss_eq_zero_of_pq (Run.nil.snoc (Step.slot ok)) pq v.toNat
    simpa only [Run.mergeLoss, Nat.zero_add] using zero
  rw [mergeZero, Nat.add_zero] at fallZ
  -- The rewards read the last state of the epoch, after justification.
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  have justifiedSame := justification_same justifiedOk
  have Jvalidators : justified.validators = z.state.validators := by
    rw [justifiedSame.1, cachedEq]
  have Jbalances : justified.balances = z.state.balances := by
    rw [justifiedSame.2.1, cachedEq]
  have Jslot : justified.slot = z.state.slot := by
    rw [justifiedSame.2.2.1, cachedEq]
  have JEpoch : getCurrentEpoch justified = getCurrentEpoch z.state := by
    simp only [getCurrentEpoch, Jslot]
  have insideZ := (Array.getElem?_eq_some_iff.mp found).1
  have insideJ : v.toNat < justified.validators.data.size := by rw [Jvalidators]; exact insideZ
  have withinJ : justified.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [Jvalidators]
    exact within
  have scoredEq : processInactivityUpdates config justified altairZ = .ok scored := by
    simpa only [EpochStage.Edge, altairZ, ↓reduceDIte] using scoredOk
  -- A base reward read at the epoch end is the one read at `z`.
  have baseRead : ∀ t reward, getBaseRewardTotal config justified = .ok t →
      getBaseReward justified t v.toNat.toUInt64 = .ok reward → reward.toNat ≤ base := by
    intro t reward tOk read
    have small : v.toNat.toUInt64 = v := by
      rw [Nat.toUInt64_eq, UInt64.ofNat_toNat]
    rw [small] at read
    have mapEq : (justified.validators.data[v.toNat]?).map (·.effectiveBalance) =
        (z.state.validators.data[v.toNat]?).map (·.effectiveBalance) := by
      rw [Jvalidators]
    rw [← getBaseReward_congr (a := z.state) insideZ mapEq.symm Iff.rfl] at read
    rw [getBaseRewardTotal_congr Jvalidators JEpoch] at tOk
    simp only [base, total, state, tOk, read, Except.toOption, Option.getD_some, le_refl,
      UInt64.ofNat_toNat]
  -- The run keeps the attesting sets well formed up to `z`, and the rewards read its sets.
  have wellFormedZ : AttestingSetsWellFormed z.state :=
    Run.attestingSetsWellFormed lookahead history (.of_lt (by rw [genesis.phase0]; decide) _)
  have setsJ : SetsKept z.state justified :=
    (show SetsKept z.state cached by rw [cachedEq]; exact SetsKept.of_eq).trans
      (setsKept_processJustificationAndFinalization justifiedOk)
  have prevJ : getPreviousEpoch justified = getPreviousEpoch z.state := by
    unfold getPreviousEpoch getCurrentEpoch
    rw [Jslot]
  have readZ : ∀ (pq' : .pq ≤ z.fork) set,
      getAttestingSet justified pq' (getPreviousEpoch justified) = .ok set →
      getAttestingSet z.state pq (getPreviousEpoch z.state) = .ok set := by
    intro pq' set read
    rwa [setsJ.getAttestingSet_eq, prevJ] at read
  have bound := (processRewardsAndPenalties_balance_le_of_inactivityUpdates altairZ withinJ
    (fun pq' set read index member w found => by
      have active := wellFormedZ.active pq _ set (readZ pq' set read) index member w
        (by rw [← Jvalidators]; exact found)
      rwa [prevJ])
    scoredEq rewardedOk v.toNat insideJ (scale := scale (UInt64.ofNat v.toNat))
    (fun pq' set read hit => by
      obtain ⟨nodup, -⟩ := wellFormedZ.orbit pq (readZ pq' set read)
      -- An orbit entry names the validator, so its own factor fits the orbit.
      obtain ⟨index, member, named⟩ := List.countP_pos_iff.mp hit
      have same : index = v := UInt64.toNat_inj.mp (beq_iff_eq.mp named)
      rw [same, Array.mem_toList_iff] at member
      have scaled := orbit set (readZ pq' set read) v member
      rw [UInt64.ofNat_toNat]
      -- No repeats: at most one orbit entry names the validator.
      have once : set.orbit.data.toList.countP (·.toNat == v.toNat) ≤ 1 := by
        refine Nat.le_trans ?_ (List.nodup_iff_count_le_one.mp nodup v)
        refine List.countP_mono_left fun index _ named => ?_
        rw [beq_iff_eq] at named
        obtain rfl := UInt64.toNat_inj.mp named
        simp
      exact ⟨by omega, scaled⟩)
    (base := base) baseRead).2
  simp only [pq, ↓reduceIte] at bound
  have effJ : ((justified.validators.data[v.toNat]?).map (·.effectiveBalance.toNat)).getD 0 =
      effective := by
    rw [Jvalidators, found]
    rfl
  have balJ : ((justified.balances.data[v.toNat]?).map (·.toNat)).getD 0 =
      actualBalanceAt z v.toNat := by
    simp only [actualBalanceAt, Jbalances]
  have scoreJ : (((justified.inactivityScores altairZ).data[v.toNat]?).map (·.toNat)).getD 0 =
      score := by
    simp only [score, altairZ, dite_true, state]
    rw [justifiedSame.2.2.2, cachedEq]
  rw [effJ, balJ, scoreJ] at bound
  -- The balance after the rewards is at least the balance that the fall reads.
  have rewardedLow : low ≤ actualBalanceAt ⟨z.fork, rewarded⟩ v.toNat := by
    simp only [low, inactivity, actualBalanceAt] at bound penLe ⊢
    omega
  have gap := fallGap_anti inc preset.downwardBand effective rewardedLow
  unfold fallGap at gap fallZ
  exact fallZ.trans (Nat.add_le_add_left gap _)

/-- The fall of the effective balance of a voter that is never slashed, over the end of an epoch.

Such a voter falls by at most a computed bound, plus a term when it was credited more.

From PQ each orbit member's base penalty is scaled by its own factor. -/
theorem effectiveFall_le_of_scales
    -- The epoch starts at `R`, right after its epoch transition.
    --
    -- A boundary run of at most one block leads to `T`, the block state of the target.
    --
    -- One branch leads from `T` to the call's state `P`, inside the epoch.
    --
    -- Another branch leads from `T` to `y` in the next epoch.
    {g R T P y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (boundary : Run config checks R T) (tailP : Run config checks T P)
    (tailS : Run config checks T y) (caps : CapOrder preset)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Izar, the upgrade delays fit.
    (delays : .izar ≤ R.fork → config.UpgradeDelayFits)
    -- From PQ, the seed lookahead keeps each attesting-set member in the registry.
    (lookahead : .pq ≤ R.fork →
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- From PQ, `max 1 (scale i)` bounds the orbit scaling of member `i`'s rewards at the epoch end.
    {scale : ValidatorIndex → ℕ}
    (orbit : ∀ (pq : .pq ≤ P.fork) set, getAttestingSet P.state pq (getPreviousEpoch P.state) =
      .ok set → ∀ i ∈ set.orbit.data,
        set.orbitCandidateCount.toNat ≤ max 1 (scale i) * set.orbit.data.size)
    -- The hysteresis holds at `R`.
    --
    -- The registry at `y` is within its limit.
    (hysteresis : Hysteresis R.state) (within : y.state.RegistryWithinLimit)
    (boundaryEpoch : getCurrentEpoch T.state = getCurrentEpoch R.state)
    (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    (single : boundary.blockCount ≤ 1) {m n : ℕ} (counted : boundary.blockCount + m ≤ n)
    (credit : ValidatorIndex → ℕ) :
    -- Every read is at `P`, except the queue of partial withdrawals, which is read at `T`.
    let state := P.state
    let epoch := getCurrentEpoch state
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let slots := preset.SLOTS_PER_EPOCH.toNat
    let p := parameters preset P.fork
    let validator (i : ℕ) := state.validators.data[i]?
    let effective (i : ℕ) := balanceAt state i
    let actual (i : ℕ) := ((state.balances.data[i]?).map (·.toNat)).getD 0
    let current (i : ℕ) := isActiveAt state epoch i
    let totalGwei := (getBaseRewardTotal config state).toOption.getD 0
    let base (i : ℕ) := ((getBaseReward state totalGwei (UInt64.ofNat i)).toOption.getD 0).toNat
    let seatReward := if .altair ≤ P.fork then ((syncParticipantReward state).toOption.getD 0).toNat
      else 0
    let seats (i : ℕ) := if altair : .altair ≤ P.fork ∧ P.fork < .izar then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    let sync (i : ℕ) := seats i * seatReward
    let score (i : ℕ) := if altair : .altair ≤ P.fork then
        (((state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0
    let delay := ((getFinalityDelay state).toOption.getD 0).toNat
    let inactivity (i : ℕ) := if .altair ≤ P.fork then
        effective i * (score i + config.INACTIVITY_SCORE_BIAS.toNat) /
          (config.INACTIVITY_SCORE_BIAS.toNat * p.INACTIVITY_PENALTY_QUOTIENT.toNat)
      else if preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY.toNat < delay then
        4 * base i + effective i * delay / p.INACTIVITY_PENALTY_QUOTIENT.toNat
      else 0
    -- From PQ the orbit scales the base penalty of validator `i` by at most `max 1 (scale i)`.
    let penalty (i : ℕ) :=
      (if .pq ≤ P.fork then base i * max 1 (scale (UInt64.ofNat i))
        else if .altair ≤ P.fork then base i else 3 * base i) + inactivity i + slots * sync i
    let syncP (i : ℕ) := n * sync i
    let partials (i : ℕ) := if electra : .pectra ≤ T.fork then
        (((T.state.pendingPartialWithdrawals electra).data.toList.filter fun w =>
          w.validatorIndex.toNat = i ∧ w.withdrawableEpoch ≤ epoch).map (·.amount.toNat)).sum
      else 0
    -- The update of an effective balance lowers it only when it crosses the downward band.
    --
    -- That update reads the balance after the rewards pass.
    let fall (i : ℕ) :=
      -- From the call's state to that pass, the balance falls by at most the sum of three amounts.
      --
      -- The first two are the sync penalties and the queued partial withdrawals that are due.
      --
      -- The third is the penalties of that pass.
      --
      -- The withdrawal sweep pays only the excess above the largest effective balance.
      --
      -- So the bound reads the smaller of the balance and the effective balance.
      let low := min (actual i - syncP i) (effective i) - (partials i + penalty i)
      if effective i ≤ low + preset.downwardBand then 0 else effective i - (low - low % inc)
    -- From Electra an effective balance reaches `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    let maskCap := if .pectra ≤ P.fork then
        preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
          (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - preset.MIN_ACTIVATION_BALANCE.toNat)
      else 0
    -- A validator's own largest effective balance, read at `R`.
    let capR (i : ℕ) := ((R.state.validators.data[i]?).map fun w =>
        (withdrawalMaxEffectiveBalance preset R.fork w).toNat).getD 0
    (∀ v : ValidatorIndex,
      actualBalanceAt P v.toNat ≤ actualBalanceAt T v.toNat + m * sync v.toNat + credit v) →
    -- A queued amount is what the boundary block's queued payments took from a voter.
    --
    -- It is capped at its effective balance above the activation balance.
    ∃ (below : ValidatorIndex → ℕ) (owed : Finset ValidatorIndex),
      -- Those amounts add up to at most what one sweep can pay below the largest effective balance.
      (∀ v, v ∉ owed → below v = 0) ∧ ∑ v ∈ owed, below v ≤ maskCap ∧
      ∀ v : ValidatorIndex, current v.toNat = true →
        ((y.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false →
        -- Take a voter whose balance on the branch of `P` rose by at most its sync rewards.
        effective v.toNat - effectiveAt y v.toNat ≤ fall v.toNat +
          -- Take a voter credited more on that branch.
          --
          -- It falls by at most one increment, two downward bands, its sync amount and a term.
          --
          -- That term is the smaller of its credit and a queued amount.
          (if credit v = 0 then 0
           else inc + 2 * preset.downwardBand + syncP v.toNat + min (credit v) (below v)) +
          -- From PQ an effective balance can exceed the voter's own cap.
          --
          -- The update then clamps it to that cap.
          --
          -- A voter above its cap at `R` may fall by its whole effective balance.
          (if .pq ≤ P.fork ∧ capR v.toNat < effective v.toNat then effective v.toNat else 0) := by
  have low : getCurrentEpoch P.state ≤ activityFixedEpoch R.state := by
    rw [callEpoch]; exact getCurrentEpoch_le_activityFixedEpoch R.state
  exact effectiveFall_le_of_scales_risers genesis history boundary tailP tailS caps bands
    withdrawDelay delays lookahead orbit hysteresis within boundaryEpoch callEpoch next single
    counted credit (fun i => isActiveAt P.state (getCurrentEpoch P.state) i)
    fun _ act => ⟨_, UInt64.le_refl _, low, act⟩

/-- The fall of the effective balance of a voter that is never slashed, over the end of an epoch.

Every orbit member's base penalty is scaled by at most the same factor `max 1 scale`. -/
theorem effectiveFall_le
    -- The epoch starts at `R`, right after its epoch transition.
    --
    -- A boundary run of at most one block leads to `T`, the block state of the target.
    --
    -- One branch leads from `T` to the call's state `P`, inside the epoch.
    --
    -- Another branch leads from `T` to `y` in the next epoch.
    {g R T P y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (boundary : Run config checks R T) (tailP : Run config checks T P)
    (tailS : Run config checks T y) (caps : CapOrder preset)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Izar, the upgrade delays fit.
    (delays : .izar ≤ R.fork → config.UpgradeDelayFits)
    -- From PQ, the seed lookahead keeps each attesting-set member in the registry.
    (lookahead : .pq ≤ R.fork →
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- From PQ, `max 1 scale` bounds the orbit scaling of the rewards at the epoch's end.
    {scale : ℕ}
    (orbit : ∀ (pq : .pq ≤ P.fork) set, getAttestingSet P.state pq (getPreviousEpoch P.state) =
      .ok set → set.orbitCandidateCount.toNat ≤ max 1 scale * set.orbit.data.size)
    -- The hysteresis holds at `R`.
    --
    -- The registry at `y` is within its limit.
    (hysteresis : Hysteresis R.state) (within : y.state.RegistryWithinLimit)
    (boundaryEpoch : getCurrentEpoch T.state = getCurrentEpoch R.state)
    (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    (single : boundary.blockCount ≤ 1) {m n : ℕ} (counted : boundary.blockCount + m ≤ n)
    (credit : ValidatorIndex → ℕ) :
    -- Every read is at `P`, except the queue of partial withdrawals, which is read at `T`.
    let state := P.state
    let epoch := getCurrentEpoch state
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let slots := preset.SLOTS_PER_EPOCH.toNat
    let p := parameters preset P.fork
    let validator (i : ℕ) := state.validators.data[i]?
    let effective (i : ℕ) := balanceAt state i
    let actual (i : ℕ) := ((state.balances.data[i]?).map (·.toNat)).getD 0
    let current (i : ℕ) := isActiveAt state epoch i
    let totalGwei := (getBaseRewardTotal config state).toOption.getD 0
    let base (i : ℕ) := ((getBaseReward state totalGwei (UInt64.ofNat i)).toOption.getD 0).toNat
    let seatReward := if .altair ≤ P.fork then ((syncParticipantReward state).toOption.getD 0).toNat
      else 0
    let seats (i : ℕ) := if altair : .altair ≤ P.fork ∧ P.fork < .izar then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    let sync (i : ℕ) := seats i * seatReward
    let score (i : ℕ) := if altair : .altair ≤ P.fork then
        (((state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0
    let delay := ((getFinalityDelay state).toOption.getD 0).toNat
    let inactivity (i : ℕ) := if .altair ≤ P.fork then
        effective i * (score i + config.INACTIVITY_SCORE_BIAS.toNat) /
          (config.INACTIVITY_SCORE_BIAS.toNat * p.INACTIVITY_PENALTY_QUOTIENT.toNat)
      else if preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY.toNat < delay then
        4 * base i + effective i * delay / p.INACTIVITY_PENALTY_QUOTIENT.toNat
      else 0
    -- From PQ the orbit scales the base penalty by at most `max 1 scale`.
    let penalty (i : ℕ) :=
      (if .pq ≤ P.fork then base i * max 1 scale
        else if .altair ≤ P.fork then base i else 3 * base i) + inactivity i + slots * sync i
    let syncP (i : ℕ) := n * sync i
    let partials (i : ℕ) := if electra : .pectra ≤ T.fork then
        (((T.state.pendingPartialWithdrawals electra).data.toList.filter fun w =>
          w.validatorIndex.toNat = i ∧ w.withdrawableEpoch ≤ epoch).map (·.amount.toNat)).sum
      else 0
    -- The update of an effective balance lowers it only when it crosses the downward band.
    --
    -- That update reads the balance after the rewards pass.
    let fall (i : ℕ) :=
      -- From the call's state to that pass, the balance falls by at most the sum of three amounts.
      --
      -- The first two are the sync penalties and the queued partial withdrawals that are due.
      --
      -- The third is the penalties of that pass.
      --
      -- The withdrawal sweep pays only the excess above the largest effective balance.
      --
      -- So the bound reads the smaller of the balance and the effective balance.
      let low := min (actual i - syncP i) (effective i) - (partials i + penalty i)
      if effective i ≤ low + preset.downwardBand then 0 else effective i - (low - low % inc)
    -- From Electra an effective balance reaches `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    let maskCap := if .pectra ≤ P.fork then
        preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
          (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - preset.MIN_ACTIVATION_BALANCE.toNat)
      else 0
    -- A validator's own largest effective balance, read at `R`.
    let capR (i : ℕ) := ((R.state.validators.data[i]?).map fun w =>
        (withdrawalMaxEffectiveBalance preset R.fork w).toNat).getD 0
    (∀ v : ValidatorIndex,
      actualBalanceAt P v.toNat ≤ actualBalanceAt T v.toNat + m * sync v.toNat + credit v) →
    -- A queued amount is what the boundary block's queued payments took from a voter.
    --
    -- It is capped at its effective balance above the activation balance.
    ∃ (below : ValidatorIndex → ℕ) (owed : Finset ValidatorIndex),
      -- Those amounts add up to at most what one sweep can pay below the largest effective balance.
      (∀ v, v ∉ owed → below v = 0) ∧ ∑ v ∈ owed, below v ≤ maskCap ∧
      ∀ v : ValidatorIndex, current v.toNat = true →
        ((y.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false →
        -- Take a voter whose balance on the branch of `P` rose by at most its sync rewards.
        effective v.toNat - effectiveAt y v.toNat ≤ fall v.toNat +
          -- Take a voter credited more on that branch.
          --
          -- It falls by at most one increment, two downward bands, its sync amount and a term.
          --
          -- That term is the smaller of its credit and a queued amount.
          (if credit v = 0 then 0
           else inc + 2 * preset.downwardBand + syncP v.toNat + min (credit v) (below v)) +
          -- From PQ an effective balance can exceed the voter's own cap.
          --
          -- The update then clamps it to that cap.
          --
          -- A voter above its cap at `R` may fall by its whole effective balance.
          (if .pq ≤ P.fork ∧ capR v.toNat < effective v.toNat then effective v.toNat else 0) :=
  effectiveFall_le_of_scales genesis history boundary tailP tailS caps bands withdrawDelay delays
    lookahead (scale := fun _ => scale) (fun pq set read _ _ => orbit pq set read) hysteresis
    within boundaryEpoch callEpoch next single counted credit

/-- **From PQ, a key that was not active at the previous epoch falls at an end only to its band.**

The end pays it nothing: it is unslashed and was not active at the previous epoch.

So its balance after the rewards is its balance at the epoch's last state `z`.

Its effective balance then falls only if that balance is below it by more than the band.

The deep pin reads it for a key that is still pending at the end (pq-orbit-swarm task 350). -/
theorem effective_le_at_crossing_of_idle {g z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g z)
    (ok : advanceSlotAcross config checks z = .ok z') (pq : .pq ≤ z.fork)
    (within : z.state.RegistryWithinLimit)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {v : ValidatorIndex} {old : Validator} (found : z.state.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch z.state < old.exitEpoch) (unslashed : old.slashed = false)
    (capped : old.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset z.fork old)
    (idle : isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false) :
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let effective := old.effectiveBalance.toNat
    let low := actualBalanceAt z v.toNat
    effective ≤ effectiveAt z' v.toNat +
      (if effective ≤ low + preset.downwardBand then 0 else effective - (low - low % inc)) := by
  intro inc effective low
  have altairZ : .altair ≤ z.fork := Nat.le_trans (by decide) pq
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := withdrawDelay
  have inv := reach_invariant genesis history
  have holds : PendingConsolidationInvariant config z.state :=
    fun electra => Run.pendingConsolidation_invariant history genesis electra delayPos
      fun _ => delays
  obtain ⟨cached, justified, scored, rewarded, cachedOk, justifiedOk, scoredOk, rewardedOk,
    fallZ⟩ := crossing_fall ok within next bands holds inv.balancesMatch delayPos found exits
      (fun early => absurd pq (Nat.not_le_of_lt early)) unslashed capped
  have mergeZero : (Step.slot ok : Step config checks z z').mergeLoss v.toNat = 0 := by
    have zero := Run.mergeLoss_eq_zero_of_pq (Run.nil.snoc (Step.slot ok)) pq v.toNat
    simpa only [Run.mergeLoss, Nat.zero_add] using zero
  rw [mergeZero, Nat.add_zero] at fallZ
  -- The states before the rewards keep the validators, the balances and the slot of `z`.
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  have justifiedSame := justification_same justifiedOk
  have scoredEq : processInactivityUpdates config justified altairZ = .ok scored := by
    simpa only [EpochStage.Edge, altairZ, ↓reduceDIte] using scoredOk
  have frame := processInactivityUpdates_frame scoredEq
  have Svalidators : scored.validators = z.state.validators := by
    rw [frame]; exact justifiedSame.1.trans (by rw [cachedEq])
  have Sbalances : scored.balances = z.state.balances := by
    rw [frame]; exact justifiedSame.2.1.trans (by rw [cachedEq])
  have Sslot : scored.slot = z.state.slot := by
    rw [frame]; exact justifiedSame.2.2.1.trans (by rw [cachedEq])
  have prevS : getPreviousEpoch scored = getPreviousEpoch z.state := by
    unfold getPreviousEpoch getCurrentEpoch
    rw [Sslot]
  have insideZ := (Array.getElem?_eq_some_iff.mp found).1
  have foundS : scored.validators.data[v.toNat]? = some old := by rw [Svalidators]; exact found
  -- The sets that the rewards read are those of `z`, whose members are active at their epoch.
  have wellFormedZ : AttestingSetsWellFormed z.state :=
    Run.attestingSetsWellFormed lookahead history (.of_lt (by rw [genesis.phase0]; decide) _)
  have setsS : ∀ (pq' : .pq ≤ z.fork) e, getAttestingSet scored pq' e =
      getAttestingSet z.state pq' e := by
    intro pq' e
    have setsJ : SetsKept z.state justified :=
      (show SetsKept z.state cached by rw [cachedEq]; exact SetsKept.of_eq).trans
        (setsKept_processJustificationAndFinalization justifiedOk)
    rw [← setsJ.getAttestingSet_eq, frame]
    rfl
  have activeS : AttestingSetsActive scored := by
    intro pq' e set read index member w foundW
    rw [setsS] at read
    exact wellFormedZ.active pq' e set read index member w (by rw [← Svalidators]; exact foundW)
  -- The key is not eligible, so the rewards keep its balance.
  have ineligible : eligibleAtPosition scored old v.toNat = false := by
    cases eligible : eligibleAtPosition scored old v.toNat
    · rfl
    exfalso
    rcases eligibleAtPosition_active_or_slashed activeS foundS eligible with active | ⟨flag, -⟩
    · rw [prevS] at active
      have : isActiveAt z.state (getPreviousEpoch z.state) v.toNat = true :=
        isActiveAt_eq_true_iff.mpr ⟨old, found, active⟩
      rw [idle] at this
      exact Bool.false_ne_true this
    · rw [unslashed] at flag
      exact Bool.false_ne_true flag
  have indexable : scored.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [Svalidators]
    exact inv.registryIndexable
  have insideS : v.toNat < scored.validators.data.size := by rw [Svalidators]; exact insideZ
  have readS : scored.balances.data[v.toNat]? =
      z.state.balances.data[v.toNat]? := by rw [Sbalances]
  have kept : actualBalanceAt ⟨z.fork, rewarded⟩ v.toNat = low := by
    cases readZ : z.state.balances.data[v.toNat]? with
    | none =>
      have size := inv.balancesMatch
      unfold BalancesMatch at size
      have : v.toNat < z.state.balances.data.size := by omega
      simp [Array.getElem?_eq_getElem this] at readZ
    | some b =>
      have oldEq : scored.validators.data[v.toNat] = old :=
        Option.some.inj ((Array.getElem?_eq_getElem insideS).symm.trans foundS)
      have keptB := processRewardsAndPenalties_balance_of_ineligible_pq pq indexable rewardedOk
        insideS (oldEq ▸ ineligible) (readS.trans readZ)
      simp only [low, actualBalanceAt, keptB, readZ]
  unfold fallGap at fallZ
  rw [kept] at fallZ
  exact fallZ

end EthLib.Consensus
