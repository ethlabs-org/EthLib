module

public import EthLib.Consensus.Proofs.Transition.TargetPending
public import EthLib.Consensus.Proofs.Transition.BranchLedger
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition

import Batteries.Data.UInt

/-!
# Proofs: before Electra, a slot that ends an epoch, read at each validator

Before Electra, the epoch transition has no pending deposits, consolidations or builder payments.

Up to the update of the effective balances, it keeps each effective balance.

Only the slashings lower a balance after the rewards, and only for a slashed validator.

The update then raises an effective balance only above its band, or lowers it by a bounded fall.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 EpochStage

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A slot that crosses into the next epoch without an upgrade runs one epoch transition. -/
private theorem crossingEpoch {z z' : ForkedBeaconState preset}
    (edge : advanceSlotAcross config checks z = .ok z') (fixed : z'.fork = z.fork)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1) :
    ∃ (s : Slot) (cached after : BeaconState preset z.fork), s.toNat = z.state.slot.toNat + 1 ∧
      processSlot z.state = .ok cached ∧ processEpoch config checks cached = .ok after ∧
      z' = ⟨z.fork, { after with slot := s }⟩ := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp edge
  have eq := processUpgrades_eq_of_fork_le upgraded
    (show z'.fork ≤ z.fork by rw [fixed]; exact Nat.le_refl _)
  obtain ⟨s, cached, after, sum, cache, ep, written⟩ := advanceSlot_ok advancedOk
  refine ⟨s, cached, after, sum, cache, ?_, by rw [eq, written]⟩
  rcases epochIfLast_cases ep with ⟨-, ran⟩ | ⟨inside, -⟩
  · exact ran
  · have same := nextSlot_epoch_of_inside sum inside
    rw [eq, written, getCurrentEpoch_toNat, getCurrentEpoch_toNat] at next
    change s.toNat / _ = _ + 1 at next
    omega

/-- Justification after the slot keeps the registry, the balances and the pending attestations. -/
private theorem justifiedPending {f : Fork} {s cached j : BeaconState preset f}
    (cache : processSlot s = .ok cached)
    (justify : processJustificationAndFinalization cached = .ok j) :
    j.validators = s.validators ∧ j.balances = s.balances ∧
      ∀ early : f < .altair, ∀ c, recentPending j early c = recentPending s early c := by
  obtain ⟨w, rfl⟩ := processSlot_ok cache
  have written := processJustificationAndFinalization_eq justify
  rw [written]
  exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- Before Electra, a slot that ends an epoch, with the states of its first ten epoch stages.

At each validator it keeps the effective balance up to the update.

After the rewards only a slashing lowers a balance.

The update raises an effective balance within the balance and the cap, or bounds its fall. -/
theorem preElectraCrossing {g z z' : ForkedBeaconState preset}
    -- The run starts at genesis.
    (_genesis : Genesis config checks g) (_run : Run config checks g z)
    -- The slot crosses into the next epoch, without an upgrade, before Electra.
    (edge : advanceSlotAcross config checks z = .ok z')
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (fixed : z'.fork = z.fork) (before : z.fork < .pectra) :
    ∃ (next : Slot) (cached J scored W registered slashed reset deposited consolidated settled
      updated after : BeaconState preset z.fork),
      next.toNat = z.state.slot.toNat + 1 ∧ processSlot z.state = .ok cached ∧
      processEpoch config checks cached = .ok after ∧ z' = ⟨z.fork, { after with slot := next }⟩ ∧
      action config checks .justification cached = .ok J ∧
      action config checks .inactivity J = .ok scored ∧
      action config checks .rewards scored = .ok W ∧
      action config checks .registry W = .ok registered ∧
      action config checks .slashings registered = .ok slashed ∧
      action config checks .eth1Reset slashed = .ok reset ∧
      action config checks .pendingDeposits reset = .ok deposited ∧
      action config checks .pendingConsolidations deposited = .ok consolidated ∧
      action config checks .payments consolidated = .ok settled ∧
      action config checks .effectiveBalances settled = .ok updated ∧
      EpochTrace (action config checks) [.slashingsReset, .randaoReset, .history, .participation,
        .syncCommittees, .proposerLookahead, .ptcWindow] updated after ∧
      J.validators = z.state.validators ∧ J.balances = z.state.balances ∧
      (∀ h : z.fork < .altair, scored = J ∧ ∀ c, recentPending J h c = recentPending z.state h c) ∧
      ∀ i v, z.state.validators.data[i]? = some v →
        let EB := effectiveAt z i
        let later := effectiveAt z' i
        let bal := actualBalanceAt ⟨z.fork, settled⟩ i
        let rewarded := actualBalanceAt ⟨z.fork, W⟩ i
        let capMax := preset.MAX_EFFECTIVE_BALANCE.toNat
        effectiveAt ⟨z.fork, settled⟩ i = EB ∧ effectiveAt ⟨z.fork, updated⟩ i = later ∧
        bal ≤ rewarded ∧ (v.slashed = false → bal = rewarded) ∧
        (later ≤ EB ∨ (EB + preset.upwardBand < bal ∧ later ≤ bal ∧ later ≤ capMax)) ∧
        (isActiveValidator v (getCurrentEpoch z.state) = true → v.slashed = false → EB ≤ capMax →
          preset.IncrementWithinUpwardBand → EB ≤ later +
            (if EB ≤ rewarded + preset.downwardBand then 0 else
              EB - (rewarded - rewarded % preset.EFFECTIVE_BALANCE_INCREMENT.toNat))) := by
  obtain ⟨s, cached, after, sum, cache, epoch, written⟩ := crossingEpoch edge fixed next
  obtain ⟨J, scored, W, registered, slashed, reset, deposited, consolidated, settled, updated,
    justifiedOk, scoredOk, rewardedOk, registeredOk, slashedOk, resetOk, depositedOk,
    consolidatedOk, settledOk, updatedOk, tail⟩ :=
    (processEpoch_trace epoch).through_effectiveBalances
  obtain ⟨justifiedValidators, justifiedBalances, pending⟩ :=
    justifiedPending cache (action_cases.mp justifiedOk)
  refine ⟨s, cached, J, scored, W, registered, slashed, reset, deposited, consolidated, settled,
    updated, after, sum, cache, epoch, written, justifiedOk, scoredOk, rewardedOk, registeredOk,
    slashedOk, resetOk, depositedOk, consolidatedOk, settledOk, updatedOk, tail,
    justifiedValidators, justifiedBalances, fun early => ⟨?_, pending early⟩, ?_⟩
  · -- Before Altair the inactivity stage does nothing.
    have noAltair : ¬ .altair ≤ z.fork := Nat.not_le_of_lt early
    have scoredEdge := action_cases.mp scoredOk
    simp only [Edge, noAltair, ↓reduceDIte] at scoredEdge
    exact scoredEdge.symm
  -- Before Electra there are no pending deposits, consolidations or builder payments.
  have noElectra : ¬ .pectra ≤ z.fork := Nat.not_le_of_lt before
  have noGloas : ¬ .glamsterdam ≤ z.fork := fun gloas =>
    noElectra (Nat.le_trans (by decide : Fork.pectra ≤ .glamsterdam) gloas)
  have depositedEdge := action_cases.mp depositedOk
  have consolidatedEdge := action_cases.mp consolidatedOk
  have settledEdge := action_cases.mp settledOk
  simp only [Edge, noElectra, noGloas, ↓reduceDIte] at depositedEdge consolidatedEdge settledEdge
  subst depositedEdge consolidatedEdge settledEdge
  -- The stages before the update keep the registry, except the registry updates.
  have scoredValidators := (action_cases.mp scoredOk).validators_eq ⟨nofun, nofun, nofun⟩
  have rewardedValidators := (action_cases.mp rewardedOk).validators_eq ⟨nofun, nofun, nofun⟩
  have registeredEq : processRegistryUpdates config W = .ok registered :=
    action_cases.mp registeredOk
  have slashedEq : processSlashings registered = .ok slashed := action_cases.mp slashedOk
  have slashedValidators := (action_cases.mp slashedOk).validators_eq ⟨nofun, nofun, nofun⟩
  have resetEdge := action_cases.mp resetOk
  have resetValidators := resetEdge.validators_eq ⟨nofun, nofun, nofun⟩
  have resetBalances := resetEdge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have updatedEq : processEffectiveBalanceUpdates reset = .ok updated := action_cases.mp updatedOk
  -- The stages after the update keep the registry.
  have tailValidators : after.validators = updated.validators := by
    obtain _ | ⟨one, tail⟩ := tail
    obtain _ | ⟨two, tail⟩ := tail
    obtain _ | ⟨three, tail⟩ := tail
    obtain _ | ⟨four, tail⟩ := tail
    obtain _ | ⟨five, tail⟩ := tail
    obtain _ | ⟨six, tail⟩ := tail
    obtain _ | ⟨seven, tail⟩ := tail
    cases tail
    exact ((action_cases.mp seven).validators_eq ⟨nofun, nofun, nofun⟩).trans <|
      ((action_cases.mp six).validators_eq ⟨nofun, nofun, nofun⟩).trans <|
      ((action_cases.mp five).validators_eq ⟨nofun, nofun, nofun⟩).trans <|
      ((action_cases.mp four).validators_eq ⟨nofun, nofun, nofun⟩).trans <|
      ((action_cases.mp three).validators_eq ⟨nofun, nofun, nofun⟩).trans <|
      ((action_cases.mp two).validators_eq ⟨nofun, nofun, nofun⟩).trans
      ((action_cases.mp one).validators_eq ⟨nofun, nofun, nofun⟩)
  intro i v found
  dsimp only
  -- The validator reaches the update with its effective balance, credentials and flag.
  have atRewarded : W.validators.data[i]? = some v := by
    rw [rewardedValidators, scoredValidators, justifiedValidators]
    exact found
  obtain ⟨kept, atRegistered, same⟩ := (processRegistryUpdates_kept registeredEq).1 i v atRewarded
  have atReset : reset.validators.data[i]? = some kept := by
    rw [resetValidators, slashedValidators]
    exact atRegistered
  have effectiveBefore : effectiveAt z i = v.effectiveBalance.toNat := by
    simp [effectiveAt, found]
  have effectiveReset : effectiveAt ⟨z.fork, reset⟩ i = v.effectiveBalance.toNat := by
    simp [effectiveAt, atReset, same.2.1]
  obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned updatedEq atReset
  obtain ⟨effective, atUpdated, computed⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq updatedEq atReset owned
  -- Before Electra every validator has the same largest effective balance.
  simp only [withdrawalMaxEffectiveBalance, noElectra, ↓reduceIte, same.2.1] at computed
  have effectiveUpdated : effectiveAt ⟨z.fork, updated⟩ i = effective.toNat := by
    simp [effectiveAt, atUpdated]
  have effectiveAfter : effectiveAt z' i = effective.toNat := by
    rw [written]
    simp [effectiveAt, tailValidators, atUpdated]
  have balanceReset : actualBalanceAt ⟨z.fork, reset⟩ i = balance.toNat := by
    simp [actualBalanceAt, owned]
  -- The slashings lower only the balance of a slashed validator; nothing else changes it.
  have inside : i < registered.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp atRegistered).1
  obtain ⟨_, _, _, _, each⟩ := processSlashings_balances_of_lt_electra before slashedEq
  obtain ⟨charged, atCharged, slashedBalance⟩ := (each i).1 inside
  rw [atRegistered, Option.some.injEq] at atCharged
  subst atCharged
  rw [← resetBalances, owned, processRegistryUpdates_balances registeredEq] at slashedBalance
  cases atW : W.balances.data[i]? with
  | none => rw [atW] at slashedBalance; cases slashedBalance
  | some earlier =>
  rw [atW, Option.map_some, Option.some.injEq] at slashedBalance
  have rewardedValue : actualBalanceAt ⟨z.fork, W⟩ i = earlier.toNat := by
    simp [actualBalanceAt, atW]
  have lowered : balance.toNat ≤ earlier.toNat := by
    rw [slashedBalance]
    split
    · rw [toNat_saturatingSub]
      exact Nat.sub_le _ _
    · exact Nat.le_refl _
  have unchanged : v.slashed = false → balance.toNat = earlier.toNat := fun unslashed => by
    rw [slashedBalance]
    split
    · rename_i due
      have flag := due.1
      rw [same.2.2.2, unslashed] at flag
      exact absurd flag Bool.false_ne_true
    · rfl
  rw [effectiveBefore, effectiveReset, effectiveUpdated, effectiveAfter, balanceReset,
    rewardedValue]
  refine ⟨rfl, rfl, lowered, unchanged, ?_, fun _ unslashed capped bands => ?_⟩
  · -- The update keeps the effective balance or rounds the balance down within the cap.
    rcases updatedEffectiveBalance_split computed with ⟨rfl, -, -⟩ | ⟨rfl, crossed⟩
    · exact .inl (Nat.le_refl _)
    · rw [UInt64.toNat_min, toNat_rounded]
      have := Nat.mod_le balance.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      have := Nat.min_le_left (balance.toNat - balance.toNat %
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat) preset.MAX_EFFECTIVE_BALANCE.toNat
      rcases crossed with down | up
      · exact .inl (by omega)
      · exact .inr ⟨up, by omega, Nat.min_le_right _ _⟩
  · -- An unslashed validator updates from its balance after the rewards.
    rw [← unchanged unslashed]
    have increment := bands.1
    have band := bands.2
    rcases updatedEffectiveBalance_split computed with ⟨rfl, -, -⟩ | ⟨rfl, crossed⟩
    · exact Nat.le_add_right _ _
    · rw [UInt64.toNat_min, toNat_rounded]
      have := Nat.mod_lt balance.toNat increment
      have := Nat.mod_le balance.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      generalize balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = r at *
      split <;> omega

end EthLib.Consensus
