module

public import EthLib.Consensus.Proofs.Transition.BlockCredits
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Operations
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.Totality.FlagsActive
import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
import EthLib.Consensus.Proofs.Transition.ParticipationFlagsKept
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.ValidatorStep
import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
import EthLib.Consensus.Proofs.Participation
import EthLib.Consensus.Proofs.Transition.RunAttestingSets

/-!
# The balances along a branch inside one epoch

A tally follows the blocks of a run inside one epoch.

It reads every balance change of the run from its last state.

Withdrawals and conversions debit a counted set.

The sync committee moves each member by its seats.

The other credits go to the proposers of the blocks and to the recipients of deposits.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open BlockLedger BlockCredits

/-! ### The blocks of one epoch -/

section Epoch

variable {fork : Fork}

/-- A later state of the same epoch.

Its registry grows and keeps activity and effective balances.

It keeps the attesting sets, whose members at the start are in its registry. -/
private structure Within (a s : BeaconState preset fork) : Prop where
  sets : SetsKept a s
  inRange : AttestingSetsInRange a
  size : a.validators.data.size ≤ s.validators.data.size
  epoch : getCurrentEpoch s = getCurrentEpoch a
  active : ActiveKept (activityFixedEpoch a) a s
  effective : EffectiveKept a s

/-- Every state whose attesting sets name positions of its registry is within its own epoch. -/
private theorem Within.refl (a : BeaconState preset fork) (inRange : AttestingSetsInRange a) :
    Within a a :=
  ⟨SetsKept.refl a, inRange, Nat.le_refl _, rfl, ActiveKept.refl _ _, EffectiveKept.refl _⟩

/-- A steady step that keeps the attesting sets stays within the epoch. -/
private theorem Within.steady {a s t : BeaconState preset fork} (w : Within a s)
    (kept : Steady s t) (sets : SetsKept s t) : Within a t where
  sets := w.sets.trans sets
  inRange := w.inRange
  size := Nat.le_trans w.size kept.keeps.1
  epoch := kept.epoch.trans w.epoch
  active := by
    have fixed : activityFixedEpoch s = activityFixedEpoch a := by
      simp only [activityFixedEpoch, w.epoch]
    have step := kept.keeps.2.2
    rw [fixed] at step
    exact w.active.trans step
  effective := EffectiveKept.trans w.effective kept.effective w.size

/-- The effective balances below the registry size of the start, read as options. -/
private theorem Within.effective_map {a s : BeaconState preset fork} (w : Within a s) (j : ℕ)
    (inside : j < a.validators.data.size) :
    (a.validators.data[j]?).map (·.effectiveBalance) =
      (s.validators.data[j]?).map (·.effectiveBalance) := by
  have same := w.effective j inside
  have later : j < s.validators.data.size := Nat.lt_of_lt_of_le inside w.size
  simp only [effectiveAt, Array.getElem?_eq_getElem inside, Array.getElem?_eq_getElem later,
    Option.map_some, Option.getD_some] at same ⊢
  exact congrArg some (UInt64.toNat_inj.mp same.symm)

/-- Activity kept up to an epoch is the activity that the active indices test, at every fork. -/
private theorem forkActiveKept_of_activeKept {a s : BeaconState preset fork} {bound : Epoch}
    (kept : ActiveKept bound a s) : ForkActiveKept bound a s := by
  intro epoch le position
  have same := kept epoch le position
  simp only [isActiveAt] at same
  simpa only [isActiveAtFork, isActiveValidatorAtFork] using same

/-- A state within the epoch has the total active balance of the start. -/
private theorem Within.activeBalanceTotal {a s : BeaconState preset fork} (w : Within a s) :
    activeBalanceTotal s = activeBalanceTotal a :=
  activeBalanceTotal_eq w.epoch
    ((forkActiveKept_of_activeKept w.active).getActiveValidatorIndices_eq
      (getCurrentEpoch_le_activityFixedEpoch a)
      (sets := fun pq _ => w.sets.getAttestingSet_eq pq _))
    w.effective w.size w.inRange

/-- Before PQ, a state within the epoch reads the total of the start, with its errors. -/
private theorem Within.total {a s : BeaconState preset fork} (w : Within a s)
    (early : fork < .pq) : getTotalActiveBalance s = getTotalActiveBalance a :=
  DirectSafety.total_active_congr (w.active.mono (getCurrentEpoch_le_activityFixedEpoch a))
    w.epoch w.effective early early

/-- A state within the epoch reads the base reward total of the start, with its errors. -/
private theorem Within.baseRewardTotal {a s : BeaconState preset fork} (w : Within a s) :
    getBaseRewardTotal config s = getBaseRewardTotal config a :=
  getBaseRewardTotal_congr_of_kept w.epoch (w.active.mono (getCurrentEpoch_le_activityFixedEpoch a))
    w.effective w.size

/-- Before PQ, a state within the epoch reads the participant reward of the start. -/
private theorem Within.read {a s : BeaconState preset fork} (w : Within a s)
    (early : fork < .pq) : SyncRewardRead s ↔ SyncRewardRead a := by
  unfold SyncRewardRead
  rw [syncParticipantReward_congr (w.total early)]

/-- A state within the epoch has the recent validators of the start. -/
private theorem Within.recent {a s : BeaconState preset fork} (w : Within a s) (i : ℕ) :
    (isActiveAt s (getPreviousEpoch s) i = true ∨ isActiveAt s (getCurrentEpoch s) i = true) ↔
      (isActiveAt a (getPreviousEpoch a) i = true ∨ isActiveAt a (getCurrentEpoch a) i = true) := by
  have previous : getPreviousEpoch s = getPreviousEpoch a := by
    unfold getPreviousEpoch; rw [w.epoch]
  have fixed := getCurrentEpoch_le_activityFixedEpoch a
  have previousLe : getPreviousEpoch a ≤ activityFixedEpoch a :=
    UInt64.le_trans (getPreviousEpoch_le a) fixed
  rw [previous, w.epoch, w.active _ previousLe, w.active _ fixed]

/-- At the previous or the current epoch, activity within the epoch is activity at the start. -/
private theorem Within.recentAt {a s : BeaconState preset fork} (w : Within a s) {target : Epoch}
    (recent : target = getPreviousEpoch a ∨ target = getCurrentEpoch a) (i : ℕ) :
    isActiveAt s target i = isActiveAt a target i := by
  have fixed := getCurrentEpoch_le_activityFixedEpoch a
  rcases recent with rfl | rfl
  · exact w.active _ (UInt64.le_trans (getPreviousEpoch_le a) fixed) i
  · exact w.active _ fixed i

/-- A validator active at the previous or the current epoch is in the registry. -/
private theorem lt_size_of_isActiveAt_target {a : BeaconState preset fork} {target : Epoch}
    (recent : target = getPreviousEpoch a ∨ target = getCurrentEpoch a) {i : ℕ}
    (isActive : isActiveAt a target i = true) : i < a.validators.data.size := by
  rcases recent with rfl | rfl
  · exact lt_size_of_isActiveAt_recent (.inl isActive)
  · exact lt_size_of_isActiveAt_recent (.inr isActive)

/-- Take the weights of the attester rewards read at the start.

They bound those read at every state within the epoch. -/
private theorem Within.reads {a s : BeaconState preset fork} (w : Within a s) {base : ℕ → ℕ}
    (reads : Reads a base) : Reads s base := by
  intro index total reward target recent isActive totalOk rewardOk
  have previous : getPreviousEpoch s = getPreviousEpoch a := by
    unfold getPreviousEpoch; rw [w.epoch]
  rw [previous, w.epoch] at recent
  rw [w.recentAt recent] at isActive
  have inside := lt_size_of_isActiveAt_target recent isActive
  obtain ⟨config, totalOk⟩ := totalOk
  rw [w.baseRewardTotal] at totalOk
  rw [attesterRewardAt_congr w.sets (getBaseReward_congr inside (w.effective_map _ inside)).symm]
    at rewardOk
  exact reads index total reward target recent isActive ⟨config, totalOk⟩ rewardOk

/-- Take the weights of the attester rewards read at a state within the epoch.

They bound those read at the start. -/
private theorem Within.reads_back {a s : BeaconState preset fork} (w : Within a s)
    {base : ℕ → ℕ} (reads : Reads s base) : Reads a base := by
  intro index total reward target recent isActive totalOk rewardOk
  have previous : getPreviousEpoch s = getPreviousEpoch a := by
    unfold getPreviousEpoch; rw [w.epoch]
  have inside := lt_size_of_isActiveAt_target recent isActive
  obtain ⟨config, totalOk⟩ := totalOk
  refine reads index total reward target (by rw [previous, w.epoch]; exact recent)
    (by rw [w.recentAt recent]; exact isActive) ⟨config, by rw [w.baseRewardTotal]; exact totalOk⟩
    ?_
  rw [attesterRewardAt_congr w.sets (getBaseReward_congr inside (w.effective_map _ inside)).symm]
  exact rewardOk

/-- Whether the validator at an index is slashed, and false outside the registry. -/
private def slashedAt (s : BeaconState preset fork) (v : ValidatorIndex) : Bool :=
  ((s.validators.data[v.toNat]?).map (·.slashed)).getD false

/-- The initial slashing penalty of a slashed validator, read at its effective balance. -/
private def slashBackAt (s : BeaconState preset fork) (v : ValidatorIndex) : ℕ :=
  if slashedAt s v then effectiveAt ⟨fork, s⟩ v.toNat /
    (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0

/-- The sync amount of a validator for one block, its seats times a participant reward. -/
private def syncAt (s : BeaconState preset fork) (reward : ℕ) (v : ValidatorIndex) : ℕ :=
  if altair : .altair ≤ fork then syncSeats s altair v.toNat * reward else 0

/-- A slashed validator stays slashed along a frame. -/
private theorem slashedAt_of_frame {s t : BeaconState preset fork} (frame : Frame s t)
    {v : ValidatorIndex} (marked : slashedAt s v = true) : slashedAt t v = true := by
  unfold slashedAt at marked ⊢
  cases found : s.validators.data[v.toNat]? with
  | none => simp [found] at marked
  | some old =>
    simp only [found, Option.map_some, Option.getD_some] at marked
    have later : v.toNat < t.validators.data.size :=
      Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 frame.registryGrows
    rw [Array.getElem?_eq_getElem later]
    simpa using frame.slashed v.toNat old _ found (Array.getElem?_eq_getElem later) marked

/-- A slashed validator is in the registry. -/
private theorem inside_of_slashedAt {s : BeaconState preset fork} {v : ValidatorIndex}
    (marked : slashedAt s v = true) : v.toNat < s.validators.data.size := by
  unfold slashedAt at marked
  cases found : s.validators.data[v.toNat]? with
  | none => simp [found] at marked
  | some _ => exact (Array.getElem?_eq_some_iff.mp found).1

/-- The slashing penalty read at a state only grows along a frame that keeps effective balances. -/
private theorem slashBackAt_le {s t : BeaconState preset fork} (frame : Frame s t)
    (kept : EffectiveKept s t) (v : ValidatorIndex) : slashBackAt s v ≤ slashBackAt t v := by
  unfold slashBackAt
  by_cases marked : slashedAt s v = true
  · rw [ite_eq_left marked, ite_eq_left (slashedAt_of_frame frame marked),
      kept v.toNat (inside_of_slashedAt marked)]
  · rw [ite_eq_right marked]
    exact Nat.zero_le _

/-- A frame that keeps the committee keeps the seats of every old validator. -/
private theorem syncSeats_le {s t : BeaconState preset fork} (frame : Frame s t)
    (altair : .altair ≤ fork)
    (committee : ∀ before : fork < .izar,
      t.currentSyncCommittee ⟨altair, before⟩ = s.currentSyncCommittee ⟨altair, before⟩)
    (v : ValidatorIndex) : syncSeats s altair v.toNat ≤ syncSeats t altair v.toNat := by
  unfold syncSeats
  by_cases before : fork < .izar
  swap
  · simp [before]
  simp only [before, ↓reduceDIte]
  rw [committee before]
  cases found : s.validators.data[v.toNat]? with
  | none => simp
  | some w =>
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have keyS : (validatorKeys s)[v.toNat]? = some w.pubkey := by
      simp [validatorKeys, found]
    have keyT : (validatorKeys t)[v.toNat]? = some w.pubkey := by
      obtain ⟨rest, joined⟩ := frame.pubkeysPrefix
      rw [← joined, List.getElem?_append_left (by simpa [validatorKeys] using inside)]
      exact keyS
    cases later : t.validators.data[v.toNat]? with
    | none => simp [validatorKeys, later] at keyT
    | some w' =>
      simp only [validatorKeys, List.getElem?_map, Array.getElem?_toList, later, Option.map_some,
        Option.some.injEq] at keyT
      simp [keyT]

/-- A frame that keeps the committee keeps the sync amount of every old validator. -/
private theorem syncAt_le {s t : BeaconState preset fork} (frame : Frame s t)
    (committee : ∀ during : .altair ≤ fork ∧ fork < .izar,
      t.currentSyncCommittee during = s.currentSyncCommittee during)
    (reward : ℕ) (v : ValidatorIndex) : syncAt s reward v ≤ syncAt t reward v := by
  unfold syncAt
  by_cases altair : .altair ≤ fork
  · rw [dite_eq_left altair, dite_eq_left altair]
    exact Nat.mul_le_mul_right _
      (syncSeats_le frame altair (fun before => committee ⟨altair, before⟩) v)
  · rw [dite_eq_right altair, dite_eq_right altair]

/-- What the blocks of one epoch so far did to the balances.

It is read from the start `a` of the epoch at a later state `s` after `n` blocks. -/
private structure Tally (config : Config) (a s : BeaconState preset fork)
    (path : List (ForkedBeaconState preset)) (n : ℕ)
    (deb conv props sl : Finset ValidatorIndex) (pc : ValidatorIndex → ℕ)
    (credits shares : ℕ) (keys : Finset ValidatorIndex) (dep : ValidatorIndex → ℕ) : Prop where
  within : Within a s
  matched : BalancesMatch s
  persist : ∀ (v : ValidatorIndex) validator, a.validators.data[v.toNat]? = some validator →
    validator.slashed = true → slashedAt s v = true
  debCard : deb.card ≤
    ((if .shapella ≤ fork then preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat else 0) +
      (if .pectra ≤ fork then preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat else 0)) *
      n
  convSub : conv ⊆ deb
  down : ∀ v, v ∉ deb → actualBalanceAt ⟨fork, a⟩ v.toNat ≤
    actualBalanceAt ⟨fork, s⟩ v.toNat + slashBackAt s v + n * syncAt s (syncRewardAt a) v
  up : ∀ v, actualBalanceAt ⟨fork, s⟩ v.toNat ≤
    actualBalanceAt ⟨fork, a⟩ v.toNat + n * syncAt s (syncRewardAt a) v + pc v + dep v
  -- From every state of the path, a balance rises by at most the same credits.
  rises : ∀ m ∈ path, ∀ v, actualBalanceAt ⟨fork, s⟩ v.toNat ≤
    actualBalanceAt m v.toNat + n * syncAt s (syncRewardAt a) v + pc v + dep v
  converted : ∀ v ∈ conv, actualBalanceAt ⟨fork, s⟩ v.toNat ≤
    preset.MIN_ACTIVATION_BALANCE.toNat + n * syncAt s (syncRewardAt a) v + pc v + dep v
  kept : ∀ (v : ValidatorIndex) validator, v ∉ conv →
    a.validators.data[v.toNat]? = some validator →
    ∃ later, s.validators.data[v.toNat]? = some later ∧
      hasCompoundingWithdrawalCredential later = hasCompoundingWithdrawalCredential validator ∧
      (fork < .izar → withdrawalMaxEffectiveBalance preset fork later =
        withdrawalMaxEffectiveBalance preset fork validator)
  pcZero : ∀ v, v ∉ props → pc v = 0
  budget : ∑ v ∈ props, pc v ≤ credits + shares + ∑ v ∈ sl, effectiveAt ⟨fork, s⟩ v.toNat /
    (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  potential : ∀ (altair : .altair ≤ fork) (base : ℕ → ℕ) (count : ℕ), 2 ^ 64 ≤ count →
    Reads a base → (∀ i, a.validators.data.size ≤ i → base i = 0) →
    credits * proposerDenominator + recentFlagSum a altair base count ≤
      recentFlagSum s altair base count
  share : shares ≤ n * (preset.SYNC_COMMITTEE_SIZE.toNat *
    (syncRewardAt a * PROPOSER_WEIGHT.toNat / (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat)))
  newly : ∀ v ∈ sl, (∀ validator, a.validators.data[v.toNat]? = some validator →
    validator.slashed = false) ∧ slashedAt s v = true
  propsCard : props.card ≤ n
  idle : n = 0 → credits = 0
  propsPos : props.Nonempty → 0 < credits ∨ 0 < shares ∨ sl.Nonempty
  syncRead : .altair ≤ fork ∧ fork < .izar → 0 < n → SyncRewardRead a
  lives : Lives a s
  life : RegistryLifecycle a s
  persists : SlashedPersistence a s
  eligible : ∀ v ∈ sl, ∃ old, a.validators.data[v.toNat]? = some old ∧
    Eligible (getCurrentEpoch a) old
  depZero : ∀ v, v ∉ keys → dep v = 0
  depCard : keys.card ≤ (if .pectra ≤ fork then 0 else preset.MAX_DEPOSITS.toNat) * n
  depIndex : fork < .pectra → keys.card + depositIndexAt a ≤ depositIndexAt s
  early : ¬.altair ≤ fork → credits = 0 ∧ shares = 0
  -- From Izar no sync aggregate pays a proposer share.
  late : .izar ≤ fork → shares = 0
  -- From Izar a stored maximum falls only to a value at or above the first balance.
  stored : .izar ≤ fork → CapOrder preset →
    0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
    ∀ (v : ValidatorIndex) validator, v ∉ deb → a.validators.data[v.toNat]? = some validator →
      ∃ later, s.validators.data[v.toNat]? = some later ∧
        (later.exitEpoch = FAR_FUTURE_EPOCH →
          actualBalanceAt ⟨fork, a⟩ v.toNat ≤ actualBalanceAt ⟨fork, s⟩ v.toNat) ∧
        (validator.maxEffectiveBalance ≤ later.maxEffectiveBalance ∨
          actualBalanceAt ⟨fork, a⟩ v.toNat ≤ later.maxEffectiveBalance.toNat)

/-- Before any block, the tally is empty. -/
private theorem Tally.start (a : BeaconState preset fork) (matched : BalancesMatch a)
    (inRange : AttestingSetsInRange a) : Tally config a a [⟨fork, a⟩] 0 ∅ ∅ ∅ ∅ 0 0 0 ∅ 0 where
  within := Within.refl a inRange
  matched := matched
  persist v validator found flag := by simp [slashedAt, found, flag]
  debCard := by simp
  convSub := Finset.empty_subset _
  down v _ := by simp
  up v := by simp
  rises m member v := by
    obtain rfl := List.mem_singleton.mp member
    simp
  converted v member := absurd member (Finset.notMem_empty v)
  kept v validator _ found := ⟨validator, found, rfl, fun _ => rfl⟩
  pcZero _ _ := rfl
  budget := by simp
  potential _ _ _ _ _ _ := by simp
  share := by simp
  newly v member := absurd member (Finset.notMem_empty v)
  propsCard := by simp
  idle _ := rfl
  propsPos h := absurd h (by simp)
  syncRead _ h := absurd h (Nat.lt_irrefl 0)
  lives := Lives.refl a
  life := .refl a
  persists := .refl a
  eligible v member := absurd member (Finset.notMem_empty v)
  depZero _ _ := rfl
  depCard := by simp
  depIndex _ := by simp
  early _ := ⟨rfl, rfl⟩
  late _ := rfl
  stored _ _ _ _ validator _ found :=
    ⟨validator, found, fun _ => Nat.le_refl _, .inl (UInt64.le_refl _)⟩

/-- A slot step inside the epoch keeps the tally. -/
private theorem Tally.slot {a s cached : BeaconState preset fork} {next : Slot} {n : ℕ}
    {path : List (ForkedBeaconState preset)}
    {deb conv props sl : Finset ValidatorIndex} {pc : ValidatorIndex → ℕ}
    {credits shares : ℕ} {keys : Finset ValidatorIndex} {dep : ValidatorIndex → ℕ}
    (tally : Tally config a s path n deb conv props sl pc credits shares keys dep)
    (computed : processSlot s = .ok cached)
    (epoch : getCurrentEpoch ({ cached with slot := next } : BeaconState preset fork) =
      getCurrentEpoch s) :
    Tally config a { cached with slot := next }
      (path ++ [⟨fork, s⟩, ⟨fork, { cached with slot := next }⟩]) n deb conv props sl pc credits
      shares keys dep := by
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  exact { tally with
    rises := fun m member v => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with old | rfl | rfl
      · exact tally.rises m old v
      · exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))
      · exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))
    within := { tally.within with epoch := epoch.trans tally.within.epoch
                                  active := tally.within.active }
    lives := tally.lives.of_data_right rfl
    life := tally.life.trans (.of_data rfl)
    persists := tally.persists.trans (.of_data rfl) }

/-- A later registry keeps each exit, and lowers a stored maximum only for an unexited validator.

The new maximum is then at least the balance in the first state. -/
private def MaximaFollow (s t : BeaconState preset fork) : Prop :=
  ∀ (i : ℕ) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch ∧
      (v.maxEffectiveBalance ≤ w.maxEffectiveBalance ∨
        (v.exitEpoch = FAR_FUTURE_EPOCH ∧
          actualBalanceAt ⟨fork, s⟩ i ≤ w.maxEffectiveBalance.toNat))

/-- Two later registries make one, when the first step keeps the balances. -/
private theorem MaximaFollow.trans {s u t : BeaconState preset fork} (one : MaximaFollow s u)
    (balances : u.balances = s.balances) (two : MaximaFollow u t) : MaximaFollow s t := by
  intro i v found
  obtain ⟨w, atU, exit, cap⟩ := one i v found
  obtain ⟨z, atT, exit', cap'⟩ := two i w atU
  refine ⟨z, atT, exit'.trans exit, ?_⟩
  rcases cap' with rises | ⟨unset, above⟩
  · rcases cap with low | ⟨unset, above⟩
    · exact .inl (UInt64.le_trans low rises)
    · exact .inr ⟨unset, Nat.le_trans above (UInt64.le_iff_toNat_le.mp rises)⟩
  · exact .inr ⟨exit.symm.trans unset, by simpa only [actualBalanceAt, balances] using above⟩

/-- A sweep threshold request sets no maximum below the balance, and none after an exit. -/
private theorem maximaFollow_threshold {s t : BeaconState preset fork} {izar : .izar ≤ fork}
    {request : SetSweepThresholdRequest}
    (computed : processSetSweepThresholdRequest s izar request = .ok t) :
    t.balances = s.balances ∧ MaximaFollow s t := by
  have same : t = s → t.balances = s.balances ∧ MaximaFollow s t := by
    rintro rfl
    exact ⟨rfl, fun _ v found => ⟨v, found, rfl, .inl (UInt64.le_refl _)⟩⟩
  unfold processSetSweepThresholdRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' first | split at computed | contradiction | (cases computed; exact same rfl)
  rename_i position _ _ index converted _ unexited _ _ balance balanceOk above _ _ _ _
  simp only [liftAccessor, liftArith, mapError_ok_iff, ofNatChecked_ok_iff] at converted
  rw [liftAccessor, mapError_ok_iff, getBalance_eq_ok_iff] at balanceOk
  rw [liftAccessor, mapError_ok_iff] at computed
  obtain ⟨_, rfl⟩ := setValidator_ok computed
  refine ⟨rfl, fun i v found => ?_⟩
  by_cases here : position.val = i
  · subst here
    obtain rfl : s.validators.data[position] = v :=
      Option.some.inj ((Array.getElem?_eq_getElem position.isLt).symm.trans found)
    refine ⟨{ s.validators.data[position] with maxEffectiveBalance := request.threshold },
      by simp [BeaconState.putValidator, converted.2], rfl, .inr ⟨by simpa using unexited, ?_⟩⟩
    have read : actualBalanceAt ⟨fork, s⟩ position.val = balance.toNat := by
      rw [converted.2] at balanceOk
      simp [actualBalanceAt, balanceOk]
    rw [read]
    exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp above)
  · exact ⟨v, by simpa [BeaconState.putValidator, converted.2, here] using found, rfl,
      .inl (UInt64.le_refl _)⟩

/-- From Izar a block lowers a stored maximum only to a value at or above the balance before it.

The validator then had no exit before the block. -/
theorem processBlock_maximum_or_balance {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (izar : .izar ≤ fork)
    (computed : processBlock config checks engine s block = .ok t)
    {i : ℕ} {v : Validator} (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧
      (v.maxEffectiveBalance ≤ w.maxEffectiveBalance ∨
        (v.exitEpoch = FAR_FUTURE_EPOCH ∧
          actualBalanceAt ⟨fork, s⟩ i ≤ w.maxEffectiveBalance.toNat)) := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  obtain ⟨run, rfl⟩ := started.exists_run
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) izar
  have paidOk := run.parentedOk gloas
  obtain ⟨m, requests, balances, maxima, r, folded, validators, -⟩ :=
    processParentExecutionPayload_before_thresholds izar paidOk
  -- The threshold requests of the parent payload are the only steps that write a maximum.
  have follow : r.balances = m.balances ∧ MaximaFollow m r :=
    foldlM_ok_rel (fun a b : BeaconState preset fork =>
        b.balances = a.balances ∧ MaximaFollow a b)
      (fun _ => ⟨rfl, fun _ v found => ⟨v, found, rfl, .inl (UInt64.le_refl _)⟩⟩)
      (fun {a b c} (one : b.balances = a.balances ∧ MaximaFollow a b)
        (two : c.balances = b.balances ∧ MaximaFollow b c) =>
          ⟨two.1.trans one.1, one.2.trans one.1 two.2⟩)
      (fun _ _ _ ok => maximaFollow_threshold ok) folded
  obtain ⟨u, atM, same⟩ := maxima i v found
  obtain ⟨w, atR, exit, cap⟩ := follow.2 i u atM
  have atParented : run.parented.validators.data[i]? = some w := by rw [validators]; exact atR
  -- The later steps before the operations keep the registry.
  have registry : run.result.validators = run.parented.validators := by
    have headed : run.headed.validators = run.parented.validators := by
      obtain ⟨_, _, eq⟩ := processBlockHeader_eq run.headedOk
      rw [eq]
    have executed := processBlockExecution_validators
      (run.executedOk (Nat.le_trans (by decide) izar))
    have revealed : run.revealed.validators = run.executed.validators := by
      obtain ⟨_, eq⟩ := processRandao_eq run.revealedOk
      rw [eq]
    have voted := run.votedSkipped (Nat.le_trans (by decide) izar)
    show run.voted.validators = _
    rw [voted, revealed, executed, headed]
  obtain ⟨z, atLast, kept⟩ := processOperations_maxEffectiveBalance gloas operated
    (i := i) (v := w) (by rw [registry]; exact atParented)
  have ended : t = last := by
    rw [dite_eq_right fun during => Nat.not_lt.mpr izar during.2] at synced
    exact (Except.ok.inj synced).symm
  refine ⟨z, by rw [ended]; exact atLast, ?_⟩
  rw [kept, ← same]
  rcases cap with rises | ⟨unset, above⟩
  · exact .inl rises
  · refine .inr ⟨?_, ?_⟩
    · -- The exits only gain a date, so an unset exit after the requests was unset before.
      by_contra set
      obtain ⟨w', atW, life⟩ :=
        (livesLifecycle_processParentExecutionPayload paidOk).2.validators i v found
      obtain rfl : w' = w := Option.some.inj (atW.symm.trans atParented)
      exact set ((life.exitEpoch set).symm.trans (exit.trans unset))
    · simpa only [actualBalanceAt, balances] using above

/-- A block extends the tally by one block.

From PQ the attesting sets of the state before it must be well formed. -/
private theorem Tally.block {a s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {path : List (ForkedBeaconState preset)}
    {n : ℕ} {deb conv props sl : Finset ValidatorIndex}
    {pc : ValidatorIndex → ℕ} {credits shares : ℕ} {keys : Finset ValidatorIndex}
    {dep : ValidatorIndex → ℕ}
    (tally : Tally config a s path n deb conv props sl pc credits shares keys dep)
    (wellFormed : AttestingSetsWellFormed s)
    (computed : processBlock config checks engine s block = .ok t) :
    ∃ (deb' conv' props' sl' : Finset ValidatorIndex) (pc' : ValidatorIndex → ℕ)
      (credits' shares' : ℕ) (keys' : Finset ValidatorIndex) (dep' : ValidatorIndex → ℕ),
      Tally config a t (path ++ [⟨fork, s⟩, ⟨fork, t⟩]) (n + 1) deb' conv' props' sl' pc'
        credits' shares' keys' dep' := by
  obtain ⟨paid, cv, slashed, blockKeys, sync, other, slash, blockDep, proposer, credit, share,
    ledger, paidCard, convCard, credited, depositedB, keysCard, indexB, penalized, newly, rewards,
    earlyB, lateB, syncRead, potential, livesB, lifeB, eligibleB⟩ :=
    block_balances wellFormed tally.matched computed
  have frame := frame_processBlock computed
  have steady : Steady s t := ⟨stepKeeps_processBlock computed, effectiveKept_processBlock computed⟩
  have within := tally.within.steady steady (setsKept_processBlock computed)
  have committee : ∀ during : .altair ≤ fork ∧ fork < .izar,
      t.currentSyncCommittee during = s.currentSyncCommittee during :=
    fun during => processBlock_currentSyncCommittee during computed
  have syncMono : ∀ v, syncAt s (syncRewardAt a) v ≤ syncAt t (syncRewardAt a) v :=
    syncAt_le frame committee _
  have backMono : ∀ v, slashBackAt s v ≤ slashBackAt t v := slashBackAt_le frame steady.effective
  -- The participant reward of the block is the one read at the start.
  have rewardEq : syncRewardAt s = syncRewardAt a := by
    unfold syncRewardAt
    rw [tally.within.activeBalanceTotal]
  -- Before Altair no sync committee moves a balance.
  have syncLe : ∀ v, sync v ≤ syncAt t (syncRewardAt a) v := by
    intro v
    by_cases altair : .altair ≤ fork
    · obtain ⟨seats, -⟩ := rewards altair
      rw [rewardEq] at seats
      unfold syncAt
      rw [dite_eq_left altair]
      exact seats v
    · rw [(earlyB altair).1]
      exact Nat.zero_le _
  have shareBound : share ≤ preset.SYNC_COMMITTEE_SIZE.toNat * (syncRewardAt a *
      PROPOSER_WEIGHT.toNat / (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat)) := by
    by_cases altair : .altair ≤ fork
    · obtain ⟨-, bound⟩ := rewards altair
      rw [rewardEq] at bound
      exact bound
    · rw [(earlyB altair).2.1]
      exact Nat.zero_le _
  -- The unslashed validators that the block slashes.
  have unslashedS : ∀ v ∈ slashed, slashedAt s v = false := by
    intro v member
    unfold slashedAt
    cases found : s.validators.data[v.toNat]? with
    | none => rfl
    | some w => simp [(newly v member).1 w found]
  have slashedT : ∀ v ∈ slashed, slashedAt t v = true := by
    intro v member
    obtain ⟨later, found, marked⟩ := (newly v member).2
    simp [slashedAt, found, marked]
  have slashLe : ∀ v, slash v + slashBackAt s v ≤ slashBackAt t v := by
    intro v
    have pen := penalized v
    by_cases member : v ∈ slashed
    · rw [ite_eq_left member] at pen
      simp only [slashBackAt, unslashedS v member, slashedT v member, Bool.false_eq_true,
        ↓reduceIte]
      omega
    · rw [ite_eq_right member] at pen
      have := backMono v
      omega
  set whistle := ∑ x ∈ slashed, effectiveAt ⟨fork, t⟩ x.toNat /
    (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat with whistleEq
  refine ⟨deb ∪ (paid ∪ cv), conv ∪ cv,
    if 0 < credit + share + whistle then insert proposer props else props,
    sl ∪ slashed, fun v => pc v + other v, credits + credit, shares + share, keys ∪ blockKeys,
    fun v => dep v + blockDep v,
    { within := within
      matched := frame.balancesMatch tally.matched
      persist := fun v validator found flag =>
        slashedAt_of_frame frame (tally.persist v validator found flag)
      debCard := ?_
      convSub := Finset.union_subset_union tally.convSub Finset.subset_union_right
      down := ?_
      up := ?_
      rises := ?_
      converted := ?_
      kept := ?_
      pcZero := ?_
      budget := ?_
      potential := ?_
      share := ?_
      newly := ?_
      propsCard := ?_
      idle := fun h => absurd h (Nat.succ_ne_zero n)
      propsPos := ?_
      syncRead := fun during _ => (tally.within.read
        (Nat.lt_trans during.2 (by decide))).mp (syncRead during)
      lives := tally.lives.trans livesB tally.life (.of_frame frame)
      life := tally.life.trans lifeB
      persists := tally.persists.trans (.of_frame frame)
      eligible := ?_
      depZero := ?_
      depCard := ?_
      depIndex := ?_
      early := ?_
      late := fun pq => by rw [tally.late pq, lateB pq]
      stored := ?_ }⟩
  · have one := Finset.card_union_le deb (paid ∪ cv)
    have two := Finset.card_union_le paid cv
    have three := tally.debCard
    rw [Nat.mul_succ]
    omega
  · intro v notIn
    simp only [Finset.mem_union, not_or] at notIn
    have h1 := tally.down v notIn.1
    have h2 := ledger.down v notIn.2.1 notIn.2.2
    have h3 := slashLe v
    have h4 := syncLe v
    have h5 := Nat.mul_le_mul_left n (syncMono v)
    rw [Nat.succ_mul]
    omega
  · intro v
    have h1 := tally.up v
    have h2 := ledger.up v
    simp only [Pi.add_apply] at h2
    have h4 := syncLe v
    have h5 := Nat.mul_le_mul_left n (syncMono v)
    rw [Nat.succ_mul]
    omega
  · intro m member v
    have h2 := ledger.up v
    simp only [Pi.add_apply] at h2
    have h4 := syncLe v
    have h5 := Nat.mul_le_mul_left n (syncMono v)
    rw [Nat.succ_mul]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with old | rfl | rfl
    · have h1 := tally.rises m old v
      omega
    · omega
    · omega
  · intro v member
    have h4 := syncLe v
    have h5 := Nat.mul_le_mul_left n (syncMono v)
    rw [Nat.succ_mul]
    by_cases fresh : v ∈ cv
    · have := ledger.converted v fresh
      simp only [Pi.add_apply] at this
      omega
    · have old : v ∈ conv := by
        rcases Finset.mem_union.mp member with h | h
        · exact h
        · exact absurd h fresh
      have h1 := tally.converted v old
      have h2 := ledger.up v
      simp only [Pi.add_apply] at h2
      omega
  · intro v validator notIn found
    simp only [Finset.mem_union, not_or] at notIn
    obtain ⟨middle, middleFound, same, cap⟩ := tally.kept v validator notIn.1 found
    obtain ⟨later, laterFound, same', cap'⟩ := ledger.kept v middle notIn.2 middleFound
    exact ⟨later, laterFound, same'.trans same, fun early => (cap' early).trans (cap early)⟩
  · intro v notIn
    have notProps : v ∉ props := fun h => notIn (by split <;> simp [h])
    rw [tally.pcZero v notProps, Nat.zero_add]
    have bound := credited v
    split at bound
    · rename_i eq
      subst eq
      have zero : ¬ 0 < credit + share + whistle := fun pos => notIn (by simp [pos])
      omega
    · omega
  · -- The budget: the old credits, and the amount of this block, which goes to its proposer.
    rw [Finset.sum_add_distrib]
    have sub : props ⊆ if 0 < credit + share + whistle then insert proposer props else props := by
      split
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _
    rw [← Finset.sum_subset sub fun v _ notIn => tally.pcZero v notIn]
    have blockPart : ∑ v ∈ (if 0 < credit + share + whistle then insert proposer props else props),
        other v ≤ credit + share + whistle := by
      calc _ ≤ ∑ v ∈ (if 0 < credit + share + whistle then insert proposer props else props),
            (if v = proposer then credit + share + whistle else 0) :=
            Finset.sum_le_sum fun v _ => credited v
        _ ≤ credit + share + whistle := by
            rw [Finset.sum_ite_eq']
            split_ifs <;> omega
    have disjoint : Disjoint sl slashed := by
      rw [Finset.disjoint_left]
      intro v inOld inNew
      have := (tally.newly v inOld).2
      rw [unslashedS v inNew] at this
      cases this
    rw [Finset.sum_union disjoint]
    have oldSame : ∑ v ∈ sl, effectiveAt ⟨fork, t⟩ v.toNat /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat =
        ∑ v ∈ sl, effectiveAt ⟨fork, s⟩ v.toNat /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat :=
      Finset.sum_congr rfl fun v member => by
        rw [steady.effective v.toNat (inside_of_slashedAt (tally.newly v member).2)]
    rw [oldSame, ← whistleEq]
    have := tally.budget
    omega
  · intro altair base count big reads support
    have readsS : Reads s base := tally.within.reads reads
    have first := tally.potential altair base count big reads support
    have second := potential altair base count big readsS fun i outside =>
      support i (Nat.le_trans tally.within.size outside)
    rw [Nat.add_mul]
    omega
  · have := tally.share
    rw [Nat.succ_mul]
    omega
  · intro v member
    rcases Finset.mem_union.mp member with old | fresh
    · exact ⟨(tally.newly v old).1, slashedAt_of_frame frame (tally.newly v old).2⟩
    · refine ⟨fun validator found => ?_, slashedT v fresh⟩
      cases flag : validator.slashed
      · rfl
      · have := tally.persist v validator found flag
        rw [unslashedS v fresh] at this
        cases this
  · split
    · have := Finset.card_insert_le proposer props
      have := tally.propsCard
      omega
    · have := tally.propsCard
      omega
  · intro nonempty
    split at nonempty
    · rename_i positive
      by_cases c : 0 < credit
      · left; omega
      by_cases d : 0 < share
      · right; left; omega
      right; right
      have : 0 < whistle := by omega
      obtain ⟨v, member⟩ : slashed.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro empty
        rw [whistleEq, empty, Finset.sum_empty] at this
        exact Nat.lt_irrefl 0 this
      exact ⟨v, Finset.mem_union_right _ member⟩
    · rcases tally.propsPos nonempty with h | h | ⟨v, member⟩
      · left; omega
      · right; left; omega
      · right; right; exact ⟨v, Finset.mem_union_left _ member⟩
  · intro v member
    rcases Finset.mem_union.mp member with old | fresh
    · exact tally.eligible v old
    · obtain ⟨w, found, eligible⟩ := eligibleB v fresh
      rw [tally.within.epoch] at eligible
      exact tally.lives.back tally.life tally.persists found eligible
  · intro v notIn
    simp only [Finset.mem_union, not_or] at notIn
    rw [tally.depZero v notIn.1, depositedB v notIn.2]
  · have := Finset.card_union_le keys blockKeys
    have := tally.depCard
    rw [Nat.mul_succ]
    omega
  · intro early
    have := Finset.card_union_le keys blockKeys
    have := tally.depIndex early
    have := indexB early
    omega
  · intro notAltair
    obtain ⟨creditsZero, sharesZero⟩ := tally.early notAltair
    obtain ⟨-, shareZero, creditZero⟩ := earlyB notAltair
    omega
  · intro izar caps delay v validator notIn found
    simp only [Finset.mem_union, not_or] at notIn
    obtain ⟨middle, middleFound, balance, cap⟩ := tally.stored izar caps delay v validator
      notIn.1 found
    obtain ⟨later, laterFound, follows⟩ := processBlock_maximum_or_balance izar computed middleFound
    obtain ⟨later', laterFound', kept⟩ := lifeB.validators v.toNat middle middleFound
    obtain rfl : later' = later := Option.some.inj (laterFound'.symm.trans laterFound)
    refine ⟨later', laterFound, fun far => ?_, ?_⟩
    · -- An unset exit was unset before the block, and the block did not slash the validator.
      have before : middle.exitEpoch = FAR_FUTURE_EPOCH := by
        by_contra set
        exact set ((kept.exitEpoch set).symm.trans far)
      have clean : v ∉ slashed := by
        intro member
        obtain ⟨w, wFound, marked⟩ := (newly v member).2
        obtain rfl : w = later' := Option.some.inj (wFound.symm.trans laterFound)
        have step := Internal.CapStep.processBlock caps computed
        exact ((step.withdrawal _ _ _ middleFound laterFound).2 delay
          ((newly v member).1 middle middleFound) marked).1 far
      have fallen := ledger.down v notIn.2.1 notIn.2.2
      have penalty := penalized v
      rw [ite_eq_right clean] at penalty
      have seats := (rewards (Nat.le_trans (by decide) izar)).1 v
      -- From Izar no validator has a sync committee seat.
      have none : syncSeats t (Nat.le_trans (by decide) izar) v.toNat = 0 :=
        dite_eq_right (Nat.not_lt.mpr izar)
      rw [none, Nat.zero_mul] at seats
      have := balance before
      omega
    · rcases follows with rises | ⟨before, above⟩
      · rcases cap with low | low
        · exact .inl (UInt64.le_trans low rises)
        · exact .inr (Nat.le_trans low (UInt64.le_iff_toNat_le.mp rises))
      · exact .inr (Nat.le_trans (balance before) above)

/-- Two participation lists cost at most twice the flag weight of the fork. -/
private theorem recentFlagSum_le (s : BeaconState preset fork) (altair : .altair ≤ fork)
    (base : ℕ → ℕ) (count : ℕ) :
    recentFlagSum s altair base count ≤
      (2 * flagWeightTotal fork) * ∑ i ∈ Finset.range count, base i := by
  have one := flagSumOf_le base count (s.previousEpochParticipation altair)
  have two := flagSumOf_le base count (s.currentEpochParticipation altair)
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe,
    Multiset.sum_coe]
  unfold recentFlagSum
  by_cases pq : .pq ≤ fork <;> simp only [flagWeightTotal, pq, ite_true, ite_false] at * <;> omega

end Epoch

section BlockLives

/-- Later registries, a kept lifecycle and slashed keys kept slashed, as one step relation. -/
private def LivesStep {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  Lives s t ∧ RegistryLifecycle s t ∧ SlashedPersistence s t

private theorem LivesStep.refl {fork : Fork} (s : BeaconState preset fork) : LivesStep s s :=
  ⟨Lives.refl s, .refl s, .refl s⟩

private theorem LivesStep.trans {fork : Fork} {s u t : BeaconState preset fork}
    (one : LivesStep s u) (two : LivesStep u t) : LivesStep s t :=
  ⟨one.1.trans two.1 one.2.1 two.2.2, one.2.1.trans two.2.1, one.2.2.trans two.2.2⟩

private theorem LivesStep.of_validators {fork : Fork} {s t : BeaconState preset fork}
    (same : t.validators = s.validators) : LivesStep s t :=
  ⟨Lives.of_data (congrArg (·.data) same), .of_data (congrArg (·.data) same),
    .of_data (congrArg (·.data) same)⟩

/-- A block's validators live on, at every fork.

Each operation is a step of later registries; none reads the attesting sets for this.

The registry lifecycle and the slashed keys of the same block come with the step. -/
theorem livesStep_processBlock {fork : Fork} {a t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine a block = .ok t) :
    Lives a t ∧ RegistryLifecycle a t ∧ SlashedPersistence a t := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  have head : LivesStep a input := started.step_of LivesStep LivesStep.refl
    (fun one two => one.trans two)
    (fun _ paid => ⟨(livesLifecycle_processParentExecutionPayload paid).1,
      (livesLifecycle_processParentExecutionPayload paid).2,
      .of_frame (frame_processParentExecutionPayload paid).toFrame⟩)
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact .of_validators rfl)
    (fun _ executed => .of_validators (processBlockExecution_validators executed))
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact .of_validators rfl)
    (fun _ voted => by
      obtain ⟨-, -, same⟩ := processEth1Data_eq voted
      exact .of_validators (by rw [← same]))
  obtain ⟨proposersDone, slashingsDone, attested, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun ok => ⟨lives_processDeposit ok, registryLifecycle_processDeposit ok,
        .of_frame (frame_processDeposit ok).toFrame⟩)
      (fun ok => ⟨lives_processVoluntaryExit ok, registryLifecycle_processVoluntaryExit ok,
        .of_frame (frame_processVoluntaryExit ok).toFrame⟩)
      (fun ok => by
        refine ⟨?_, registryLifecycle_processBlsToExecutionChange ok,
          .of_frame (frame_processBlsToExecutionChange ok).toFrame⟩
        obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
        exact Lives.setValidator run.validatorOk run.nextOk
          ⟨rfl, fun _ => ⟨UInt64.le_refl _, .inr rfl⟩⟩)
      (fun ok => ⟨lives_processExecutionRequests ok, registryLifecycle_processExecutionRequests ok,
        .of_frame (frame_processExecutionRequests ok).toFrame⟩)
      operated
  have folds := (foldlM_ok_rel LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => ⟨lives_processProposerSlashing ok,
        registryLifecycle_processProposerSlashing ok,
        .of_frame (frame_processProposerSlashing ok).toFrame⟩) proposersOk).trans <|
    (foldlM_ok_rel LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => ⟨lives_processAttesterSlashing ok,
        registryLifecycle_processAttesterSlashing ok,
        .of_frame (frame_processAttesterSlashing ok).toFrame⟩) slashingsOk).trans <|
    (foldlM_ok_rel LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => .of_validators (processAttestation_registry ok).1) attestedOk).trans rest
  -- The sync aggregate keeps the registry.
  have tail : LivesStep last t := by
    split at synced
    · obtain ⟨_, syncedEq⟩ := processSyncAggregate_eq synced
      exact .of_validators (by rw [syncedEq])
    · cases synced
      exact .refl _
  exact head.trans (folds.trans tail)

/-- The operations of a block are a step of later registries.

The registry lifecycle and the slashed keys come with the step. -/
theorem livesStep_processOperations {fork : Fork} {a t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks a body parentSlot = .ok t) :
    Lives a t ∧ RegistryLifecycle a t ∧ SlashedPersistence a t := by
  obtain ⟨proposersDone, slashingsDone, attested, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun ok => ⟨lives_processDeposit ok, registryLifecycle_processDeposit ok,
        .of_frame (frame_processDeposit ok).toFrame⟩)
      (fun ok => ⟨lives_processVoluntaryExit ok, registryLifecycle_processVoluntaryExit ok,
        .of_frame (frame_processVoluntaryExit ok).toFrame⟩)
      (fun ok => by
        refine ⟨?_, registryLifecycle_processBlsToExecutionChange ok,
          .of_frame (frame_processBlsToExecutionChange ok).toFrame⟩
        obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
        exact Lives.setValidator run.validatorOk run.nextOk
          ⟨rfl, fun _ => ⟨UInt64.le_refl _, .inr rfl⟩⟩)
      (fun ok => ⟨lives_processExecutionRequests ok, registryLifecycle_processExecutionRequests ok,
        .of_frame (frame_processExecutionRequests ok).toFrame⟩)
      computed
  have folds := (foldlM_ok_rel LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => ⟨lives_processProposerSlashing ok,
        registryLifecycle_processProposerSlashing ok,
        .of_frame (frame_processProposerSlashing ok).toFrame⟩) proposersOk).trans <|
    (foldlM_ok_rel LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => ⟨lives_processAttesterSlashing ok,
        registryLifecycle_processAttesterSlashing ok,
        .of_frame (frame_processAttesterSlashing ok).toFrame⟩) slashingsOk).trans <|
    (foldlM_ok_rel LivesStep LivesStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => .of_validators (processAttestation_registry ok).1) attestedOk).trans rest
  exact folds

end BlockLives

/-- The tally of a run inside one epoch, read at its last state.

From PQ the attesting sets of the start must be well formed, which the run keeps. -/
private theorem Run.tally {F : Fork} {a : BeaconState preset F} {y : ForkedBeaconState preset}
    (tail : Run config checks ⟨F, a⟩ y)
    (same : getCurrentEpoch y.state = getCurrentEpoch a) (matched : BalancesMatch a)
    (lookahead : .pq ≤ F →
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (wellFormed : AttestingSetsWellFormed a) :
    ∃ b : BeaconState preset F, y = ⟨F, b⟩ ∧
      ∃ (deb conv props sl : Finset ValidatorIndex) (pc : ValidatorIndex → ℕ)
        (credits shares : ℕ) (keys : Finset ValidatorIndex) (dep : ValidatorIndex → ℕ),
        Tally config a b tail.balancePath tail.blockCount deb conv props sl pc credits shares
          keys dep :=
    Run.induction_of_same_epoch (fun z pre => ∃ s : BeaconState preset F, z = ⟨F, s⟩ ∧
      ∃ (deb conv props sl : Finset ValidatorIndex) (pc : ValidatorIndex → ℕ)
        (credits shares : ℕ) (keys : Finset ValidatorIndex) (dep : ValidatorIndex → ℕ),
        Tally config a s pre.balancePath pre.blockCount deb conv props sl pc credits shares keys
          dep)
      ⟨a, rfl, _, _, _, _, _, _, _, _, _,
        by simpa [Run.blockCount, Run.balancePath] using Tally.start a matched wellFormed.inRange⟩
      (fun engine signed due ok pre prior => by
        obtain ⟨_, eq, _, _, _, _, _, _, _, _, _, tally⟩ := prior
        cases eq
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        -- The run keeps the attesting sets well formed up to the block.
        refine ⟨_, rfl, tally.block ?_ blockRun.processedOk⟩
        by_cases pq : Fork.pq ≤ F
        · exact Run.attestingSetsWellFormed (lookahead pq) pre wellFormed
        · exact .of_lt (Nat.lt_of_not_le pq) _)
      (fun {middle after _ _} pre ok last computed epoch prior => by
        have count : (pre.snoc (.slot ok)).blockCount = pre.blockCount := rfl
        -- Inside an epoch no upgrade runs, so the path adds only the two ends of the slot.
        have path : ∀ m ∈ (pre.snoc (.slot ok)).balancePath,
            m ∈ pre.balancePath ++ [middle, after] := by
          obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
          have same := processUpgrades_eq_of_fork_le upgraded (by rw [last]; exact Nat.le_refl _)
          intro m member
          simpa [Run.balancePath, Step.balancePath, advancedOk, Except.toOption, ← same]
            using member
        generalize pre.snoc (.slot ok) = run at count path ⊢
        clear ok
        obtain ⟨_, rfl, _, _, _, _, _, _, _, _, _, tally⟩ := prior
        subst last
        rw [count]
        have stepped := tally.slot computed epoch
        exact ⟨_, rfl, _, _, _, _, _, _, _, _, _,
          { stepped with rises := fun m member => stepped.rises m (path m member) }⟩)
      tail same

-- `matched` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- Inside one epoch, take each validator with an exit set.

Its withdrawable epoch only rises, and moves only for a slashed validator.

A block keeps every validator later without reading the attesting sets.

A slot inside the epoch changes no validator, so the theorem takes no premise from PQ. -/
theorem Run.withdrawableKept_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (matched : BalancesMatch x.state) :
    WithdrawableKept x.state y.state := by
  obtain ⟨F, a⟩ := x
  have lives := Run.induction_of_same_epoch
    (fun z _ => ∃ s : BeaconState preset F, z = ⟨F, s⟩ ∧ LivesStep a s)
    ⟨a, rfl, LivesStep.refl a⟩
    (fun _ _ _ ok _ prior => by
      obtain ⟨s, eq, livesPrior⟩ := prior
      cases eq
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have step : LivesStep _ _ := livesStep_processBlock blockRun.processedOk
      exact ⟨_, rfl, livesPrior.trans step⟩)
    (fun _ _ lastEq cachedOk _ prior => by
      obtain ⟨s, rfl, livesPrior⟩ := prior
      subst lastEq
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      exact ⟨_, rfl, livesPrior.trans (.of_validators rfl)⟩)
    tail same
  obtain ⟨_, rfl, livesAB, -⟩ := lives
  exact livesAB.withdrawableKept

-- `early` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- Take a validator with an exit set.

Before PQ, inside one epoch, its withdrawable epoch only rises.

Before PQ, inside one epoch, it moves only for a slashed validator. -/
theorem Run.withdrawableKept_of_same_epoch_of_lt {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (matched : BalancesMatch x.state)
    (early : x.fork < .pq) : WithdrawableKept x.state y.state :=
  tail.withdrawableKept_of_same_epoch same matched

/-! ## The branch corrections -/

/-- Along a run inside one epoch, balances move by bounded amounts.

Read at the last state of the run:

- Off the debited validators, a balance falls by at most its slashing and sync penalties.
- Withdrawals and conversions debit validators, at most the payload limits in each block.
- Before Izar, off the debited validators, the largest effective balance stays.
- From Izar, off them, it falls at most to the balance at the first state.
- A balance rises by at most the sync rewards of the blocks and its other credits.
- The other credits go only to the proposers and the recipients of deposits.
- From each earlier state of the run, a balance rises by at most the same credits.
- From Electra, a block credits no deposit to a balance.
- The credits apart from deposits sum to at most the proposer credit and whistleblower rewards.
- The proposer credit covers attestation rewards and the proposer share of sync aggregates.
- The whistleblower rewards are those of the validators slashed at the last state.
- The bound also holds with only the validators slashed within the run.
- Those validators were slashable at the first state, whose exits must be ordered.
- Before Izar, a validator whose largest effective balance changed was converted.
- A converted balance ends within the activation balance above its later credits.
- Effective balances stay.

The proposer credit of attestations reads a value for each recent validator.

It is the larger of its attester rewards at the previous and the current epoch.

Before PQ both are its base reward; from PQ each scales the base reward of an orbit member.

From Izar a sweep threshold request sets no maximum below the balance, and none after an exit.

Before that request only a debit or a slashing can lower the balance, and a slashing sets an exit.

From PQ the attesting sets of the first state must be well formed.

From PQ `MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD` must hold too. -/
theorem Run.balanceCorrections_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    -- The exits of the first state must be ordered.
    (matched : BalancesMatch x.state) (exits : ExitsOrdered x.state)
    (lookahead : .pq ≤ x.fork →
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (wellFormed : AttestingSetsWellFormed x.state) :
    let state := y.state
    let slots := preset.SLOTS_PER_EPOCH.toNat
    let p := parameters preset y.fork
    let positions := Finset.range state.validators.data.size
    let validator (i : ℕ) := state.validators.data[i]?
    let effective (i : ℕ) := balanceAt state i
    let current (i : ℕ) := isActiveAt state (getCurrentEpoch state) i
    let before (i : ℕ) := isActiveAt state (getPreviousEpoch state) i
    let recent (i : ℕ) := before i || current i
    let slashed (i : ℕ) := ((validator i).map (·.slashed)).getD false
    let totalGwei := (getBaseRewardTotal config state).toOption.getD 0
    let base (i : ℕ) := max
      ((attesterRewardAt state totalGwei (UInt64.ofNat i) (getPreviousEpoch state)).toOption.getD
        0).toNat
      ((attesterRewardAt state totalGwei (UInt64.ofNat i) (getCurrentEpoch state)).toOption.getD
        0).toNat
    let seatReward := if .altair ≤ y.fork ∧ y.fork < .izar then
        ((syncParticipantReward state).toOption.getD 0).toNat
      else 0
    let seats (i : ℕ) := if altair : .altair ≤ y.fork then syncSeats state altair i else 0
    let sync (i : ℕ) := seats i * seatReward
    let syncProposer := if .altair ≤ y.fork ∧ y.fork < .izar then
        slots * preset.SYNC_COMMITTEE_SIZE.toNat *
          ((syncProposerReward (UInt64.ofNat seatReward)).toOption.getD 0).toNat
      else 0
    let proposerCredit := (∑ i ∈ positions with recent i, base i) + syncProposer
    let whistleblowerP :=
      (∑ i ∈ positions with slashed i, effective i) / p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
    let slashBack (i : ℕ) :=
      if slashed i then effective i / p.MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0
    let blocks := tail.blockCount
    let debited := ((if .shapella ≤ y.fork then preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat else 0) +
      (if .pectra ≤ y.fork then preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat else 0)) *
        blocks
    let blockDeposits := if h : y.fork < .hegota then
        (if .pectra ≤ y.fork then 0
         else min (preset.MAX_DEPOSITS.toNat * blocks) (state.eth1DepositIndex h).toNat)
      else 0
    let creditedP :=
      (if proposerCredit = 0 ∧ seatReward = 0 ∧ positions.filter (slashed ·) = ∅ then 0
        else blocks) + blockDeposits
    ∃ (debitedKeys creditedKeys : Finset ValidatorIndex) (pc deposit : ValidatorIndex → ℕ),
      -- A withdrawal or a conversion debits a validator, at most the payload limits per block.
      debitedKeys.card ≤ debited ∧ creditedKeys.card ≤ creditedP ∧
      -- Off the debited validators, a balance falls by at most its slashing and sync penalties.
      (∀ v, v ∉ debitedKeys → actualBalanceAt x v.toNat ≤
        actualBalanceAt y v.toNat + slashBack v.toNat + blocks * sync v.toNat) ∧
      -- A balance rises by at most the sync rewards of the blocks and its other credits.
      (∀ v, actualBalanceAt y v.toNat ≤
        actualBalanceAt x v.toNat + blocks * sync v.toNat + pc v + deposit v) ∧
      -- The other credits are zero off the credited validators.
      (∀ v, v ∉ creditedKeys → pc v = 0 ∧ deposit v = 0) ∧
      -- From Electra, a block credits no deposit to a balance.
      (.pectra ≤ y.fork → ∀ v, deposit v = 0) ∧
      -- Credits apart from deposits sum to at most the proposer credit and whistleblower rewards.
      --
      -- The proposer credit covers attestation rewards and the proposer share of sync aggregates.
      --
      -- The whistleblower rewards are those of the validators slashed at the last state.
      ∑ v ∈ creditedKeys, pc v ≤ proposerCredit + whistleblowerP ∧
      -- The bound also holds with only the validators slashed within the run.
      (∃ slashedNow : Finset ValidatorIndex,
        -- Those validators were slashable at the first state.
        (∀ v ∈ slashedNow, (∀ validator, x.state.validators.data[v.toNat]? = some validator →
            validator.slashed = false) ∧ slashed v.toNat = true ∧
          ∃ validator, x.state.validators.data[v.toNat]? = some validator ∧
            validator.activationEpoch ≤ getCurrentEpoch x.state ∧
            getCurrentEpoch x.state < validator.withdrawableEpoch) ∧
        ∑ v ∈ creditedKeys, pc v ≤ (∑ i ∈ positions with recent i, base i) + syncProposer +
          (∑ v ∈ slashedNow, effective v.toNat) / p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat) ∧
      -- Before Izar, a validator whose largest effective balance changed was converted.
      --
      -- A converted balance ends within the activation balance above its later credits.
      (x.fork < .izar → ∀ v validator later,
        x.state.validators.data[v.toNat]? = some validator →
        y.state.validators.data[v.toNat]? = some later →
        withdrawalMaxEffectiveBalance preset y.fork later ≠
          withdrawalMaxEffectiveBalance preset x.fork validator →
        actualBalanceAt y v.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat +
          blocks * sync v.toNat + pc v + deposit v) ∧
      -- The credited validators are the proposers and the deposit recipients.
      (∃ proposerKeys depositKeys : Finset ValidatorIndex,
        creditedKeys = proposerKeys ∪ depositKeys ∧
        proposerKeys.card ≤ (if proposerCredit = 0 ∧ seatReward = 0 ∧
          positions.filter (slashed ·) = ∅ then 0 else blocks) ∧
        depositKeys.card ≤ blockDeposits ∧
        (∀ v, v ∉ proposerKeys → pc v = 0) ∧ (∀ v, v ∉ depositKeys → deposit v = 0)) ∧
      -- Before Izar, the largest effective balance stays off the debited validators.
      (x.fork < .izar → ∀ v validator, v ∉ debitedKeys →
        x.state.validators.data[v.toNat]? = some validator →
        ∃ later, y.state.validators.data[v.toNat]? = some later ∧
          withdrawalMaxEffectiveBalance preset y.fork later =
            withdrawalMaxEffectiveBalance preset x.fork validator) ∧
      -- From Izar, off the debited validators, a request lowers the maximum at most to the balance.
      --
      -- The balance is the one at the first state.
      (.izar ≤ x.fork → CapOrder preset →
        0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
        ∀ v : ValidatorIndex, v ∉ debitedKeys →
          capAt x v.toNat ≤ capAt y v.toNat ∨
            actualBalanceAt x v.toNat ≤ capAt y v.toNat) ∧
      -- The same credits bound the rise from every state on the balance path of the run.
      (∀ m ∈ tail.balancePath, ∀ v : ValidatorIndex, actualBalanceAt y v.toNat ≤
        actualBalanceAt m v.toNat + blocks * sync v.toNat + pc v + deposit v) ∧
      -- Effective balances stay.
      x.fork = y.fork ∧ EffectiveKept x.state y.state := by
  obtain ⟨F, a⟩ := x
  obtain ⟨b, rfl, deb, conv, props, sl, pc, credits, shares, keys, dep, tally⟩ :=
    Run.tally tail same matched lookahead wellFormed
  intro state slots p positions validator effective current before recent slashed totalGwei
    base seatReward seats sync syncProposer proposerCredit whistleblowerP slashBack
    blocks debited blockDeposits creditedP
  -- From Altair, with a block, the sync step read the participant reward, total and share.
  --
  -- So the last state reads them too.
  have read : .altair ≤ F ∧ F < .izar → 0 < blocks → ∃ (reward total share : Gwei),
      syncParticipantReward b = .ok reward ∧ reward.toNat = syncRewardAt a ∧
      getTotalActiveBalance b = .ok total ∧ total.toNat = activeBalanceTotal b ∧
      syncProposerReward reward = .ok share ∧ share.toNat = reward.toNat *
        PROPOSER_WEIGHT.toNat / (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat) := by
    intro altair positive
    obtain ⟨reward, rewardOk⟩ := (tally.within.read
      (Nat.lt_trans altair.2 (by decide))).mpr (tally.syncRead altair positive)
    obtain ⟨total, -, totalOk, -, -, -⟩ := syncParticipantReward_ok
      (Nat.lt_trans altair.2 (by decide)) rewardOk
    obtain ⟨share, shareOk, shareValue⟩ := syncProposerReward_of_participant rewardOk
    refine ⟨reward, total, share, rewardOk, ?_, totalOk, getTotalActiveBalance_toNat totalOk,
      shareOk, shareValue⟩
    rw [(syncRewardRead_of_ok rewardOk).1]
    unfold syncRewardAt
    rw [tally.within.activeBalanceTotal]
  -- The participant reward read at the start is the reward read at the end.
  have rewardEq : .altair ≤ F ∧ F < .izar → 0 < blocks → syncRewardAt a = seatReward := by
    intro during positive
    obtain ⟨reward, -, -, rewardOk, rewardValue, -⟩ := read during positive
    simp only [seatReward, state, ite_eq_left during, rewardOk, Except.toOption, Option.getD_some,
      rewardValue]
  have syncEq : ∀ v, blocks * syncAt b (syncRewardAt a) v = blocks * sync v.toNat := by
    intro v
    by_cases altair : .altair ≤ F
    swap
    · simp only [syncAt, dite_eq_right altair, sync, seats]
      simp
    -- From Izar no validator has a seat.
    by_cases before : F < .izar
    swap
    · simp only [syncAt, dite_eq_left altair, sync, seats, syncSeats, before, ↓reduceDIte,
        Nat.zero_mul]
    rcases Nat.eq_zero_or_pos blocks with zero | positive
    · rw [zero, Nat.zero_mul, Nat.zero_mul]
    · rw [rewardEq ⟨altair, before⟩ positive]
      simp only [syncAt, dite_eq_left altair, sync, seats]
      rfl
  -- The proposer credits of attestations are at most the attester rewards of the recent validators.
  have creditsLe : credits ≤ ∑ i ∈ positions with recent i, base i := by
    by_cases altair : .altair ≤ F
    swap
    · rw [(tally.early altair).1]; exact Nat.zero_le _
    let weight (i : ℕ) := if recent i then base i else 0
    have readsB : Reads b weight := by
      intro index tot reward target recentT isActive ⟨_, totOk⟩ rewardOk
      have isRecent : recent index.toNat = true := by
        simp only [recent, before, current, Bool.or_eq_true]
        rcases recentT with rfl | rfl
        · exact .inl isActive
        · exact .inr isActive
      -- The base reward total reads no configuration.
      have totalOk : getBaseRewardTotal config b = .ok tot := totOk
      rw [show weight index.toNat = base index.toNat from ite_eq_left isRecent]
      rcases recentT with rfl | rfl <;>
      · simp only [base, totalGwei, state, totalOk, rewardOk, Except.toOption, Option.getD_some,
          UInt64.ofNat_toNat]
        omega
    have support : ∀ i, a.validators.data.size ≤ i → weight i = 0 := by
      intro i outside
      by_cases isRecent : recent i = true
      · have recentB : isActiveAt b (getPreviousEpoch b) i = true ∨
            isActiveAt b (getCurrentEpoch b) i = true := by
          simpa [recent, before, current] using isRecent
        have := lt_size_of_isActiveAt_recent ((tally.within.recent i).mp recentB)
        omega
      · exact ite_eq_right isRecent
    -- The potential counts every position of the registry, however large it is.
    let count := max (2 ^ 64) b.validators.data.size
    have bound := tally.potential altair weight count (Nat.le_max_left _ _)
      (tally.within.reads_back readsB) support
    have upper := recentFlagSum_le b altair weight count
    have sumEq : ∑ i ∈ Finset.range count, weight i =
        ∑ i ∈ positions with recent i, base i := by
      rw [show ∑ i ∈ Finset.range count, weight i =
        ∑ i ∈ Finset.range count, (if recent i = true then base i else 0) from rfl,
        ← Finset.sum_filter]
      symm
      apply Finset.sum_subset
      · intro i member
        simp only [Finset.mem_filter, Finset.mem_range, positions] at member ⊢
        exact ⟨Nat.lt_of_lt_of_le member.1 (Nat.le_max_right _ _), member.2⟩
      · intro i member notIn
        exfalso
        simp only [Finset.mem_filter, Finset.mem_range, positions, not_and] at member notIn
        have recentB : isActiveAt b (getPreviousEpoch b) i = true ∨
            isActiveAt b (getCurrentEpoch b) i = true := by
          simpa [recent, before, current] using member.2
        exact notIn (lt_size_of_isActiveAt_recent recentB) member.2
    have denominator : proposerDenominator = 448 := by decide
    rw [denominator] at bound
    rw [sumEq] at upper
    by_cases pq : .pq ≤ F <;>
      simp only [flagWeightTotal, pq, ite_true, ite_false] at upper <;> omega
  -- A run inside one epoch has at most one block for each slot of the epoch.
  have blocksLe : 0 < slots → blocks ≤ slots := by
    intro positive
    simpa only [blocks, same, Nat.add_sub_cancel_left, Nat.one_mul] using
      tail.blockCount_le_epochs positive
  -- The proposer shares of the sync aggregates.
  have sharesLe : shares ≤ syncProposer := by
    by_cases altair : .altair ≤ F
    swap
    · rw [(tally.early altair).2]; exact Nat.zero_le _
    by_cases before : F < .izar
    swap
    · rw [tally.late (Nat.le_of_not_lt before)]; exact Nat.zero_le _
    have bound := tally.share
    change shares ≤ blocks * _ at bound
    rcases Nat.eq_zero_or_pos blocks with zero | positive
    · rw [zero, Nat.zero_mul] at bound
      omega
    obtain ⟨reward, -, share, rewardOk, rewardValue, -, -, shareOk, shareValue⟩ :=
      read ⟨altair, before⟩ positive
    have proposerEq : syncProposer = slots * preset.SYNC_COMMITTEE_SIZE.toNat * share.toNat := by
      simp only [syncProposer, ite_eq_left (show .altair ≤ F ∧ F < .izar from ⟨altair, before⟩),
        seatReward, state, rewardOk, Except.toOption,
        Option.getD_some, UInt64.ofNat_toNat, shareOk]
    rw [proposerEq, shareValue, rewardValue]
    rcases Nat.eq_zero_or_pos slots with none | some
    · have : syncRewardAt a = 0 := by
        simp only [syncRewardAt, show preset.SLOTS_PER_EPOCH.toNat = 0 from none,
          Nat.div_zero, Nat.zero_div, ite_self]
      rw [this, Nat.zero_mul, Nat.zero_div, Nat.mul_zero, Nat.mul_zero] at bound
      omega
    · calc shares ≤ blocks * _ := bound
        _ ≤ slots * _ := Nat.mul_le_mul_right _ (blocksLe some)
        _ = _ := by rw [Nat.mul_assoc]
  have whistleLe : ∑ v ∈ sl, effectiveAt ⟨F, b⟩ v.toNat /
      (parameters preset F).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤
      (∑ v ∈ sl, effective v.toNat) / p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
    have quotients := Base.sum_map_div_le (fun v => effectiveAt ⟨F, b⟩ v.toNat)
      p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat sl.toList
    simp only [Finset.sum_map_toList] at quotients
    exact quotients
  have slashedSub : ∑ v ∈ sl, effective v.toNat ≤ ∑ i ∈ positions with slashed i, effective i := by
    rw [← Finset.sum_image (f := effective) (s := sl) (g := UInt64.toNat)
      (fun x _ y _ eq => UInt64.toNat_inj.mp eq)]
    apply Finset.sum_le_sum_of_subset
    intro i member
    obtain ⟨v, inSl, rfl⟩ := Finset.mem_image.mp member
    have marked := (tally.newly v inSl).2
    simp only [Finset.mem_filter, Finset.mem_range, positions]
    exact ⟨inside_of_slashedAt marked, marked⟩
  have budget : ∑ v ∈ props, pc v ≤ (∑ i ∈ positions with recent i, base i) +
      syncProposer + (∑ v ∈ sl, effective v.toNat) / p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
    have := tally.budget
    omega
  -- The credited validators.
  have propsCard : props.card ≤ (if proposerCredit = 0 ∧ seatReward = 0 ∧
      positions.filter (slashed ·) = ∅ then 0 else blocks) := by
    split
    · rename_i zero
      obtain ⟨credit0, -, slash0⟩ := zero
      have credit0' : (∑ i ∈ positions with recent i, base i) + syncProposer = 0 := credit0
      suffices empty : props = ∅ by rw [empty]; rfl
      by_contra nonempty
      rcases tally.propsPos (Finset.nonempty_iff_ne_empty.mpr nonempty) with
        positive | positive | ⟨v, member⟩
      · omega
      · omega
      · have marked := (tally.newly v member).2
        have : v.toNat ∈ positions.filter (slashed ·) := by
          simp only [Finset.mem_filter, Finset.mem_range, positions]
          exact ⟨inside_of_slashedAt marked, marked⟩
        rw [slash0] at this
        exact Finset.notMem_empty _ this
    · exact tally.propsCard
  -- Before Electra the deposits credit at most one recipient each, and each takes its own index.
  have keysCard : keys.card ≤ blockDeposits := by
    by_cases electra : .pectra ≤ F
    · have := tally.depCard
      simp only [electra, ↓reduceIte, Nat.zero_mul] at this
      omega
    · have early : F < .pectra := Nat.lt_of_not_le electra
      have beforeHeze : F < .hegota := Nat.lt_trans early (by decide)
      have count : keys.card ≤ preset.MAX_DEPOSITS.toNat * blocks := by
        have := tally.depCard
        simp only [electra, ↓reduceIte] at this
        exact this
      have index : keys.card ≤ (state.eth1DepositIndex beforeHeze).toNat := by
        have := tally.depIndex early
        simp only [depositIndexAt, beforeHeze, ↓reduceDIte] at this
        exact Nat.le_of_add_right_le this
      simp only [blockDeposits, beforeHeze, ↓reduceDIte, electra, ↓reduceIte]
      exact le_min count index
  -- The proposers take all the credits apart from deposits.
  have sumProps : ∑ v ∈ props ∪ keys, pc v = ∑ v ∈ props, pc v :=
    (Finset.sum_subset Finset.subset_union_left fun v _ notIn => tally.pcZero v notIn).symm
  refine ⟨deb, props ∪ keys, pc, dep, tally.debCard, ?_, ?_, ?_, fun v notIn => ?_,
    fun electra v => ?_,
    by rw [sumProps]
       exact Nat.le_trans budget (Nat.add_le_add_left (Nat.div_le_div_right slashedSub) _),
    ?_, ?_, ⟨props, keys, rfl, propsCard, keysCard, tally.pcZero, tally.depZero⟩, ?_, ?_, ?_, rfl,
    tally.within.effective⟩
  · have := Finset.card_union_le props keys
    have := propsCard
    omega
  · intro v notIn
    have := tally.down v notIn
    rw [syncEq v] at this
    exact this
  · intro v
    have := tally.up v
    rw [syncEq v] at this
    exact this
  · simp only [Finset.mem_union, not_or] at notIn
    exact ⟨tally.pcZero v notIn.1, tally.depZero v notIn.2⟩
  · -- From Electra the tally counts no recipient of a deposit.
    have := tally.depCard
    simp only [electra, ↓reduceIte, Nat.zero_mul, Nat.le_zero, Finset.card_eq_zero] at this
    exact tally.depZero v (by simp [this])
  · refine ⟨sl, fun v member => ⟨(tally.newly v member).1, (tally.newly v member).2, ?_⟩,
      by rw [sumProps]; exact budget⟩
    obtain ⟨old, found, -, active, below, window⟩ := tally.eligible v member
    refine ⟨old, found, active, ?_⟩
    rcases window with far | before
    · have ordered := exits old (Array.mem_of_getElem? found)
      rw [far] at ordered
      exact UInt64.lt_of_lt_of_le below ordered
    · exact before
  · intro early v validator later found foundB differ
    have member : v ∈ conv := by
      by_contra notConv
      obtain ⟨later', found', -, cap⟩ := tally.kept v validator notConv found
      have : some later' = some later := found'.symm.trans foundB
      cases this
      exact differ (cap early)
    have := tally.converted v member
    rw [syncEq v] at this
    exact this
  · intro early v validator notIn found
    obtain ⟨later, foundB, -, cap⟩ :=
      tally.kept v validator (fun h => notIn (tally.convSub h)) found
    exact ⟨later, foundB, cap early⟩
  · intro izar caps delay v notIn
    cases found : a.validators.data[v.toNat]? with
    | none => exact .inl (by simp [capAt, found])
    | some validator =>
      obtain ⟨later, foundB, -, cap⟩ := tally.stored izar caps delay v validator notIn found
      simpa [capAt, found, foundB,
        withdrawalMaxEffectiveBalance, izar, ← UInt64.le_iff_toNat_le] using cap
  · intro m member v
    have := tally.rises m member v
    rw [syncEq v] at this
    exact this

end EthLib.Consensus
