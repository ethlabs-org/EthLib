module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Totality.Upgrades
public import EthLib.Consensus.Proofs.Transition.Totality.UpgradeIzar1880Total
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: each upgrade to the next fork succeeds under its conditions

The upgrade from each fork to the next has a totality theorem under its own conditions.

The upgrades due at a slot then succeed when a property of states holds at the start.

Before Altair, a run of slots that ends two epochs later clears the pending attestations.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Each index that a fold of insertions holds is in the start or is the key of an item. -/
private theorem mem_foldl_insert {α : Type} (key : α → Nat) :
    ∀ (items : List α) (start : Std.TreeSet Nat) (k : Nat),
      k ∈ items.foldl (fun (s : Std.TreeSet Nat) x => s.insert (key x)) start →
        k ∈ start ∨ ∃ x ∈ items, key x = k
  | [], _, _, member => .inl member
  | x :: rest, start, k, member => by
    rcases mem_foldl_insert key rest (start.insert (key x)) k member with old | ⟨y, inRest, rfl⟩
    · rcases Std.TreeSet.mem_insert.mp old with same | old
      · exact .inr ⟨x, List.mem_cons_self, Std.LawfulEqCmp.eq_of_compare same⟩
      · exact .inl old
    · exact .inr ⟨y, List.mem_cons_of_mem _ inRest, rfl⟩

/-- A chain's finalized epoch cannot exceed its current epoch. -/
def PqFinalizedNotAhead (pre : BeaconState preset .hegota) : Prop :=
  pre.finalizedCheckpoint.epoch ≤ getCurrentEpoch pre

/-- The first slot of a finalized epoch that is not ahead of the current epoch fits 64 bits. -/
theorem PqFinalizedNotAhead.finalizedSlot_lt {pre : BeaconState preset .hegota}
    (notAhead : PqFinalizedNotAhead pre) :
    pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  have le := UInt64.le_iff_toNat_le.mp notAhead
  simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at le
  -- `e * k <= (s / k) * k <= s < 2^64`, for the slot `s` and `k` slots per epoch.
  calc pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat
      ≤ pre.slot.toNat / preset.SLOTS_PER_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat :=
        Nat.mul_le_mul_right _ le
    _ ≤ pre.slot.toNat := Nat.div_mul_le_self _ _
    _ < 2 ^ 64 := UInt64.toNat_lt _

/-- Take a seed lookahead of one epoch or more.

Then the seed room of the upgrade's lookahead gives the seed room of the epoch after the upgrade. -/
theorem nextSeedRoom_of_lookahead {epoch : Epoch} (oneAhead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (seedRoom : epoch.toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64) :
    epoch.toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 := by
  omega

/-- The mainnet and minimal presets look one epoch ahead for seeds. -/
theorem minSeedLookahead_pos_mainnet : 1 ≤ Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat := by decide

theorem minSeedLookahead_pos_minimal : 1 ≤ Preset.minimal.MIN_SEED_LOOKAHEAD.toNat := by decide

/-- The mainnet and minimal presets fit the PQ payload committee in the Gloas one. -/
theorem ptcSizePq_le_mainnet :
    Preset.mainnet.PTC_SIZE_PQ.toNat ≤ Preset.mainnet.PTC_SIZE.toNat := by
  decide

theorem ptcSizePq_le_minimal :
    Preset.minimal.PTC_SIZE_PQ.toNat ≤ Preset.minimal.PTC_SIZE.toNat := by
  decide

/-- The mainnet and minimal presets look ahead for seeds less far than the mix history. -/
theorem minSeedLookahead_lt_mainnet :
    Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat <
      Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
  decide

theorem minSeedLookahead_lt_minimal :
    Preset.minimal.MIN_SEED_LOOKAHEAD.toNat <
      Preset.minimal.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
  decide

/-- On the mainnet preset the seed lookahead plus two epochs is shorter than the mix history. -/
theorem minSeedLookahead_add_two_lt_mainnet :
    Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 2 <
      Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
  decide

/-- On the minimal preset the seed lookahead plus two epochs is shorter than the mix history. -/
theorem minSeedLookahead_add_two_lt_minimal :
    Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 2 <
      Preset.minimal.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
  decide

/-- On the mainnet preset the seed lookahead plus three epochs is shorter than the mix history. -/
theorem minSeedLookahead_add_three_lt_mainnet :
    Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 3 <
      Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
  decide

/-- On the minimal preset the seed lookahead plus three epochs is shorter than the mix history. -/
theorem minSeedLookahead_add_three_lt_minimal :
    Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 3 <
      Preset.minimal.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
  decide

/-- A registered index of a Heze state is the index of one of its registrations. -/
theorem mem_pqRegisteredIndices {pre : BeaconState preset .hegota} {index : Nat}
    (registered : (pqRegisteredIndices pre).contains index = true) :
    ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex.toNat = index := by
  have held := Std.TreeSet.contains_iff_mem.mp registered
  unfold pqRegisteredIndices at held
  rw [← Array.foldl_toList] at held
  rcases mem_foldl_insert (fun r : ValidatorPQRegistration => r.validatorIndex.toNat) _ ∅ index
    held with empty | ⟨r, listed, rfl⟩
  · simp at empty
  · exact ⟨r, (Array.mem_filter.mp (Array.mem_toList_iff.mp listed)).1, rfl⟩

/-- At least `SLOTS_PER_EPOCH` registered, unslashed validators are active at an epoch.

They are active as the upgrade leaves them.

The indices are distinct positions of the registry. -/
def IzarUpgradeLiveAt (pre : BeaconState preset .hegota) (epoch : Epoch) : Prop :=
  ∃ indices : List Nat, indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
    ∀ i ∈ indices, ∃ v : Validator, pre.validators.data[i]? = some v ∧
      (pqRegisteredIndices pre).contains i = true ∧ v.slashed = false ∧
      isActiveValidator v epoch = true

/-- PQ liveness at the upgrade (spec 196f71028, fork.md).

`IzarUpgradeLiveAt` holds in each epoch that the upgrade draws for.

They are its own epoch and the `MIN_SEED_LOOKAHEAD` epochs after it.

The upgrade draws a payload timeliness committee for each of their slots, from its committees.

So each slot needs a validator. -/
def PqUpgradeReady (pre : BeaconState preset .hegota) : Prop :=
  ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
    IzarUpgradeLiveAt pre (getCurrentEpoch pre + offset.toUInt64)

/-- The direct upgrade needs the run and preset bounds, enough registrations and finite draws. -/
abbrev UpgradeReadyIzar (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  Izar1880RunFacts config pre ∧ Izar1880PresetFacts preset config ∧
    EnoughRegistered config pre ∧ IzarPqUpgradeDrawsEnd config pre

/-- A ready Heze state upgrades directly to the complete Izar state. -/
theorem UpgradeReadyIzar.success {pre : BeaconState preset .hegota}
    (h : UpgradeReadyIzar config pre) : ∃ post, upgradeToIzar1880 config pre = .ok post :=
  upgradeToIzar1880_ok h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The conditions under which the upgrade from the fork of a state to the next fork succeeds.

They are those of the totality theorem of that upgrade.

A fork with no next fork, such as PQ, is never ready. -/
def UpgradeReady (config : Config) (forked : ForkedBeaconState preset) : Prop :=
  match forked with
  | ⟨.phase0, pre⟩ =>
    (getCurrentEpoch pre).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      preset.SYNC_COMMITTEE_SIZE ≠ 0 ∧ SyncDrawable pre ∧
      ∀ attestation ∈ (pre.previousEpochAttestations (by decide)).data.toList,
        (∃ flags, getAttestationParticipationFlagIndices pre attestation.data
            attestation.inclusionDelay pre.latestBlockHeader.slot = .ok flags) ∧
          ∃ attesters, getPendingAttestingIndices pre attestation = .ok attesters
  | ⟨.altair, _⟩ => True
  | ⟨.bellatrix, _⟩ => True
  | ⟨.shapella, _⟩ => True
  | ⟨.dencun, pre⟩ =>
    BalancesMatch pre ∧ effectiveBalanceSum pre < 2 ^ 64 ∧
      (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64 ∧
      2 * pre.validators.data.size ≤ preset.PENDING_DEPOSITS_LIMIT.toNat
  | ⟨.pectra, pre⟩ =>
    (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 ∧
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        ProposersDrawable pre (getCurrentEpoch pre + offset.toUInt64)
  | ⟨.fusaka, pre⟩ =>
    (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 ∧
      preset.SLOTS_PER_EPOCH ≠ 0 ∧
      (∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        PtcDrawable pre (getCurrentEpoch pre + offset.toUInt64)) ∧
      pendingAmount (pre.pendingDeposits (by decide)).data.toList < 2 ^ 64
  | ⟨.glamsterdam, _⟩ => True
  | ⟨.hegota, pre⟩ => UpgradeReadyIzar config pre
  | _ => False

/-- The upgrade to the next fork succeeds under the conditions of that upgrade. -/
theorem upgradeNext_exists_ok {forked : ForkedBeaconState preset}
    -- The upgrade to Electra divides by the churn quotient.
    (quotient : forked.fork = .dencun → config.CHURN_LIMIT_QUOTIENT ≠ 0)
    -- It also rounds the churns down to an increment.
    (increment : forked.fork = .dencun → preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (ready : UpgradeReady config forked) : ∃ next, upgradeNext config checks forked = .ok next := by
  obtain ⟨fork, pre⟩ := forked
  cases fork with
  | phase0 =>
    obtain ⟨room, look, members, drawable, translated⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToAltair_exists_ok (config := config) room look members
      drawable translated
    exact ⟨⟨⟨.altair, post⟩, (by decide : Fork.phase0 < .altair)⟩, by simp [upgradeNext, ok]⟩
  -- The upgrades to Bellatrix, Capella and Deneb only carry fields, so they never fail.
  | altair => exact ⟨_, rfl⟩
  | bellatrix => exact ⟨_, rfl⟩
  | shapella => exact ⟨_, rfl⟩
  | dencun =>
    obtain ⟨matched, summed, room, queue⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToElectra_exists_ok (config := config) (quotient rfl)
      (increment rfl) matched summed room queue
    exact ⟨⟨⟨.pectra, post⟩, (by decide : Fork.dencun < .pectra)⟩, by simp [upgradeNext, ok]⟩
  | pectra =>
    obtain ⟨seedRoom, look, slotRoom, drawable⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToFulu_ok (config := config) seedRoom look slotRoom drawable
    exact ⟨⟨⟨.fusaka, post⟩, (by decide : Fork.pectra < .fusaka)⟩, by simp [upgradeNext, ok]⟩
  | fusaka =>
    obtain ⟨seedRoom, look, slotRoom, perEpoch, drawable, funded⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToGloas_ok (config := config) (checks := checks) seedRoom
      look slotRoom perEpoch drawable funded
    exact ⟨⟨⟨.glamsterdam, post⟩, (by decide : Fork.fusaka < .glamsterdam)⟩,
      by simp [upgradeNext, ok]⟩
  -- The upgrade to Heze always succeeds.
  | glamsterdam =>
    have ok : upgradeToHeze config pre = .ok (upgradeHezeFields config pre) :=
      upgradeToHeze_ok_iff.mpr rfl
    exact ⟨⟨⟨.hegota, upgradeHezeFields config pre⟩, (by decide : Fork.glamsterdam < .hegota)⟩,
      by simp [upgradeNext, ok]⟩
  | hegota =>
    obtain ⟨post, ok⟩ := UpgradeReadyIzar.success (config := config) (pre := pre) ready
    exact ⟨⟨⟨.pq, post⟩, (by decide : Fork.hegota < .pq)⟩, by simp [upgradeNext, ok]⟩
  | _ => exact ready.elim

/-- The upgrades due at a slot succeed, and keep a property, when each due upgrade does.

The property must hold at the start.

From each state with the property at which an upgrade is due, that upgrade must succeed.

The state it returns must have the property too. -/
theorem processUpgrades_exists_ok {property : ForkedBeaconState preset → Prop}
    {forked : ForkedBeaconState preset} (holds : property forked)
    (step : ∀ reached, property reached → upgradeDue config reached = true →
      ∃ next, upgradeNext config checks reached = .ok next ∧ property next.val) :
    ∃ after, processUpgrades config checks forked = .ok after ∧ property after := by
  fun_induction processUpgrades config checks forked with
  | case1 forked due more =>
    obtain ⟨next, nextOk, nextHolds⟩ := step forked holds due
    obtain ⟨after, afterOk, afterHolds⟩ := more next nextHolds
    refine ⟨after, ?_, afterHolds⟩
    rw [nextOk]
    exact afterOk
  | case2 forked notDue =>
    exact ⟨forked, rfl, holds⟩

/-- Before Altair, one slot keeps or rotates the two lists of pending attestations. -/
theorem advanceSlot_pending
    -- A fork, and the states before and after the slot.
    {fork : Fork} {state after : BeaconState preset fork}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- One slot takes `state` to `after`.
    (computed : advanceSlot config checks state = .ok after) :
    -- Either the slot stays inside the epoch.
    ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat ∧
      -- Then it keeps both lists.
      after.previousEpochAttestations before = state.previousEpochAttestations before ∧
      after.currentEpochAttestations before = state.currentEpochAttestations before) ∨
    -- Or the slot crosses an epoch boundary.
    ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 ∧
      -- Then the current list becomes the previous one.
      after.previousEpochAttestations before = state.currentEpochAttestations before ∧
      -- And the current list is emptied.
      (after.currentEpochAttestations before).data = #[]) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have stateEpoch := getCurrentEpoch_toNat state
  have afterEpoch := getCurrentEpoch_toNat run.result
  dsimp only at afterEpoch
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, kept⟩ := processEpochIfLastSlot_cases run.epochedOk
  · obtain ⟨rotated, emptied⟩ := processEpoch_pendingRotation before epochedOk
    refine Or.inr ⟨?_, ?_, emptied⟩
    · rw [afterEpoch, stateEpoch]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    · show run.epoched.previousEpochAttestations before = _
      rw [rotated, cachedEq]
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · rw [afterEpoch, stateEpoch]
      exact nextSlot_epoch_of_inside run.next_toNat inside
    · show run.epoched.previousEpochAttestations before = _
      rw [kept, cachedEq]
    · show run.epoched.currentEpochAttestations before = _
      rw [kept, cachedEq]

/-- Before Altair, a run of slots acts on the two lists of pending attestations by its epoch gap. -/
private theorem advanceSlots_pending {fork : Fork}
    -- The fork is before Altair.
    (before : fork < .altair) :
    -- The result holds for every count of slots and every pair of states.
    ∀ (count : Nat) {state after : BeaconState preset fork},
      -- The run of `count` slots takes `state` to `after`.
      advanceSlots config checks count state = .ok after →
      -- Within one epoch, the run keeps both lists.
      ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat →
        -- The list of the previous epoch stays.
        after.previousEpochAttestations before = state.previousEpochAttestations before ∧
        -- The list of the current epoch stays.
        after.currentEpochAttestations before = state.currentEpochAttestations before) ∧
      -- One epoch later, the run has rotated the lists once.
      ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 →
        -- The list of the previous epoch is the old list of the current epoch.
        after.previousEpochAttestations before = state.currentEpochAttestations before ∧
        -- The list of the current epoch is empty.
        (after.currentEpochAttestations before).data = #[]) ∧
      -- Two or more epochs later, both lists are empty.
      ((getCurrentEpoch state).toNat + 2 ≤ (getCurrentEpoch after).toNat →
        -- The list of the previous epoch is empty.
        (after.previousEpochAttestations before).data = #[] ∧
        -- The list of the current epoch is empty.
        (after.currentEpochAttestations before).data = #[])
  | 0, state, after, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
  | count + 1, state, after, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨mid, midOk, rest⟩ := computed
    obtain ⟨zero, one, two⟩ := advanceSlots_pending before count rest
    have mono : (getCurrentEpoch mid).toNat ≤ (getCurrentEpoch after).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, advanceSlots_slot count rest]
      exact Nat.div_le_div_right (by omega)
    rcases advanceSlot_pending before midOk with ⟨same, prev, cur⟩ | ⟨step, prev, cur⟩
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := zero (by omega)
        exact ⟨a.trans prev, b.trans cur⟩
      · obtain ⟨a, b⟩ := one (by omega)
        exact ⟨a.trans cur, b⟩
      · exact two (by omega)
    · refine ⟨fun h => by omega, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := zero (by omega)
        exact ⟨a.trans prev, by rw [b]; exact cur⟩
      · by_cases h1 : (getCurrentEpoch after).toNat = (getCurrentEpoch mid).toNat + 1
        · obtain ⟨a, b⟩ := one h1
          exact ⟨by rw [a, cur], b⟩
        · exact two (by omega)

/-- Before Altair, a run of slots clears the pending attestations two epochs later.

The epoch at the end must be at least two more than the epoch at the start.

Both the list of the previous epoch and the list of the current epoch are then empty.

The upgrade to Altair then has none to translate. -/
theorem advanceSlots_pendingAttestations_empty {fork : Fork} {state after : BeaconState preset fork}
    (before : fork < .altair) {count : Nat}
    (computed : advanceSlots config checks count state = .ok after)
    (later : (getCurrentEpoch state).toNat + 2 ≤ (getCurrentEpoch after).toNat) :
    (after.previousEpochAttestations before).data = #[] ∧
      (after.currentEpochAttestations before).data = #[] :=
  -- One epoch moves the list of the current epoch to the previous one, and starts an empty list.
  --
  -- So two epochs later both lists are empty.
  (advanceSlots_pending before count computed).2.2 later

end EthLib.Consensus
