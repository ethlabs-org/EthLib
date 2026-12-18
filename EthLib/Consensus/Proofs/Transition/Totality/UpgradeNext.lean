module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Totality.Upgrades
public import EthLib.Consensus.Proofs.Transition.UpgradePqTotality
public import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
public import EthLib.Consensus.Proofs.Transition.UpgradeAttestingSetsTotal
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

/-- A bind in `Except` succeeds when its first step does and every continuation does. -/
private theorem exists_ok_bind {α β ε : Type} {x : Except ε α} {g : α → Except ε β}
    (first : ∃ a, x = .ok a) (rest : ∀ a, ∃ b, g a = .ok b) : ∃ b, (x >>= g) = .ok b := by
  obtain ⟨a, rfl⟩ := first
  exact rest a

/-- A map over a vector succeeds when the function succeeds on every entry. -/
private theorem vector_mapM_exists_ok {α β ε : Type} {n : Nat} {f : α → Except ε β}
    {xs : Vector α n} (each : ∀ x ∈ xs.toArray, ∃ y, f x = .ok y) :
    ∃ ys, xs.mapM f = .ok ys := by
  cases mapped : xs.mapM f with
  | ok ys => exact ⟨ys, rfl⟩
  | error e =>
    have onArray : Vector.toArray <$> xs.mapM f = xs.toArray.mapM f := Vector.toArray_mapM
    rw [mapped] at onArray
    exact absurd onArray.symm (array_mapM_ne_error each)

/-- The pending payments of the upgrade are computed when each nonzero payment names a builder. -/
theorem computeBuilderPendingPayments_exists_ok {pre : BeaconState preset .hegota}
    (named : ∀ payment ∈ (pre.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size) :
    ∃ payments, computeBuilderPendingPayments pre = .ok payments := by
  unfold computeBuilderPendingPayments
  refine exists_ok_bind (vector_mapM_exists_ok fun payment member => ?_) fun _ => ⟨_, rfl⟩
  by_cases zero : payment.withdrawal.amount = 0
  · simp [zero, pure, Except.pure]
  · have inside := named payment member zero
    simp [zero, paymentBuilder, Array.getElem?_eq_getElem inside, bind, Except.bind, pure,
      Except.pure]
    split <;> exact ⟨_, rfl⟩

/-- The pending withdrawals of the upgrade are computed when:

each nonzero payment names a builder, and the payment quorum of the Heze state is computed. -/
theorem computeBuilderPendingWithdrawals_exists_ok {pre : BeaconState preset .hegota}
    (named : ∀ payment ∈ (pre.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size)
    (quorum : ∃ q, getBuilderPaymentQuorumThreshold pre = .ok q) :
    ∃ withdrawals, computeBuilderPendingWithdrawals pre = .ok withdrawals := by
  obtain ⟨q, quorumOk⟩ := quorum
  unfold computeBuilderPendingWithdrawals
  refine exists_ok_bind ⟨q, by simp [liftAccessor, quorumOk, Except.mapError]⟩ fun _ => ?_
  refine exists_ok_bind (filterMapM_ok_of_forall fun payment member => ?_) fun _ => ⟨_, rfl⟩
  by_cases zero : payment.withdrawal.amount = 0
  · simp [zero, pure, Except.pure]
  · have inside := named payment (by simpa using member) zero
    simp [zero, paymentBuilder, Array.getElem?_eq_getElem inside, bind, Except.bind, pure,
      Except.pure]

/-- The upgrade of a filtered Heze state to Izar succeeds under its conditions.

Each validator has an effective balance within the cap of Electra.

The current epoch plus the unregistered delay fits 64 bits.

So `computeValidators` succeeds.

Each nonzero pending payment of a builder names a builder, and the quorum is computed.

So the builder payments and withdrawals of the upgrade are computed.

The proposers of the upgrade epoch and of the lookahead are drawable on the upgraded registry.

The payload timeliness committees of those epochs are drawable on the state after the proposers.

The upgrade draws them from that state (izar fork.md). -/
theorem upgradeToIzarMerged_exists_ok {pre : BeaconState preset .hegota}
    (delayRoom : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat)
    (seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (named : ∀ payment ∈ (pre.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size)
    (quorum : ∃ q, getBuilderPaymentQuorumThreshold pre = .ok q)
    (drawable : ∀ delay out, computeValidators delay pre = .ok out →
      ∀ post : BeaconState preset .izar, post.validators.data = out →
        post.randaoMixes.elements = pre.randaoMixes.elements →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64))
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (ptcDrawable : ∀ post, upgradeToIzarMergedLookahead config pre = .ok post →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        PtcDrawable post (getCurrentEpoch pre + offset.toUInt64)) :
    ∃ post, upgradeToIzarMerged config pre = .ok post := by
  obtain ⟨out, outOk⟩ := computeValidators_exists_ok_of_lt (delay :=
    config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) delayRoom
  obtain ⟨payments, paymentsOk⟩ := computeBuilderPendingPayments_exists_ok named
  obtain ⟨withdrawals, withdrawalsOk⟩ := computeBuilderPendingWithdrawals_exists_ok named quorum
  -- The upgrade runs the worker of `computeValidators` on the one dictionary it builds.
  have workerOk : computeValidatorsWith (upgradePqDataMap pre)
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre = .ok out := outOk
  -- The lookahead is computed on the upgraded state, which keeps the slot and the mixes.
  have drawn : ∀ post : BeaconState preset .izar, post.slot = pre.slot →
      post.validators.data = out → post.randaoMixes.elements = pre.randaoMixes.elements →
      ∃ next, (do
        let l ← liftAccessor (initializeProposerLookahead post)
        return { post with proposerLookahead := fun _ => l } :
        Except TransitionError (BeaconState preset .izar)) = .ok next ∧
          next.slot = pre.slot := by
    intro post slot validators mixes
    have epoch : getCurrentEpoch post = getCurrentEpoch pre := by
      simp only [getCurrentEpoch, slot]
    obtain ⟨l, ok⟩ := initializeProposerLookahead_ok (state := post)
      (by rw [epoch]; exact seedRoom) lookahead (by rw [epoch]; exact slotRoom)
      (by rw [epoch]; exact drawable _ out outOk post validators mixes)
    exact ⟨{ post with proposerLookahead := fun _ => l }, by
      simp only [liftAccessor, Except.mapError, ok, bind, Except.bind, pure, Except.pure], slot⟩
  -- The upgrade up to the proposer lookahead succeeds and keeps the slot.
  have upToLookahead : ∃ mid, upgradeToIzarMergedLookahead config pre = .ok mid ∧
      mid.slot = pre.slot := by
    unfold upgradeToIzarMergedLookahead
    simp only [workerOk, paymentsOk, withdrawalsOk, bind, Except.bind, ptc, ↓reduceDIte, pure,
      Except.pure]
    exact drawn _ rfl rfl rfl
  obtain ⟨mid, midOk, midSlot⟩ := upToLookahead
  have epochMid : getCurrentEpoch mid = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, midSlot]
  -- The committees of the upgrade epoch and the next are then drawn on that state.
  obtain ⟨window, windowOk⟩ := initializePtcWindow_ok (state := mid)
    (by rw [epochMid]; exact seedRoom) lookahead (by rw [epochMid]; exact slotRoom) slots
    (by rw [epochMid]; exact ptcDrawable mid midOk)
  simp only [upgradeToIzarMerged, midOk, redrawUpgradePtcWindow, windowOk, liftAccessor,
    Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq, exists_eq']

/-- The upgrade of an Izar state to PQ succeeds under its conditions.

The attesting sets of the upgrade epoch and the next are computed on the upgraded state:

- their seeds exist;
- the registry fits the shuffle (the proposer draw at the upgrade epoch needs that too);
- a full core and orbit fit their lists;
- the ring of sets has a positive length.

`upgradeAttestingSets_exists_ok` gives them.

The proposers of the upgrade epoch and of the lookahead are drawable on the PQ state.

That state has the validators and the mixes of the Izar state.

The payload timeliness committees of those epochs are drawable on the state after the proposers.

The upgrade draws them from that state (pq fork.md). -/
theorem upgradeToPq_exists_ok {pre : BeaconState preset .izar}
    (cap : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (nextRoom : (getCurrentEpoch pre).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat <
      2 ^ 64)
    (fits : AttestingSetFits preset config) (ring : preset.ATTESTING_SET_EPOCHS ≠ 0)
    (drawable : ∀ post : BeaconState preset .pq, post.validators.data = pre.validators.data →
      post.randaoMixes.elements = pre.randaoMixes.elements →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64))
    -- The payload timeliness committees are drawn after the proposers (spec 196f71028).
    (ptcDrawable : ∀ post, upgradeToPqLookahead config pre = .ok post →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        PtcDrawable post (getCurrentEpoch pre + offset.toUInt64)) :
    ∃ post, upgradeToPq config pre = .ok post := by
  -- The sets, then the lookahead, are computed on the upgraded state.
  --
  -- That state keeps the slot, the validators and the mixes, and writing the sets keeps them.
  have drawn : ∀ post : BeaconState preset .pq, post.slot = pre.slot →
      post.validators.data = pre.validators.data →
      post.randaoMixes.elements = pre.randaoMixes.elements →
      ∃ next, (do
        let post ← liftAccessor (upgradeAttestingSets config post)
        let l ← liftAccessor (initializeProposerLookahead post)
        return { post with proposerLookahead := fun _ => l } :
        Except TransitionError (BeaconState preset .pq)) = .ok next ∧ next.slot = pre.slot := by
    intro post slot validators mixes
    have epochPost : getCurrentEpoch post = getCurrentEpoch pre := by
      simp only [getCurrentEpoch, slot]
    obtain ⟨written, writtenOk⟩ := upgradeAttestingSets_exists_ok (config := config) (post := post)
      (by rw [epochPost]; exact nextRoom) lookahead
      (drawable post validators mixes 0 (Nat.zero_le _)).few fits
      (by rw [validators]; exact cap) ring
    have frame := upgradeAttestingSets_frame writtenOk
    have epoch : getCurrentEpoch written = getCurrentEpoch pre := by
      rw [frame]; simp only [getCurrentEpoch, slot]
    obtain ⟨l, ok⟩ := initializeProposerLookahead_ok (state := written)
      (by rw [epoch]; exact seedRoom) lookahead (by rw [epoch]; exact slotRoom)
      (by
        rw [epoch]
        refine drawable written ?_ ?_ <;> rw [frame] <;> assumption)
    refine ⟨{ written with proposerLookahead := fun _ => l }, ?_, ?_⟩
    · simp only [liftAccessor, Except.mapError, writtenOk, ok, bind, Except.bind, pure,
        Except.pure]
    · rw [frame]
      exact slot
  have upToLookahead : ∃ mid, upgradeToPqLookahead config pre = .ok mid ∧
      mid.slot = pre.slot := by
    unfold upgradeToPqLookahead
    exact drawn _ rfl rfl rfl
  obtain ⟨mid, midOk, midSlot⟩ := upToLookahead
  have epochMid : getCurrentEpoch mid = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, midSlot]
  -- The committees of the upgrade epoch and the next are then drawn on that state.
  obtain ⟨window, windowOk⟩ := initializePtcWindow_ok (state := mid)
    (by rw [epochMid]; exact seedRoom) lookahead (by rw [epochMid]; exact slotRoom) slots
    (by rw [epochMid]; exact ptcDrawable mid midOk)
  simp only [upgradeToPq, midOk, redrawUpgradePtcWindow, windowOk, liftAccessor,
    Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq, exists_eq']

/-- OPEN premise of the upgrade to PQ: the finalized epoch is at most the current epoch.

The upgrade computes the first slot of the finalized epoch, and fails when it overflows 64 bits.

This premise rules that out (`PqFinalizedNotAhead.finalizedSlot_lt`). -/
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

/-- The upgrade to Izar succeeds where the specification does.

The upgrade of the filtered state succeeds as `upgradeToIzarMerged_exists_ok` says.

Its registry premises are read on the filtered state.

The filter keeps the slot, so the epoch premises read on `pre`.

At spec 1747ff569 the upgrade carries the departure queues, and does not restart them.

PQ-FORK records it under this heading:

"The upgrade carries the departure queues and rewrites the keys of pending deposits". -/
theorem upgradeToIzar_exists_ok {pre : BeaconState preset .hegota}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (delayRoom : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat)
    (seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (merged : ∀ m, removeUnfinalizedPqRegistrations pre = m →
      (∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
        payment.withdrawal.amount ≠ 0 →
          payment.withdrawal.builderIndex.toNat < (m.builders (by decide)).data.size) ∧
      (∃ q, getBuilderPaymentQuorumThreshold m = .ok q) ∧
      (∀ delay out, computeValidators delay m = .ok out →
        ∀ post : BeaconState preset .izar, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
            ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)) ∧
      -- The payload timeliness committees are drawn after the proposers (spec 196f71028).
      ∀ post, upgradeToIzarMergedLookahead config m = .ok post →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          PtcDrawable post (getCurrentEpoch pre + offset.toUInt64))
    -- The finalized epoch is not ahead, so the finalized slot that the upgrade reads fits.
    (finalized : PqFinalizedNotAhead pre) :
    ∃ post, upgradeToIzar config pre = .ok post := by
  obtain ⟨named, quorum, drawable, ptcDrawable⟩ := merged _ rfl
  obtain ⟨mid, upgraded⟩ :=
    upgradeToIzarMerged_exists_ok (pre := removeUnfinalizedPqRegistrations pre) delayRoom
    ptc seedRoom lookahead slotRoom named quorum drawable slots ptcDrawable
  refine ⟨mid, ?_⟩
  unfold upgradeToIzar
  simp only [liftArith, Uint64.divChecked, slots, ite_false, computeStartSlotAtEpoch,
    Uint64.mulChecked_of_lt finalized.finalizedSlot_lt, liftAccessor, Except.mapError,
    bind, Except.bind, upgraded]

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

/-- The conditions of `upgradeToIzar_exists_ok` on a Heze state that `UpgradeReady` does not give.

`UpgradeReady` gives:

- the payload committee bound;
- the three epoch bounds.

`upgradeNext_exists_ok` takes the room for the unregistered delay on its own. -/
def IzarUpgradeTotal (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  preset.SLOTS_PER_EPOCH ≠ 0 ∧
    (∀ m, removeUnfinalizedPqRegistrations pre = m →
      (∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
        payment.withdrawal.amount ≠ 0 →
          payment.withdrawal.builderIndex.toNat < (m.builders (by decide)).data.size) ∧
      (∃ q, getBuilderPaymentQuorumThreshold m = .ok q) ∧
      (∀ delay out, computeValidators delay m = .ok out →
        ∀ post : BeaconState preset .izar, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
            ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)) ∧
      -- The payload timeliness committees are drawn after the proposers (spec 196f71028).
      ∀ post, upgradeToIzarMergedLookahead config m = .ok post →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          PtcDrawable post (getCurrentEpoch pre + offset.toUInt64)) ∧
    PqFinalizedNotAhead pre

/-- The conditions of `upgradeToPq_exists_ok` on an Izar state that `UpgradeReady` does not give.

`UpgradeReady` gives the three epoch bounds and the proposer draw on the PQ state.

The attesting sets need their fit and a ring of positive length.

They also need the cap of Electra and the seed room of the next epoch. -/
def PqUpgradeTotal (config : Config) (pre : BeaconState preset .izar) : Prop :=
  (∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA) ∧
  preset.SLOTS_PER_EPOCH ≠ 0 ∧
    (getCurrentEpoch pre).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
    AttestingSetFits preset config ∧ preset.ATTESTING_SET_EPOCHS ≠ 0 ∧
    -- The payload timeliness committees are drawn after the proposers (spec 196f71028).
    ∀ post, upgradeToPqLookahead config pre = .ok post →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        PtcDrawable post (getCurrentEpoch pre + offset.toUInt64)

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

/-- The registered branch of PQ `compute_validators`, at spec 0272625d3.

That spec is a WIP mirror of pq-fast/gloas-min-ring 0272625d3.

This branch leaves a registered validator unchanged.

The upgrade then places its keys (`upgradePqKeys`).

Its activation follows Heze's rule, as before the upgrade.

The lookahead of the upgrade draws from these validators.

`computeValidators` applies it through `upgradePqValidator`.

`computeValidators_registered` shows that the two agree.
-/
def computeRegisteredValidator (_pre : BeaconState preset .hegota) (v : Validator) : Validator := v

/-- The upgrade to PQ leaves a registered validator as `computeRegisteredValidator` gives it.

It holds the keys that `upgradePqKeys` places. -/
theorem computeValidators_registered {delay : Epoch} {pre : BeaconState preset .hegota}
    {out : Array Validator} (ok : computeValidators delay pre = .ok out) {i : Nat} {v : Validator}
    (found : pre.validators.data[i]? = some v)
    (registered : (pqRegisteredIndices pre).contains i = true) :
    out[i]? = some (upgradePqKeys (upgradePqData pre i) (computeRegisteredValidator pre v)) := by
  obtain ⟨size, each⟩ := computeValidators_spec ok
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  have ho : i < out.size := size ▸ hi
  obtain ⟨w, computed, eq⟩ := each i hi ho
  have same := upgradePqValidator_eq computed
  simp only [registered, ↓reduceIte] at same
  rw [Array.getElem?_eq_getElem ho, eq, same]
  rfl

/-- At least `SLOTS_PER_EPOCH` registered, unslashed validators are active at an epoch.

They are active as the upgrade leaves them.

The indices are distinct positions of the registry. -/
def IzarUpgradeLiveAt (pre : BeaconState preset .hegota) (epoch : Epoch) : Prop :=
  ∃ indices : List Nat, indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
    ∀ i ∈ indices, ∃ v : Validator, pre.validators.data[i]? = some v ∧
      (pqRegisteredIndices pre).contains i = true ∧ v.slashed = false ∧
      isActiveValidator (computeRegisteredValidator pre v) epoch = true

/-- PQ liveness at the upgrade (spec 196f71028, fork.md).

`IzarUpgradeLiveAt` holds in each epoch that the upgrade draws for.

They are its own epoch and the `MIN_SEED_LOOKAHEAD` epochs after it.

The upgrade draws a payload timeliness committee for each of their slots, from its committees.

So each slot needs a validator. -/
def PqUpgradeReady (pre : BeaconState preset .hegota) : Prop :=
  ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
    IzarUpgradeLiveAt pre (getCurrentEpoch pre + offset.toUInt64)

/-- A successful upgrade of a filtered Heze state has `SLOTS_PER_EPOCH` attesting validators.

It has them in each epoch that it draws for (spec 196f71028).

It draws the payload timeliness committee of the first slot of each such epoch.

With fewer attesting validators than slots, that slot has no member of its beacon committees. -/
theorem slots_le_active_of_upgradeToIzarMerged {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {offset : Nat}
    (within : offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat) :
    preset.SLOTS_PER_EPOCH.toNat ≤
      (getActiveValidatorIndices post (getCurrentEpoch pre + offset.toUInt64)).length := by
  -- Position `(offset + 1) * P` holds the committee of the first slot of that epoch.
  have inside : (offset + 1) * preset.SLOTS_PER_EPOCH.toNat <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_lt_mul_of_pos_right (by omega) positive
  obtain ⟨slot, slotOk, computed⟩ :=
    (upgradeToIzarMerged_ptcWindow ok inside).2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have rest : (offset + 1) * preset.SLOTS_PER_EPOCH.toNat - preset.SLOTS_PER_EPOCH.toNat =
      offset * preset.SLOTS_PER_EPOCH.toNat := by
    rw [Nat.succ_mul]
    omega
  rw [rest] at slotOk
  have epoch := computeEpochAtSlot_ptcWindowSlot_eq_add positive slotOk
  rw [Nat.mul_div_cancel _ positive] at epoch
  have first := ptcWindowSlot_toNat_mod positive slotOk
  rw [Nat.mul_mod_left] at first
  refine Nat.le_of_not_lt fun few => computePtc_ne_ok_of_lt_slots first ?_ _ computed
  rw [epoch]
  exact few

/-- The conditions of the upgrade to Izar, on the Heze state that it reads.

It draws the proposers of its epoch and the lookahead on the upgraded state. -/
abbrev UpgradeReadyIzar (pre : BeaconState preset .hegota) : Prop :=
  preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat ∧
    (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
    preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
    ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 ∧
    ∀ delay out, computeValidators delay pre = .ok out →
      ∀ post : BeaconState preset .izar, post.validators.data = out →
        post.randaoMixes.elements = pre.randaoMixes.elements →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)

/-- The conditions under which the upgrade from the fork of a state to the next fork succeeds.

They are those of the totality theorem of that upgrade.

A fork with no next fork, such as PQ, is never ready. -/
def UpgradeReady (forked : ForkedBeaconState preset) : Prop :=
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
  -- The upgrade to Izar redraws the proposers on the Izar state (izar fork.md).
  | ⟨.hegota, pre⟩ => UpgradeReadyIzar pre
  -- The upgrade to PQ redraws the proposers on the PQ state, which has the validators of Izar.
  | ⟨.izar, pre⟩ =>
    (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 ∧
      ∀ post : BeaconState preset .pq, post.validators.data = pre.validators.data →
        post.randaoMixes.elements = pre.randaoMixes.elements →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)
  | _ => False

/-- The upgrade to the next fork succeeds under the conditions of that upgrade. -/
theorem upgradeNext_exists_ok {forked : ForkedBeaconState preset}
    -- The upgrade to Electra divides by the churn quotient.
    (quotient : forked.fork = .dencun → config.CHURN_LIMIT_QUOTIENT ≠ 0)
    -- The upgrade to Izar adds the unregistered delay to the current epoch.
    (delayRoom : forked.fork = .hegota → (getCurrentEpoch forked.state).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    -- The upgrade to Izar filters the registrations, and computes the builder payments.
    (izarTotal : ∀ pre : BeaconState preset .hegota, forked = ⟨.hegota, pre⟩ →
      IzarUpgradeTotal config pre)
    -- The upgrade to PQ computes the attesting sets, and carries the departure queues.
    --
    -- Source: spec 1747ff569.
    (pqTotal : ∀ pre : BeaconState preset .izar, forked = ⟨.izar, pre⟩ →
      PqUpgradeTotal config pre)
    (ready : UpgradeReady forked) : ∃ next, upgradeNext config checks forked = .ok next := by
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
    obtain ⟨post, ok⟩ := upgradeToElectra_exists_ok (config := config) (quotient rfl) matched summed
      room queue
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
    obtain ⟨ptc, seedRoom, look, slotRoom, -⟩ := ready
    obtain ⟨slots, merged, finalized⟩ := izarTotal pre rfl
    obtain ⟨post, ok⟩ := upgradeToIzar_exists_ok (config := config) slots (delayRoom rfl) ptc
      seedRoom look slotRoom merged finalized
    exact ⟨⟨⟨.izar, post⟩, (by decide : Fork.hegota < .izar)⟩, by simp [upgradeNext, ok]⟩
  | izar =>
    obtain ⟨seedRoom, look, slotRoom, drawable⟩ := ready
    obtain ⟨cap, slots, nextRoom, fits, ring, ptcDrawable⟩ := pqTotal pre rfl
    obtain ⟨post, ok⟩ := upgradeToPq_exists_ok (config := config) cap slots seedRoom look slotRoom
      nextRoom fits ring drawable ptcDrawable
    exact ⟨⟨⟨.pq, post⟩, (by decide : Fork.izar < .pq)⟩, by simp [upgradeNext, ok]⟩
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

/-- Before Altair, one slot keeps or rotates the two lists of pending attestations.

Inside an epoch it keeps both lists.

At an epoch boundary the current list becomes the previous one, and the current list is emptied. -/
theorem advanceSlot_pending {fork : Fork} {state after : BeaconState preset fork}
    (before : fork < .altair) (computed : advanceSlot config checks state = .ok after) :
    ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat ∧
      after.previousEpochAttestations before = state.previousEpochAttestations before ∧
      after.currentEpochAttestations before = state.currentEpochAttestations before) ∨
    ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 ∧
      after.previousEpochAttestations before = state.currentEpochAttestations before ∧
      (after.currentEpochAttestations before).data = #[]) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have stateEpoch := getCurrentEpoch_toNat state
  have afterEpoch := getCurrentEpoch_toNat run.result
  dsimp only at afterEpoch
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, kept⟩ := epochIfLast_cases run.epochedOk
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

/-- Before Altair, a run of slots acts on the two lists of pending attestations by its epoch gap.

Within one epoch it keeps both lists.

One epoch later it has rotated them once.

Two or more epochs later both lists are empty. -/
private theorem advanceSlots_pending {fork : Fork} (before : fork < .altair) :
    ∀ (count : Nat) {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
      ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat →
        after.previousEpochAttestations before = state.previousEpochAttestations before ∧
        after.currentEpochAttestations before = state.currentEpochAttestations before) ∧
      ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 →
        after.previousEpochAttestations before = state.currentEpochAttestations before ∧
        (after.currentEpochAttestations before).data = #[]) ∧
      ((getCurrentEpoch state).toNat + 2 ≤ (getCurrentEpoch after).toNat →
        (after.previousEpochAttestations before).data = #[] ∧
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
