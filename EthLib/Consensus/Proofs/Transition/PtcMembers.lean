module

public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.DepositBinding
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.Totality.SyncCommittee
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Proofs: the members of the payload timeliness committees are validators

From Gloas the state keeps a window of payload timeliness committees, as [EIP-7732] specifies.

The committees are drawn when an epoch ends, or at the upgrades to Gloas and Izar.

The draw reads the validator of each candidate, so each member is in the registry.

The registry never shrinks, so each member stays in it.

At the upgrade to Gloas, the committees of the previous epoch hold validator 0 in each seat.

The upgrade to Izar keeps those of the previous epoch, each cut to its first members.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- From Gloas, each member of a committee of the window is a validator of the registry. -/
def PtcMembersInside (state : BeaconState preset fork) : Prop :=
  ∀ (gloas : .glamsterdam ≤ fork), ∀ committee ∈ (state.ptcWindow gloas).elements.toList,
    ∀ member ∈ committee.toList, member.toNat < state.validators.data.size

/-- **Each member of the committee of a slot is a validator**, when the window has this property. -/
theorem PtcMembersInside.getPtc {gloas : .glamsterdam ≤ fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset fork} (inside : PtcMembersInside state)
    (read : getPtc config state gloas slot = .ok committee) :
    ∀ member ∈ committee.toList, member.toNat < state.validators.data.size := by
  unfold Consensus.getPtc at read
  obtain ⟨position, -, read⟩ := bind_ok_iff.mp read
  split at read
  · rename_i found
    cases read
    exact inside gloas _ (Vector.mem_toList_iff.mpr (Vector.mem_of_getElem? found))
  · cases read

/-- A step that keeps the window and does not shrink the registry keeps the property. -/
theorem PtcMembersInside.of_kept (inside : PtcMembersInside state)
    (window : after.ptcWindow = state.ptcWindow)
    (grows : state.validators.data.size ≤ after.validators.data.size) :
    PtcMembersInside after := fun gloas committee listed member seated => by
  rw [window] at listed
  exact Nat.lt_of_lt_of_le (inside gloas committee listed member seated) grows

/-- Each member of a computed committee is a validator, since the draw reads each candidate. -/
private theorem lt_size_of_computePtc {slot : Slot}
    {committee : PayloadTimelinessCommittee preset fork}
    (computed : computePtc state slot = .ok committee) :
    ∀ member ∈ committee.toList, member.toNat < state.validators.data.size := by
  simp only [computePtc, computePtcOf, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, selected⟩ := computed
  intro member seated
  obtain ⟨_, found⟩ := (reads_of_computeBalanceWeightedSelection selected).2 member
    (mem_of_computeBalanceWeightedSelection selected member seated)
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- The end of an epoch drops the oldest committees, and draws new ones from the registry. -/
private theorem PtcMembersInside.processPtcWindow
    {gloas : .glamsterdam ≤ fork} (inside : PtcMembersInside state)
    (computed : processPtcWindow state gloas = .ok after) : PtcMembersInside after := by
  have registry : after.validators = state.validators := by
    have shape := computed
    simp only [Consensus.processPtcWindow, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at shape
    obtain ⟨_, -, _, -, rfl⟩ := shape
    rfl
  obtain ⟨moved, _, -, drawn⟩ := processPtcWindow_spec computed
  intro _ committee listed member seated
  rw [registry]
  obtain ⟨position, lt, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp listed)
  by_cases kept : position + preset.SLOTS_PER_EPOCH.toNat <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat
  · have same := moved position kept
    change (after.ptcWindow gloas).elements[position] = _ at same
    rw [same] at seated
    exact inside gloas _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _)) member seated
  · obtain ⟨_, -, ptc⟩ := drawn position lt (Nat.le_of_not_lt kept)
    exact lt_size_of_computePtc ptc member seated

/-- A slot keeps the members of the window in the registry. -/
private theorem PtcMembersInside.advanceSlot (inside : PtcMembersInside state)
    (computed : advanceSlot config checks state = .ok after) : PtcMembersInside after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached : PtcMembersInside run.cached := by
    obtain ⟨_, same⟩ := processSlot_ok run.cachedOk
    rw [same]
    exact inside.of_kept rfl (Nat.le_refl _)
  suffices epoched : PtcMembersInside run.epoched from epoched.of_kept rfl (Nat.le_refl _)
  obtain ⟨-, epochOk⟩ | ⟨-, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · intro gloas
    have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
    obtain ⟨before, -, window, moved⟩ := processEpoch_ptcWindow_cut gloas epochOk
    -- The last stage keeps the registry, and the epoch does not shrink it.
    have registry : run.epoched.validators = before.validators := by
      have shape := moved
      simp only [Consensus.processPtcWindow, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at shape
      obtain ⟨_, -, _, -, same⟩ := shape
      rw [← same]
    have grows := (stepKeeps_epochTrace altair (processEpoch_trace epochOk)).1
    rw [registry] at grows
    exact (cached.of_kept window grows).processPtcWindow moved gloas
  · rw [same]
    exact cached

/-- The window at the fork holds validator 0 in the past seats, and drawn validators elsewhere.

A drawn committee with a seat shows that the registry has a validator. -/
private theorem lt_size_of_initializePtcWindow
    {window : PayloadTimelinessCommitteeWindow preset fork}
    (computed : initializePtcWindow state = .ok window) :
    ∀ committee ∈ window.elements.toList, ∀ member ∈ committee.toList,
      member.toNat < state.validators.data.size := by
  rw [initializePtcWindow_eq] at computed
  obtain ⟨elements, drawn, rfl⟩ := map_ok_iff.mp computed
  have entry := fun position (lt : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat) => vector_mapM_ok_getElem drawn position lt
  simp only [Vector.getElem_range] at entry
  have later : ∀ position (lt : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat), ¬position < preset.SLOTS_PER_EPOCH.toNat →
      ∀ member ∈ elements[position].toList, member.toNat < state.validators.data.size := by
    intro position lt past
    have here := entry position lt
    simp only [past, ↓reduceIte, bind_ok_iff] at here
    obtain ⟨_, -, ptc⟩ := here
    exact lt_size_of_computePtc ptc
  intro committee listed member seated
  obtain ⟨position, lt, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp listed)
  by_cases past : position < preset.SLOTS_PER_EPOCH.toNat
  · -- A seat holds validator 0, and the committee one epoch later has the same number of seats.
    have here := entry position lt
    simp only [past, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at here
    change member ∈ elements[position].toList at seated
    rw [← here] at seated
    obtain ⟨seat, seatLt, zero⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp seated)
    have next : position + preset.SLOTS_PER_EPOCH.toNat <
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
      rw [Nat.add_mul]
      omega
    have drawnSeat := later _ next (by omega) _
      (Vector.mem_toList_iff.mpr (Vector.getElem_mem (xs := elements[_]'next) seatLt))
    rw [← zero]
    simp only [Vector.getElem_replicate, UInt64.toNat_zero]
    omega
  · exact later position lt past member seated

/-- The upgrade to Izar keeps the members of the window in the registry.

It cuts the committees of the epoch before, and draws the others again. -/
private theorem ptcMembersInside_upgradeToIzar {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (inside : PtcMembersInside pre)
    (upgraded : upgradeToIzar1880 config pre = .ok post) : PtcMembersInside post := by
  obtain ⟨_, -, size, -⟩ := upgradeToIzar1880_keys upgraded
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at upgraded
  obtain ⟨_, -, _, -, ⟨_, _, _⟩, -, first, firstOk, moved, movedOk, _, -, _, -, _, -, updated,
    updatedOk, sets, setsOk, lookahead, -, window, windowOk, rfl⟩ := upgraded
  -- Between the cut and the draw, no step writes the window.
  have kept : sets.ptcWindow = first.ptcWindow := by
    have movedEq : moved.ptcWindow = first.ptcWindow := by
      rw [(processConsolidations_fields movedOk).1]
    rw [upgradeAttestingSets_frame setsOk, processEffectiveBalanceUpdates_frame updatedOk]
    exact movedEq
  have cut : ∀ position (lt : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat), ∀ member ∈
        (first.ptcWindow (by decide)).elements[position].toList,
      member ∈ ((pre.ptcWindow (by decide)).elements[position]).toList := by
    intro position lt member seated
    unfold IzarUpgrade.initial at firstOk
    dsimp only at firstOk
    split at firstOk
    · cases firstOk
      simp only [Serialization.Ssz.RootedVector.elements_ofVector, Vector.getElem_map] at seated
      have taken : ∀ {m k : Nat} (v : Vector ValidatorIndex m) (n : Nat) (h : min n m = k),
          member ∈ (Vector.cast h (v.take n)).toList → member ∈ v.toList := fun v n h listed => by
        rw [Vector.toList_cast, Vector.toList_take] at listed
        exact List.mem_of_mem_take listed
      exact taken _ _ _ seated
    · cases firstOk
  obtain ⟨drawn, drawnOk, windowEq⟩ := bind_ok_iff.mp windowOk
  simp only [pure, Except.pure, Except.ok.injEq] at windowEq
  subst windowEq
  intro _ committee listed member seated
  obtain ⟨position, lt, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp listed)
  simp only [Serialization.Ssz.RootedVector.elements_ofVector, Vector.getElem_ofFn] at seated
  split at seated
  · rw [size]
    change member ∈ ((sets.ptcWindow _).elements[position]).toList at seated
    rw [kept] at seated
    exact inside (by decide) _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem lt)) member
      (cut position lt member seated)
  · exact lt_size_of_initializePtcWindow (state := { sets with proposerLookahead := _ })
      drawnOk _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem lt)) member seated

/-- An upgrade keeps the members of the window in the registry. -/
private theorem ptcMembersInside_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (inside : PtcMembersInside pre.state) (ok : upgradeNext config checks pre = .ok post) :
    PtcMembersInside post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, -, rfl⟩ := ok
    exact fun gloas => ((by decide : ¬ Fork.glamsterdam ≤ .altair) gloas).elim
  · subst ok
    exact fun gloas => ((by decide : ¬ Fork.glamsterdam ≤ .bellatrix) gloas).elim
  · subst ok
    exact fun gloas => ((by decide : ¬ Fork.glamsterdam ≤ .shapella) gloas).elim
  · subst ok
    exact fun gloas => ((by decide : ¬ Fork.glamsterdam ≤ .dencun) gloas).elim
  · obtain ⟨_, -, rfl⟩ := ok
    exact fun gloas => ((by decide : ¬ Fork.glamsterdam ≤ .pectra) gloas).elim
  · obtain ⟨_, -, rfl⟩ := ok
    exact fun gloas => ((by decide : ¬ Fork.glamsterdam ≤ .fusaka) gloas).elim
  · obtain ⟨_, upgraded, rfl⟩ := ok
    unfold upgradeToGloas at upgraded
    obtain ⟨root, -, upgraded⟩ := bind_ok_iff.mp upgraded
    obtain ⟨window, windowOk, onboarded⟩ := bind_ok_iff.mp upgraded
    obtain ⟨⟨builders, deposits, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    exact fun _ => lt_size_of_initializePtcWindow (liftAccessor_ok.mp windowOk)
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact fun _ committee listed => inside (by decide : Fork.glamsterdam ≤ .glamsterdam)
      committee listed
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact ptcMembersInside_upgradeToIzar inside upgraded

/-- **A slot keeps the members of the window in the registry, with its upgrades.** -/
theorem PtcMembersInside.advanceSlotAcross {x y : ForkedBeaconState preset}
    (inside : PtcMembersInside x.state)
    (computed : Consensus.advanceSlotAcross config checks x = .ok y) :
    PtcMembersInside y.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp computed
  exact processUpgrades_induction (forked := ⟨x.fork, advanced⟩)
    (property := fun s : ForkedBeaconState preset => PtcMembersInside s.state)
    ptcMembersInside_upgradeNext (inside.advanceSlot slotOk) upgrades

/-- A block keeps the members of the window in the registry. -/
theorem PtcMembersInside.processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (inside : PtcMembersInside state)
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    PtcMembersInside after :=
  inside.of_kept (processBlock_ptcWindow computed) (frame_processBlock computed).registryGrows

/-- **Each step of a run keeps the members of the window in the registry.** -/
theorem Step.ptcMembersInside {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (inside : PtcMembersInside x.state) : PtcMembersInside y.state := by
  cases step with
  | slot ok => exact inside.advanceSlotAcross ok
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact inside.processBlock blockRun.processedOk

/-- **A run keeps the members of the payload committees in the registry.**

These are the payload timeliness committees of the window, at every fork from Gloas.

A state before Gloas has no window, so a run from it needs nothing of its start. -/
theorem Run.ptcMembersInside {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (start : PtcMembersInside x.state) : PtcMembersInside y.state := by
  induction run with
  | nil => exact start
  | snoc _ step ih => exact step.ptcMembersInside ih

end EthLib.Consensus
