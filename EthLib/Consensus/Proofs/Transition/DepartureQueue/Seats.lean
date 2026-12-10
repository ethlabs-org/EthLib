module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatRecords
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
import all EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatBlock
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatEpoch
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
-- The upgrade proofs use the private merge lemmas `mergeCap_merge` and `MergeCap`.
import all EthLib.Consensus.Proofs.Transition.ValidatorStep

/-!
# The PQ trace of the departure queues

From PQ the consolidation queue also books the seats of the attesting set.

A run's departures and handovers are each matched to a call of the queues.

The consolidation queue is traced from the start of the run to its end.

The PQ upgrade carries it.

The PQ upgrade restarts the exit queue.

A run that crosses it has two exit traces.

One runs from the start of the run to the Heze state that the run upgrades.

The other runs from the restarted PQ state to the end of the run.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The upgrade chain of one slot: each link upgrades a state whose next fork is due. -/
inductive UpgradeLinks (config : Config) (checks : SignatureChecks) :
    ForkedBeaconState preset → ForkedBeaconState preset → Prop
  | refl (s : ForkedBeaconState preset) : UpgradeLinks config checks s s
  | link {s t : ForkedBeaconState preset}
      (next : {post : ForkedBeaconState preset // s.fork < post.fork})
      (due : upgradeDue config s = true) (ok : upgradeNext config checks s = .ok next)
      (rest : UpgradeLinks config checks next.val t) : UpgradeLinks config checks s t

/-- The run upgrades the Heze state `pre` to the PQ state `post` at one of its slots.

The slot advances its input, and its upgrade chain reaches `pre`, whose upgrade to PQ is due. -/
def _root_.EthLib.Consensus.Run.PqUpgrade {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (pre : BeaconState preset .hegota) (post : BeaconState preset .pq) : Prop :=
  ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), tail.Contains step ∧
    ∃ advanced, advanceSlot config checks u.state = .ok advanced ∧
      UpgradeLinks config checks ⟨u.fork, advanced⟩ ⟨.hegota, pre⟩ ∧
      upgradeDue config ⟨.hegota, pre⟩ = true ∧ upgradeToPq config pre = .ok post ∧
      w = ⟨.pq, post⟩

/-- The upgrade to PQ carries the consolidation queue of the Heze state.

The merge writes neither field, and the restart keeps them from the merged state (940d380f8). -/
private theorem upgradeToPq_consolidationQueue {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) ∧
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) := by
  obtain ⟨_, _, _, _, _, merge, balance, epoch⟩ := upgradeToPq_departureQueues ok
  obtain ⟨_, _, _, _, _, rfl⟩ := mergeConsolidationRegistrations_shape merge
  exact ⟨epoch, balance⟩

/-- Each validator keeps its exit, or gets one at most a bound. -/
private structure ExitsLowered {f h : Fork} (bound : Nat) (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop where
  size_le : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      (w.exitEpoch = v.exitEpoch ∨ w.exitEpoch.toNat ≤ bound)

private theorem ExitsLowered.of_data {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (bound : Nat) (same : t.validators.data = s.validators.data) :
    ExitsLowered bound s t :=
  ⟨Nat.le_of_eq (by rw [same]), fun _ v found => ⟨v, by rw [same]; exact found, .inl rfl⟩⟩

private theorem ExitsLowered.trans {f g h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h} {bound : Nat}
    (one : ExitsLowered bound s t) (two : ExitsLowered bound t u) : ExitsLowered bound s u :=
  ⟨Nat.le_trans one.size_le two.size_le, fun i v found => by
    obtain ⟨m, middle, first⟩ := one.validators i v found
    obtain ⟨w, last, second⟩ := two.validators i m middle
    refine ⟨w, last, ?_⟩
    rcases second with same | low
    · rcases first with same' | low'
      · exact .inl (same.trans same')
      · exact .inr (by rw [same]; exact low')
    · exact .inr low⟩

/-- The upgrade to PQ keeps each exit, or lowers it to its current epoch.

The consolidation merge keeps an exit or sets the current epoch.

`upgradePqValidator` keeps it or lowers it to the current epoch. -/
private theorem upgradeToPq_exitsLowered {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    ExitsLowered (getCurrentEpoch pre).toNat pre post := by
  obtain ⟨merged, -, mergedOk, -, -⟩ := upgradeToPq_merged ok
  have keeps := Internal.mergeCap_merge (Q := False) (fun impossible => impossible.elim) mergedOk
  obtain ⟨size, roles⟩ := computeValidators_spec (upgradeToPq_validators ok mergedOk)
  have mergedEpoch := mergeConsolidationRegistrations_epoch mergedOk
  refine ⟨Nat.le_of_eq (size.trans keeps.1).symm, fun i v found => ?_⟩
  obtain ⟨m, read, keep⟩ := keeps.2 i v found
  obtain ⟨inMerged, readEq⟩ := Array.getElem?_eq_some_iff.mp read
  have inPost : i < post.validators.data.size := size ▸ inMerged
  refine ⟨post.validators.data[i], Array.getElem?_eq_getElem inPost, ?_⟩
  have written := upgradePqValidator_eq (roles i inMerged inPost)
  rw [readEq, mergedEpoch] at written
  have merge : m.exitEpoch = v.exitEpoch ∨ m.exitEpoch.toNat ≤ (getCurrentEpoch pre).toNat := by
    rcases keep.2.2.1 with ⟨same, -⟩ | ⟨-, atEpoch, -⟩
    · exact .inl same
    · exact .inr (by rw [atEpoch])
  rw [written]
  -- Main's `upgradePqValidator` keeps the merged exit, or lowers it to the current epoch.
  split
  · split <;> exact merge
  · split
    · exact merge
    · exact .inr (UInt64.le_iff_toNat_le.mp Std.min_le_right)

/-- The upgrades of a slot from `s` reach `t`, and carry the consolidation queue.

They keep each exit or lower it to the epoch of `s`.

Either they do not reach PQ from before it, and carry the exit queue.

Or their chain reaches a Heze state `pre` with the exit queue of `s`, upgraded to PQ at `t`. -/
private def UpgradesForm (config : Config) (checks : SignatureChecks)
    (s t : ForkedBeaconState preset) (electra : .pectra ≤ s.fork) : Prop :=
  ∃ targetElectra : .pectra ≤ t.fork,
    t.state.earliestConsolidationEpoch targetElectra =
        s.state.earliestConsolidationEpoch electra ∧
      t.state.consolidationBalanceToConsume targetElectra =
        s.state.consolidationBalanceToConsume electra ∧
      ExitsLowered (getCurrentEpoch s.state).toNat s.state t.state ∧
      ((¬ (s.fork < .pq ∧ .pq ≤ t.fork) ∧
          t.state.earliestExitEpoch targetElectra = s.state.earliestExitEpoch electra ∧
          t.state.exitBalanceToConsume targetElectra = s.state.exitBalanceToConsume electra) ∨
        ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
          UpgradeLinks config checks s ⟨.hegota, pre⟩ ∧ upgradeDue config ⟨.hegota, pre⟩ = true ∧
          upgradeToPq config pre = .ok post ∧ t = ⟨.pq, post⟩ ∧
          pre.earliestExitEpoch (by decide) = s.state.earliestExitEpoch electra ∧
          pre.exitBalanceToConsume (by decide) = s.state.exitBalanceToConsume electra)

/-- An upgrade before Heze that carries both queues and the slot extends the upgrades after it. -/
private theorem UpgradesForm.cons {s t : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // s.fork < post.fork}}
    (due : upgradeDue config s = true) (nextOk : upgradeNext config checks s = .ok next)
    (electra : .pectra ≤ s.fork) (nextElectra : .pectra ≤ next.val.fork)
    (early : next.val.fork < .pq)
    (exitEpoch : next.val.state.earliestExitEpoch nextElectra = s.state.earliestExitEpoch electra)
    (exitBalance : next.val.state.exitBalanceToConsume nextElectra =
      s.state.exitBalanceToConsume electra)
    (consolidationEpoch : next.val.state.earliestConsolidationEpoch nextElectra =
      s.state.earliestConsolidationEpoch electra)
    (consolidationBalance : next.val.state.consolidationBalanceToConsume nextElectra =
      s.state.consolidationBalanceToConsume electra)
    (lowered : ExitsLowered (getCurrentEpoch s.state).toNat s.state next.val.state)
    (epoch : getCurrentEpoch next.val.state = getCurrentEpoch s.state)
    (rest : UpgradesForm config checks next.val t nextElectra) :
    UpgradesForm config checks s t electra := by
  obtain ⟨targetElectra, e, b, restLowered, cases⟩ := rest
  rw [epoch] at restLowered
  refine ⟨targetElectra, e.trans consolidationEpoch, b.trans consolidationBalance,
    lowered.trans restLowered, ?_⟩
  rcases cases with ⟨across, e', b'⟩ | ⟨pre, post, links, preDue, upgraded, rfl, e', b'⟩
  · refine .inl ⟨fun crossing => across ⟨early, crossing.2⟩, e'.trans exitEpoch,
      b'.trans exitBalance⟩
  · exact .inr ⟨pre, post, .link next due nextOk links, preDue, upgraded, rfl,
      e'.trans exitEpoch, b'.trans exitBalance⟩

/-- From Electra, the upgrades of a slot have their form. -/
private theorem upgrades_crossing {s t : ForkedBeaconState preset}
    (electra : .pectra ≤ s.fork) (ok : processUpgrades config checks s = .ok t) :
    UpgradesForm config checks s t electra := by
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have nextElectra := Nat.le_trans electra (Nat.le_of_lt next.property)
    have epoch : getCurrentEpoch next.val.state = getCurrentEpoch s.state := by
      simp only [getCurrentEpoch, (upgradeFrame_upgradeNext nextOk).slot]
    obtain ⟨fork, state⟩ := s
    change Fork.pectra ≤ fork at electra
    have forkCases : fork = .pectra ∨ fork = .fusaka ∨ fork = .glamsterdam ∨
        fork = .hegota := by
      cases fork <;> simp_all (config := { decide := true })
      all_goals cases nextOk
    have link := nextOk
    rcases forkCases with rfl | rfl | rfl | rfl
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, upgraded, rfl⟩ := nextOk
      have data := (upgradeToFulu_spec upgraded).1
      simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
      obtain ⟨_, _, rfl⟩ := upgraded
      exact UpgradesForm.cons due link electra nextElectra (show Fork.fusaka < .pq by decide)
        rfl rfl rfl rfl (ExitsLowered.of_data _ data) epoch (ih _ nextElectra rest)
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, upgraded, rfl⟩ := nextOk
      have data := (upgradeToGloas_spec upgraded).1
      unfold upgradeToGloas at upgraded
      obtain ⟨root, -, rest'⟩ := bind_ok_iff.mp upgraded
      obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest'
      obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
      exact UpgradesForm.cons due link electra nextElectra (show Fork.glamsterdam < .pq by decide)
        rfl rfl rfl rfl (ExitsLowered.of_data _ data) epoch (ih _ nextElectra rest)
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, upgraded, rfl⟩ := nextOk
      obtain rfl := upgradeToHeze_ok_iff.mp upgraded
      exact UpgradesForm.cons due link electra nextElectra (show Fork.hegota < .pq by decide)
        rfl rfl rfl rfl (ExitsLowered.of_data _ (upgradeHezeFields_lists _).1) epoch
        (ih _ nextElectra rest)
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨post, upgraded, rfl⟩ := nextOk
      obtain rfl := processUpgrades_eq_of_pq (show Fork.pq ≤ .pq by decide) rest
      obtain ⟨e, b⟩ := upgradeToPq_consolidationQueue upgraded
      exact ⟨show Fork.pectra ≤ .pq by decide, e, b, upgradeToPq_exitsLowered upgraded,
        .inr ⟨state, post, .refl _, due, upgraded, rfl, rfl, rfl⟩⟩
  | case2 s notDue =>
    cases ok
    exact ⟨electra, rfl, rfl, ExitsLowered.of_data _ rfl,
      .inl ⟨fun crossing => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le crossing.1 crossing.2), rfl,
        rfl⟩⟩

/-- Each charge is matched to its call, or its exit is at most a bound. -/
private def ChargesCovered (charges : List DepartureCharge)
    (calls : List (IndexedDepartureCall preset config)) (bound : Nat) : Prop :=
  ∀ charge ∈ charges,
    (∃ called ∈ calls, called.index = some charge.index ∧
      called.call.epoch.toNat = charge.epoch ∧ called.call.amount.toNat = charge.amount) ∨
    charge.epoch ≤ bound

private theorem ChargesCovered.mono {charges : List DepartureCharge}
    {calls more : List (IndexedDepartureCall preset config)} {bound later : Nat}
    (covered : ChargesCovered charges calls bound) (sub : calls ⊆ more) (le : bound ≤ later) :
    ChargesCovered charges more later := by
  intro charge member
  rcases covered charge member with ⟨called, present, paired⟩ | low
  · exact .inl ⟨called, sub present, paired⟩
  · exact .inr (low.trans le)

/-- A step that starts before PQ charges no handover. -/
private theorem handoverCharges_of_lt {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (early : x.fork < .pq) : step.handoverCharges = [] := by
  unfold Step.handoverCharges
  exact dite_eq_right_of_eq_false (eq_false (Nat.not_le_of_lt early))

/-- Before PQ, a step's calls give its PQ form, with every departure matched. -/
private theorem seatStep_of_lt {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (targetElectra : .pectra ≤ y.fork) (targetEarly : y.fork < .pq) (cap exitCap : Nat)
    (indexable : x.state.RegistryIndexable)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config x.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config x.state = .ok rate → rate.toNat ≤ cap) :
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  obtain ⟨exits, consolidations, -, covered, exitTrace, consolidationTrace, exitBelow,
    consolidationBelow, -⟩ :=
    step_indexedTrace_sites_cap step electra indexable targetElectra targetEarly cap exitCap
      exitRates (fun site member _ rate computed => by
        obtain ⟨u, w, found, contained, -, same⟩ :=
          consolidationSite_rate_beforePq (Run.nil.snoc step) site
            (by simpa [Run.consolidationSites] using member)
        cases contained with
        | last => exact rates rate (same rate computed)
        | earlier member => cases member)
  refine ⟨exits, consolidations, fun charge member =>
    .inl (covered.step_charges step charge member), ?_, exitTrace, consolidationTrace,
    exitBelow, consolidationBelow⟩
  rw [handoverCharges_of_lt step (Nat.lt_of_le_of_lt step.chainStep.fork_le targetEarly)]
  intro _ member
  cases member

/-- A slot from before PQ: its exits have their calls, which trace the exit queue.

The trace ends at the advanced state, which keeps the consolidation queue.

Its upgrades have their form. -/
private theorem slot_lt_form {x y : ForkedBeaconState preset}
    {advanced : BeaconState preset x.fork} (electra : .pectra ≤ x.fork) (early : x.fork < .pq)
    (advancedOk : advanceSlot config checks x.state = .ok advanced)
    (upgraded : processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y)
    (step : Step config checks x y) (exitCap : Nat)
    (indexable : x.state.RegistryIndexable)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config x.state = .ok rate → rate.toNat ≤ exitCap) :
    ∃ calls : List (IndexedDepartureCall preset config),
      ChargesCovered step.departureCharges calls (getCurrentEpoch y.state).toNat ∧
      (∀ called ∈ calls, called.call.rate.toNat ≤ exitCap) ∧
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (calls.map (·.call))
        (advanced.earliestExitEpoch electra) (advanced.exitBalanceToConsume electra) ∧
      advanced.earliestConsolidationEpoch electra = x.state.earliestConsolidationEpoch electra ∧
      advanced.consolidationBalanceToConsume electra =
        x.state.consolidationBalanceToConsume electra ∧
      UpgradesForm config checks ⟨x.fork, advanced⟩ y electra := by
  obtain ⟨calls, -, trace, covered, rates, -⟩ :=
    slot_indexedTrace electra early indexable exitCap exitRates advancedOk
  have consolidationFrame := slot_consolidationFrame electra early advancedOk
  have form := upgrades_crossing (s := ⟨x.fork, advanced⟩) electra upgraded
  obtain ⟨-, -, -, lowered, -⟩ := id form
  have epoch : getCurrentEpoch y.state = getCurrentEpoch advanced := by
    simp only [getCurrentEpoch, processUpgrades_slot upgraded]
  have grows := (registryLifecycle_advanceSlot_atFork advancedOk).size_le
  have epochField := congrArg Prod.fst consolidationFrame
  have balanceField := congrArg (fun q => q.2.1) consolidationFrame
  refine ⟨calls, ?_, rates, trace, epochField, balanceField, form⟩
  intro charge member
  obtain ⟨⟨old, i⟩, before, produced⟩ := List.mem_filterMap.mp member
  have found : x.state.validators.data[i]? = some old := by
    simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using before
  dsimp only at produced
  split at produced
  · cases produced
  · rename_i next after
    split at produced
    · rename_i assigned
      have conditions : old.exitEpoch = FAR_FUTURE_EPOCH ∧
          next.exitEpoch ≠ FAR_FUTURE_EPOCH := by simpa using assigned
      cases Option.some.inj produced
      have inside : i < advanced.validators.data.size :=
        Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 grows
      have middleFound : advanced.validators.data[i]? = some advanced.validators.data[i] := by
        simp [inside]
      obtain ⟨w, last, kept⟩ := lowered.validators i _ middleFound
      obtain rfl : w = next := Option.some.inj (last.symm.trans after)
      rcases kept with same | low
      · have pending : advanced.validators.data[i].exitEpoch ≠ FAR_FUTURE_EPOCH :=
          same ▸ conditions.2
        obtain ⟨called, present, index, callEpoch, amount⟩ :=
          covered i old _ found middleFound conditions.1 pending
        exact .inl ⟨called, present, index,
          by rw [callEpoch, ← same], congrArg UInt64.toNat amount⟩
      · exact .inr (by rw [epoch]; exact low)
    · cases produced

/-- A slot from before PQ whose upgrades stay before PQ gives its PQ form. -/
private theorem seatStep_slot_lt {x y : ForkedBeaconState preset}
    {advanced : BeaconState preset x.fork} (electra : .pectra ≤ x.fork) (early : x.fork < .pq)
    (across : ¬ (x.fork < .pq ∧ .pq ≤ y.fork))
    (advancedOk : advanceSlot config checks x.state = .ok advanced)
    (upgraded : processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y)
    (step : Step config checks x y) (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    (indexable : x.state.RegistryIndexable)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config x.state = .ok rate → rate.toNat ≤ exitCap) :
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  obtain ⟨calls, covered, rates, trace, epochField, balanceField, _, e₂, b₂, -, cases⟩ :=
    slot_lt_form electra early advancedOk upgraded step exitCap indexable exitRates
  rcases cases with ⟨-, e₁, b₁⟩ | ⟨_, _, _, _, _, rfl, -⟩
  · refine ⟨calls, [], ?_, ?_, ?_, ?_, rates, by simp⟩
    · exact covered.mono (fun _ member => List.mem_append_left _ member) (Nat.le_refl _)
    · rw [handoverCharges_of_lt step early]
      intro _ member
      cases member
    · rw [e₁, b₁]
      exact trace
    · rw [e₂, b₂]
      change DepartureQueueTrace _ _ [] (advanced.earliestConsolidationEpoch electra)
        (advanced.consolidationBalanceToConsume electra)
      rw [epochField, balanceField]
      exact .nil _ _
  · exact absurd ⟨early, Nat.le_refl _⟩ across

/-- A step that crosses to PQ: its exits have their calls, which trace the exit queue.

The trace ends at the Heze state that it upgrades.

Its upgrade to PQ carries the consolidation queue. -/
private def CrossStep (exitCap : Nat) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork) : Prop :=
  ∃ exits : List (IndexedDepartureCall preset config),
    ChargesCovered step.departureCharges exits (getCurrentEpoch y.state).toNat ∧
    (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
    ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
      (∃ advanced, advanceSlot config checks x.state = .ok advanced ∧
        UpgradeLinks config checks ⟨x.fork, advanced⟩ ⟨.hegota, pre⟩ ∧
        upgradeDue config ⟨.hegota, pre⟩ = true ∧ upgradeToPq config pre = .ok post ∧
        y = ⟨.pq, post⟩) ∧
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (pre.earliestExitEpoch (by decide)) (pre.exitBalanceToConsume (by decide)) ∧
      post.earliestConsolidationEpoch (by decide) = x.state.earliestConsolidationEpoch electra ∧
      post.consolidationBalanceToConsume (by decide) =
        x.state.consolidationBalanceToConsume electra

/-- A step from before PQ to PQ is a slot, and gives its crossing form. -/
private theorem crossStep_of_step {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork) (early : x.fork < .pq)
    (crossing : .pq ≤ y.fork) (exitCap : Nat) (indexable : x.state.RegistryIndexable)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config x.state = .ok rate → rate.toNat ≤ exitCap) :
    CrossStep (config := config) exitCap step electra := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain ⟨calls, covered, rates, trace, epochField, balanceField, _, e₂, b₂, -, cases⟩ :=
      slot_lt_form electra early advancedOk upgraded (.slot ok) exitCap indexable exitRates
    rcases cases with ⟨across, -, -⟩ | ⟨pre, post, links, due, upgradedPq, rfl, e₁, b₁⟩
    · exact absurd ⟨early, crossing⟩ across
    · refine ⟨calls, covered, rates, pre, post,
        ⟨advanced, advancedOk, links, due, upgradedPq, rfl⟩, ?_, ?_, ?_⟩
      · rw [e₁, b₁]
        exact trace
      · exact e₂.trans epochField
      · exact b₂.trans balanceField
  | block engine signed due ok =>
    exact absurd (Nat.lt_of_lt_of_le early crossing) (Nat.lt_irrefl _)

/-- The PQ epoch case, as `SeatEpoch` proves it. -/
private def EpochSeats (config : Config) (checks : SignatureChecks) (fork : Fork)
    (pq : .pq ≤ fork) : Prop :=
  ∀ {s t : BeaconState preset fork}, s.RegistryIndexable → RecordsWellFormed config s pq →
    processEpoch config checks s = .ok t →
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      PqCoverage (getCurrentEpoch s).toNat s t (exits ++ consolidations) ∧
      HandoverCover (effectiveAtIndex s) s t consolidations ∧
      DepartureQueueTrace (s.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (s.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
        (t.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (t.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      DepartureQueueTrace (s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (s.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (consolidations.map (·.call))
        (t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (t.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      (∀ called ∈ exits, exitChurnLimit config s = .ok called.call.rate) ∧
      (∀ called ∈ consolidations, getConsolidationChurnLimit config s = .ok called.call.rate)

/-- A slot at PQ gives its PQ form from the PQ epoch case.

The caching of the slot and the slot increment keep the registry, the records and both queues. -/
private theorem seatStep_slot_pq {x y : ForkedBeaconState preset}
    {advanced : BeaconState preset x.fork} (pq : .pq ≤ x.fork)
    (epochCase : EpochSeats (preset := preset) config checks x.fork pq)
    (advancedOk : advanceSlot config checks x.state = .ok advanced)
    (upgraded : processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y)
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    (indexable : x.state.RegistryIndexable) (wellFormed : RecordsWellFormed config x.state pq)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config x.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config x.state = .ok rate → rate.toNat ≤ cap) :
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochs : (getCurrentEpoch x.state).toNat ≤
      (getCurrentEpoch (run.result (config := config) (checks := checks))).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
  obtain ⟨_, epoched⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · rw [cachedEq] at epoched
    have cachedIndexable : (writes.apply x.state).RegistryIndexable := indexable
    have cachedFormed : RecordsWellFormed config (writes.apply x.state) pq :=
      ⟨wellFormed.unique, wellFormed.inRegistry, wellFormed.activated, wellFormed.counted⟩
    obtain ⟨exits, consolidations, covered, handed, exitTrace, consolidationTrace,
      exitCalls, consolidationCalls⟩ := epochCase cachedIndexable cachedFormed epoched
    apply seatStep_of_covers step electra targetElectra cap exitCap (exits := exits)
      (consolidations := consolidations)
    · exact covered.mono epochs (fun _ member => member)
    · exact handed
    · exact exitTrace
    · exact consolidationTrace
    · intro called member
      exact exitRates _ (exitCalls called member)
    · intro called member
      exact rates _ (consolidationCalls called member)
  · have kept : run.epoched = writes.apply x.state := same.trans cachedEq
    apply seatStep_of_covers step electra targetElectra cap exitCap (exits := [])
      (consolidations := [])
    · intro i old next before after _ assigned
      change ({ run.epoched with slot := run.next } : BeaconState preset x.fork).validators.data[i]?
        = some next at after
      simp only [kept] at after
      rw [before] at after
      cases after
      contradiction
    · apply HandoverCover.of_records
      intro sPq tPq v
      simp only [kept, getAttesterRecord?]
    · simp only [kept]
      exact .nil _ _
    · simp only [kept]
      exact .nil _ _
    · simp
    · simp

/-- A block at PQ gives its PQ form: its exits have their calls, and it keeps the records. -/
private theorem seatStep_block_pq {fork : Fork} {before after : BeaconState preset fork}
    (pq : .pq ≤ fork) (engine : ExecutionEngine preset fork)
    (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, before⟩ = false)
    (ok : applySignedBlock config checks engine before signed true = .ok after)
    (electra : .pectra ≤ fork) (cap exitCap : Nat)
    (indexable : before.RegistryIndexable)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config before = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config before = .ok rate → rate.toNat ≤ cap) :
    SeatStep (config := config) (x := ⟨fork, before⟩) (y := ⟨fork, after⟩) exitCap cap
      (.block engine signed due ok) electra electra := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  obtain ⟨exits, consolidations, covered, handed, exitTrace, consolidationTrace,
    exitCalls, consolidationCalls⟩ := block_seats_pq pq indexable run.processedOk
  exact seatStep_of_covers _ electra electra cap exitCap
    (PqCoverage.of_coverage covered _) handed exitTrace consolidationTrace
    (fun called member => exitRates _ (exitCalls called member))
    (fun called member => rates _ (consolidationCalls called member))

/-- Every step from Electra that does not cross to PQ gives its PQ form.

From PQ the epoch case is `SeatEpoch`'s, which reads well-formed attester records. -/
private theorem seatStep_of_step {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat) (caps : CapOrder preset)
    (across : ¬ (x.fork < .pq ∧ .pq ≤ y.fork))
    (indexable : x.state.RegistryIndexable)
    (wellFormed : ∀ pq : .pq ≤ x.fork, RecordsWellFormed config x.state pq)
    (exitRates : ∀ rate : Gwei, exitChurnLimit config x.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config x.state = .ok rate → rate.toNat ≤ cap) :
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  by_cases pq : .pq ≤ x.fork
  · cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      exact seatStep_slot_pq pq
        (fun indexable wellFormed ok => epoch_seats_pq pq caps indexable wellFormed ok)
        advancedOk upgraded _ electra targetElectra cap exitCap indexable (wellFormed pq)
        exitRates rates
    | block engine signed due ok =>
      exact seatStep_block_pq pq engine signed due ok electra cap exitCap indexable exitRates
        rates
  · have early := Nat.lt_of_not_le pq
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      exact seatStep_slot_lt electra early across advancedOk upgraded _ targetElectra cap
        exitCap indexable exitRates
    | block engine signed due ok =>
      exact seatStep_of_lt _ electra targetElectra early cap exitCap indexable exitRates rates

/-- A run's upgrade to PQ is also one of a longer run. -/
private theorem pqUpgrade_snoc {x middle last : ForkedBeaconState preset}
    {tail : Run config checks x middle} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgrade : tail.PqUpgrade pre post)
    (step : Step config checks middle last) : (tail.snoc step).PqUpgrade pre post := by
  obtain ⟨u, w, found, contained, rest⟩ := upgrade
  exact ⟨u, w, found, .earlier contained step, rest⟩

/-- The trace of a run, from the form of each of its steps. -/
private theorem run_seats_of_steps {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (cap exitCap : Nat)
    (steps : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ (uElectra : .pectra ≤ u.fork) (wElectra : .pectra ≤ w.fork),
        (¬ (u.fork < .pq ∧ .pq ≤ w.fork) →
          SeatStep (config := config) exitCap cap step uElectra wElectra) ∧
        (u.fork < .pq → .pq ≤ w.fork → CrossStep (config := config) exitCap step uElectra)) :
    ∃ before after consolidations : List (IndexedDepartureCall preset config),
      ChargesCovered tail.departureCharges (before ++ after ++ consolidations)
        (getCurrentEpoch y.state).toNat ∧
      (∀ handover ∈ tail.handoverCharges, ∃ called ∈ consolidations,
        called.index = some handover.index ∧ called.call.epoch.toNat = handover.epoch ∧
          handover.amount ≤ called.call.amount.toNat ∧
          ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), tail.Contains step ∧
            ∃ j : ValidatorIndex, called.call.amount.toNat ≤
              max (effectiveAtIndex u.state j).toNat (capMaxAt preset u.fork).toNat) ∧
      ((¬ (x.fork < .pq ∧ .pq ≤ y.fork) ∧ after = [] ∧
          DepartureQueueTrace (x.state.earliestExitEpoch electra)
            (x.state.exitBalanceToConsume electra) (before.map (·.call))
            (y.state.earliestExitEpoch
              (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
            (y.state.exitBalanceToConsume
              (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))) ∨
        (x.fork < .pq ∧ .pq ≤ y.fork ∧
          ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
            tail.PqUpgrade pre post ∧
            DepartureQueueTrace (x.state.earliestExitEpoch electra)
              (x.state.exitBalanceToConsume electra) (before.map (·.call))
              (pre.earliestExitEpoch (by decide)) (pre.exitBalanceToConsume (by decide)) ∧
            computeActivationExitEpoch preset (getCurrentEpoch pre) =
              .ok (post.earliestExitEpoch (by decide)) ∧
            getExitChurnLimit config post = .ok (post.exitBalanceToConsume (by decide)) ∧
            DepartureQueueTrace (post.earliestExitEpoch (by decide))
              (post.exitBalanceToConsume (by decide)) (after.map (·.call))
              (y.state.earliestExitEpoch
                (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
              (y.state.exitBalanceToConsume
                (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))))) ∧
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
        (y.state.consolidationBalanceToConsume
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))) ∧
      (∀ called ∈ before ++ after, called.call.rate.toNat ≤ exitCap) ∧
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) := by
  induction tail with
  | nil =>
    refine ⟨[], [], [], by simp [ChargesCovered, Run.departureCharges],
      by simp [Run.handoverCharges],
      .inl ⟨fun crossing => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le crossing.1 crossing.2), rfl,
        .nil _ _⟩, .nil _ _, by simp, by simp⟩
  | @snoc middle last pre step ih =>
    have middleLe := fork_le_of_chainSteps pre.chainSteps
    have middleElectra := Nat.le_trans electra middleLe
    have lastElectra := Nat.le_trans middleElectra step.chainStep.fork_le
    obtain ⟨before, after, consolidations, matched, handovers, exitPart, consolidationTrace,
      exitRates, consolidationRates⟩ :=
      ih (fun step' contained => steps step' (.earlier contained step))
    have later := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have forms := steps step (.last pre step) middleElectra lastElectra
    by_cases cross : middle.fork < .pq ∧ .pq ≤ last.fork
    · obtain ⟨exits, covered, stepRates, preState, post,
        ⟨advanced, advancedOk, links, due, upgraded, rfl⟩, exitTrace, epochField,
        balanceField⟩ := forms.2 cross.1 cross.2
      rcases exitPart with ⟨-, rfl, beforeTrace⟩ | ⟨-, crossed, -⟩
      · obtain ⟨_, _, firstOk, postEarliest, churn, -⟩ := upgradeToPq_departureQueues upgraded
        refine ⟨before ++ exits, [], consolidations, ?_, ?_,
          .inr ⟨Nat.lt_of_le_of_lt middleLe cross.1,
          Nat.le_refl _, preState, post,
          ⟨_, _, step, .last pre step, advanced, advancedOk, links, due, upgraded, rfl⟩,
          by simpa only [List.map_append] using beforeTrace.append exitTrace,
          by rw [postEarliest]; exact firstOk, churn, .nil _ _⟩, ?_, ?_, consolidationRates⟩
        · intro charge member
          rcases List.mem_append.mp member with earlier | latest
          · refine (matched.mono ?_ later) charge earlier
            intro a present
            simp only [List.mem_append, List.append_nil] at present ⊢
            rcases present with present | present <;> simp [present]
          · refine (covered.mono ?_ (Nat.le_refl _)) charge latest
            intro a present
            simp [present]
        · intro handover member
          rcases List.mem_append.mp member with earlier | latest
          · obtain ⟨called, present, index, epoch, amount, u, w, found, contained, entrant⟩ :=
              handovers handover earlier
            exact ⟨called, present, index, epoch, amount, u, w, found,
              .earlier contained step, entrant⟩
          · rw [handoverCharges_of_lt _ cross.1] at latest
            cases latest
        · have trace := consolidationTrace
          rw [← epochField, ← balanceField] at trace
          exact trace
        · intro called member
          simp only [List.append_nil, List.mem_append] at member
          rcases member with present | present
          · exact exitRates called (by simpa using present)
          · exact stepRates called present
      · exact absurd (Nat.lt_of_lt_of_le cross.1 crossed) (Nat.lt_irrefl _)
    · obtain ⟨exits, stepConsolidations, covered, stepHandovers, exitTrace,
        stepConsolidationTrace, stepRates, stepConsolidationRates⟩ := forms.1 cross
      have handed : ∀ handover ∈ (pre.snoc step).handoverCharges,
          ∃ called ∈ consolidations ++ stepConsolidations,
            called.index = some handover.index ∧ called.call.epoch.toNat = handover.epoch ∧
            handover.amount ≤ called.call.amount.toNat ∧
            ∃ (u w : ForkedBeaconState preset) (step' : Step config checks u w),
              (pre.snoc step).Contains step' ∧ ∃ j : ValidatorIndex, called.call.amount.toNat ≤
                max (effectiveAtIndex u.state j).toNat (capMaxAt preset u.fork).toNat := by
        intro handover member
        rcases List.mem_append.mp member with earlier | latest
        · obtain ⟨called, present, index, epoch, amount, u, w, found, contained, entrant⟩ :=
            handovers handover earlier
          exact ⟨called, List.mem_append_left _ present, index, epoch, amount, u, w, found,
            .earlier contained step, entrant⟩
        · obtain ⟨called, present, index, epoch, amount, entrant⟩ := stepHandovers handover latest
          exact ⟨called, List.mem_append_right _ present, index, epoch, amount, _, _, step,
            .last pre step, entrant⟩
      have coverage : ∀ more : List (IndexedDepartureCall preset config),
          before ++ after ++ consolidations ⊆ more → exits ++ stepConsolidations ⊆ more →
          ChargesCovered (pre.snoc step).departureCharges more
            (getCurrentEpoch last.state).toNat := by
        intro more one two charge member
        rcases List.mem_append.mp member with earlier | latest
        · exact (matched.mono one later) charge earlier
        · exact (ChargesCovered.mono covered two (Nat.le_refl _)) charge latest
      have consolidated : DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
          (x.state.consolidationBalanceToConsume electra)
          ((consolidations ++ stepConsolidations).map (·.call))
          (last.state.earliestConsolidationEpoch lastElectra)
          (last.state.consolidationBalanceToConsume lastElectra) := by
        simpa only [List.map_append] using consolidationTrace.append stepConsolidationTrace
      have consolidationRates' : ∀ called ∈ consolidations ++ stepConsolidations,
          called.call.rate.toNat ≤ cap := fun called member =>
        (List.mem_append.mp member).elim (consolidationRates called)
          (stepConsolidationRates called)
      rcases exitPart with ⟨across, rfl, beforeTrace⟩ |
        ⟨xEarly, crossed, preState, post, upgrade, beforeTrace, firstOk, churn, afterTrace⟩
      · refine ⟨before ++ exits, [], consolidations ++ stepConsolidations,
          coverage _ ?_ ?_, handed, .inl ⟨?_, rfl, ?_⟩, consolidated, ?_, consolidationRates'⟩
        · intro a present
          simp only [List.mem_append, List.append_nil] at present ⊢
          rcases present with present | present <;> simp [present]
        · intro a present
          simp only [List.mem_append, List.append_nil] at present ⊢
          rcases present with present | present <;> simp [present]
        · intro whole
          by_cases middleEarly : middle.fork < .pq
          · exact cross ⟨middleEarly, whole.2⟩
          · exact across ⟨whole.1, Nat.le_of_not_lt middleEarly⟩
        · simpa only [List.map_append] using beforeTrace.append exitTrace
        · intro called member
          simp only [List.append_nil, List.mem_append] at member
          rcases member with present | present
          · exact exitRates called (by simpa using present)
          · exact stepRates called present
      · refine ⟨before, after ++ exits, consolidations ++ stepConsolidations,
          coverage _ ?_ ?_, handed, .inr ⟨xEarly, Nat.le_trans crossed step.chainStep.fork_le,
            preState, post, pqUpgrade_snoc upgrade step, beforeTrace, firstOk, churn,
            by simpa only [List.map_append] using afterTrace.append exitTrace⟩,
          consolidated, ?_, consolidationRates'⟩
        · intro a present
          simp only [List.mem_append] at present ⊢
          rcases present with (present | present) | present <;> simp [present]
        · intro a present
          simp only [List.mem_append] at present ⊢
          rcases present with present | present <;> simp [present]
        · intro called member
          simp only [List.mem_append] at member
          rcases member with present | present | present
          · exact exitRates called (List.mem_append_left _ present)
          · exact exitRates called (List.mem_append_right _ present)
          · exact stepRates called present

/-- The departure calls of a run from Electra, at every fork, with the seat bookings of PQ.

A departure is matched to its call, or its exit is at most the current epoch of `y`.

From PQ the upgrade, the unseated entrants and the created-exited deposits write such exits.

A handover is matched to its replacer's booking, which is at least the holder's effective balance.

The booking is at most the entrant's effective balance at a step input or that fork's top cap.

The PQ upgrade restarts the exit queue (940d380f8).

If the run stays on one side of it, the exit calls trace the exit queue from `x` to `y`.

If the run crosses it, one of its slots upgrades a Heze state `pre` to a PQ state `post`.

That is `Run.PqUpgrade`.

The exit calls before the upgrade, the crossing slot's included, trace the queue from `x` to `pre`.

The calls after it trace the restarted queue of `post` to `y`.

The other calls trace the consolidation queue from `x` to `y`, which the upgrade carries.

Each step from PQ starts with well-formed attester records. -/
theorem Run.departureCallTraces_seats {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (caps : CapOrder preset)
    (cap exitCap : Nat)
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimit config u.state = .ok rate → rate.toNat ≤ exitCap)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap)
    (records : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ pq : .pq ≤ u.fork, RecordsWellFormed config u.state pq) :
    ∃ before after consolidations : List (IndexedDepartureCall preset config),
      (∀ charge ∈ tail.departureCharges,
        (∃ called ∈ before ++ after ++ consolidations, called.index = some charge.index ∧
          called.call.epoch.toNat = charge.epoch ∧ called.call.amount.toNat = charge.amount) ∨
        charge.epoch ≤ (getCurrentEpoch y.state).toNat) ∧
      (∀ handover ∈ tail.handoverCharges, ∃ called ∈ consolidations,
        called.index = some handover.index ∧ called.call.epoch.toNat = handover.epoch ∧
          handover.amount ≤ called.call.amount.toNat ∧
          ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), tail.Contains step ∧
            ∃ j : ValidatorIndex, called.call.amount.toNat ≤
              max (effectiveAtIndex u.state j).toNat (capMaxAt preset u.fork).toNat) ∧
      ((¬ (x.fork < .pq ∧ .pq ≤ y.fork) ∧ after = [] ∧
          DepartureQueueTrace (x.state.earliestExitEpoch electra)
            (x.state.exitBalanceToConsume electra) (before.map (·.call))
            (y.state.earliestExitEpoch
              (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
            (y.state.exitBalanceToConsume
              (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))) ∨
        (x.fork < .pq ∧ .pq ≤ y.fork ∧
          ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
            tail.PqUpgrade pre post ∧
            DepartureQueueTrace (x.state.earliestExitEpoch electra)
              (x.state.exitBalanceToConsume electra) (before.map (·.call))
              (pre.earliestExitEpoch (by decide)) (pre.exitBalanceToConsume (by decide)) ∧
            computeActivationExitEpoch preset (getCurrentEpoch pre) =
              .ok (post.earliestExitEpoch (by decide)) ∧
            getExitChurnLimit config post = .ok (post.exitBalanceToConsume (by decide)) ∧
            DepartureQueueTrace (post.earliestExitEpoch (by decide))
              (post.exitBalanceToConsume (by decide)) (after.map (·.call))
              (y.state.earliestExitEpoch
                (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
              (y.state.exitBalanceToConsume
                (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))))) ∧
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
        (y.state.consolidationBalanceToConsume
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))) ∧
      (∀ called ∈ before ++ after, called.call.rate.toNat ≤ exitCap) ∧
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) :=
  run_seats_of_steps tail electra cap exitCap fun step contained uElectra wElectra =>
    ⟨fun across => seatStep_of_step step uElectra wElectra cap exitCap caps across
        (indexable step contained) (records step contained) (exitRates step contained)
        (rates step contained uElectra),
      fun early crossing => crossStep_of_step step uElectra early crossing exitCap
        (indexable step contained) (exitRates step contained)⟩

end EthLib.Consensus.DirectSafety
