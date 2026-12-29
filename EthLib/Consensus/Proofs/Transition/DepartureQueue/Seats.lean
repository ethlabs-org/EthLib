module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatCover
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
import all EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.SeatBlock
import EthLib.Consensus.Proofs.Transition.IzarConsolidations

/-!
# The PQ trace of the departure queues

A run's departures are each matched to a call of the queues, or to an exit outside the queue.

The upgrade to Izar writes that exit: the Izar fork epoch, at most the epoch of the run's output.

The consolidation queue is traced from the start of the run to its end, through that upgrade.

The upgrade carries it.

A run that crosses the upgrade has two exit traces.

The first runs from the start of the run to the Heze state that the run upgrades.

The second runs from the upgraded state to the end of the run.

The upgrade carries the exit queue, so the second trace starts where the first ends.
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

/-- An upgrade chain does not lower the fork. -/
private theorem UpgradeLinks.fork_le {s t : ForkedBeaconState preset}
    (links : UpgradeLinks config checks s t) : s.fork ≤ t.fork := by
  induction links with
  | refl => exact Nat.le_refl _
  | link next _ _ _ ih => exact Nat.le_trans (Nat.le_of_lt next.property) ih

/-- The run upgrades the Heze state `pre` to the upgraded state `post` at one of its slots.

The slot advances its input, and its upgrade chain reaches `pre`, whose upgrade to Izar is due.

The upgraded state has the tag `.pq`, and no upgrade follows it, so it is the output of the slot. -/
def _root_.EthLib.Consensus.Run.IzarUpgrade {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (pre : BeaconState preset .hegota) (post : BeaconState preset .pq) : Prop :=
  ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), tail.Contains step ∧
    ∃ advanced, advanceSlot config checks u.state = .ok advanced ∧
      UpgradeLinks config checks ⟨u.fork, advanced⟩ ⟨.hegota, pre⟩ ∧
      upgradeDue config ⟨.hegota, pre⟩ = true ∧ upgradeToIzar1880 config pre = .ok post ∧
      UpgradeLinks config checks ⟨.pq, post⟩ w

/-- Each validator keeps its exit, or gets the Izar fork epoch as its exit, at most a bound. -/
private structure ExitsLowered {f h : Fork} (bound : Nat) (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop where
  size_le : s.validators.data.size ≤ t.validators.data.size
  validators : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧
      (w.exitEpoch = v.exitEpoch ∨
        (w.exitEpoch.toNat ≤ bound ∧ w.exitEpoch = config.IZAR_FORK_EPOCH))

private theorem ExitsLowered.of_data {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (bound : Nat) (same : t.validators.data = s.validators.data) :
    ExitsLowered (config := config) bound s t :=
  ⟨Nat.le_of_eq (by rw [same]), fun _ v found => ⟨v, by rw [same]; exact found, .inl rfl⟩⟩

private theorem ExitsLowered.trans {f g h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h} {bound : Nat}
    (one : ExitsLowered (config := config) bound s t)
    (two : ExitsLowered (config := config) bound t u) :
    ExitsLowered (config := config) bound s u :=
  ⟨Nat.le_trans one.size_le two.size_le, fun i v found => by
    obtain ⟨m, middle, first⟩ := one.validators i v found
    obtain ⟨w, last, second⟩ := two.validators i m middle
    refine ⟨w, last, ?_⟩
    rcases second with same | low
    · rcases first with same' | low'
      · exact .inl (same.trans same')
      · exact .inr (by rw [same]; exact low')
    · exact .inr low⟩

/-- The upgrade to Izar, due at the Izar fork epoch, keeps each exit or lowers it to that epoch.

A legacy validator with no exit, or a later one, exits at that epoch. -/
private theorem upgradeToIzar_exitsLowered {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    (due : getCurrentEpoch pre = config.IZAR_FORK_EPOCH) :
    ExitsLowered (config := config) (getCurrentEpoch pre).toNat pre post := by
  obtain ⟨-, size, dates⟩ := upgradeToIzar1880_validators ok
  refine ⟨Nat.le_of_eq size.symm, fun i v found => ?_⟩
  have inside : i < post.validators.data.size := by
    rw [size]
    exact (Array.getElem?_eq_some_iff.mp found).1
  have read := Array.getElem?_eq_getElem inside
  obtain ⟨-, -, -, exit, -⟩ := dates i v _ found read
  refine ⟨_, read, ?_⟩
  have atEpoch : ∀ e : Epoch, e = v.exitEpoch ∨ e = getCurrentEpoch pre →
      e = v.exitEpoch ∨ (e.toNat ≤ (getCurrentEpoch pre).toNat ∧ e = config.IZAR_FORK_EPOCH) :=
    fun e cases => cases.imp_right fun same => ⟨by rw [same], same.trans due⟩
  refine atEpoch _ ?_
  rw [exit]
  split
  · unfold legacyValidatorExit
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    split
    · exact .inr rfl
    · exact Std.MinEqOr.min_eq_or v.exitEpoch (getCurrentEpoch pre)
  · exact .inl rfl

/-- The upgrade to Izar carries both departure queues. -/
private theorem upgradeToIzar_queues {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
      post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) =
        pre.earliestConsolidationEpoch (by decide) := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, -, _, -, _, -, first, firstOk, moved, movedOk, _, -, _, -, _, -, updated, updatedOk,
    sets, setsOk, _, -, _, -, rfl⟩ := ok
  -- The consolidations of the upgrade move only balances.
  have movedEq : moved = { first with balances := moved.balances } := by
    simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at movedOk
    obtain ⟨_, -, folded⟩ := movedOk
    refine foldlM_ok_invariant (fun s => s = { first with balances := s.balances }) ?_ rfl folded
    rintro s ⟨source, target⟩ t held step
    simp only [bind_ok_iff] at step
    obtain ⟨_, -, _, -, step⟩ := step
    split at step
    · simp only [applyConsolidation, bind_ok_iff] at step
      obtain ⟨_, -, _, -, _, -, _, -, _, lowered, raised⟩ := step
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      have swap : ∀ balances, { s with balances } = { first with balances } := fun _ => by rw [held]
      exact swap _
    · cases step
      exact held
  rw [upgradeAttestingSets_frame setsOk, processEffectiveBalanceUpdates_frame updatedOk, movedEq]
  unfold IzarUpgrade.initial at firstOk
  dsimp only at firstOk
  split at firstOk
  · cases firstOk
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases firstOk

/-- From Izar no upgrade follows, so the registry, the slot and both queues stay. -/
private theorem upgrades_keep_of_izar {fork : Fork} {a : BeaconState preset fork}
    -- The Izar rules apply at this fork.
    {t : ForkedBeaconState preset} (izar : .pq ≤ fork) (electra : .pectra ≤ fork)
    (ok : processUpgrades config checks ⟨fork, a⟩ = .ok t) :
    UpgradeLinks config checks ⟨fork, a⟩ t ∧ ∃ targetElectra : .pectra ≤ t.fork,
      t.state.validators.data = a.validators.data ∧ t.state.slot = a.slot ∧
      t.state.earliestExitEpoch targetElectra = a.earliestExitEpoch electra ∧
      t.state.exitBalanceToConsume targetElectra = a.exitBalanceToConsume electra ∧
      t.state.earliestConsolidationEpoch targetElectra = a.earliestConsolidationEpoch electra ∧
      t.state.consolidationBalanceToConsume targetElectra =
        a.consolidationBalanceToConsume electra := by
  rw [processUpgrades] at ok
  split at ok
  · obtain ⟨next, nextOk, -⟩ := bind_ok_iff.mp ok
    -- Neither tag from Izar has a next upgrade.
    cases fork <;> first
      | exact absurd izar (by decide)
      | cases nextOk
  · cases ok
    exact ⟨.refl _, electra, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The upgrades of a slot from `s` reach `t`.

They carry the consolidation queue, and keep or lower each exit to the epoch of `s`.

The upgrades fall into one of two cases.

Either they do not reach Izar from before it, and carry the exit queue.

Or their chain reaches a Heze state `pre` with the exit queue of `s`.

Then it upgrades `pre` to the upgraded state `post`, and carries the exit queue of `post` to `t`. -/
private def UpgradesForm (config : Config) (checks : SignatureChecks)
    (s t : ForkedBeaconState preset) (electra : .pectra ≤ s.fork) : Prop :=
  ∃ targetElectra : .pectra ≤ t.fork,
    t.state.earliestConsolidationEpoch targetElectra =
        s.state.earliestConsolidationEpoch electra ∧
      t.state.consolidationBalanceToConsume targetElectra =
        s.state.consolidationBalanceToConsume electra ∧
      ExitsLowered (config := config) (getCurrentEpoch s.state).toNat s.state t.state ∧
      ((¬ (s.fork < .pq ∧ .pq ≤ t.fork) ∧
          t.state.earliestExitEpoch targetElectra = s.state.earliestExitEpoch electra ∧
          t.state.exitBalanceToConsume targetElectra = s.state.exitBalanceToConsume electra) ∨
        ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
          UpgradeLinks config checks s ⟨.hegota, pre⟩ ∧ upgradeDue config ⟨.hegota, pre⟩ = true ∧
          upgradeToIzar1880 config pre = .ok post ∧ UpgradeLinks config checks ⟨.pq, post⟩ t ∧
          pre.earliestExitEpoch (by decide) = s.state.earliestExitEpoch electra ∧
          pre.exitBalanceToConsume (by decide) = s.state.exitBalanceToConsume electra ∧
          t.state.earliestExitEpoch targetElectra = post.earliestExitEpoch (by decide) ∧
          t.state.exitBalanceToConsume targetElectra = post.exitBalanceToConsume (by decide))

/-- An upgrade before Izar that carries both queues and the slot extends the upgrades after it. -/
private theorem UpgradesForm.cons {s t : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // s.fork < post.fork}}
    (due : upgradeDue config s = true) (nextOk : upgradeNext config checks s = .ok next)
    (electra : .pectra ≤ s.fork) (nextElectra : .pectra ≤ next.val.fork)
    -- The fork precedes the switch to Izar.
    (early : next.val.fork < .pq)
    (exitEpoch : next.val.state.earliestExitEpoch nextElectra = s.state.earliestExitEpoch electra)
    (exitBalance : next.val.state.exitBalanceToConsume nextElectra =
      s.state.exitBalanceToConsume electra)
    (consolidationEpoch : next.val.state.earliestConsolidationEpoch nextElectra =
      s.state.earliestConsolidationEpoch electra)
    (consolidationBalance : next.val.state.consolidationBalanceToConsume nextElectra =
      s.state.consolidationBalanceToConsume electra)
    (lowered : ExitsLowered (config := config) (getCurrentEpoch s.state).toNat s.state
      next.val.state)
    (epoch : getCurrentEpoch next.val.state = getCurrentEpoch s.state)
    (rest : UpgradesForm config checks next.val t nextElectra) :
    UpgradesForm config checks s t electra := by
  obtain ⟨targetElectra, e, b, restLowered, cases⟩ := rest
  rw [epoch] at restLowered
  refine ⟨targetElectra, e.trans consolidationEpoch, b.trans consolidationBalance,
    lowered.trans restLowered, ?_⟩
  rcases cases with ⟨across, e', b'⟩ | ⟨pre, post, links, preDue, upgraded, after, e', b', te, tb⟩
  · refine .inl ⟨fun crossing => across ⟨early, crossing.2⟩, e'.trans exitEpoch,
      b'.trans exitBalance⟩
  · exact .inr ⟨pre, post, .link next due nextOk links, preDue, upgraded, after,
      e'.trans exitEpoch, b'.trans exitBalance, te, tb⟩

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
        fork = .hegota ∨ fork = .pq := by
      cases fork <;> simp_all (config := { decide := true })
      all_goals cases nextOk
    have link := nextOk
    rcases forkCases with rfl | rfl | rfl | rfl | rfl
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
      exact UpgradesForm.cons due link electra nextElectra
        (show Fork.glamsterdam < .pq by decide)
        rfl rfl rfl rfl (ExitsLowered.of_data _ data) epoch (ih _ nextElectra rest)
    · simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨_, upgraded, rfl⟩ := nextOk
      obtain rfl := upgradeToHeze_ok_iff.mp upgraded
      exact UpgradesForm.cons due link electra nextElectra (show Fork.hegota < .pq by decide)
        rfl rfl rfl rfl (ExitsLowered.of_data _ (upgradeHezeFields_lists _).1) epoch
        (ih _ nextElectra rest)
    · -- The upgrade to Izar rewrites the registry, and no upgrade follows it.
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨post, upgraded, rfl⟩ := nextOk
      obtain ⟨postBalance, postEarliest, postConsolidationBalance, postConsolidationEpoch⟩ :=
        upgradeToIzar_queues upgraded
      obtain ⟨links, targetElectra, validators, slot, te, tb, tce, tcb⟩ :=
        upgrades_keep_of_izar (by decide) (by decide) rest
      have lowered := upgradeToIzar_exitsLowered upgraded (upgradeDue_izar_epoch due)
      refine ⟨targetElectra, tce.trans postConsolidationEpoch,
        tcb.trans postConsolidationBalance, lowered.trans ?_,
        .inr ⟨state, post, .refl _, due, upgraded, links, rfl, rfl, te, tb⟩⟩
      exact ExitsLowered.of_data _ validators
    · -- From Izar no upgrade follows.
      obtain ⟨-, targetElectra, validators, slot, te, tb, tce, tcb⟩ :=
        upgrades_keep_of_izar (config := config) (checks := checks) (a := state) (Nat.le_refl _)
          electra
          (by rw [processUpgrades]; simp only [due, ↓reduceIte]; exact ok)
      exact ⟨targetElectra, tce, tcb, ExitsLowered.of_data _ validators,
        .inl ⟨fun crossing => absurd crossing.1 (by dsimp only; decide), te, tb⟩⟩
  | case2 s notDue =>
    cases ok
    exact ⟨electra, rfl, rfl, ExitsLowered.of_data _ rfl,
      .inl ⟨fun crossing => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le crossing.1 crossing.2), rfl,
        rfl⟩⟩

/-- Each charge is matched to its call, or its exit is the Izar fork epoch, at most a bound. -/
private def ChargesCovered (charges : List DepartureCharge)
    (calls : List (IndexedDepartureCall preset config)) (bound : Nat) : Prop :=
  ∀ charge ∈ charges,
    (∃ called ∈ calls, called.index = some charge.index ∧
      called.call.epoch.toNat = charge.epoch ∧ called.call.amount.toNat = charge.amount) ∨
    (charge.epoch ≤ bound ∧ charge.epoch = config.IZAR_FORK_EPOCH.toNat)

private theorem ChargesCovered.mono {charges : List DepartureCharge}
    {calls more : List (IndexedDepartureCall preset config)} {bound later : Nat}
    (covered : ChargesCovered charges calls bound) (sub : calls ⊆ more) (le : bound ≤ later) :
    ChargesCovered charges more later := by
  intro charge member
  rcases covered charge member with ⟨called, present, paired⟩ | ⟨low, fork⟩
  · exact .inl ⟨called, sub present, paired⟩
  · exact .inr ⟨low.trans le, fork⟩

/-- Before Izar, a block step's calls give its seat form, with every departure matched. -/
private theorem seatStep_of_lt {x y : ForkedBeaconState preset}
    -- The step goes from `x` to `y`, and `x` is from Electra.
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    -- The state `y` is from Electra and before Izar.
    (targetElectra : .pectra ≤ y.fork) (targetEarly : y.fork < .pq) (cap exitCap : Nat)
    -- Each registry position of `x` fits a 64-bit index.
    (indexable : x.state.RegistryIndexable)
    -- The exit churn limit of `x` is at most `exitCap` when it computes.
    (exitRates : ∀ rate : Gwei,
      exitChurnLimitAtFork config x.state = .ok rate → rate.toNat ≤ exitCap)
    -- The consolidation churn limit of `x` is at most `cap` when it computes.
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config x.state = .ok rate → rate.toNat ≤ cap) :
    -- The step has its seat form: calls for its departures, which trace both queues.
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  obtain ⟨exits, consolidations, -, covered, exitTrace, consolidationTrace, exitBelow,
    consolidationBelow, -⟩ :=
    step_indexedTrace_sites_cap step electra indexable targetElectra targetEarly cap exitCap
      exitRates (fun site member _ rate computed => by
        obtain ⟨u, w, found, contained, -, same⟩ :=
          consolidationSite_rate_any_fork (Run.nil.snoc step) site
            (by simpa [Run.consolidationSites] using member)
        cases contained with
        | last => exact rates rate (same rate computed)
        | earlier member => cases member)
  exact seatStep_of_covers step electra targetElectra cap exitCap
    (PqCoverage.of_coverage covered _) exitTrace consolidationTrace exitBelow consolidationBelow

/-- A slot from before Izar.

Its exits have their calls, which trace the exit queue to the advanced state.

It keeps the consolidation queue.

Its upgrades have their form. -/
private theorem slot_lt_form {x y : ForkedBeaconState preset}
    -- The state `x` is from Electra and before Izar.
    {advanced : BeaconState preset x.fork} (electra : .pectra ≤ x.fork) (early : x.fork < .pq)
    -- The advance of `x` by one slot gives `advanced`.
    (advancedOk : advanceSlot config checks x.state = .ok advanced)
    -- The upgrades due at that slot take `advanced` to `y`.
    (upgraded : processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y)
    -- The step goes from `x` to `y`.
    (step : Step config checks x y) (exitCap : Nat)
    -- Each registry position of `x` fits a 64-bit index.
    (indexable : x.state.RegistryIndexable)
    -- The exit churn limit of `x` is at most `exitCap` when it computes.
    (exitRates : ∀ rate : Gwei,
      exitChurnLimitAtFork config x.state = .ok rate → rate.toNat ≤ exitCap) :
    -- There are exit calls with the properties below.
    ∃ calls : List (IndexedDepartureCall preset config),
      -- Each departure has its call, or exits at the Izar fork epoch, at most the epoch of `y`.
      ChargesCovered step.departureCharges calls (getCurrentEpoch y.state).toNat ∧
      -- Each call has a rate of at most `exitCap`.
      (∀ called ∈ calls, called.call.rate.toNat ≤ exitCap) ∧
      -- The calls trace the exit queue from `x` to `advanced`.
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (calls.map (·.call))
        (advanced.earliestExitEpoch electra) (advanced.exitBalanceToConsume electra) ∧
      -- The advance keeps the epoch of the consolidation queue.
      advanced.earliestConsolidationEpoch electra = x.state.earliestConsolidationEpoch electra ∧
      -- It keeps the balance to consume of the consolidation queue.
      advanced.consolidationBalanceToConsume electra =
        x.state.consolidationBalanceToConsume electra ∧
      -- The upgrades from `advanced` to `y` have their form.
      UpgradesForm config checks ⟨x.fork, advanced⟩ y electra := by
  obtain ⟨calls, -, trace, covered, rates, -⟩ :=
    slot_indexedTrace electra early indexable exitCap exitRates
      advancedOk
  have consolidationFrame :=
    slot_consolidationFrame electra early advancedOk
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
      · exact .inr ⟨by rw [epoch]; exact low.1, congrArg UInt64.toNat low.2⟩
    · cases produced

/-- A slot from before Izar whose upgrades stay before Izar gives its seat form. -/
private theorem seatStep_slot_lt {x y : ForkedBeaconState preset}
    -- The state `x` is from Electra and before Izar.
    {advanced : BeaconState preset x.fork} (electra : .pectra ≤ x.fork) (early : x.fork < .pq)
    -- The slot does not cross from before Izar to Izar or later.
    (across : ¬ (x.fork < .pq ∧ .pq ≤ y.fork))
    -- The advance of `x` by one slot gives `advanced`.
    (advancedOk : advanceSlot config checks x.state = .ok advanced)
    -- The upgrades due at that slot take `advanced` to `y`.
    (upgraded : processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y)
    -- The step goes from `x` to `y`, and `y` is from Electra.
    (step : Step config checks x y) (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    -- Each registry position of `x` fits a 64-bit index.
    (indexable : x.state.RegistryIndexable)
    -- The exit churn limit of `x` is at most `exitCap` when it computes.
    (exitRates : ∀ rate : Gwei,
      exitChurnLimitAtFork config x.state = .ok rate → rate.toNat ≤ exitCap) :
    -- The step has its seat form: calls for its departures, which trace both queues.
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  obtain ⟨calls, covered, rates, trace, epochField, balanceField, _, e₂, b₂, -, cases⟩ :=
    slot_lt_form electra early advancedOk upgraded step exitCap indexable exitRates
  rcases cases with ⟨-, e₁, b₁⟩ | ⟨_, _, _, _, _, links, -⟩
  · refine ⟨calls, [], ?_, ?_, ?_, rates, by simp⟩
    · exact covered.mono (fun _ member => List.mem_append_left _ member) (Nat.le_refl _)
    · rw [e₁, b₁]
      exact trace
    · rw [e₂, b₂]
      change DepartureQueueTrace _ _ [] (advanced.earliestConsolidationEpoch electra)
        (advanced.consolidationBalanceToConsume electra)
      rw [epochField, balanceField]
      exact .nil _ _
  · exact absurd ⟨early, Nat.le_trans (by decide : Fork.pq ≤ .pq) links.fork_le⟩ across

/-- A step that crosses to Izar.

Its exits have their calls, which trace the exit queue to the Heze state that it upgrades.

The upgrade to Izar carries both queues. -/
private def CrossStep (exitCap : Nat) {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork) : Prop :=
  ∃ exits : List (IndexedDepartureCall preset config),
    ChargesCovered step.departureCharges exits (getCurrentEpoch y.state).toNat ∧
    (∀ called ∈ exits, called.call.rate.toNat ≤ exitCap) ∧
    ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq)
      (targetElectra : .pectra ≤ y.fork),
      (∃ advanced, advanceSlot config checks x.state = .ok advanced ∧
        UpgradeLinks config checks ⟨x.fork, advanced⟩ ⟨.hegota, pre⟩ ∧
        upgradeDue config ⟨.hegota, pre⟩ = true ∧ upgradeToIzar1880 config pre = .ok post ∧
        UpgradeLinks config checks ⟨.pq, post⟩ y) ∧
      DepartureQueueTrace (x.state.earliestExitEpoch electra)
        (x.state.exitBalanceToConsume electra) (exits.map (·.call))
        (pre.earliestExitEpoch (by decide)) (pre.exitBalanceToConsume (by decide)) ∧
      y.state.earliestExitEpoch targetElectra = post.earliestExitEpoch (by decide) ∧
      y.state.exitBalanceToConsume targetElectra = post.exitBalanceToConsume (by decide) ∧
      y.state.earliestConsolidationEpoch targetElectra =
        x.state.earliestConsolidationEpoch electra ∧
      y.state.consolidationBalanceToConsume targetElectra =
        x.state.consolidationBalanceToConsume electra

/-- A step from before Izar to Izar or later is a slot, and gives its crossing form. -/
private theorem crossStep_of_step {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (electra : .pectra ≤ x.fork) (early : x.fork < .pq)
    (crossing : .pq ≤ y.fork) (exitCap : Nat) (indexable : x.state.RegistryIndexable)
    (exitRates : ∀ rate : Gwei,
      exitChurnLimitAtFork config x.state = .ok rate → rate.toNat ≤ exitCap) :
    CrossStep (config := config) exitCap step electra := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    obtain ⟨calls, covered, rates, trace, epochField, balanceField, targetElectra, e₂, b₂, -,
      cases⟩ :=
      slot_lt_form electra early advancedOk upgraded (.slot ok) exitCap indexable exitRates
    rcases cases with ⟨across, -, -⟩ |
      ⟨pre, post, links, due, upgradedIzar, after, e₁, b₁, te, tb⟩
    · exact absurd ⟨early, crossing⟩ across
    · refine ⟨calls, covered, rates, pre, post, targetElectra,
        ⟨advanced, advancedOk, links, due, upgradedIzar, after⟩, ?_, te, tb, ?_, ?_⟩
      · rw [e₁, b₁]
        exact trace
      · exact e₂.trans epochField
      · exact b₂.trans balanceField
  | block engine signed due ok =>
    exact absurd (Nat.lt_of_lt_of_le early crossing) (Nat.lt_irrefl _)

/-- The epoch case from Izar: its departures have their calls, which trace both queues. -/
private def EpochSeats (config : Config) (checks : SignatureChecks) (fork : Fork)
    (pq : .pq ≤ fork) : Prop :=
  ∀ {s t : BeaconState preset fork}, s.RegistryIndexable →
    processEpoch config checks s = .ok t →
    ∃ exits consolidations : List (IndexedDepartureCall preset config),
      PqCoverage (getCurrentEpoch s).toNat s t (exits ++ consolidations) ∧
      DepartureQueueTrace (s.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (s.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
        (t.earliestExitEpoch (Nat.le_trans (by decide) pq))
        (t.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      DepartureQueueTrace (s.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (s.consolidationBalanceToConsume (Nat.le_trans (by decide) pq))
        (consolidations.map (·.call))
        (t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        (t.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
      (∀ called ∈ exits, exitChurnLimitAtFork config s = .ok called.call.rate) ∧
      (∀ called ∈ consolidations, getConsolidationChurnLimit config s = .ok called.call.rate)

/-- The epoch case from Izar holds: an epoch calls only the exit queue (`epoch_departures`). -/
private theorem epochSeats_pq {fork : Fork} (pq : .pq ≤ fork) :
    EpochSeats (preset := preset) config checks fork pq := by
  intro s t indexable ok
  obtain ⟨calls, covered, trace, epoch, balance, rates⟩ :=
    epoch_departures (Nat.le_trans (by decide) pq) indexable ok
  refine ⟨calls, [], ?_, trace, ?_, rates, by simp⟩
  · exact (PqCoverage.of_coverage covered _).mono (Nat.le_refl _)
      (fun _ member => List.mem_append_left _ member)
  · rw [epoch, balance]
    exact .nil _ _

/-- A slot from Izar gives its seat form from the epoch case.

The caching of the slot and the slot increment keep the registry and both queues.

No upgrade follows. -/
private theorem seatStep_slot_pq {x y : ForkedBeaconState preset}
    -- The state `x` is from Izar.
    {advanced : BeaconState preset x.fork} (pq : .pq ≤ x.fork)
    -- The advance of `x` by one slot gives `advanced`.
    (advancedOk : advanceSlot config checks x.state = .ok advanced)
    -- The upgrades due at that slot take `advanced` to `y`.
    (upgraded : processUpgrades config checks ⟨x.fork, advanced⟩ = .ok y)
    -- The step goes from `x` to `y`, and `x` is from Electra.
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    -- The state `y` is from Electra.
    (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    -- Each registry position of `x` fits a 64-bit index.
    (indexable : x.state.RegistryIndexable)
    -- The exit churn limit of `x` is at most `exitCap` when it computes.
    (exitRates : ∀ rate : Gwei,
      exitChurnLimitAtFork config x.state = .ok rate → rate.toNat ≤ exitCap)
    -- The consolidation churn limit of `x` is at most `cap` when it computes.
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config x.state = .ok rate → rate.toNat ≤ cap) :
    -- The step has its seat form: calls for its departures, which trace both queues.
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  obtain ⟨-, te, validators, slot, ee, eb, ce, cb⟩ := upgrades_keep_of_izar pq electra upgraded
  have epochY : getCurrentEpoch y.state = getCurrentEpoch advanced := by
    simp only [getCurrentEpoch, slot]
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochs : (getCurrentEpoch x.state).toNat ≤
      (getCurrentEpoch (run.result (config := config) (checks := checks))).toNat :=
    UInt64.le_iff_toNat_le.mp
      (epochY ▸ currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
  obtain ⟨_, epoched⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [cachedEq] at epoched
    have cachedIndexable : (writes.apply x.state).RegistryIndexable := indexable
    obtain ⟨exits, consolidations, covered, exitTrace, consolidationTrace,
      exitCalls, consolidationCalls⟩ := epochSeats_pq pq cachedIndexable epoched
    apply seatStep_of_covers step electra targetElectra cap exitCap (exits := exits)
      (consolidations := consolidations)
    · intro i old next before after unset assigned
      rw [validators] at after
      rcases (covered.mono epochs (fun _ member => member)) i old next before after unset
          assigned with paired | ⟨low, atFork⟩
      · exact .inl paired
      · exact .inr ⟨by rw [epochY]; exact low, atFork⟩
    · rw [ee, eb]
      exact exitTrace
    · rw [ce, cb]
      exact consolidationTrace
    · intro called member
      exact exitRates _ (exitCalls called member)
    · intro called member
      exact rates _ (consolidationCalls called member)
  · have kept : run.epoched = writes.apply x.state := same.trans cachedEq
    apply seatStep_of_covers step electra targetElectra cap exitCap (exits := [])
      (consolidations := [])
    · intro i old next before after _ assigned
      rw [validators] at after
      change ({ run.epoched with slot := run.next } : BeaconState preset x.fork).validators.data[i]?
        = some next at after
      simp only [kept] at after
      rw [before] at after
      cases after
      contradiction
    · rw [ee, eb]
      simp only [kept]
      exact .nil _ _
    · rw [ce, cb]
      simp only [kept]
      exact .nil _ _
    · simp
    · simp

/-- A block from Izar gives its seat form: its exits have their calls. -/
private theorem seatStep_block_pq {fork : Fork} {before after : BeaconState preset fork}
    -- The fork is Izar or later.
    (pq : .pq ≤ fork) (engine : ExecutionEngine preset fork)
    -- No upgrade is due at `before`.
    (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, before⟩ = false)
    -- The signed block takes `before` to `after`.
    (ok : applySignedBlock config checks engine before signed true = .ok after)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) (cap exitCap : Nat)
    -- Each registry position of `before` fits a 64-bit index.
    (indexable : before.RegistryIndexable)
    -- The exit churn limit of `before` is at most `exitCap` when it computes.
    (exitRates : ∀ rate : Gwei,
      exitChurnLimitAtFork config before = .ok rate → rate.toNat ≤ exitCap)
    -- The consolidation churn limit of `before` is at most `cap` when it computes.
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config before = .ok rate → rate.toNat ≤ cap) :
    -- The block step has its seat form: calls for its departures, which trace both queues.
    SeatStep (config := config) (x := ⟨fork, before⟩) (y := ⟨fork, after⟩) exitCap cap
      (.block engine signed due ok) electra electra := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  obtain ⟨exits, consolidations, covered, exitTrace, consolidationTrace,
    exitCalls, consolidationCalls⟩ := block_seats_pq pq indexable run.processedOk
  exact seatStep_of_covers _ electra electra cap exitCap
    (PqCoverage.of_coverage covered _) exitTrace consolidationTrace
    (fun called member => exitRates _ (exitCalls called member))
    (fun called member => rates _ (consolidationCalls called member))

/-- Every step from Electra that does not cross to Izar gives its seat form. -/
private theorem seatStep_of_step {x y : ForkedBeaconState preset}
    -- The step goes from `x` to `y`, and `x` is from Electra.
    (step : Step config checks x y) (electra : .pectra ≤ x.fork)
    -- The state `y` is from Electra.
    (targetElectra : .pectra ≤ y.fork) (cap exitCap : Nat)
    -- The step does not cross from before Izar to Izar or later.
    (across : ¬ (x.fork < .pq ∧ .pq ≤ y.fork))
    -- Each registry position of `x` fits a 64-bit index.
    (indexable : x.state.RegistryIndexable)
    -- The exit churn limit of `x` is at most `exitCap` when it computes.
    (exitRates : ∀ rate : Gwei,
      exitChurnLimitAtFork config x.state = .ok rate → rate.toNat ≤ exitCap)
    -- The consolidation churn limit of `x` is at most `cap` when it computes.
    (rates : ∀ rate : Gwei,
      getConsolidationChurnLimit config x.state = .ok rate → rate.toNat ≤ cap) :
    -- The step has its seat form: calls for its departures, which trace both queues.
    SeatStep (config := config) exitCap cap step electra targetElectra := by
  by_cases pq : .pq ≤ x.fork
  · cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      exact seatStep_slot_pq pq advancedOk upgraded _ electra targetElectra cap exitCap
        indexable exitRates rates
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

/-- A run's upgrade to Izar is also one of a longer run. -/
private theorem izarUpgrade_snoc {x middle last : ForkedBeaconState preset}
    {tail : Run config checks x middle} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (upgrade : tail.IzarUpgrade pre post)
    (step : Step config checks middle last) : (tail.snoc step).IzarUpgrade pre post := by
  obtain ⟨u, w, found, contained, rest⟩ := upgrade
  exact ⟨u, w, found, .earlier contained step, rest⟩

/-- The trace of a run, from the form of each of its steps. -/
private theorem run_seats_of_steps {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (cap exitCap : Nat)
    (steps : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ (uElectra : .pectra ≤ u.fork) (wElectra : .pectra ≤ w.fork),
        -- Separate the step that crosses into Izar.
        (¬ (u.fork < .pq ∧ .pq ≤ w.fork) →
          SeatStep (config := config) exitCap cap step uElectra wElectra) ∧
        -- Separate the step that crosses into Izar.
        (u.fork < .pq → .pq ≤ w.fork → CrossStep (config := config) exitCap step uElectra)) :
    ∃ before after consolidations : List (IndexedDepartureCall preset config),
      ChargesCovered tail.departureCharges (before ++ after ++ consolidations)
        (getCurrentEpoch y.state).toNat ∧
      -- Separate the step that crosses into Izar.
      ((¬ (x.fork < .pq ∧ .pq ≤ y.fork) ∧ after = [] ∧
          DepartureQueueTrace (x.state.earliestExitEpoch electra)
            (x.state.exitBalanceToConsume electra) (before.map (·.call))
            (y.state.earliestExitEpoch
              (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
            (y.state.exitBalanceToConsume
              (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))) ∨
        -- Separate the step that crosses into Izar.
        (x.fork < .pq ∧ .pq ≤ y.fork ∧
          ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
            tail.IzarUpgrade pre post ∧
            DepartureQueueTrace (x.state.earliestExitEpoch electra)
              (x.state.exitBalanceToConsume electra) (before.map (·.call))
              (pre.earliestExitEpoch (by decide)) (pre.exitBalanceToConsume (by decide)) ∧
            post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
            post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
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
      .inl ⟨fun crossing => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le crossing.1 crossing.2), rfl,
        .nil _ _⟩, .nil _ _, by simp, by simp⟩
  | @snoc middle last pre step ih =>
    have middleLe := fork_le_of_chainSteps pre.chainSteps
    have middleElectra := Nat.le_trans electra middleLe
    have lastElectra := Nat.le_trans middleElectra step.chainStep.fork_le
    obtain ⟨before, after, consolidations, matched, exitPart, consolidationTrace, exitRates,
      consolidationRates⟩ := ih (fun step' contained => steps step' (.earlier contained step))
    have later := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have forms := steps step (.last pre step) middleElectra lastElectra
    by_cases cross : middle.fork < .pq ∧ .pq ≤ last.fork
    · obtain ⟨exits, covered, stepRates, preState, post, targetElectra,
        ⟨advanced, advancedOk, links, due, upgraded, after⟩, exitTrace, te, tb, epochField,
        balanceField⟩ := forms.2 cross.1 cross.2
      rcases exitPart with ⟨-, rfl, beforeTrace⟩ | ⟨-, crossed, -⟩
      · obtain ⟨postBalance, postEarliest, -, -⟩ := upgradeToIzar_queues upgraded
        have afterTrace : DepartureQueueTrace (post.earliestExitEpoch (by decide))
            (post.exitBalanceToConsume (by decide)) (([] : List (IndexedDepartureCall preset
              config)).map (·.call)) (last.state.earliestExitEpoch targetElectra)
            (last.state.exitBalanceToConsume targetElectra) := by
          rw [te, tb]
          exact .nil _ _
        refine ⟨before ++ exits, [], consolidations, ?_, .inr ⟨Nat.lt_of_le_of_lt middleLe cross.1,
          cross.2, preState, post,
          ⟨_, _, step, .last pre step, advanced, advancedOk, links, due, upgraded, after⟩,
          by simpa only [List.map_append] using beforeTrace.append exitTrace,
          postEarliest, postBalance, afterTrace⟩, ?_, ?_, consolidationRates⟩
        · intro charge member
          rcases List.mem_append.mp member with earlier | latest
          · refine (matched.mono ?_ later) charge earlier
            intro a present
            simp only [List.mem_append, List.append_nil] at present ⊢
            rcases present with present | present <;> simp [present]
          · refine (covered.mono ?_ (Nat.le_refl _)) charge latest
            intro a present
            simp [present]
        · have trace := consolidationTrace
          rw [← epochField, ← balanceField] at trace
          exact trace
        · intro called member
          simp only [List.append_nil, List.mem_append] at member
          rcases member with present | present
          · exact exitRates called (by simpa using present)
          · exact stepRates called present
      · exact absurd (Nat.lt_of_lt_of_le cross.1 crossed) (Nat.lt_irrefl _)
    · obtain ⟨exits, stepConsolidations, covered, exitTrace, stepConsolidationTrace,
        stepRates, stepConsolidationRates⟩ := forms.1 cross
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
          coverage _ ?_ ?_, .inl ⟨?_, rfl, ?_⟩, consolidated, ?_, consolidationRates'⟩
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
          coverage _ ?_ ?_, .inr ⟨xEarly, Nat.le_trans crossed step.chainStep.fork_le,
            preState, post, izarUpgrade_snoc upgrade step, beforeTrace, firstOk, churn,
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

/-- The departure calls of a run from Electra, at every fork, with each unmatched exit named.

A departure is matched to its call, or the upgrade to Izar lowered its exit to the Izar fork epoch.

That epoch is at most the current epoch of `y`.

A created-exited deposit from Izar adds a validator, and charges no departure.

If the run does not cross the Izar upgrade, the exit calls trace the exit queue from `x` to `y`.

If the run crosses it, it upgrades a Heze state `pre` to `post` (`Run.IzarUpgrade`).

The exit calls before the upgrade, those of the crossing slot included, trace the queue to `pre`.

The calls after it trace the queue from `post` to `y`.

The upgrade to Izar carries the exit queue of `pre` to `post`.

The other calls trace the consolidation queue from `x` to `y`, which the upgrade carries. -/
theorem Run.departureCallTraces_seatsLowered {x y : ForkedBeaconState preset}
    -- The run goes from `x` to `y`, and `x` is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (cap exitCap : Nat)
    -- At the start of each step, each registry position fits a 64-bit index.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- At the start of each step, the exit churn limit is at most `exitCap` when it computes.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, the consolidation churn limit there is at most `cap` when it computes.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- There are exit calls before and after the upgrade, and consolidation calls.
    ∃ before after consolidations : List (IndexedDepartureCall preset config),
      -- Each departure of the run is one of two kinds.
      (∀ charge ∈ tail.departureCharges,
        -- It has a call with its index, its epoch and its amount.
        (∃ called ∈ before ++ after ++ consolidations, called.index = some charge.index ∧
          called.call.epoch.toNat = charge.epoch ∧ called.call.amount.toNat = charge.amount) ∨
        -- Or it exits at the Izar fork epoch, which is at most the current epoch of `y`.
        (charge.epoch ≤ (getCurrentEpoch y.state).toNat ∧
          charge.epoch = config.IZAR_FORK_EPOCH.toNat)) ∧
      -- Either the run does not cross from before Izar to Izar or later.
      ((¬ (x.fork < .pq ∧ .pq ≤ y.fork) ∧
          -- Then no call is after the upgrade.
          after = [] ∧
          -- The exit calls trace the exit queue from `x` to `y`.
          DepartureQueueTrace (x.state.earliestExitEpoch electra)
            (x.state.exitBalanceToConsume electra) (before.map (·.call))
            (y.state.earliestExitEpoch
              (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
            (y.state.exitBalanceToConsume
              (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))) ∨
        -- Or the run crosses from before Izar to Izar or later.
        (x.fork < .pq ∧ .pq ≤ y.fork ∧
          -- Then it upgrades a Heze state `pre` to `post`.
          ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
            tail.IzarUpgrade pre post ∧
            -- The calls before the upgrade trace the exit queue from `x` to `pre`.
            DepartureQueueTrace (x.state.earliestExitEpoch electra)
              (x.state.exitBalanceToConsume electra) (before.map (·.call))
              (pre.earliestExitEpoch (by decide)) (pre.exitBalanceToConsume (by decide)) ∧
            -- The upgrade keeps the epoch of the exit queue.
            post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
            -- It keeps the balance to consume of the exit queue.
            post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
            -- The calls after the upgrade trace the exit queue from `post` to `y`.
            DepartureQueueTrace (post.earliestExitEpoch (by decide))
              (post.exitBalanceToConsume (by decide)) (after.map (·.call))
              (y.state.earliestExitEpoch
                (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
              (y.state.exitBalanceToConsume
                (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))))) ∧
      -- The consolidation calls trace the consolidation queue from `x` to `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
        (y.state.consolidationBalanceToConsume
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))) ∧
      -- Each exit call has a rate of at most `exitCap`.
      (∀ called ∈ before ++ after, called.call.rate.toNat ≤ exitCap) ∧
      -- Each consolidation call has a rate of at most `cap`.
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) :=
  run_seats_of_steps tail electra cap exitCap fun step contained uElectra wElectra =>
    ⟨fun across => seatStep_of_step step uElectra wElectra cap exitCap across
        (indexable step contained) (exitRates step contained) (rates step contained uElectra),
      fun early crossing => crossStep_of_step step uElectra early crossing exitCap
        (indexable step contained) (exitRates step contained)⟩

/-- The departure calls of a run from Electra, at every fork.

A departure is matched to its call, or its exit is at most the current epoch of `y`.

`Run.departureCallTraces_seatsLowered` names that exit.

The upgrade lowered it to the Izar fork epoch.

If the run does not cross the Izar upgrade, the exit calls trace the exit queue from `x` to `y`.

If the run crosses it, it upgrades a Heze state `pre` to `post` (`Run.IzarUpgrade`).

The exit calls before the upgrade, those of the crossing slot included, trace the queue to `pre`.

The calls after it trace the queue from `post` to `y`.

The upgrade to Izar carries the exit queue of `pre` to `post`.

The other calls trace the consolidation queue from `x` to `y`, which the upgrade carries. -/
theorem Run.departureCallTraces_seats {x y : ForkedBeaconState preset}
    -- The run goes from `x` to `y`, and `x` is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork) (cap exitCap : Nat)
    -- At the start of each step, each registry position fits a 64-bit index.
    (indexable : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → u.state.RegistryIndexable)
    -- At the start of each step, the exit churn limit is at most `exitCap` when it computes.
    (exitRates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config u.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, the consolidation churn limit there is at most `cap` when it computes.
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → .pectra ≤ u.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    -- There are exit calls before and after the upgrade, and consolidation calls.
    ∃ before after consolidations : List (IndexedDepartureCall preset config),
      -- Each departure of the run is one of two kinds.
      (∀ charge ∈ tail.departureCharges,
        -- It has a call with its index, its epoch and its amount.
        (∃ called ∈ before ++ after ++ consolidations, called.index = some charge.index ∧
          called.call.epoch.toNat = charge.epoch ∧ called.call.amount.toNat = charge.amount) ∨
        -- Or its exit is at most the current epoch of `y`.
        charge.epoch ≤ (getCurrentEpoch y.state).toNat) ∧
      -- Either the run does not cross from before Izar to Izar or later.
      ((¬ (x.fork < .pq ∧ .pq ≤ y.fork) ∧
          -- Then no call is after the upgrade.
          after = [] ∧
          -- The exit calls trace the exit queue from `x` to `y`.
          DepartureQueueTrace (x.state.earliestExitEpoch electra)
            (x.state.exitBalanceToConsume electra) (before.map (·.call))
            (y.state.earliestExitEpoch
              (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
            (y.state.exitBalanceToConsume
              (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))) ∨
        -- Or the run crosses from before Izar to Izar or later.
        (x.fork < .pq ∧ .pq ≤ y.fork ∧
          -- Then it upgrades a Heze state `pre` to `post`.
          ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
            tail.IzarUpgrade pre post ∧
            -- The calls before the upgrade trace the exit queue from `x` to `pre`.
            DepartureQueueTrace (x.state.earliestExitEpoch electra)
              (x.state.exitBalanceToConsume electra) (before.map (·.call))
              (pre.earliestExitEpoch (by decide)) (pre.exitBalanceToConsume (by decide)) ∧
            -- The upgrade keeps the epoch of the exit queue.
            post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
            -- It keeps the balance to consume of the exit queue.
            post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
            -- The calls after the upgrade trace the exit queue from `post` to `y`.
            DepartureQueueTrace (post.earliestExitEpoch (by decide))
              (post.exitBalanceToConsume (by decide)) (after.map (·.call))
              (y.state.earliestExitEpoch
                (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
              (y.state.exitBalanceToConsume
                (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))))) ∧
      -- The consolidation calls trace the consolidation queue from `x` to `y`.
      DepartureQueueTrace (x.state.earliestConsolidationEpoch electra)
        (x.state.consolidationBalanceToConsume electra) (consolidations.map (·.call))
        (y.state.earliestConsolidationEpoch
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)))
        (y.state.consolidationBalanceToConsume
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))) ∧
      -- Each exit call has a rate of at most `exitCap`.
      (∀ called ∈ before ++ after, called.call.rate.toNat ≤ exitCap) ∧
      -- Each consolidation call has a rate of at most `cap`.
      (∀ called ∈ consolidations, called.call.rate.toNat ≤ cap) := by
  obtain ⟨before, after, consolidations, covered, rest⟩ :=
    Run.departureCallTraces_seatsLowered tail electra cap exitCap indexable exitRates rates
  exact ⟨before, after, consolidations,
    fun charge member => (covered charge member).imp_right (·.1), rest⟩

end EthLib.Consensus.DirectSafety
