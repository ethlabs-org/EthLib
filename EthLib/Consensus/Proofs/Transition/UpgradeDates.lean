module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Seats
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Seats
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.RegistryKept
import EthLib.Consensus.Proofs.Transition.UpgradeExitsPq
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.UpgradeAttestingSets

/-!
# Proofs: when an exited validator can withdraw, across the upgrade to Izar

Before Izar, an unslashed validator can withdraw exactly the withdrawal delay after its exit.

The upgrade to Izar can move the dates of a legacy validator, whose XMSS key anyone can derive.

It reads the validator's own record in the Heze state that it upgrades.

It leaves the dates of a slashed validator, and of one withdrawable before the fork epoch.

Every later state of the run keeps the new dates, unless the validator is slashed.
-/

@[expose] public section

namespace EthLib.Consensus

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- No upgrade follows PQ, so an upgrade chain from it ends where it starts. -/
private theorem links_pq {post : BeaconState preset .pq} {w : ForkedBeaconState preset}
    (links : UpgradeLinks config checks ⟨.pq, post⟩ w) : w = ⟨.pq, post⟩ := by
  cases links with
  | refl => rfl
  | link next _ nextOk _ => cases nextOk

/-- An upgrade to Izar that succeeds is not at the last epoch.

It writes the attesting set of the next epoch too, so that epoch fits 64 bits. -/
private theorem upgradeToIzar1880_epoch_lt {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    (getCurrentEpoch pre).toNat + 1 < 2 ^ 64 := by
  obtain ⟨p, q, setsOk, -, eq⟩ := upgradeToIzar1880_attestingSets ok
  have drawn : q.slot = p.slot := congrArg (·.slot) (upgradeAttestingSets_frame setsOk)
  have last : post.slot = q.slot := congrArg (·.slot) eq
  have slot : p.slot = pre.slot :=
    drawn.symm.trans (last.symm.trans (upgradeFrame_upgradeToIzar1880 ok).slot)
  have next := upgradeAttestingSets_next setsOk
  simp only [getCurrentEpoch, slot] at next ⊢
  exact next

/-- **After the upgrade to Izar, the dates of a legacy validator come from its Heze record.**

Let `F` be the Izar fork epoch, and `U` the delay of an unregistered validator.

The exit is the earlier of the old exit and `F`.

The withdrawable epoch is `F + U` if the old exit was not assigned.

Otherwise it is the later of the old withdrawable epoch and `F + U`.

This is `initiate_legacy_validator_exits` in izar/fork.md. -/
theorem Run.dates_of_izarUpgrade {x y : ForkedBeaconState preset} {run : Run config checks x y}
    -- The run upgrades the Heze state `pre` to `post`.
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (upgrade : run.IzarUpgrade pre post)
    -- The validator at `i` is `old` before the upgrade, `new` after it and `v` in the last state.
    {i : Nat} {old new v : Validator} (before : pre.validators.data[i]? = some old)
    -- The upgrade keeps it at that index, and so does every later state.
    (after : post.validators.data[i]? = some new) (found : y.state.validators.data[i]? = some v)
    -- The upgrade gives it a derived key.
    (legacy : IzarUpgrade.legacy old new = true)
    -- It was not withdrawable before the fork epoch.
    (live : config.IZAR_FORK_EPOCH ≤ old.withdrawableEpoch)
    -- It is not slashed in the last state.
    (unslashed : v.slashed = false) :
    -- Its exit is the earlier of the old one and `F`.
    v.exitEpoch = min old.exitEpoch config.IZAR_FORK_EPOCH ∧
      -- It can withdraw at `F + U`, or later if its assigned exit had a later date.
      v.withdrawableEpoch =
        if old.exitEpoch = FAR_FUTURE_EPOCH then
          config.IZAR_FORK_EPOCH + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
        else max old.withdrawableEpoch
          (config.IZAR_FORK_EPOCH + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) := by
  obtain ⟨u, w, step, member, advanced, -, -, due, ok, links⟩ := upgrade
  have epoch : getCurrentEpoch pre = config.IZAR_FORK_EPOCH := upgradeDue_izar_epoch due
  obtain rfl := links_pq links
  obtain ⟨-, rest, -⟩ := Run.contains_split run step member
  have kept := rest.registryKept_of_sides (.inr (show Fork.izar ≤ .pq by decide))
  -- A slash stays, so the validator is not slashed before the upgrade either.
  have clean : new.slashed = false := by
    by_contra flag
    obtain ⟨v', read, marked⟩ := kept.slashed i new after (by simpa using flag)
    cases found.symm.trans read
    exact absurd unslashed (by simp [marked])
  have start : old.slashed = false := by
    obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
    exact (each i old new before after).1.symm.trans clean
  -- The dates that the upgrade writes.
  have dates : new.exitEpoch = min old.exitEpoch config.IZAR_FORK_EPOCH ∧
      new.withdrawableEpoch =
        if old.exitEpoch = FAR_FUTURE_EPOCH then
          config.IZAR_FORK_EPOCH + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
        else max old.withdrawableEpoch
          (config.IZAR_FORK_EPOCH + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) := by
    by_cases far : old.exitEpoch = FAR_FUTURE_EPOCH
    · obtain ⟨exit, withdrawable⟩ := upgradeToIzar1880_dates_of_unexited ok before after legacy
        start (epoch ▸ live) far
      rw [ite_eq_left far, far, exit, withdrawable, epoch]
      refine ⟨?_, rfl⟩
      rw [UInt64.min_def]
      split
      · exact UInt64.le_antisymm (le_farFuture _) ‹_›
      · rfl
    · rw [ite_eq_right far, ← epoch]
      exact upgradeToIzar1880_dates_of_queued ok before after legacy start (epoch ▸ live) far
  -- The new exit is at the fork epoch at the latest, which is not the last epoch.
  have assigned : new.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    have low : new.exitEpoch ≤ config.IZAR_FORK_EPOCH := dates.1 ▸ Std.min_le_right
    have last := UInt64.le_iff_toNat_le.mp (far ▸ low)
    have fit := epoch ▸ upgradeToIzar1880_epoch_lt ok
    have top : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    omega
  -- Later states keep those dates.
  obtain ⟨v', read, life⟩ := kept.life.validators i new after
  cases found.symm.trans read
  have same := ((kept.withdrawable i new v after found assigned).2).resolve_left
    (by simp [unslashed])
  rw [life.exitEpoch assigned, same]
  exact dates

/-- The upgrades of one slot form an upgrade chain. -/
private theorem links_of_processUpgrades {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) : UpgradeLinks config checks s t := by
  fun_induction processUpgrades config checks s with
  | case1 forked due more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    exact .link next due nextOk (more next rest)
  | case2 forked notDue =>
    cases ok
    exact .refl _

/-- The upgrades of one slot that cross into Izar upgrade a Heze state on the way. -/
private theorem crossing_of_processUpgrades {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (early : s.fork < .izar)
    (late : .izar ≤ t.fork) :
    ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
      UpgradeLinks config checks s ⟨.hegota, pre⟩ ∧ upgradeDue config ⟨.hegota, pre⟩ = true ∧
        upgradeToIzar1880 config pre = .ok post ∧ UpgradeLinks config checks ⟨.pq, post⟩ t := by
  fun_induction processUpgrades config checks s with
  | case1 forked due more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    by_cases before : next.val.fork < .izar
    · obtain ⟨pre, post, links, reached, upgraded, tail⟩ := more next rest before
      exact ⟨pre, post, .link next due nextOk links, reached, upgraded, tail⟩
    · obtain ⟨pre, post, rfl, same, upgraded⟩ :=
        upgradeNext_toPq nextOk (upgradeNext_pq_of_izar_le nextOk (Nat.le_of_not_lt before))
      exact ⟨pre, post, .refl _, due, upgraded, same ▸ links_of_processUpgrades rest⟩
  | case2 forked notDue =>
    cases ok
    exact absurd late (Nat.not_le_of_lt early)

/-- A run that starts before Izar and ends at Izar or later upgrades a Heze state to Izar. -/
private theorem exists_izarUpgrade {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (early : x.fork < .izar) (late : .izar ≤ y.fork) :
    ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
      run.IzarUpgrade pre post := by
  induction run with
  | nil => exact absurd late (Nat.not_le_of_lt early)
  | @snoc middle last before step ih =>
    by_cases crossed : .izar ≤ middle.fork
    · obtain ⟨pre, post, u, w, found, contained, rest⟩ := ih crossed
      exact ⟨pre, post, u, w, found, .earlier contained step, rest⟩
    cases step with
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      obtain ⟨pre, post, links, due, upgraded, tail⟩ :=
        crossing_of_processUpgrades upgrades (Nat.lt_of_not_le crossed) late
      exact ⟨pre, post, _, _, .slot ok, .last before _, advanced, slotOk, links, due, upgraded,
        tail⟩
    | block => exact absurd late crossed

/-- An upgrade chain that ends before Izar keeps the exact dates. -/
private theorem exactExitDates_of_links {s t : ForkedBeaconState preset} {i : Nat}
    (links : UpgradeLinks config checks s t) (early : t.fork < .izar)
    (exact : ExactExitDates config i s.state) : ExactExitDates config i t.state := by
  induction links with
  | refl => exact exact
  | link next due ok rest ih =>
    exact ih early (exact.upgradeNext due ok fun _ => Nat.lt_of_le_of_lt rest.fork_le early)

/-- **At every fork, when a validator that is not slashed can withdraw.**

Without an assigned exit it has no withdrawable epoch.

With one, it can withdraw exactly the withdrawal delay after its exit, with one exception.

The exception is a legacy validator whose dates the upgrade to Izar wrote.

Then its dates come from `old`, its own record in the Heze state that the run upgrades.

Let `F` be the Izar fork epoch, and `U` the delay of an unregistered validator.

The exit is the earlier of the old exit and `F`.

The withdrawable epoch is `F + U` if the old exit was not assigned.

Otherwise it is the later of the old withdrawable epoch and `F + U`.

The upgrade leaves these dates unchanged:

- those of a validator that is not legacy;
- those of a slashed validator;
- those of a validator whose withdrawable epoch is before `F`.

So `Run.withdrawable_eq_exit_delay` fails from Izar.

For example, take `F = 1000`, a withdrawal delay of 256 and `U = 16384`.

A legacy validator with exit 990 could withdraw at 1246, and the upgrade moves that to 17384.

Its exit stays 990, so the date is neither the exact delay nor an exit of `PqUnqueuedExit`. -/
theorem Run.withdrawable_eq_exit_delay_or_upgrade {first last : ForkedBeaconState preset}
    -- A run from genesis.
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    -- Take a validator of the last state that is not slashed.
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v → v.slashed = false →
      -- Its exit is not assigned, and it has no withdrawable epoch.
      (v.exitEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = FAR_FUTURE_EPOCH) ∨
        -- Or it can withdraw exactly the withdrawal delay after its exit.
        v.withdrawableEpoch.toNat =
          v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∨
        -- Or the run upgrades a Heze state `pre`, where the validator is `old`.
        ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq)
          (old new : Validator), run.IzarUpgrade pre post ∧
          pre.validators.data[i]? = some old ∧ post.validators.data[i]? = some new ∧
          -- It is legacy, not slashed, and not withdrawable before the fork epoch.
          IzarUpgrade.legacy old new = true ∧ old.slashed = false ∧
          config.IZAR_FORK_EPOCH ≤ old.withdrawableEpoch ∧
          -- Its old dates are both unassigned, or have the exact delay.
          ((old.exitEpoch = FAR_FUTURE_EPOCH ∧ old.withdrawableEpoch = FAR_FUTURE_EPOCH) ∨
            old.withdrawableEpoch.toNat =
              old.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
          -- Its exit is the earlier of the old one and the fork epoch.
          v.exitEpoch = min old.exitEpoch config.IZAR_FORK_EPOCH ∧
          -- It can withdraw at `F + U`, or later if its assigned exit had a later date.
          v.withdrawableEpoch =
            if old.exitEpoch = FAR_FUTURE_EPOCH then
              config.IZAR_FORK_EPOCH + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
            else max old.withdrawableEpoch
              (config.IZAR_FORK_EPOCH + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) := by
  intro i v found unslashed
  by_cases early : last.fork < .izar
  · exact (run.withdrawable_eq_exit_delay_of_lt_pq genesis early i v found unslashed).imp_right
      .inl
  obtain ⟨pre, post, crossing⟩ := exists_izarUpgrade run
    (by rw [genesis.phase0]; decide) (Nat.le_of_not_lt early)
  have upgrade := crossing
  obtain ⟨u, w, step, member, advanced, advancedOk, links, due, ok, tail⟩ := upgrade
  have epoch : getCurrentEpoch pre = config.IZAR_FORK_EPOCH := upgradeDue_izar_epoch due
  obtain rfl := links_pq tail
  obtain ⟨shared, rest, -⟩ := Run.contains_split run step member
  -- If the dates are exact after the upgrade, they are exact at the end.
  have later (exact : ExactExitDates config i post) :
      (v.exitEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = FAR_FUTURE_EPOCH) ∨
        v.withdrawableEpoch.toNat =
          v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    have held := rest.exactExitDates ((shared.snoc step).invariant genesis.invariant)
      (show Fork.izar ≤ .pq by decide) exact v found
    by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
    · exact .inl ⟨far, held.1 far⟩
    · exact .inr (held.2 unslashed far)
  -- Just before the upgrade the dates are exact.
  have start : ExactExitDates config i pre := by
    have before : u.fork < .izar := Nat.lt_of_le_of_lt links.fork_le (by dsimp only; decide)
    have atSlot : ExactExitDates config i u.state := fun o read =>
      ⟨shared.withdrawable_far_of_exit_far genesis o (Array.mem_of_getElem? read),
        fun clean far => (shared.withdrawable_eq_exit_delay_of_lt_pq genesis before i o read
          clean).resolve_left fun both => far both.1⟩
    exact exactExitDates_of_links links (by dsimp only; decide)
      (atSlot.advanceSlot (shared.invariant genesis.invariant) advancedOk)
  obtain ⟨-, size, each⟩ := upgradeToIzar1880_validators ok
  by_cases inside : i < pre.validators.data.size
  swap
  -- The validator enters after the upgrade.
  · exact (later fun n read =>
      absurd (size ▸ (Array.getElem?_eq_some_iff.mp read).1) inside).imp_right .inl
  have readOld := Array.getElem?_eq_getElem inside
  have readNew := Array.getElem?_eq_getElem (size.symm ▸ inside)
  generalize pre.validators.data[i] = old at readOld
  generalize post.validators.data[i]'(size.symm ▸ inside) = new at readNew
  have slashed := (each i old new readOld readNew).1
  -- If the upgrade leaves the dates, they stay exact.
  have kept (dates : new.exitEpoch = old.exitEpoch ∧
      new.withdrawableEpoch = old.withdrawableEpoch) : ExactExitDates config i post := by
    intro n read
    cases readNew.symm.trans read
    rw [dates.1, dates.2, slashed]
    exact start old readOld
  by_cases legacy : IzarUpgrade.legacy old new = true
  swap
  · exact (later (kept (upgradeToIzar1880_dates_of_not_legacy ok readOld readNew
      (by simpa using legacy)).2.2)).imp_right .inl
  by_cases retired : old.slashed = true ∨ old.withdrawableEpoch < getCurrentEpoch pre
  · exact (later (kept (upgradeToIzar1880_dates_of_retired ok readOld readNew
      retired))).imp_right .inl
  obtain ⟨clean, live⟩ := not_or.mp retired
  have clean : old.slashed = false := by simpa using clean
  have live : config.IZAR_FORK_EPOCH ≤ old.withdrawableEpoch := epoch ▸ UInt64.not_lt.mp live
  have dates := run.dates_of_izarUpgrade crossing readOld readNew found legacy live unslashed
  refine .inr (.inr ⟨pre, post, old, new, crossing, readOld, readNew, legacy, clean, live, ?_,
    dates⟩)
  by_cases far : old.exitEpoch = FAR_FUTURE_EPOCH
  · exact .inl ⟨far, (start old readOld).1 far⟩
  · exact .inr ((start old readOld).2 clean far)

end EthLib.Consensus
