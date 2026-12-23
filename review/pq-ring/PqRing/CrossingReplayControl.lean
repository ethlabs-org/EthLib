import PqRing.BoundaryControl
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Assembly

/-!
# The replay of the upgrades into PQ lists the crossing

Control for the premise `within : PqUncrossed u.fork v.fork` of `upgradeBalanceReplay_electra_nil`.

It replaces the replay half of the stored-cap crossing control (pq-orbit-swarm task 392).

That control goes with the stored cap at pq-orbit c49bb00df.

The state is BoundaryControl's Heze state, with eight registered validators at the 2,048 ETH cap.

At the cap each draw of the upgrades accepts the candidate it reads, so the proof evaluates no hash.

The spec upgrades a Heze state to Izar (`upgrade_to_izar`).

Then it upgrades the Izar state to PQ (`upgrade_to_pq`).

This historical control schedules both upgrades at epoch 10, slot 80.

The direct upgrade at `IZAR_FORK_EPOCH` has no intermediate state and needs a separate control.

- `upgrades_crossing`: the upgrades due at a Heze state run to Izar and then to PQ.
  Their replay lists one crossing, from the Izar state to the PQ state.
- `upgradeBalanceReplay_crossing_nonempty`: the upgrades due there cross into PQ, so `within` fails.
  Their replay lists one crossing, so the conclusion `crossings = []` fails too.

The state carries no run premise and is not shown reachable from genesis.
-/

namespace EthLib.Consensus.CrossingReplayControl

open Base DirectSafety
open BoundaryControl (config heze upgradeDue_heze upgradeDue_izar upgrades_heze_ok)

/-- The upgrades due at a Heze state at the Izar and PQ fork epoch are its upgrades to Izar and PQ.

The upgrade to PQ is due at the Izar state, as the upgrade to Izar was due at the Heze state.

Their replay lists one crossing, from the Izar state to the PQ state, with limits 0.

The PQ state records the Izar version as its previous version (`upgrade_to_pq`). -/
theorem upgrades_crossing (checks : SignatureChecks) {u : ForkedBeaconState Preset.minimal}
    {pre : BeaconState Preset.minimal .hegota} {mid : BeaconState Preset.minimal .izar}
    {post : BeaconState Preset.minimal .pq}
    (state : u = ⟨.hegota, pre⟩) (due : upgradeDue config u = true)
    (izar : upgradeToIzar config pre = .ok mid) (izarDue : upgradeDue config ⟨.izar, mid⟩ = true)
    (ok : upgradeToPq config mid = .ok post) :
    processUpgrades config checks u = .ok ⟨.pq, post⟩ ∧
      upgradeBalanceReplay (config := config) (checks := checks) u =
        .ok [⟨.crossing, ⟨.izar, mid⟩, ⟨.pq, post⟩, 0, 0⟩] := by
  subst state
  -- From PQ no upgrade is due.
  have notDue : upgradeDue config
      (⟨.pq, post⟩ : ForkedBeaconState Preset.minimal) = false := by
    simp [upgradeDue, Config.nextFork]
  have nextHeze : upgradeNext config checks ⟨.hegota, pre⟩ =
      .ok ⟨⟨.izar, mid⟩, (by decide : Fork.hegota < .izar)⟩ := by
    simp [upgradeNext, izar, bind, Except.bind, pure, Except.pure]
  have nextIzar : upgradeNext config checks ⟨.izar, mid⟩ =
      .ok ⟨⟨.pq, post⟩, (by decide : Fork.izar < .pq)⟩ := by
    simp [upgradeNext, ok, bind, Except.bind, pure, Except.pure]
  constructor
  · rw [processUpgrades]
    simp only [due, ↓reduceIte, nextHeze, bind, Except.bind]
    rw [processUpgrades]
    simp only [izarDue, ↓reduceIte, nextIzar, bind, Except.bind]
    rw [processUpgrades]
    simp [notDue, pure, Except.pure]
  · rw [upgradeBalanceReplay]
    simp only [due, ↓reduceIte, nextHeze, bind, Except.bind]
    rw [upgradeBalanceReplay]
    simp only [izarDue, ↓reduceIte, nextIzar, bind, Except.bind]
    rw [upgradeBalanceReplay]
    simp [notDue, pure, Except.pure]

/-- On BoundaryControl's Heze state the replay of the upgrades lists the crossing.

The upgrades cross into PQ, so `within` fails, and `upgradeBalanceReplay_electra_nil` needs it. -/
theorem upgradeBalanceReplay_crossing_nonempty (checks : SignatureChecks) :
    ∃ (v : ForkedBeaconState Preset.minimal) (crossings : List (BalanceEvent Preset.minimal)),
      processUpgrades config checks ⟨.hegota, heze⟩ = .ok v ∧
      ¬ PqUncrossed Fork.hegota v.fork ∧
      upgradeBalanceReplay (config := config) (checks := checks) ⟨.hegota, heze⟩ = .ok crossings ∧
      crossings ≠ [] := by
  obtain ⟨mid, post, izar, ok⟩ := upgrades_heze_ok
  obtain ⟨upgrades, replayed⟩ := upgrades_crossing checks (u := ⟨.hegota, heze⟩) rfl
    upgradeDue_heze izar (upgradeDue_izar izar) ok
  exact ⟨_, _, upgrades, (by decide : ¬ PqUncrossed Fork.hegota Fork.pq), replayed,
    List.cons_ne_nil _ _⟩

#print axioms upgradeBalanceReplay_crossing_nonempty

end EthLib.Consensus.CrossingReplayControl
