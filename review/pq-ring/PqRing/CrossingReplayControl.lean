import PqRing.BoundaryControl
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Assembly
import EthLib.Consensus.Proofs.Transition.Totality.IzarPremises

/-!
# The replay of the upgrades into PQ lists the crossing

Control for the premise `within : PqUncrossed u.fork v.fork` of `upgradeBalanceReplay_electra_nil`.

It replaces the replay half of the stored-cap crossing control (pq-orbit-swarm task 392).

That control goes with the stored cap at pq-orbit c49bb00df.

The state is BoundaryControl's Heze state, with eight registered validators at the 2,048 ETH cap.

At the cap every draw of the upgrade accepts the candidate it reads, so the proof evaluates no hash.

- `upgradeBalanceReplay_crossing_nonempty`: the upgrades due there cross into PQ, so `within` fails.
  Their replay lists one crossing, so the conclusion `crossings = []` fails too.

The state carries no run premise and is not shown reachable from genesis.
-/

namespace EthLib.Consensus.CrossingReplayControl

open Base DirectSafety
open BoundaryControl (config heze upgradeDue_heze upgradeToPq_heze_ok)

/-- The upgrades due at a Heze state at the Izar and PQ fork epoch are its upgrades to Izar and PQ.

Their replay lists one crossing, from the Izar state to the PQ state, with limits 0.

The PQ state records the Izar version as its previous version. -/
theorem upgrades_crossing (checks : SignatureChecks) {u : ForkedBeaconState Preset.minimal}
    {pre : BeaconState Preset.minimal .hegota} {post : BeaconState Preset.minimal .pq}
    (state : u = ⟨.hegota, pre⟩) (due : upgradeDue config u = true)
    (ok : upgradeToPqFromHeze config pre = .ok post) :
    processUpgrades config checks u =
        .ok ⟨.pq, post.withPreviousVersion config.IZAR_FORK_VERSION⟩ ∧
      upgradeBalanceReplay (config := config) (checks := checks) u =
        .ok [⟨.crossing, ⟨.izar, upgradeIzarFields config pre⟩,
          ⟨.pq, post.withPreviousVersion config.IZAR_FORK_VERSION⟩, 0, 0⟩] := by
  subst state
  -- From PQ no upgrade is due.
  have notDue : upgradeDue config
      (⟨.pq, post.withPreviousVersion config.IZAR_FORK_VERSION⟩ :
        ForkedBeaconState Preset.minimal) = false := by
    simp [upgradeDue, Config.nextFork]
  -- The upgrade to Izar carries the fields, and the upgrade to PQ is due at the state it makes.
  have izarDue := upgradeDue_izar_of_hegota (by decide) due
  have upgraded : upgradeToPq config (upgradeIzarFields config pre) =
      .ok (post.withPreviousVersion config.IZAR_FORK_VERSION) := by
    show upgradeToPqFromHeze config (izarAsHeze (upgradeIzarFields config pre)) = _
    rw [izarAsHeze_upgradeIzarFields, upgradeToPqFromHeze_withVersions, ok]
    rfl
  have next : upgradeNext config checks ⟨.izar, upgradeIzarFields config pre⟩ =
      .ok ⟨⟨.pq, post.withPreviousVersion config.IZAR_FORK_VERSION⟩,
        (by decide : Fork.izar < .pq)⟩ := by
    simp [upgradeNext, upgraded, bind, Except.bind, pure, Except.pure]
  constructor
  · rw [processUpgrades]
    simp only [due, ↓reduceIte, upgradeNext_hegota, bind, Except.bind]
    rw [processUpgrades]
    simp only [izarDue, ↓reduceIte, next, bind, Except.bind]
    rw [processUpgrades]
    simp [notDue, pure, Except.pure]
  · rw [upgradeBalanceReplay]
    simp only [due, ↓reduceIte, upgradeNext_hegota, bind, Except.bind]
    rw [upgradeBalanceReplay]
    simp only [izarDue, ↓reduceIte, next, bind, Except.bind]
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
  obtain ⟨post, ok⟩ := upgradeToPq_heze_ok
  obtain ⟨upgrades, replayed⟩ := upgrades_crossing checks (u := ⟨.hegota, heze⟩) rfl
    upgradeDue_heze ok
  exact ⟨_, _, upgrades, (by decide : ¬ PqUncrossed Fork.hegota Fork.pq), replayed,
    List.cons_ne_nil _ _⟩

#print axioms upgradeBalanceReplay_crossing_nonempty

end EthLib.Consensus.CrossingReplayControl
