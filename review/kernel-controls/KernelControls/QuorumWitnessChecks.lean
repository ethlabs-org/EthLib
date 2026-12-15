import KernelControls.QuorumWitnessStates
import EthLib.Consensus.Proofs.HonestCoreQuorumLight

/-!
# The honest core quorum witness: premises and conclusions on one run's states

Part of the witness of pq-orbit-swarm task 465.

Its label:

```text
premises checked on one run's states, conclusions checked directly;
universal premises (subsetRises, falls, bounded, count, churns) not witnessed
```

The run is `q80` to `q103` under `cfg`, a two-constant change of minimal, not a spec config.

`q80` is the PQ state that the upgrade gives from the constructed Heze state `heze`.

It is a constructed state, not a run from genesis.

It shows that these premises hold together on this run for this config only.

It does not show that for mainnet or minimal constants.

Nor does it show that the premises of the theorems, which read every run, are jointly satisfiable.

`x` is `q80`, in epoch 10, the PQ fork epoch.

`t1` is `q95` and `t2` is `q103`, the last slots of epochs 11 and 12.

The honest set is validators 0 to 6, seven of the eight members of the core.

The values are read from the states: `R = F = 0`, `N = 1`, `C = 1 ETH`, `M = 32 ETH`, carry 0.

- `effective_constant`: eight validators at 32 ETH at every state, so no subset rises or falls.
- `sets_at_x`: the sets read at `x` are within the sizes and have no repeats.
- `active_at_x`: the honest members of the core of `e + 1` are active at `e + 2`.
- `churn_read`: the churn read at slots 87 and 88, a proxy for the read at the update, is 1 ETH.
- `committees_read`: the last slots' committees each seat one member.
- `margins_met`: the top margin, the cap margin, and the next-epoch margin for `t1`, hold at `x`.
- `conclusions_hold`: the quorum holds at `t1` and `t2`.
- `control_six`: with six honest members, every margin fails and so does the quorum at both slots.

The steps of the run are checked by compiled evaluation in `QuorumWitnessRun`, not in the kernel.
-/

namespace EthLib.Consensus.QuorumWitness

open Base Models

/-- The weight of a validator at a state, its effective balance. -/
def w (s : BeaconState Preset.minimal .pq) (v : ValidatorIndex) : Nat := balanceAt s v.toNat

/-- The core of `e + 1` at `x`. -/
def core1 : Finset ValidatorIndex := Network.heldCore (by decide) q80 (getCurrentEpoch q80 + 1)

/-- The honest members: validators 0 to 6. -/
def honest7 : Finset ValidatorIndex := {0, 1, 2, 3, 4, 5, 6}

/-- One honest member fewer: validators 0 to 5. -/
def honest6 : Finset ValidatorIndex := {0, 1, 2, 3, 4, 5}

/-- The written states of the run, `q80` to `q103`. -/
def runStates : List (BeaconState Preset.minimal .pq) :=
  [q80, q81, q82, q83, q84, q85, q86, q87, q88, q89, q90, q91, q92, q93, q94, q95, q96, q97, q98,
    q99, q100, q101, q102, q103]

/-- The margin of `quorum_two_epochs_top` at `x` with `R = F = 0`, `N = 1` and `C = 1 ETH`. -/
def topMargin (honest : Finset ValidatorIndex) : Bool :=
  let carry := (q80.coreEntryBalance (by decide)).toNat
  decide (2 * stake (w q80) core1 + 2 * (carry + 1000000000) + (2 * 0 + 3 * 0) +
      (2 * 0 + 3 * 0 + 3 * (topStake (w q80) core1 1 + 2 * 0 + carry + 1000000000)) ≤
    3 * stake (w q80) (honest.filter (· ∈ core1)))

/-- The margin of `quorum_next_epoch_top` at `x` with `R = F = 0` and `N = 1`. -/
def nextMargin (honest : Finset ValidatorIndex) : Bool :=
  decide (2 * stake (w q80) core1 + 2 * 0 + 3 * 0 + 3 * (topStake (w q80) core1 1 + 0) ≤
    3 * stake (w q80) (honest.filter (· ∈ core1)))

/-- The margin of `quorum_of_x` at `x` with `R = F = 0`, `N = 1`, `M = 32 ETH`, `C = 1 ETH`. -/
def capMargin (honest : Finset ValidatorIndex) : Bool :=
  let carry := (q80.coreEntryBalance (by decide)).toNat
  decide (2 * stake (w q80) core1 + 2 * (carry + 1000000000) + (2 * 0 + 3 * 0) +
      (2 * 0 + 3 * 0 + 3 * (1 * 32000000000)) ≤
    3 * stake (w q80) (honest.filter (· ∈ core1)))

/-- The committees of the slot of `t`. -/
def committeesAt (t : BeaconState Preset.minimal .pq) :
    Except AccessorError (List (Array ValidatorIndex)) :=
  (List.range (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
    (fun position => getBeaconCommittee t t.slot position.toUInt64)

/-- The conclusion of the quorum theorems at `t`. -/
def quorumAt (honest : Finset ValidatorIndex) (t : BeaconState Preset.minimal .pq) : Bool :=
  match getAttestingSet t (by decide) (getCurrentEpoch t), committeesAt t with
  | .ok attestingSet, .ok committees =>
    decide (2 * stake (w t) attestingSet.core.data.toList.toFinset ≤
      3 * stake (w t) (honest.filter (· ∈ attestingSet.core.data) \
        (committees.flatMap Array.toList).toFinset))
  | _, _ => false

/-- Every state of the run has the same eight validators, each at 32 ETH.

So no subset of the core rises or falls between its states: `R = F = 0` on them. -/
theorem effective_constant :
    runStates.all (fun s => s.validators.data.size == 8 &&
      s.validators.data.all (·.effectiveBalance == 32000000000)) = true := by
  decide +kernel

/-- The sets read at `x`, for epochs 9 to 11, are within the sizes of `cfg` and have no repeats.

That every other epoch reads as an error is argued, not checked here.

The ring holds three sets, at `epoch % 3`, and a read needs the stored epoch to match. -/
theorem sets_at_x : ([9, 10, 11] : List Epoch).all (fun epoch =>
      match getAttestingSet q80 (by decide) epoch with
      | .ok a => decide (a.core.data.size ≤ cfg.CORE_SIZE.toNat ∧
          a.orbit.data.size ≤ cfg.ORBIT_SIZE.toNat ∧ a.members.Nodup)
      | .error _ => false) = true := by
  decide +kernel

/-- `x` is in epoch 10, and the honest members of its core of epoch 11 are active at epoch 12. -/
theorem active_at_x : getCurrentEpoch q80 = 10 ∧ core1.card = 8 ∧
    (List.range 8).all (fun v => !decide (v.toUInt64 ∈ honest7 ∧ v.toUInt64 ∈ core1) ||
      isActiveAt q80 (getCurrentEpoch q80 + 2) v) = true := by
  decide +kernel

/-- The carry at `x` is 0, and the churn read at slots 87 and 88 is 1 ETH.

`churns` reads the state inside the step from slot 87, between its epoch stages.

That state is not written out; the reads at `q87` and `q88` bracket it.

That its own read is also 1 ETH is argued from the unchanged total active balance, not checked. -/
theorem churn_read : (q80.coreEntryBalance (by decide)).toNat = 0 ∧
    getCoreEntryChurnLimit cfg q87 = .ok 1000000000 ∧
    getCoreEntryChurnLimit cfg q88 = .ok 1000000000 := by
  decide +kernel

/-- The committees of the last slots of epochs 11 and 12 each seat one member. -/
theorem committees_read : q95.slot = 95 ∧ q103.slot = 103 ∧
    (committeesAt q95).map (·.flatMap Array.toList) = .ok [4] ∧
    (committeesAt q103).map (·.flatMap Array.toList) = .ok [5] := by
  decide +kernel

/-- With seven honest members the three margins hold at `x`. -/
theorem margins_met : topMargin honest7 = true ∧ nextMargin honest7 = true ∧
    capMargin honest7 = true := by
  decide +kernel

/-- With seven honest members the quorum holds at the last slots of epochs 11 and 12. -/
theorem conclusions_hold : quorumAt honest7 q95 = true ∧ quorumAt honest7 q103 = true := by
  decide +kernel

/-- With six honest members every margin fails, and so does the quorum at both last slots.

The theorems are sufficient conditions only; here the quorum fails as well. -/
theorem control_six : topMargin honest6 = false ∧ nextMargin honest6 = false ∧
    capMargin honest6 = false ∧ quorumAt honest6 q95 = false ∧ quorumAt honest6 q103 = false := by
  decide +kernel

end EthLib.Consensus.QuorumWitness
