# Review-only evidence: the voter run bound at PQ

This directory is evidence for the review of `effectiveBalance_ge_of_voterRun` (InactivityLeakVoterRun).
It is not part of the library, and `lake build` does not read it.
Do not merge it.

Replay each file from the repository root:

```bash
lake build EthLib.Consensus.Proofs.Transition.InactivityLeakVoter EthLib.Consensus.Transition.UpgradePq EthLib.Consensus.Transition.ForkBoundary EthLib.Consensus.Transition.Genesis
lake env lean review/pq-voter-run-witness/RunWitness.lean
lake env lean review/pq-voter-run-witness/RunControlMinimal.lean
lake env lean review/pq-voter-run-witness/RunControlAligned.lean
lake env lean review/pq-voter-run-witness/StepWitness.lean
lake env lean review/pq-voter-run-witness/AlignedRun.lean
lake env lean review/pq-voter-run-witness/WeakBandRun.lean
lake env lean review/pq-voter-run-witness/RunBoundaryHolds.lean
lake env lean review/pq-voter-run-witness/RunBoundaryFails.lean
```

## What each file shows

- `RunWitness.lean` executes a two-epoch run with `#eval`.
  It is evidence, not a proof.
  The preset is minimal with `HYSTERESIS_UPWARD_MULTIPLIER := 1`, so the upward band is a quarter increment.
  The voter is an unscheduled reserve validator with `0x01` credentials and an effective balance of 31.5 ETH, so its PQ cap is frozen at 31.5 ETH.
  Every premise of the headline is evaluated, and its conclusion is false: the bound is 31.5 ETH and the final effective balance is 31 ETH.
- `RunControlMinimal.lean` is the same run on the unmodified minimal preset, where the bound holds.
- `RunControlAligned.lean` is the same run with a starting effective balance of 31 ETH, a whole number of increments, where the bound holds.
- `StepWitness.lean` is kernel-checked.
  It refutes the one-epoch step lemma without the upward band, not the run.
- `AlignedRun.lean` is kernel-checked.
  It proves the step lemma and the generic run lemma with a whole-number starting effective balance in place of the upward band.
- `WeakBandRun.lean` is kernel-checked.
  It proves the step lemma and the generic run lemma with `0 < inc ∧ inc ≤ upwardBand + 2`, which is weaker than `IncrementWithinUpwardBand`.
  Neither file applies the generic run lemma to `VoterStep` runs: that needs the new `voterSteps_kept` and `voterSteps_kept_of_lt_pq`.
- `RunBoundaryHolds.lean` and `RunBoundaryFails.lean` run the same scenario with an increment of 4 or 5 Gwei and an upward band of 2 Gwei.
  The voter starts at 31500000001 Gwei and its top-up is 3 Gwei.
  With `inc = upwardBand + 2` the bound holds; with `inc = upwardBand + 3` the final effective balance is 1 Gwei below it.
  The scalar boundary is therefore sharp for this scenario.

## Assumptions of the executed run

- `VoterStep.block` takes the agreed sync guard `∀ altair : .altair ≤ fork ∧ fork < .pq, …`.
  At PQ that guard is false, so the premise holds vacuously.
  The text in `BalanceCappedBlock` at this ref still has `.altair ≤ fork`, which does not typecheck at PQ.
- The starting state is built by hand.
  It is a phase0 genesis upgraded to Heze, then a copy of `upgradeToPq` without the registration filter, then a jump to slot 87.
  The headline allows such a state, but an aligned genesis does not reach it.
- `voted` holds vacuously, because the voter is not eligible at either visited state.
- `unslashed` is checked as `validator.slashed = false` at both visited states.
