# Minimal PQ fork

The validator selection at the fork follows [2de2179fd](https://github.com/ethlabs-org/consensus-specs/tree/2de2179fd22d56d18ed8d7c6bc4cd2abdef66c14/specs/_features/pq).
The mainnet and minimal parameters match [9b5bf5750](https://github.com/ethlabs-org/consensus-specs/tree/9b5bf5750816cf64f62f4810deeefbf4e21a5369).
That revision is the target for the PQ state transition; the parameter maps alone do not enable the fork.
The [parent-bid clarification](https://github.com/ethlabs-org/consensus-specs/commit/adc4e06fe3e8179efabee2b7418ed08439f9a54e) changes no executable rule.

A full pre-PQ parent uses the Heze request root, including its two registration lists but no voluntary exit list.
This assumes Heze starts before PQ and at least one Heze block replaces the cached Gloas bid before PQ.
Without that block a PQ child can treat the Gloas parent as empty but cannot apply its full payload.
Heze itself still checks a pre-Heze parent against the five Gloas request lists.

## Committee transports at PQ

From PQ, `getActiveValidatorIndices` and `getActiveValidatorIndicesChecked` use `isActiveValidatorAtFork`, which also excludes a replaced signer.
`ActiveKept` compares only `isActiveAt`, the ordinary activity, so it cannot fix the PQ index list.

- **Declarations:** `ActiveKept.getActiveValidatorIndices_eq`, `ActiveKept.getActiveValidatorIndicesChecked_eq`, `CommitteesKept.of_activeKept`, `getAttestingIndices_eq_of_activeKept` and `CommitteesKept.of_eq`, in `Proofs/Transition/Committees`.
- **Before:** each held for any forks of the two states.
- **After:** the four `ActiveKept` transports take `fork < .pq`, and for two states also `post < .pq`; `CommitteesKept.of_eq` takes `.pq ≤ post ↔ .pq ≤ fork`.
  Each premise defaults to `by decide`, or for `of_eq` to `Iff.rfl`, so a caller at a concrete fork or at one fork keeps its call.
- **Counterexample:** at epoch 5 a validator with activation 0, eligibility 5 and exit `FAR` is active by `isActiveAt` but not by `isActiveValidatorAtFork .pq`.
  Two states with this registry are `ActiveKept`, and equal registries, yet a Heze state lists the index and a PQ state does not.
  At one PQ fork, `ActiveKept` also holds when one state marks the validator as replaced at epoch 5 and the other does not.
- **Callers:** readers at a generic fork must supply the premises, among them `RunKept`, `MixesKept`, `TargetPending`, `PendingBlock`, `HonestBlockInput`, `ActiveKept:1150`, the fast-confirmation readers and `DirectSafety`.
  None of them builds on this base yet; a PQ transport needs a fork-aware `ActiveKept`.
- **Checks:** `lake build --wfail EthLib.Consensus.Proofs.Transition.Committees` passes, `check-decls` on the module reports no findings, and the changed theorems use only `propext`, `Classical.choice` and `Quot.sound`.
- **Review:** pending an independent review.
