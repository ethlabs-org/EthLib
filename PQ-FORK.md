# Minimal PQ fork

The validator selection at the fork follows [2de2179fd](https://github.com/ethlabs-org/consensus-specs/tree/2de2179fd22d56d18ed8d7c6bc4cd2abdef66c14/specs/_features/pq).
The mainnet and minimal parameters match [9b5bf5750](https://github.com/ethlabs-org/consensus-specs/tree/9b5bf5750816cf64f62f4810deeefbf4e21a5369).
That revision is the target for the PQ state transition; the parameter maps alone do not enable the fork.
The [parent-bid clarification](https://github.com/ethlabs-org/consensus-specs/commit/adc4e06fe3e8179efabee2b7418ed08439f9a54e) changes no executable rule.

A full pre-PQ parent uses the Heze request root, including its two registration lists but no voluntary exit list.
This assumes Heze starts before PQ and at least one Heze block replaces the cached Gloas bid before PQ.
Without that block a PQ child can treat the Gloas parent as empty but cannot apply its full payload.
Heze itself still checks a pre-Heze parent against the five Gloas request lists.

## Slot activity for carried flags

`SlotActivityKept` previously required equality of ordinary activity at the old current epoch
for every index outside the PQ `HandedOver` exception. `FlagsActive.of_advanceSlot_except`
only needs the forward implication at an epoch boundary: an active index carrying a nonzero
current flag remains active at the epoch that ended. The same exception applies. The flag becomes
a previous flag; current flags reset. The theorem's conclusion does not change.

Before PQ, `slotActivityKept_of_beforePq` obtains the implication from equality and
`FlagsActive.of_advanceSlot` still gives full flag activity. At PQ the implication remains a premise;
this change proves neither activity for excepted flags nor preservation of historical activity.
