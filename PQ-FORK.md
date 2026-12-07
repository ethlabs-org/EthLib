# Minimal PQ fork

The executable specification is pinned to [b533f09bc](https://github.com/ethlabs-org/consensus-specs/tree/b533f09bca0f37ddb4964ae17c583bbc68fb9c42/specs/_features/pq).
The [parent-bid clarification](https://github.com/ethlabs-org/consensus-specs/commit/adc4e06fe3e8179efabee2b7418ed08439f9a54e) changes no executable rule.

A full pre-PQ parent uses the Heze request root, including its two registration lists but no voluntary exit list.
This assumes Heze starts before PQ and at least one Heze block replaces the cached Gloas bid before PQ.
Without that block a PQ child can treat the Gloas parent as empty but cannot apply its full payload.
Heze itself still checks a pre-Heze parent against the five Gloas request lists.
