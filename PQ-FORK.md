# Minimal PQ fork

The validator selection at the fork follows [2de2179fd](https://github.com/ethlabs-org/consensus-specs/tree/2de2179fd22d56d18ed8d7c6bc4cd2abdef66c14/specs/_features/pq).
The mainnet and minimal parameters match [9b5bf5750](https://github.com/ethlabs-org/consensus-specs/tree/9b5bf5750816cf64f62f4810deeefbf4e21a5369).
That revision is the target for the PQ state transition; the parameter maps alone do not enable the fork.
The [parent-bid clarification](https://github.com/ethlabs-org/consensus-specs/commit/adc4e06fe3e8179efabee2b7418ed08439f9a54e) changes no executable rule.

A full pre-PQ parent uses the Heze request root, including its two registration lists but no voluntary exit list.
This assumes Heze starts before PQ and at least one Heze block replaces the cached Gloas bid before PQ.
Without that block a PQ child can treat the Gloas parent as empty but cannot apply its full payload.
Heze itself still checks a pre-Heze parent against the five Gloas request lists.

## PQ blocks and proposer slashings

The block wire format follows [the PQ beacon chain at 01c5c8943](https://github.com/ethlabs-org/consensus-specs/blob/01c5c89433cd1c4602b5d08104ece6adb996987a/specs/_features/pq/beacon-chain.md).
The PQ body has 13 positions, with gaps at 1, 6, 7, 8, 9 and 11. Its RANDAO reveal contains 32 nodes of 32 bytes each. A PQ body carries no voluntary exits, credential changes or payload attestations. Their body checks and processing stop at PQ. Requests in the parent payload still run separately.

At PQ the signatures on the block, each slashed header and the execution payload bid are 2,404-byte XMSS signatures. A proposer slashing encodes two signed headers in 5,032 bytes. Earlier forks retain BLS signatures; a Heze proposer slashing is 416 bytes. Signed envelopes are outside this change.

Lean callers supply the fork to `SignedBeaconBlockHeader` and `ProposerSlashing`. On signed blocks, headers and bids, `signature` takes a pre-PQ proof and `xmssSignature` takes a PQ proof. Both encode under the same wire name, `signature`. A derived header retains the signature of its block. Each slashed header is checked under its own signing root and slot epoch, with the key registered for the common proposer index in the checked state.
