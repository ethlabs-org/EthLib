# Minimal PQ fork

The validator selection at the fork follows [2de2179fd](https://github.com/ethlabs-org/consensus-specs/tree/2de2179fd22d56d18ed8d7c6bc4cd2abdef66c14/specs/_features/pq).
The mainnet and minimal parameters match [9b5bf5750](https://github.com/ethlabs-org/consensus-specs/tree/9b5bf5750816cf64f62f4810deeefbf4e21a5369).
That revision is the target for the PQ state transition; the parameter maps alone do not enable the fork.
The [parent-bid clarification](https://github.com/ethlabs-org/consensus-specs/commit/adc4e06fe3e8179efabee2b7418ed08439f9a54e) changes no executable rule.

A full pre-PQ parent uses the Heze request root, including its two registration lists but no voluntary exit list.
This assumes Heze starts before PQ and at least one Heze block replaces the cached Gloas bid before PQ.
Without that block a PQ child can treat the Gloas parent as empty but cannot apply its full payload.
Heze itself still checks a pre-Heze parent against the five Gloas request lists.

## Signed accountable safety

`accountable_safety_signed` and `accountable_safety_signed_third` keep their stake bounds,
collision alternatives and fork domains. Write `L = shared.append left` and `R = shared.append right`.
Their signature premises change as follows:

```text
Old: checks.AggregateSoundOn (· ∈ aggregateCalls L ∪ aggregateCalls R) signed
     checks.VerifySoundOn (· ∈ verifyCalls L ∪ verifyCalls R) signed
New: checks.AggregateSoundOn (· ∈ aggregateCalls L ∪ aggregateCalls R) signed
     XmssVoteSoundOn checks (xmssVoteCalls L ∪ xmssVoteCalls R) signed
     checks.VerifySoundOn (· ∈ verifyCalls L ∪ verifyCalls R) signed
     XmssVoteSoundOn checks (xmssHeaderCalls L ∪ xmssHeaderCalls R) signed
```

`aggregateCalls` now records only pre-PQ aggregate checks. The new premise covers every signer
position at an accepted PQ vote site, even when the lookup returns the zero key. If the check accepts
that position's signature bytes, its registry identity must exist and must have signed that root.
This is an assumption on actual calls, not a proof of registration or of XMSS unforgeability.
`AttestationCheck.signedIn` needs this premise on one run; `signedConflict_of_accountable` and
`accountableKeys_subset_signedConflictKeys` need it on both. When both runs end before PQ,
`accountable_safety_signed_of_beforePq` and `accountable_safety_signed_third_of_beforePq` give the
old BLS interfaces: both XMSS call sets are empty on these runs. Unsigned accountable safety does
not change.

A caller discharging `XmssVoteSoundOn` from registered keys must show that each registered XMSS key
belongs to at most one validator index in each checked state. This is not lifetime uniqueness:
re-registering an index frees its old key. Uniqueness among registrations does not distinguish an
index registered with the all-zero key from an unregistered index: `getValidatorXmssPubkey` returns
the same bytes for both. If either call succeeds, the caller must establish that the identity at
that call's own index signed its root. Neither zero-key rejection nor BLS proof of possession
follows from registration.

`verifyCalls` records BLS header calls before PQ. From PQ, the [proposer slashing rule](https://github.com/ethlabs-org/consensus-specs/blob/01c5c8943/specs/_features/pq/beacon-chain.md#L1981-L2004)
checks both headers with XMSS. `xmssHeaderCalls` records each header's signature and signing root
in the proposer domain at its slot epoch. Both indices equal the first header's proposer index;
`HeaderCheck.proposer` identifies the validator there in the checked state. A successful check
must authenticate that validator even if its XMSS lookup returns zero. The BLS premise alone says
nothing about an accepted XMSS header signature.

`HeaderCheck.signedIn` consumes the premise at the selected header. `signedConflict_of_accountable`
uses it once for each conflicting header, and the two signed safety theorems use the resulting
conflict. Neither a deposit's key prefix nor its presence in a registry proves who signed a header.

## PQ blocks and proposer slashings

The block wire format follows [the PQ beacon chain at 01c5c8943](https://github.com/ethlabs-org/consensus-specs/blob/01c5c89433cd1c4602b5d08104ece6adb996987a/specs/_features/pq/beacon-chain.md).
The PQ body has 13 positions, with gaps at 1, 6, 7, 8, 9 and 11. Its RANDAO reveal contains 32 nodes of 32 bytes each. A PQ body carries no voluntary exits, credential changes or payload attestations. Their body checks and processing stop at PQ. Requests in the parent payload still run separately.

At PQ the signatures on the block, each slashed header and the execution payload bid are 2,404-byte XMSS signatures. A proposer slashing encodes two signed headers in 5,032 bytes. Earlier forks retain BLS signatures; a Heze proposer slashing is 416 bytes. Signed envelopes are outside this change.

Lean callers supply the fork to `SignedBeaconBlockHeader` and `ProposerSlashing`. On signed blocks, headers and bids, `signature` takes a pre-PQ proof and `xmssSignature` takes a PQ proof. Both encode under the same wire name, `signature`. A derived header retains the signature of its block. Each slashed header is checked under its own signing root and slot epoch, with the key registered for the common proposer index in the checked state.
