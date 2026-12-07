# PQ top-N specification pins

The reference transition is `ethlabs-org/consensus-specs` at `225c0a0bb`, on the concatenation layer at `c7b5adfea`.
The Lean base is `ethereum/EthLib` at `18c1f8263f2d`.

## Signature width

The pinned `specs/_features/pq/beacon-chain.md` defines `XMSS_SIGNATURE_SIZE` as 2404 bytes.
Its pyspec calls `py-lean-pq==0.19.0` to verify one signature.
`stark_verify_aggregates` reads one such signature per public key, in statement order and then key order.
The keys are not part of the proof bytes.

EthLib's `EthLib/Consensus/Xmss.lean` defines `XMSS_SIGNATURE_SIZE` as 1556 bytes.
`XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount` proves equality to the pinned leanVM codec's byte count.
The mismatch also affects single signatures and the SSZ containers that carry them.
This branch keeps EthLib's 1556-byte signatures and its codec theorems.
The proof cap is 1024 signatures at that width.
Parity with `225c0a0bb` covers non-signature behavior only.
Wire parity waits for the reference spec to update py-lean-pq.

## Fork cap

The pinned `compute_validators` sorts registered active validators by exit status, then decreasing effective balance, then increasing registry index.
It takes at most `MAX_ACTIVE_VALIDATORS` indices from that order.
Its deactivation guard requires the pre-fork exit epoch to be `FAR_FUTURE_EPOCH` and execution withdrawal credentials.
An already-exiting validator outside the selected prefix therefore keeps its scheduled exit rather than being made inactive.
The prefix bound alone does not establish a bound on all validators active immediately after upgrade.

## Refill

The refill transition follows `ethlabs-org/consensus-specs` at `df387c873`.
Only a registered inactive validator starts with its eligibility epoch set to the fork epoch.
A request from its withdrawal address naming itself as both consolidation source and target moves that marker to the current epoch.
An ask during the fork epoch leaves the marker unchanged.
Partial withdrawal requests do not ask for a place.
Scheduling uses finalized asks and consolidation churn, and a scheduled validator takes a place immediately but earns inactive rewards until activation.

## Proof obligations

`Run.assignedProposers` cannot promise finite activation epochs for every entry copied into the PQ lookahead.
A copied proposer can move to the inactive set in the same upgrade.
Its index still names a validator.

`FlagsActive.of_upgradeToPq` cannot preserve previous-epoch activity for a demoted validator with a nonzero previous-epoch flag.
The flag is copied, but the validator no longer counts as active in that epoch.
`getUnslashedParticipatingIndices` filters by activity before reading the flag.

The generic slot-totality theorem needs a positive `INACTIVE_SET_REWARD_QUOTIENT` whenever inactive rewards divide by it.
The pinned mainnet and minimal configurations both use 10.
