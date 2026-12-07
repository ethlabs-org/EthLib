# PQ top-N specification pins

The reference transition is `ethlabs-org/consensus-specs` at `04fbb6f00` on `pq-fast/inactive-queue-v2`.
A full exit from the inactive set is effective and withdrawable at the next epoch boundary.
A delayed withdrawal does not qualify as an inactive-set exit.
Distinguishing these exits requires nonzero `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` and `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`.
The Lean base is `ethereum/EthLib` at `18c1f8263f2d`.

The combined `pq-fast/top-n-v2` pin is `16a2062cd`.
Its refill vectors set `PQ_FORK_EPOCH` to 2 and count a scheduled activation as a taken place.
It includes the payload vote margin of `a8d15caa7` and reference vector tests for fork selection, rewards, and refill.

`pq-fast/concat-aggregation-v2` at `b1aaa954e` replays the concatenation layer on `3105519e7`.
That base uses a client-chosen XMSS leaf and a PQ payload committee of 128 members on mainnet and 8 on minimal.
The Lean base already implements both, including truncating the committee window and using half the vote-list length as the threshold.
The concatenation layer allows 640 signatures; the top-N layer raises that bound to 1024.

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

The refill transition follows `ethlabs-org/consensus-specs` at `022e4f548` on `pq-fast/inactive-queue-refill-v2`.
Each candidate must have at least the minimum activation balance and no scheduled exit.
The fork writes its epoch into the eligibility field only for registered validators moved to the inactive set.
An unregistered validator keeps its old eligibility epoch.
For an upgrade at `PQ_FORK_EPOCH`, an earlier eligibility epoch cannot match the refill marker.
Refill checks the configured PQ epoch even after a later upgrade changes `state.fork.epoch`.
The marker is an epoch, not a registration bit: this exclusion does not hold for arbitrary input states.

Refill starts once the fork epoch is finalized and consolidation churn exceeds the minimum activation balance.
No request is needed, and scheduling leaves the eligibility epoch unchanged.
A scheduled validator takes a place immediately but earns inactive rewards until activation.

## Proof obligations

`Reachable.isAncestor_full_getHead_of_timely` requires simple majorities for timeliness and availability before PQ.
From PQ each vote also needs `yes > no + floor(n * PROPOSER_SCORE_BOOST / 100)` to override a boosted empty child.
This is the vote branch of `should_extend_payload` at `a8d15caa7`, not a necessary condition when the proposer builds on full.
With 8 positions and 40 percent boost, 5 yes and 3 no gives a majority but a margin of only 2 against a threshold of 3.
The threshold uses the stored vote list length, even for the last pre-fork parent evaluated under PQ rules.
EthLib's single-fork store cannot hold a pre-fork vote list at PQ, so the theorem does not cover that boundary case.

The [EthLib Space ruling](https://ampcode.com/threads/T-01a24dc1-aceb-77e5-8db6-01ca18a2d39d#:~:text=This%20is%20settled) treats the fork-gated margin as the specification's vote override, not an independent assumption about voters.
At 06:50 UTC on 2026-12-07, fradamt answered "Yes" to publishing this PQ-only premise on `work/pq-top-n`.

An empty concatenation verifies against zero statements without calling the single-signature check.
The upstream counterexample using a verifier that rejects every signature therefore no longer applies.

`Run.assignedProposers` cannot promise finite activation epochs for every entry copied into the PQ lookahead.
A copied proposer can move to the inactive set in the same upgrade.
Its index still names a validator.

`FlagsActive.of_upgradeToPq` cannot preserve previous-epoch activity for a demoted validator with a nonzero previous-epoch flag.
The flag is copied, but the validator no longer counts as active in that epoch.
`getUnslashedParticipatingIndices` filters by activity before reading the flag.

`Config.DivisorsPositive` requires a nonzero `INACTIVE_SET_REWARD_QUOTIENT` because inactive rewards divide by it.
The mainnet and minimal configuration proofs cover this divisor, which is 10 in both configurations.
