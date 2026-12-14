# Mainnet bridge-envelope measurement

The measured envelope is empty at slot 15,856,211, epoch 495,506, offset 19.
Its partials, deficits and rounding allowance sum to 0 Gwei, and coefficient 5 charges 0 ETH.
This is a measurement of a provider-served state, not an independently recomputed SSZ state root or a future PQ run.

The provider is `https://ethereum-beacon-api.publicnode.com`.
The validator response was fetched on 2026-12-12 from 18:03:01 to 18:03:31 UTC, without a status filter.
The pending-partial-withdrawal response was fetched from 18:03:01 to 18:03:02 UTC.
Both requests used state root `0xcf7040b4b8b4f807dcb99a1a24ba8536c97c2bfe0e6076afc31d42412ba5f578`.
They reported non-optimistic execution and a state that was not finalized at retrieval.
`https://lodestar-mainnet.chainsafe.io` returned the same block root and complete header message for slot 15,856,211, including the state root.
The block root is `0xf573afd45a99e1aa8a22dee9b2258045dced454aeaf71a2ab6c3cfad20533dba`.

## The envelope includes pending validators

Every registry index from 0 through 2,422,432 appeared exactly once, in order.
Of these 2,422,433 records, 722,203 were unslashed and had an exit epoch greater than 495,506.
That set includes 722,111 currently active validators and 92 pending validators.
None had effective balance minus actual balance greater than 250,000,000 Gwei.

| Reported status | Count |
| --- | ---: |
| active_ongoing | 671,959 |
| active_exiting | 50,152 |
| pending_initialized | 91 |
| pending_queued | 1 |
| exited_unslashed | 5,393 |
| withdrawal_possible | 1,392 |
| withdrawal_done | 1,693,445 |

The queue holds 1,595 pending partial withdrawals totalling 97,401,039,607,783 Gwei.
Its earliest withdrawable epoch is 495,511.
At depth 4, a call whose finalized state is this state can have call epoch at most 495,508, so the bridge's due window ends by 495,509.
No queue entry falls due by that bound, nor by the depth-2 bound 495,507.
The queued total is not the due amount: the due amount is 0 Gwei.

For each validator, the measurement sums the amounts of its due queue entries and computes `deficit = max(0, effective − actual)`.
It selects an index when the validator is unslashed, its exit epoch exceeds 495,506, and either its due amount is positive or its deficit exceeds 250,000,000 Gwei.
For each selected index it charges `due amount + deficit + 999,999,999 Gwei`, then multiplies the total by 5.
There are no selected indices in this state.
For comparison, the currently active, unslashed set also has zero indices above the downward margin.
Boundary controls for the measurement covered a pending deficit, an exited deficit, a slashed deficit, equality at the margin, one Gwei above it, repeated queue entries and both sides of the due-epoch cutoff.

## The saved responses preserve the source bytes

The `fresh-head.json`, `fresh-second-header.json` and `fresh-partials.json` files are unmodified responses.
The validator response is stored outside Git as the lossless [validators.json.gz release asset](https://github.com/skylenet/EthLib/releases/download/task322-provenance-15856211/validators.json.gz).
Decompressing it gives the original JSON bytes, with SHA-256 `f969023aca64010087444b530296cfa2a58b48e10e27ab5a69a8275dd8c4ce4b`, checked after reassembly.
The served state was not finalized, so this archive is provenance only, not library data.
`fresh-envelope-report.json` records the counts, amounts, fetch times and SHA-256 values of all four raw responses.
The two CSVs retain the per-epoch and five-epoch figures; the large derived window JSON report is omitted.

These observations do not prove the covering lemma, the cap and payment-floor inputs, or the complete bridge bound.
The same-state requests measure the full ruled envelope; they do not identify actual future PQ admissions and displacements.
