# Historical PQ attestation checks

**This harness does not test the direct Izar upgrade.** [EthLib 2c2ae7a4](https://github.com/ethlabs-org/EthLib/commit/2c2ae7a4ea565e675cc25ebef3e5da1537f0a6d9) added `Floor.lean` for the [01c5c89433 specification](https://github.com/ethlabs-org/consensus-specs/tree/01c5c89433cd1c4602b5d08104ece6adb996987a).
It checks the old sum of active and reserve balances. Its overflow examples do not test the current core and orbit rule.
Use the historical checkout and specification below to reproduce that comparison.

Run the harness against an EthLib checkout with the production PQ attestation operation enabled. It builds and installs that checkout. All fixture bytes are generated in a new output directory. The parity gate compares the entire serialized post-state, including balances.

Prepare the pinned executable specification in a separate checkout with `uv` and Python 3.12:

```bash
git clone https://github.com/ethlabs-org/consensus-specs.git spec
git -C spec checkout --detach 01c5c89433cd1c4602b5d08104ece6adb996987a
(cd spec && uv sync --python 3.12 --all-extras && uv run python -m pysetup.generate_specs --all-forks)
```

From the EthLib checkout under test, run `bash /path/to/xmss-review/run.sh /path/to/spec /new/output/directory`. Use the same harness for both sides of the reward comparison. On the shared box, run the command through `job`.

This branch tests the denominator at `c7e393f55634392c28278168a9c9d7a416f45171`, with the verifier, attestation operation dispatch and whole-epoch export. The harness writes the matching full post bytes for validator 5, the whole minimal epoch, a previous-epoch two-committee minimal attestation, and current- and previous-epoch mainnet attestations. It prints each byte count, SHA-256 digest and spec hash-tree-root. For the earlier isolated A/B comparison without the whole-epoch export, use the harness at `work/pq-xmss-parity-review`.

The signed fixture uses the spec's real XMSS signer and verifier. Only the placeholder's expected post is computed with verification stubbed: the export must reject it with verification enabled. The layout check sends entire states in both directions. Lean changes the expiry of every preregistration before returning the state; both sides compute the full root independently. The 65-entry state tests the minimal wire format above the processing limit and makes no reachability claim. No check here accepts an entire PQ block or collects proposer signatures.
