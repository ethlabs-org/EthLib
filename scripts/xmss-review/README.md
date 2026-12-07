# Reproduce the PQ attestation checks

Run the harness against an EthLib checkout with the production PQ attestation operation enabled. It builds and installs that checkout. All fixture bytes are generated in a new output directory. The parity gate compares the entire serialized post-state, including balances.

Prepare the pinned executable specification in a separate checkout with `uv` and Python 3.12:

```bash
git clone https://github.com/ethlabs-org/consensus-specs.git spec
git -C spec checkout --detach 01c5c89433cd1c4602b5d08104ece6adb996987a
(cd spec && uv sync --python 3.12 --all-extras && uv run python -m pysetup.generate_specs --all-forks)
```

From the EthLib checkout under test, run `bash /path/to/xmss-review/run.sh /path/to/spec /new/output/directory`. Use the same harness for both sides of the reward comparison. On the shared box, run the command through `job`.

For the reward comparison, create worktrees at `b5597437b2b2c96891473022de78e69aed3a8ffc` (A) and `8b937707e984a40f6c1dd41a1c4bf8dcaf0901b7` (B) from this review branch. A is the parent of the reward change with the verifier and the narrow dispatch applied. B adds only the four-file delta of `1388f36b3b49a8099fedad86e13118b39820f720`. In each worktree run the script from this review branch with its own output directory. A should fail the full-post check and print a balance difference at index 5. B should pass. The layout-validation branch at `6f9e233fba8bfe6de34d4c645032b91a6720d9cb` is a separate target, not B.

The signed fixture uses the spec's real XMSS signer and verifier. Only the placeholder's expected post is computed with verification stubbed: the export must reject it with verification enabled. The layout check sends entire states in both directions. Lean changes the expiry of every preregistration before returning the state; both sides compute the full root independently. The 65-entry state tests the minimal wire format above the processing limit and makes no reachability claim. No check here accepts an entire PQ block or collects proposer signatures.
