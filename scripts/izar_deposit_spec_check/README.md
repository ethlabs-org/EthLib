# Izar deposit path: spec check fixtures (pq-orbit-swarm task 586)

These fixtures compare the deposit path of `work/fradamt/izar-base` at `5934f106e5c1ee5ae2945d1fba60b2cdb6946ffd` with the executable spec at consensus-specs `1880af939139059909460d27ee8df15dc38fcb4a`.
Each expected outcome comes from reading the spec; none comes from EthLib.
None of the scripts has been run yet.

Spec lines are in `specs/izar/beacon-chain.md` unless they say `fork.md`.
Lean lines are at the EthLib base above.

| Case | Spec decides at | Lean models at | Spec outcome |
| --- | --- | --- | --- |
| 1a. Zero credentials, new XMSS key | `apply_pending_deposit` :2518–2519 | `applyPendingDeposit`, Transition/Operations.lean:542 | No validator and no balance. The amount takes churn (:2633) and leaves the queue (:2637) |
| 1b. Zero credentials, existing XMSS key | `apply_pending_deposit` :2537–2540 | Operations.lean:570, `depositTargetPosition` :507 | The existing validator is topped up; the credentials are not read |
| 1c. Zero credentials, legacy BLS key pending from the upgrade | `compute_deposit_pubkey` :1555–1557, then :2518–2519 | `computeValidatorDepositPubkey`, DepositPubkey.lean:79; Operations.lean:542 | As 1a |
| 1d. A deposit request that names a BLS key | `process_deposit_request` :3605–3606 | `processDepositRequest`, Operations.lean:657 | Ignored, not queued |
| 2a. `0x01` credentials | `get_validator_from_deposit` :3654–3669 | `getValidatorFromDeposit` Operations.lean:435–445, `depositExecutionAddress` ExecutionAddress.lean:36 | Address = bytes 12..31; bytes 1..2 are zero, so the stored maximum is `MAX_EFFECTIVE_BALANCE_IZAR` |
| 2b. `0x02` credentials, bytes 1..2 = `00 08` | :3654–3655 with `bytes_to_uint16` :1281–1286 | `getDepositMaxEffectiveBalance`, Operations.lean:404 | Stored maximum 2,048 ETH (little-endian) |
| 2c. `0x02` credentials, bytes 1..2 = `00 40` | :3659–3660 | Operations.lean:404 | 16,384 ETH is above the cap, so the stored maximum is 8,192 ETH |
| 3a. Legacy key, prefix `0x03`, nonzero address | :2518 (only `0x00` refused), :2532–2536, `is_fully_withdrawable_validator` :1690–1692, sweep :2970 | Operations.lean:542, :553–560; `hasWithdrawalAddress` Withdrawals.lean:66, `isFullyWithdrawableValidator` :75 | A record exits at the current epoch and is fully withdrawable at epoch + 256, to bytes 12..31 |
| 3b. Legacy key, `0x01` prefix, zero address | :1690–1692, :1724–1730 | Withdrawals.lean:66, :75 | The record exits but is never withdrawable, so nothing is refunded |

## Commands, once runs are cleared

Spec side, in a consensus-specs checkout at the pin:

```bash
make build
uv run python <EthLib>/scripts/izar_deposit_spec_check/generate.py --out /tmp/izar-586
```

The script asserts each spec outcome above, so a failing assert means the reading was wrong.

Model side, in EthLib with the Python bindings built for each commit named.
`701bccb1b` on `izar-base` lets `deposit_request` and `pending_deposits` accept the `pq` tag.

```bash
# With the bindings of a 5934f106e build, this script from the branch records the Gloas digests.
uv run --no-project --python 3.12 python scripts/izar_deposit_spec_check/replay.py record /tmp/izar-586-gloas.json
# On a build of 701bccb1b, or of this branch:
uv run --no-project --python 3.12 python scripts/izar_deposit_spec_check/replay.py fixtures /tmp/izar-586
uv run --no-project --python 3.12 python scripts/izar_deposit_spec_check/replay.py compare /tmp/izar-586-gloas.json
uv run --no-project --python 3.12 python scripts/izar_deposit_spec_check/replay.py churn /tmp/izar-586
```

`fixtures` must match every `post`, `compare` must find the same digests, and `churn` must see a rejection.
