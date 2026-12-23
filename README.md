> **Review only.** This branch shows the Izar rebuild of the PQ fork at consensus-specs `1880af939` so contributors can base draft work on it. Do not merge it or cite it as released.
>
> **The executable model builds and passes four upgrade tests.** Four direct Heze-to-Izar upgrades matched all 42 fields and the native state root. These checks do not establish transition equivalence.
>
> **The accountable-safety bounds are not valid for Izar.** A sweep request can lower a validator’s stored maximum below its effective balance. The effective balance can fall later without an exit. `StakeFall.window_fall_charged` misses that loss.
> Do not use `accountable_share_direct`, its net or `At` forms, or `accountable_safety_of_wsPeriodPq` for Izar. They can undercount a loss when **honest validators** have effective balances above their stored maxima and lose that weight on only one branch. No one has run that case. Consolidation targets that exit with more stake than they booked are already charged at Electra and Izar.
>
> **The Python run does not disprove these theorems.** They weigh double voters at the shared state `x`, where the double voters held 33.4% of the core. They make no promise about the later amount available to slash. In the 26-validator run (`b0ed6f5e2`), conflicting checkpoints finalized and only 0.53% of the original core remained slashable when the evidence arrived. Losing the double voters’ own weight does not change their weight at `x`.
> A guarantee about that later amount needs a specification fix. Rejecting thresholds below effective balance left 38.5% slashable in the comparison run, which also finalized conflicting checkpoints. The runs used scaled rewards and applied slashings directly. They are not Lean replays.
>
> **“Unwithdrawn” describes which validators count.** `accountable_unwithdrawn_share` and its `_exited`, `_one` and `_one_net` variants read the left branch’s registry. They count validators marked slashed or with a withdrawal date after the right branch’s finalized epoch. They weigh those validators at `x`. The example satisfies these bounds even though almost none of that stake remained available to slash.
>
> **We are checking the Izar fast-confirmation results for the same gap.** Their proofs also rely on the stored maximum never falling and effective balance never exceeding it. Both assumptions can fail. We have not established whether the conclusions fail.
>
> **The first comparison covered the state transition. It did not cover fork choice or peer-to-peer gossip.** Independent reviews confirmed five fixes: removal of obsolete preregistration fields, request layout and sweep dispatch, builder deposit credentials, legacy builder exits, and reward and penalty scaling for slashed orbit members. Broader checks found the following differences from the Izar specification.
>
> 1. **Fork choice cannot import a new Izar block.** `addBlock` calls `recordBlockPtcVotes`, which returns `forkNotYetSpecified` from `.pq` (Izar) onward. Even if the state transition succeeds, the handler cannot grow the store beyond its anchor. Already-known blocks can still take the no-op path. Do not rely on fork choice, fast confirmation or safety results about these stores to describe a growing Izar chain.
> 2. **An attester slashing can name a validator outside the registry.** The specification rejects the invalid index. `isValidIndexedAttestation` instead passes an all-zero XMSS key to the signature checker. With `SignatureChecks.acceptAll` the model can accept a block the specification rejects. Agreement here would require that no signature verifies under the zero key. This has not been proved.
> 3. **Attester-slashing gossip lacks the Izar clock check.** With an Izar store and a clock before `IZAR_FORK_EPOCH`, the specification says to ignore the message. `validateAttesterSlashing` takes no clock argument and can accept it.
> 4. **The network decoders reject Izar messages.** The gossip decoder rejects the PQ fork digest. The request and response protocols also reject that digest for beacon blocks and execution payload envelopes.
> 5. **This review snapshot still uses `py-lean-pq` 0.24.0b1.** Its verifier rejects signatures from the pinned 0.26.0 implementation.
>    The [separate verifier fix](https://github.com/ethlabs-org/EthLib/commit/8cd7a974083ceea02c6e1baa90176d786ae24b1f) passed the 32 Izar checks with real signature verification.
>    That fix is not in this snapshot. The older known-answer cases still need a separate check.
>
> **Four fast-confirmation statements apply to no run.** In `FastConfirmationSafety.lean`, the mainnet and minimal forms of `confirmedWalk_end_on_honest_heads_pq`, including both `_of_windowsRead` variants, require `config.PQ_FORK_EPOCH < getCurrentEpoch anchorState`.
> `ScheduledFrom` sets the fork epochs through Izar but leaves `PQ_FORK_EPOCH` at `FAR_FUTURE_EPOCH` on both presets.
> No epoch exceeds that value, even when Izar has a finite start epoch.
>
> **The slot proofs assume success of a different upgrade.** In `Totality/ChainHolds.lean`, `PqUpgradeOkAt` asks for `upgradeToIzar` at Heze and `upgradeToPq` at the intermediate `.izar` tag.
> `upgradeNext` calls `upgradeToIzar1880` directly from Heze to `.pq`.
> The `PqUpgradesOk` premise therefore does not supply success of the upgrade that runs.
>
> **Earlier proof checks do not carry over.** Some proofs still refer to removed preregistration fields. In `Transition/OrbitScale.lean`, the statements of `scaleOrbitDeltas_ok`, `scaleOrbitDeltas_eq_of_ok` and `scaleOrbitDeltas_ok_iff` are false for mixed orbits. With five candidates and two seats they predict a penalty of 7 for a slashed member whose penalty stays at 3. This also affects `Transition/Totality/Rewards.lean`.
>
> **The full `Proofs` library does not build.** `EthLib/Consensus/Proofs/Transition/Totality/Bound.lean:183` contains a false statement, `withdrawalMaxEffectiveBalance_le_capMaxAt`. Its tactic script is not a checked proof. It contains no `sorry` and does not declare the result as an axiom.
>
> The statement limits every validator’s cap to 2,048 ETH from Electra onward on mainnet. Izar allows an 8,192 ETH cap. For example, with that cap from a finalized self-registration, 2,048 ETH effective and 2,050 ETH actual, the upgrade raises the effective balance to 2,050 ETH. Rewards read that value.
>
> **Do not rely on the affected proofs.** The false lemma feeds proofs of epoch and slot totality, chain preservation, fast confirmation, the genesis quorum, and the PQ accountable-safety drift and share bounds. These proofs need repair. This does not establish that their conclusions are false.
>
> Treat `Totality/Bound`, its callers in `Totality/EpochElectra`, `Totality/RunStep`, `Transition/ValidatorStep` and `PinDriftBound/BalanceBounds`, and downstream proofs including `Totality/Rewards` and `Totality/ChainRun` as unverified. The direct Izar upgrade success theorem and its genesis-run form are also open. Do not rely on the full Totality, supply or direct safety proofs for this snapshot.

# EthLib

Formally verified Ethereum primitives, written in Lean.
EthLib is intended to be the shared home for Ethereum definitions and proofs, so that Lean projects can build on a common implementation instead of each maintaining its own.
Some of these primitives can also be used by Ethereum clients via bindings.
Clients may use the bindings temporarily until a native implementation exists, or permanently if the performance of this library is sufficient.

## Architecture

EthLib is organised in layers, from the bytes and integers of every specification up to the two protocol layers and the Engine layer above them.
A module imports only from its own layer or from those below it, and the execution and consensus layers never import each other.

[ARCHITECTURE.md](ARCHITECTURE.md) gives the scope, the rules behind each layer, the types that modules share and how forks are written.

## Where things live

| Layer | Module | What it specifies |
| --- | --- | --- |
| Base | [`U256`](EthLib/Base/U256.lean) | the 256-bit word of the EVM, and its two's complement reading |
| Cryptography | [`Hash`](EthLib/Cryptography/Hash/) | Keccak-256, Keccak-512, SHA-256, RIPEMD-160, the BLAKE2b compression function, CRC-32, CRC-32C, HMAC-SHA-256, HKDF, the Concatenation KDF, PBKDF2, scrypt |
| Cryptography | [`Secp256k1`](EthLib/Cryptography/Secp256k1/) | the secp256k1 curve, ECDSA, public key recovery, addresses |
| Cryptography | [`Secp256r1`](EthLib/Cryptography/Secp256r1/) | the secp256r1 curve, also called P-256, and ECDSA verification |
| Cryptography | [`AltBn128`](EthLib/Cryptography/AltBn128/) | the alt_bn128 curve of EIP-196 and EIP-197, also called BN254, and its pairing |
| Cryptography | [`Aes`](EthLib/Cryptography/Aes/) | the AES block cipher for 128-bit and 256-bit keys, and the CTR and GCM modes |
| Cryptography | [`Ethash`](EthLib/Cryptography/Ethash/) | the proof of work before Paris: its sizes, seed, cache, dataset items and loop |
| Cryptography | [`Bls`](EthLib/Cryptography/Bls/) | BLS12-381, BLS signatures and validator key derivation |
| Cryptography | [`Kzg`](EthLib/Cryptography/Kzg/) | KZG commitments to blobs and cells |
| Cryptography | [`Merkle`](EthLib/Cryptography/Merkle/) | the perfect binary Merkle tree that SSZ builds on |
| Serialization | [`Rlp`](EthLib/Serialization/Rlp/) | Recursive Length Prefix, the encoding of the execution layer |
| Serialization | [`Ssz`](EthLib/Serialization/Ssz/) | Simple Serialize and its merkleization, the encoding of the consensus layer |
| Networking | [`Encoding`](EthLib/Networking/Encoding/) | the protobuf varint of req/resp messages |
| Networking | [`Enr`](EthLib/Networking/Enr/) | Ethereum Node Records of EIP-778, their text form, the "v4" identity scheme, node IDs and the consensus entries |
| Networking | [`Snappy`](EthLib/Networking/Snappy/) | Snappy block decompression and compression, and the framing format |
| Networking | [`Gossip`](EthLib/Networking/Gossip/) | topic strings, the message ID, the size limits and gossipsub parameters, and the attestation subnets of a node |
| Networking | [`Discv5`](EthLib/Networking/Discv5/) | the node distance, the "v4" handshake cryptography, the packets and the messages of discv5 |
| Networking | [`ReqResp`](EthLib/Networking/ReqResp/) | the `ssz_snappy` encoding of requests and response chunks, with its size bounds |
| Networking | [`Discv4`](EthLib/Networking/Discv4/) | the packets of discv4, with EIP-8 and EIP-868 |
| Networking | [`Rlpx`](EthLib/Networking/Rlpx/) | the RLPx transport: its ECIES encryption, its handshake and its frames |
| Networking | [`Devp2p`](EthLib/Networking/Devp2p/) | the Hello, Disconnect, Ping and Pong messages of the "p2p" capability |
| Execution | [`Fees`](EthLib/Execution/Fees/) | the EIP-1559 base fee and the blob base fee |
| Execution | [`Evm`](EthLib/Execution/Evm/) | the opcodes of each fork, the stack, frame and memory of the EVM, its stack and memory instructions, and the gas prices |
| Execution | [`Precompiles`](EthLib/Execution/Evm/Precompiles/) | all 18 precompiles, from ECRECOVER to P256VERIFY, each run by address from the fork that adds it |
| Execution | [`State`](EthLib/Execution/State/) | accounts, the state, the state and storage roots, and the writes of a block and a transaction with their rollback |
| Execution | [`Transactions`](EthLib/Execution/Transactions/) | the five kinds of transaction, their bytes and hashes, the sender at each fork, and the intrinsic gas and validity of one transaction |
| Execution | [`Blocks`](EthLib/Execution/Blocks/) | the header, withdrawals, logs, receipts and block of each fork, the logs bloom filter, the header hash, and before Paris the difficulty, the proof of work, the ommers, the rewards and the DAO Fork |
| Execution | [`Trie`](EthLib/Execution/Trie/) | the root of the Merkle Patricia Trie, plain and secured, its Merkle proofs, and the hex-prefix encoding of its paths |
| Consensus | [`Consensus`](EthLib/Consensus/) | the configuration, presets and constants, slots and epochs, the fork of an epoch, signing domains, the swap-or-not shuffle and committees, containers with the execution payload, the custody of data columns, the gossip topics of each fork and the subnets of messages, the request and response messages, the weak subjectivity period of a checkpoint, the duties of an honest validator and what it puts in a block it proposes, and models of Casper FFG and the LMD-GHOST fork choice |
| Engine | [`Engine`](EthLib/Engine/) | the Engine API between the two protocol layers, with its JSON form, its authentication and its methods, the execution block of a payload, the execution engine of the beacon chain, the payload attributes event of the Beacon API, and an execution node that keeps what the Engine API tells it |

The theorems about a module live under `Proofs/` in its layer, and the C exports that the bindings call under `Exports/`.

[`SOUNDNESS.md`](SOUNDNESS.md) says what the proofs establish, and what each use of EthLib trusts on top of them.

## Contributing

Read [CONTRIBUTING.md](CONTRIBUTING.md) first.
It sets the rules and the terms under which you contribute.

### Prerequisites

Install [uv](https://docs.astral.sh/uv/getting-started/installation/) for repository Python checks.
CI uses uv 0.13.6.
The soundness checks select Python 3.12, which uv downloads if needed.

Install [elan](https://github.com/leanprover/elan):

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Download [Mathlib](https://github.com/leanprover-community/mathlib4):

```bash
lake exe cache get
```

### Building

Compile the primitives and check every proof:

```bash
lake build
```

[BUILDING.md](BUILDING.md) covers module boundaries, CI caching and build timing reports.
When you refresh the dependencies, use `lake --keep-toolchain update`, so that the toolchain stays the one Mathlib expects.

### Testing

From the repository root, run the soundness checks used by CI:

```bash
uv run --no-project --python 3.12 python scripts/soundness_facts.py --check
uv run --no-project --python 3.12 python -m unittest discover -s scripts -p 'test_soundness_facts.py'
```

These checks use only the standard library.
`--no-project` runs them without installing the native bindings.

Run the binding test suite:

```bash
uv sync --frozen --extra test
uv run --no-sync pytest -n auto
```

`-n auto` runs one test process per core.
Run `uv sync --frozen --extra test` again after changing Lean or C sources.
Sync rebuilds the native extension when its source or build inputs change.
`uv run --no-sync` tests that build.
