> **Review only.** This branch shows the Izar rebuild of the PQ fork at [consensus-specs `0df637d5f`](https://github.com/ethereum/consensus-specs/tree/0df637d5fd58a87d6a21e6c99f728fdc09dc8667/specs/izar) so contributors can base draft work on it. Do not merge it or cite it as released.
>
> **The executable model builds, and 96 test cases upgrade from Heze to Izar as the specification does.** They are the known-answer cases on the minimal preset that end in an Izar state: 15 of `izar-fork`, 48 of `pyspec minimal/izar/fork/fork`, 2 of `izar-transition` and 31 of `pyspec minimal/izar/transition/core`. In each, the whole state matches the specification's: right after the upgrade for the 63 fork cases, and after the last block for the 33 transition cases. These are tests on those states, not a proof that the upgrade always succeeds or that every transition agrees.
>
> **No request can lower a validator's stored maximum at Izar.** consensus-specs PR 6069 ([`0a523c914`](https://github.com/ethereum/consensus-specs/commit/0a523c914337c6d275fbac8fed61fecace6a1ff3)) removed the request that could. From Izar on, a validator already in the registry keeps its stored maximum (`Run.maxEffectiveBalance_eq`). On a run from genesis, every effective balance from Izar on is at most that maximum (`Run.effectiveBalance_le_maxEffectiveBalance`). The second theorem assumes `CapOrder`, the order of the preset's balance limits, which mainnet and minimal meet.
>
> **Accountable safety is still weak at Izar.** For a core of 7,168 members at 2,048 ETH each, 14,680,064 ETH, `accountable_share_direct` leaves about 1% of the core stake accountable over a window of 860 epochs, and nothing from 887 epochs on, even with every observed charge at zero. These figures are [a calculation from the theorem's charges](PQ-FORK.md#the-direct-share-is-small-at-izar), not a Lean result. The theorem places no bound on the charges. Under its premises it states only that the core total is at most three times the accountable stake, plus fixed charges that grow with the window (`directChargesPq`), plus charges observed at the shared state `x` and on the two branches (`directObservedPq`), unless a hash collision or a legacy key collision occurs. Every observed charge lowers the share below these figures, so a window of 860 epochs is no guarantee. The theorem charges churn as if all 8,192 members of the core and orbit held 8,192 ETH each. `accountable_share_directAt` takes a lower limit on that stake as an assumption, and nobody has proved such a limit for a run. This is a gap in what is proved, not a failure that anyone has shown.
>
> **Accountable stake is measured at the shared state `x`.** The theorems do not promise that the same stake can still be slashed when the evidence arrives. No run of these bounds exists on the current Izar rules.
>
> **“Unwithdrawn” describes which validators count.** `accountable_unwithdrawn_share` and its `_exited`, `_one` and `_one_net` variants read the left branch’s registry. They count validators marked slashed or with a withdrawal date after the right branch’s finalized epoch. They weigh those validators at `x`.
>
> **Fast confirmation's proofs rest on those two theorems.** They need stored maxima that never fall and effective balances within them. The guarantee covers only calls whose finalized state is at most two epochs behind.
>
> **The first comparison covered only the state transition.** Independent reviews confirmed five fixes: removal of obsolete preregistration fields, request layout and sweep dispatch, builder deposit credentials, legacy builder exits, and reward and penalty scaling for slashed orbit members.
> The known-answer tests now also run the specification's Izar cases for fork choice, fast confirmation and gossip. They cover the inputs they hold, and do not prove agreement on every input.
>
> 1. Fork choice imports Izar blocks. An Izar block carries no votes of the payload committee, so `recordBlockPtcVotes` records the block with empty votes.
> 2. `isValidIndexedAttestation` gives an error when it reaches an index outside the registry, as the specification does. A signature that fails before that index gives false. Both reject the slashing.
> 3. The gossip decoder and the response chunks for blocks and payload envelopes read the digest of the `pq` tag, which holds the Izar rules. The other response types and the light client answers of the Beacon API still refuse it.
> 4. The XMSS verifier and its test cases follow `py-lean-pq` 0.26.0.
>
> **Fast confirmation requires an anchor after the Izar epoch.** Set `IZAR_FORK_EPOCH` to a finite epoch on the intended schedule. Both default presets leave it at `FAR_FUTURE_EPOCH`, so neither default admits such an anchor. There is no separate PQ activation date.
>
> **The direct upgrade does not guarantee later proposer draws.** For the crossing proof, each of the next three draws needs enough registered validators who remain active and unslashed. See [the upgrade assumptions](PQ-FORK.md#one-epoch-controls-the-direct-upgrade).
>
> **The library and every proof of the `Proofs` target build at this snapshot.** Some files outside that target do not, and [PQ-FORK.md](PQ-FORK.md#files-that-do-not-build) lists them. The build treats warnings as errors, and the declaration check finds no axiom beyond the three standard ones. This shows that each theorem holds as written, about the model. It does not lift the warnings above.

# EthLib

Formally verified Ethereum primitives, written in Lean.
The [site of statements](https://ethereum.github.io/EthLib/) shows each definition with the theorems proved about it.
[SOUNDNESS.md](SOUNDNESS.md) says what a user trusts, and [lists the main theorems](SOUNDNESS.md#what-the-proofs-say).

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
| Cryptography | [`Hash`](EthLib/Cryptography/Hash/) | Keccak-256, Keccak-512, SHAKE256, SHA-256, RIPEMD-160, the BLAKE2b compression function, CRC-32, CRC-32C, HMAC-SHA-256, HKDF, the Concatenation KDF, PBKDF2, scrypt |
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
