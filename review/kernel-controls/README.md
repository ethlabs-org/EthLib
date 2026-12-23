# Historical quorum witness

`KernelControls/QuorumWitnessSetup.lean` uses the [two-step ring control](../pq-ring/README.md).
[EthLib 6c6216cd](https://github.com/ethlabs-org/EthLib/commit/6c6216cd024ef05742c7218ea3dfa98c745d2c99) adapted the witness to the separate Izar and PQ upgrades in [specification b73d7584e](https://github.com/ethlabs-org/consensus-specs/tree/b73d7584ea95e67838d12441c898216855480293/specs).
The witness does not check the direct upgrade. Use the [historical checkout](https://github.com/ethlabs-org/EthLib/tree/d2aa130bad2b757f92fbb2bfc58618540f26ea43/review/kernel-controls) for the original setup.
