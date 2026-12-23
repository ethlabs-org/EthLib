# Historical ring controls

**These controls do not test the direct Heze-to-PQ upgrade.**
[EthLib 4a7f999b](https://github.com/ethlabs-org/EthLib/commit/4a7f999b070b949037181d84c324a0e2e4c2a5fd) adapted `PqRing/BoundaryControl.lean` to two upgrades.
The [historical specification](https://github.com/ethlabs-org/consensus-specs/tree/b73d7584ea95e67838d12441c898216855480293/specs) first upgrades Heze to Izar, then Izar to PQ.
Setting both epochs to 10 still runs both steps at slot 80. It does not exercise the single transition in [Izar 1880af939](https://github.com/ethlabs-org/consensus-specs/tree/1880af939139059909460d27ee8df15dc38fcb4a/specs/izar).

The [historical EthLib snapshot](https://github.com/ethlabs-org/EthLib/tree/d2aa130bad2b757f92fbb2bfc58618540f26ea43/review/pq-ring) preserves the old controls and their dependencies.
