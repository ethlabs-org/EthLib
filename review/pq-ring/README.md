# Ring review controls

`lake build PqRing` builds these files. CI does not.

The controls check statements about the core, the orbit and the exits on states at the rules of Izar.
`UpgradeDirect.lean` reads the keys after the direct upgrade from Heze to Izar.

`Model.lean` still defines the two older upgrades, from Heze to Izar and then to PQ. The controls that ran both are removed, with other files that no longer built.
[An earlier commit](https://github.com/ethlabs-org/EthLib/tree/d2aa130bad2b757f92fbb2bfc58618540f26ea43/review/pq-ring) has them, and [PQ-FORK.md](../../PQ-FORK.md#review-files-that-are-removed) says why each one went.
