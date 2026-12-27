# Kernel controls

`lake build KernelControls` builds these files. CI does not.
[BUILDING.md](../../BUILDING.md#kernel-controls) lists what each one checks and how much memory it needs.

`BalanceWeightsWitnessControl` does not build now, as [PQ-FORK.md](../../PQ-FORK.md#review-files-that-are-removed) says.

The honest core quorum witness ran on the older two-step upgrade and is removed.
[An earlier commit](https://github.com/ethlabs-org/EthLib/tree/d2aa130bad2b757f92fbb2bfc58618540f26ea43/review/kernel-controls) has it.
