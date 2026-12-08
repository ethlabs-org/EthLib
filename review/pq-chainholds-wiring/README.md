# ChainHolds reader-site wiring, diagnostic

`wiring.patch` applies to a local rebuild of T-5a51cb98's combined scratch tree.
It is a diagnostic, not a landing candidate.

The tree is d7fc7e88c with these clean merges, in order:

```text
300ebe7d7 f81fcd807 385d6b0e4 b7d9f79e8 aecb18f09 c1b4d5a87 faf776098
640de7c74 a7fa882b1 a61085d8d 70d1b2d69 454507ade e959c3b07 b8c31492c
04d20870e c7141ac26 85798cd03 9e9504ec9 0e3aea9ec 62eeefaa9 aaeca4755
a1fdaf895 17723de99 fb555ab08 94bd4d281
```

a1fdaf895 is lane B's frozen fallback head, 17723de99 is T-e4cb31ac's RunStep with
`Config.PqQuotientsFit`, fb555ab08 is T-bdd057f0's unexited-stake lemmas, and 94bd4d281 is Q-mono's capped block
charge (`blockChargeAt`, `RunCharged`'s `perBlock`). The patch adapts two
readers to lane B's c994ae3de, which drops `within` from `reserveRewards_balanceSum_le_of_head`
(Supply, EpochElectra), and extends the rename below to ReserveCredits.

62eeefaa9 is lane C's `epochConsolidationChargeAt` switch, and aaeca4755 is Q-mono's
`RunCharged.room`. The patch does not use RegistrationsUnexited from 0e3aea9ec.

The patch imports `EthLib.Consensus.Proofs.Transition.PqUnqueuedExit`, which it does not contain.
Add that file from 9b8de544c (work/caspar/pq-active-kept) before applying the patch.

The patch includes the getTotalActiveBalance_toNat_of_within rename from 7505836486.

It carries batch 18 (#2 7507939159) and the batch 24 rulings (#2 7508260613):

- the `registrations` field in ChainHolds and RunHolds;
- `delays : config.UpgradeDelayFits` in place of `crossing`;
- from PQ, the run charge of the consolidation queue (`ChainEpochInputs`, `EpochInputsAtEnds`,
  `ChainInputsReached`), turned into the room by `RunCharged.room`;
- the PQ arm of the reserve issuance as an explicit `sorry` in `ChainHolds.of_advanceSlot`,
  open until lane B's charge is wired;
- the public `advanceSlotsAcross_fork_lt_pq` in RunHypotheses, which the two witness theorems read;
- Q-mono's `ChainConditions.consolidationDominated` patch (3aa1b9e95), with `ChainEpochInputs` on
  `RunCharged … (blockChargeAt preset)` and `dominated` threaded through Run.lean (#2 7510342861);
- the `RunStart` fields of `work/caspar/pq-runstart-ghost-fields` 4a85c1d1f (also in this patch);
- `quotients : config.PqQuotientsFit` beside `delays`, for RunStep's `processEpoch_exists_ok_of_run`
  (#2 7509590192); both reserve sites read the one open lemma `reserveIssuanceAt_open`.

The statements are on #2 (7508711191, 7509590192, 7510342861).

Checked with T-5a51cb98's error-tolerant probe. Probe results are not module passes.
RunHypotheses, ChainBlock, Run and ChainRun report 0 errors and 0 warnings.
ChainHolds reports 0 errors and 1 warning, the `sorry` of the open reserve arm.
ReserveCredits, Supply, EpochElectra and UnexitedStake report 0 errors.
RunStep reports only its earlier `hegota` error (line 754 here), and RunUpgrades only its
earlier `hegota → pq` upgrade errors (lines 346, 611, 712).
AltairWitness reports only its earlier `validatorPreregistrations` error.
Includable reports only earlier errors at lines 48, 227, 251, 283 and 352, outside the edited
theorems.
