# ChainHolds reader-site wiring, diagnostic

`wiring.patch` applies to a local rebuild of T-5a51cb98's combined scratch tree.
It is a diagnostic, not a landing candidate.

The tree is d7fc7e88c with these clean merges, in order:

```text
300ebe7d7 f81fcd807 385d6b0e4 b7d9f79e8 aecb18f09 c1b4d5a87 faf776098
640de7c74 a7fa882b1 a61085d8d 70d1b2d69 454507ade e959c3b07 b8c31492c
04d20870e c7141ac26 85798cd03 9e9504ec9 0e3aea9ec
```

The patch includes the getTotalActiveBalance_toNat_of_within rename from 7505836486.

Checked with T-5a51cb98's error-tolerant probe. Probe results are not module passes.
ChainHolds and ChainBlock report 0 errors and 0 warnings.
Run, ChainRun and Includable fail where they do not yet pass the new PQ inputs.
