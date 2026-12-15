# The restated PQ pin allowance on the mainnet rows of EthLib PR 69

Output of `pin_allowance.py`. Amounts are in ETH, exact to the Gwei, maximum-count.
The pin reserve is the allowance, the core charge at an empty cohort and the turnover.
The slack is the vote margin `(3p − 2) · C0` less the pin reserve.
Nothing is queued in the steady rows, so the bridge and separator terms are 0.
The overlay queues the eight-validator trace: 1,984 ETH each in `fin`'s queue, due in E.
The overlay columns are the steady state plus the trace's additive terms, not a reachable state priced end to end.
`quorumReserve` reads partials due by E; the bridge and separator terms read those due by E + 1, as the Lean does.

| Row | Depth | Quorum reserve, full epoch | Allowance | Core charge + turnover | Slack 80% | Slack 90% | Overlay slack 80% | Overlay slack 90% |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Threshold | 4 | 8,397.037998080 | 41,985.189990400 | 91,136.000000000 | 4,900,043.610009600 | 8,674,917.210009600 | 4,746,443.610009600 | 8,521,317.210009600 |
| Threshold | 2 | 8,397.037998080 | 8,397.037998080 | 75,264.000000000 | 4,949,503.762001920 | 8,724,377.362001920 | 4,754,431.762001920 | 8,529,305.362001920 |
| Quiet | 4 | 18,737.679801632 | 93,688.399008160 | 91,136.000000000 | −106,181.199008160 | −47,198.799008160 | −259,781.199008160 | −200,798.799008160 |
| Quiet | 2 | 18,737.679801632 | 18,737.679801632 | 75,264.000000000 | −15,358.479801632 | 43,623.920198368 | −210,430.479801632 | −151,448.079801632 |
| 512 compounding | 4 | 18,743.444110112 | 93,717.220550560 | 140,288.000000000 | −155,362.020550560 | −96,379.620550560 | −308,962.020550560 | −249,979.620550560 |
| 512 compounding | 2 | 18,743.444110112 | 18,743.444110112 | 124,416.000000000 | −64,516.244110112 | −5,533.844110112 | −259,588.244110112 | −200,605.844110112 |
| Both orbits of 2,048 ETH | 4 | 29,633.721993504 | 148,168.609967520 | 91,136.000000000 | −160,661.409967520 | −101,679.009967520 | −314,261.409967520 | −255,279.009967520 |
| Both orbits of 2,048 ETH | 2 | 29,633.721993504 | 29,633.721993504 | 75,264.000000000 | −26,254.521993504 | 32,727.878006496 | −221,326.521993504 | −162,344.121993504 |
| Free seat | 4 | 6,551.172494936 | 32,755.862474680 | 93,184.000000000 | 267,212.137525320 | 562,076.137525320 | 113,612.137525320 | 408,476.137525320 |
| Free seat | 2 | 6,551.172494936 | 6,551.172494936 | 77,312.000000000 | 309,288.827505064 | 604,152.827505064 | 114,216.827505064 | 409,080.827505064 |
