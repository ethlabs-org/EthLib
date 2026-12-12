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
| Threshold | 4 | 23,769.589465088 | 118,847.947325440 | 251,904.000000000 | 4,662,412.852674560 | 8,437,286.452674560 | 4,508,812.852674560 | 8,283,686.452674560 |
| Threshold | 2 | 23,769.589465088 | 23,769.589465088 | 203,776.000000000 | 4,805,619.210534912 | 8,580,492.810534912 | 4,610,547.210534912 | 8,385,420.810534912 |
| Quiet | 4 | 18,737.679801632 | 93,688.399008160 | 251,904.000000000 | −266,949.199008160 | −207,966.799008160 | −420,549.199008160 | −361,566.799008160 |
| Quiet | 2 | 18,737.679801632 | 18,737.679801632 | 203,776.000000000 | −143,870.479801632 | −84,888.079801632 | −338,942.479801632 | −279,960.079801632 |
| 512 compounding | 4 | 18,743.444110112 | 93,717.220550560 | 301,056.000000000 | −316,130.020550560 | −257,147.620550560 | −469,730.020550560 | −410,747.620550560 |
| 512 compounding | 2 | 18,743.444110112 | 18,743.444110112 | 252,928.000000000 | −193,028.244110112 | −134,045.844110112 | −388,100.244110112 | −329,117.844110112 |
| Both orbits of 8,192 ETH | 4 | 56,477.579537056 | 282,387.897685280 | 251,904.000000000 | −455,648.697685280 | −396,666.297685280 | −609,248.697685280 | −550,266.297685280 |
| Both orbits of 8,192 ETH | 2 | 56,477.579537056 | 56,477.579537056 | 203,776.000000000 | −181,610.379537056 | −122,627.979537056 | −376,682.379537056 | −317,699.979537056 |
| Free seat | 4 | 18,854.770479672 | 94,273.852398360 | 260,096.000000000 | 38,782.147601640 | 333,646.147601640 | −114,817.852398360 | 180,046.147601640 |
| Free seat | 2 | 18,854.770479672 | 18,854.770479672 | 211,968.000000000 | 162,329.229520328 | 457,193.229520328 | −32,742.770479672 | 262,121.229520328 |
