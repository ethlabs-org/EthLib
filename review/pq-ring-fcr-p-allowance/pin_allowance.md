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
| Threshold | 4 | 23,769.589465088 | 118,847.947325440 | 364,544.000000000 | 4,549,772.852674560 | 8,324,646.452674560 | 4,396,172.852674560 | 8,171,046.452674560 |
| Threshold | 2 | 23,769.589465088 | 23,769.589465088 | 301,056.000000000 | 4,708,339.210534912 | 8,483,212.810534912 | 4,513,267.210534912 | 8,288,140.810534912 |
| Quiet | 4 | 18,737.679801632 | 93,688.399008160 | 364,544.000000000 | −379,589.199008160 | −320,606.799008160 | −533,189.199008160 | −474,206.799008160 |
| Quiet | 2 | 18,737.679801632 | 18,737.679801632 | 301,056.000000000 | −241,150.479801632 | −182,168.079801632 | −436,222.479801632 | −377,240.079801632 |
| 512 compounding | 4 | 18,743.444110112 | 93,717.220550560 | 413,696.000000000 | −428,770.020550560 | −369,787.620550560 | −582,370.020550560 | −523,387.620550560 |
| 512 compounding | 2 | 18,743.444110112 | 18,743.444110112 | 350,208.000000000 | −290,308.244110112 | −231,325.844110112 | −485,380.244110112 | −426,397.844110112 |
| Both orbits of 8,192 ETH | 4 | 56,477.579537056 | 282,387.897685280 | 364,544.000000000 | −568,288.697685280 | −509,306.297685280 | −721,888.697685280 | −662,906.297685280 |
| Both orbits of 8,192 ETH | 2 | 56,477.579537056 | 56,477.579537056 | 301,056.000000000 | −278,890.379537056 | −219,907.979537056 | −473,962.379537056 | −414,979.979537056 |
| Free seat | 4 | 18,854.770479672 | 94,273.852398360 | 372,736.000000000 | −73,857.852398360 | 221,006.147601640 | −227,457.852398360 | 67,406.147601640 |
| Free seat | 2 | 18,854.770479672 | 18,854.770479672 | 309,248.000000000 | 65,049.229520328 | 359,913.229520328 | −130,022.770479672 | 164,841.229520328 |
