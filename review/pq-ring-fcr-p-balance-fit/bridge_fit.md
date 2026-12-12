# `BridgeFits` on the mainnet rows of EthLib PR 69

Output of `bridge_fit.py`: `python3 bridge_fit.py > bridge_fit.md` writes it again.
Amounts are in ETH, exact to the Gwei.
A negative slack is a shortfall, where `BridgeFits` is false.

## Terms by row and depth

Each row is a steady state: the quorum reserve at every epoch end equals the call's.
Nothing exits in the window, so the cohort is empty and `6 · pinUplift` is 0.
In the rows as stated nothing is queued and nothing departs.
The bridge is then the price drop of an admitted orbit member that missed its flags.
Participation does not enter `BridgeFits`, so the slack is the same at 80% and 90%.

| Row | Depth | Allowance | Branch A | Branch B | Bridge | 6 · uplift | Slack at 80% | Slack at 90% |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Threshold (row as stated) | 4 | 118,847.947325440 | 2 × = 47,539.178930176 | 3 × = 71,308.768395264 | 0.000000000 | 0 | 0.000000000 | 0.000000000 |
| Threshold (separator on branch B only) | 4 | 118,847.947325440 | 2 × = 47,539.178930176 | 3 × = 71,308.768395264 | 15,872.000000000 | 0 | −15,872.000000000 | −15,872.000000000 |
| Threshold (separator on both branches, B one epoch past the call) | 4 | 118,847.947325440 | 2 × = 47,539.178930176 | 3 × = 71,308.768395264 | 47,616.000000000 | 0 | −47,616.000000000 | −47,616.000000000 |
| Threshold (separator on both branches, counted state = call's state) | 4 | 118,847.947325440 | 2 × = 47,539.178930176 | 2 × = 47,539.178930176 | 47,616.000000000 | 0 | −23,846.410534912 | −23,846.410534912 |
| Threshold (no core update in either branch) | 2 | 23,769.589465088 | 0 × = 0.000000000 | 1 × = 23,769.589465088 | 0.000000000 | 0 | 0.000000000 | 0.000000000 |
| Quiet (row as stated) | 4 | 93,688.399008160 | 2 × = 37,475.359603264 | 3 × = 56,213.039404896 | 0.000000000 | 0 | 0.000000000 | 0.000000000 |
| Quiet (separator on branch B only) | 4 | 93,688.399008160 | 2 × = 37,475.359603264 | 3 × = 56,213.039404896 | 15,872.000000000 | 0 | −15,872.000000000 | −15,872.000000000 |
| Quiet (separator on both branches, B one epoch past the call) | 4 | 93,688.399008160 | 2 × = 37,475.359603264 | 3 × = 56,213.039404896 | 47,616.000000000 | 0 | −47,616.000000000 | −47,616.000000000 |
| Quiet (separator on both branches, counted state = call's state) | 4 | 93,688.399008160 | 2 × = 37,475.359603264 | 2 × = 37,475.359603264 | 47,616.000000000 | 0 | −28,878.320198368 | −28,878.320198368 |
| Quiet (no core update in either branch) | 2 | 18,737.679801632 | 0 × = 0.000000000 | 1 × = 18,737.679801632 | 0.000000000 | 0 | 0.000000000 | 0.000000000 |
| 512 compounding (row as stated) | 4 | 93,717.220550560 | 2 × = 37,486.888220224 | 3 × = 56,230.332330336 | 0.000000000 | 0 | 0.000000000 | 0.000000000 |
| 512 compounding (separator on branch B only) | 4 | 93,717.220550560 | 2 × = 37,486.888220224 | 3 × = 56,230.332330336 | 15,872.000000000 | 0 | −15,872.000000000 | −15,872.000000000 |
| 512 compounding (separator on both branches, B one epoch past the call) | 4 | 93,717.220550560 | 2 × = 37,486.888220224 | 3 × = 56,230.332330336 | 47,616.000000000 | 0 | −47,616.000000000 | −47,616.000000000 |
| 512 compounding (separator on both branches, counted state = call's state) | 4 | 93,717.220550560 | 2 × = 37,486.888220224 | 2 × = 37,486.888220224 | 47,616.000000000 | 0 | −28,872.555889888 | −28,872.555889888 |
| 512 compounding (no core update in either branch) | 2 | 18,743.444110112 | 0 × = 0.000000000 | 1 × = 18,743.444110112 | 0.000000000 | 0 | 0.000000000 | 0.000000000 |
| Both orbits of 8,192 ETH (row as stated) | 4 | 282,387.897685280 | 2 × = 112,955.159074112 | 3 × = 169,432.738611168 | 6.000000000 | 0 | −6.000000000 | −6.000000000 |
| Both orbits of 8,192 ETH (separator on branch B only) | 4 | 282,387.897685280 | 2 × = 112,955.159074112 | 3 × = 169,432.738611168 | 15,872.000000000 | 0 | −15,872.000000000 | −15,872.000000000 |
| Both orbits of 8,192 ETH (separator on both branches, B one epoch past the call) | 4 | 282,387.897685280 | 2 × = 112,955.159074112 | 3 × = 169,432.738611168 | 47,616.000000000 | 0 | −47,616.000000000 | −47,616.000000000 |
| Both orbits of 8,192 ETH (separator on both branches, counted state = call's state) | 4 | 282,387.897685280 | 2 × = 112,955.159074112 | 2 × = 112,955.159074112 | 47,616.000000000 | 0 | 8,861.579537056 | 8,861.579537056 |
| Both orbits of 8,192 ETH (no core update in either branch) | 2 | 56,477.579537056 | 0 × = 0.000000000 | 1 × = 56,477.579537056 | 0.000000000 | 0 | 0.000000000 | 0.000000000 |
| Free seat (row as stated) | 4 | 94,273.852398360 | 2 × = 37,709.540959344 | 3 × = 56,564.311439016 | 0.000000000 | 0 | 0.000000000 | 0.000000000 |
| Free seat (separator on branch B only) | 4 | 94,273.852398360 | 2 × = 37,709.540959344 | 3 × = 56,564.311439016 | 15,872.000000000 | 0 | −15,872.000000000 | −15,872.000000000 |
| Free seat (separator on both branches, B one epoch past the call) | 4 | 94,273.852398360 | 2 × = 37,709.540959344 | 3 × = 56,564.311439016 | 47,616.000000000 | 0 | −47,616.000000000 | −47,616.000000000 |
| Free seat (separator on both branches, counted state = call's state) | 4 | 94,273.852398360 | 2 × = 37,709.540959344 | 2 × = 37,709.540959344 | 47,616.000000000 | 0 | −28,761.229520328 | −28,761.229520328 |
| Free seat (no core update in either branch) | 2 | 18,854.770479672 | 0 × = 0.000000000 | 1 × = 18,854.770479672 | 0.000000000 | 0 | 0.000000000 | 0.000000000 |

## The rows as stated: an orbit member's penalty and the bridge it gives

| Row | Penalty per orbit epoch | Effective after 2 epoch ends | Bridge at depth 4 |
|---|---:|---:|---:|
| Threshold | no validator outside the core |  | 0.000000000 |
| Quiet | 0.003668876 | 32.000000000 | 0.000000000 |
| 512 compounding | 0.003668876 | 32.000000000 | 0.000000000 |
| Both orbits of 8,192 ETH | 0.665900413 | 8,190.000000000 | 6.000000000 |
| Free seat | no validator outside the core |  | 0.000000000 |

## The uplift of one cohort member

`pinUplift` charges each cohort member its cap above its effective balance at the split.
It is 0 in the rows as stated; this is the cost of one member, in ETH.

| Row | Uplift | Times six |
|---|---:|---:|
| Threshold | 6,144 (cap 8,192, effective 2,048) | 36,864 |
| Quiet | 0 (cap 32, effective 32) | 0 |
| 512 compounding | 2,016 (cap 2,048, effective 32) | 12,096 |
| Both orbits of 8,192 ETH | 0 (cap = effective) | 0 |
| Free seat | cap − 160 (the row states no cap) | 6 × (cap − 160) |

## For sizing only: the vote margin that the pin reserve leaves

Not part of `BridgeFits`.
The margin is `(3p − 2) · C0`.
Within depth 4 the pin reserve is `pinCallAllowance + pinCoreCharge + pinTurnover`.
The last two columns also pay the separator's 47,616 ETH from the margin at depth 4.

| Row | Depth | Margin 80% | Margin 90% | Pin reserve | Left 80% | Left 90% | Left 80%, bridge paid | Left 90%, bridge paid |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Threshold | 4 | 5,033,164.800000000 | 8,808,038.400000000 | 370,751.947325440 | 4,662,412.852674560 | 8,437,286.452674560 | 4,614,796.852674560 | 8,389,670.452674560 |
| Threshold | 2 | 5,033,164.800000000 | 8,808,038.400000000 | 227,545.589465088 | 4,805,619.210534912 | 8,580,492.810534912 | 4,805,619.210534912 | 8,580,492.810534912 |
| Quiet | 4 | 78,643.200000000 | 137,625.600000000 | 345,592.399008160 | −266,949.199008160 | −207,966.799008160 | −314,565.199008160 | −255,582.799008160 |
| Quiet | 2 | 78,643.200000000 | 137,625.600000000 | 222,513.679801632 | −143,870.479801632 | −84,888.079801632 | −143,870.479801632 | −84,888.079801632 |
| 512 compounding | 4 | 78,643.200000000 | 137,625.600000000 | 345,621.220550560 | −266,978.020550560 | −207,995.620550560 | −314,594.020550560 | −255,611.620550560 |
| 512 compounding | 2 | 78,643.200000000 | 137,625.600000000 | 222,519.444110112 | −143,876.244110112 | −84,893.844110112 | −143,876.244110112 | −84,893.844110112 |
| Both orbits of 8,192 ETH | 4 | 78,643.200000000 | 137,625.600000000 | 534,291.897685280 | −455,648.697685280 | −396,666.297685280 | −503,264.697685280 | −444,282.297685280 |
| Both orbits of 8,192 ETH | 2 | 78,643.200000000 | 137,625.600000000 | 260,253.579537056 | −181,610.379537056 | −122,627.979537056 | −181,610.379537056 | −122,627.979537056 |
| Free seat | 4 | 393,152.000000000 | 688,016.000000000 | 354,369.852398360 | 38,782.147601640 | 333,646.147601640 | −8,833.852398360 | 286,030.147601640 |
| Free seat | 2 | 393,152.000000000 | 688,016.000000000 | 230,822.770479672 | 162,329.229520328 | 457,193.229520328 | 162,329.229520328 | 457,193.229520328 |
