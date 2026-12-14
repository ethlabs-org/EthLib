# Bridge allowance before and after

Baseline: landed EthLib PR 77 on pq-ring 617e1012e53fe9b9484e8336f3c5c8a45eed3876.
Before/after changes only the bridge charge. Production branch weights are unchanged.
Projected weights report task 324's separate A: 2 gain + 4 loss; B: 3 gain + 2 loss.
At depth 4 the maximum end counts are A=2, B=3; at depth 2 they are A=0, B=1.
The projected depth-4 total is 13 gain + 14 loss.
The projected depth-2 total is 3 gain + 2 loss.
The projection fixes the original inputs, without task 324's orbit/pending changes.
Amounts are ETH, exact to the Gwei. Positive margins mean arithmetic confirmation only.
No due payments, above-band deficits or cohort members occur in the steady inputs.
Trace rows add eight 1984 ETH partials and zero deficits, not a priced reached state.
Rounding costs 39.999999960 ETH, once per key, on top of the coefficient change.
Reserve cutoff: E. Bridge and separator cutoff: E+1. Trace entries are due at E.
The separator is unchanged at 98304 ETH. Neither depth-2 charge is removed here.
The 512-compounding reserve remains a lower bound; all its margins are negative.

| Row | Depth | Before 80% | After 80% | Before 90% | After 90% | Projected 80% | Projected 90% |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Threshold | 4 | 4,662,412.852674560 | 4,662,412.852674560 | 8,437,286.452674560 | 8,437,286.452674560 | 4,627,061.915906048 | 8,401,935.515906048 |
| Threshold | 2 | 4,805,619.210534912 | 4,805,619.210534912 | 8,580,492.810534912 | 8,580,492.810534912 | 4,793,872.346451968 | 8,568,745.946451968 |
| Threshold + trace | 4 | 4,508,812.852674560 | 4,477,028.852674600 | 8,283,686.452674560 | 8,251,902.452674600 | 4,442,189.915906088 | 8,217,063.515906088 |
| Threshold + trace | 2 | 4,610,547.210534912 | 4,578,763.210534952 | 8,385,420.810534912 | 8,353,636.810534952 | 4,578,763.210534952 | 8,353,636.810534952 |
| Quiet | 4 | −266,949.199008160 | −266,949.199008160 | −207,966.799008160 | −207,966.799008160 | −294,598.001990928 | −235,615.601990928 |
| Quiet | 2 | −143,870.479801632 | −143,870.479801632 | −84,888.079801632 | −84,888.079801632 | −153,031.266648048 | −94,048.866648048 |
| Quiet + trace | 4 | −420,549.199008160 | −452,333.199008120 | −361,566.799008160 | −393,350.799008120 | −479,470.001990888 | −420,487.601990888 |
| Quiet + trace | 2 | −338,942.479801632 | −370,726.479801592 | −279,960.079801632 | −311,744.079801592 | −370,726.479801592 | −311,744.079801592 |
| 512 compounding | 4 | −316,130.020550560 | −316,130.020550560 | −257,147.620550560 | −257,147.620550560 | −343,787.469996048 | −284,805.069996048 |
| 512 compounding | 2 | −193,028.244110112 | −193,028.244110112 | −134,045.844110112 | −134,045.844110112 | −202,191.913110768 | −143,209.513110768 |
| 512 compounding + trace | 4 | −469,730.020550560 | −501,514.020550520 | −410,747.620550560 | −442,531.620550520 | −528,659.469996008 | −469,677.069996008 |
| 512 compounding + trace | 2 | −388,100.244110112 | −419,884.244110072 | −329,117.844110112 | −360,901.844110072 | −419,884.244110072 | −360,901.844110072 |
| Both orbits of 8,192 ETH | 4 | −455,648.697685280 | −455,648.697685280 | −396,666.297685280 | −396,666.297685280 | −516,629.282739344 | −457,646.882739344 |
| Both orbits of 8,192 ETH | 2 | −181,610.379537056 | −181,610.379537056 | −122,627.979537056 | −122,627.979537056 | −199,060.176463984 | −140,077.776463984 |
| Both orbits of 8,192 ETH + trace | 4 | −609,248.697685280 | −641,032.697685240 | −550,266.297685280 | −582,050.297685240 | −701,501.282739304 | −642,518.882739304 |
| Both orbits of 8,192 ETH + trace | 2 | −376,682.379537056 | −408,466.379537016 | −317,699.979537056 | −349,483.979537016 | −409,532.176463944 | −350,549.776463944 |
| Free seat | 4 | 38,782.147601640 | 38,782.147601640 | 333,646.147601640 | 333,646.147601640 | 10,775.068102804 | 305,639.068102804 |
| Free seat | 2 | 162,329.229520328 | 162,329.229520328 | 457,193.229520328 | 457,193.229520328 | 153,026.878926252 | 447,890.878926252 |
| Free seat + trace | 4 | −114,817.852398360 | −146,601.852398320 | 180,046.147601640 | 148,262.147601680 | −174,096.931897156 | 120,767.068102844 |
| Free seat + trace | 2 | −32,742.770479672 | −64,526.770479632 | 262,121.229520328 | 230,337.229520368 | −64,526.770479632 | 230,337.229520368 |

In the before/after columns, threshold confirms in all cells; free seat confirms except
the trace at 80% at both depths. Quiet, 512 compounding and heavy orbits never confirm.
Signs are unchanged. Non-partial repricing remains OPEN in BridgeFits.
These five registries do not establish a free-seat claim at mainnet registry size.
Task 324's composition/activation analysis qualifies that claim separately.
