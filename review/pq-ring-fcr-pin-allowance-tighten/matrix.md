# Bridge allowance before and after

Baseline: EthLib PR 77 at 617e1012e53fe9b9484e8336f3c5c8a45eed3876.
Before/after changes only the bridge charge. Production branch weights are unchanged.
Projected weights report the reserve split's separate A: 2 gain + 4 loss; B: 3 gain + 2 loss.
At depth 4 the maximum end counts are A=2, B=3; at depth 2 they are A=0, B=1.
The projected depth-4 total is 13 gain + 14 loss.
The projected depth-2 total is 3 gain + 2 loss.
The projection fixes the original inputs, without the reserve split's orbit/pending changes.
Amounts are ETH, exact to the Gwei. Positive margins mean arithmetic confirmation only.
No due payments, above-band deficits or cohort members occur in the steady inputs.
Trace rows add eight 1984 ETH partials and zero deficits, not a priced reached state.
Rounding costs 39.999999960 ETH, once per key, on top of the coefficient change.
Reserve cutoff: E. Bridge and separator cutoff: E+1. Trace entries are due at E.
The separator is unchanged at 98304 ETH. Neither depth-2 charge is removed here.
The 512-compounding reserve remains a lower bound; all its margins are negative.

| Row | Depth | Before 80% | After 80% | Before 90% | After 90% | Projected 80% | Projected 90% |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Threshold | 4 | 4,549,772.852674560 | 4,549,772.852674560 | 8,324,646.452674560 | 8,324,646.452674560 | 4,514,421.915906048 | 8,289,295.515906048 |
| Threshold | 2 | 4,708,339.210534912 | 4,708,339.210534912 | 8,483,212.810534912 | 8,483,212.810534912 | 4,696,592.346451968 | 8,471,465.946451968 |
| Threshold + trace | 4 | 4,396,172.852674560 | 4,364,388.852674600 | 8,171,046.452674560 | 8,139,262.452674600 | 4,329,549.915906088 | 8,104,423.515906088 |
| Threshold + trace | 2 | 4,513,267.210534912 | 4,481,483.210534952 | 8,288,140.810534912 | 8,256,356.810534952 | 4,481,483.210534952 | 8,256,356.810534952 |
| Quiet | 4 | −379,589.199008160 | −379,589.199008160 | −320,606.799008160 | −320,606.799008160 | −407,238.001990928 | −348,255.601990928 |
| Quiet | 2 | −241,150.479801632 | −241,150.479801632 | −182,168.079801632 | −182,168.079801632 | −250,311.266648048 | −191,328.866648048 |
| Quiet + trace | 4 | −533,189.199008160 | −564,973.199008120 | −474,206.799008160 | −505,990.799008120 | −592,110.001990888 | −533,127.601990888 |
| Quiet + trace | 2 | −436,222.479801632 | −468,006.479801592 | −377,240.079801632 | −409,024.079801592 | −468,006.479801592 | −409,024.079801592 |
| 512 compounding | 4 | −428,770.020550560 | −428,770.020550560 | −369,787.620550560 | −369,787.620550560 | −456,427.469996048 | −397,445.069996048 |
| 512 compounding | 2 | −290,308.244110112 | −290,308.244110112 | −231,325.844110112 | −231,325.844110112 | −299,471.913110768 | −240,489.513110768 |
| 512 compounding + trace | 4 | −582,370.020550560 | −614,154.020550520 | −523,387.620550560 | −555,171.620550520 | −641,299.469996008 | −582,317.069996008 |
| 512 compounding + trace | 2 | −485,380.244110112 | −517,164.244110072 | −426,397.844110112 | −458,181.844110072 | −517,164.244110072 | −458,181.844110072 |
| Both orbits of 8,192 ETH | 4 | −568,288.697685280 | −568,288.697685280 | −509,306.297685280 | −509,306.297685280 | −629,269.282739344 | −570,286.882739344 |
| Both orbits of 8,192 ETH | 2 | −278,890.379537056 | −278,890.379537056 | −219,907.979537056 | −219,907.979537056 | −296,340.176463984 | −237,357.776463984 |
| Both orbits of 8,192 ETH + trace | 4 | −721,888.697685280 | −753,672.697685240 | −662,906.297685280 | −694,690.297685240 | −814,141.282739304 | −755,158.882739304 |
| Both orbits of 8,192 ETH + trace | 2 | −473,962.379537056 | −505,746.379537016 | −414,979.979537056 | −446,763.979537016 | −506,812.176463944 | −447,829.776463944 |
| Free seat | 4 | −73,857.852398360 | −73,857.852398360 | 221,006.147601640 | 221,006.147601640 | −101,864.931897196 | 192,999.068102804 |
| Free seat | 2 | 65,049.229520328 | 65,049.229520328 | 359,913.229520328 | 359,913.229520328 | 55,746.878926252 | 350,610.878926252 |
| Free seat + trace | 4 | −227,457.852398360 | −259,241.852398320 | 67,406.147601640 | 35,622.147601680 | −286,736.931897156 | 8,127.068102844 |
| Free seat + trace | 2 | −130,022.770479672 | −161,806.770479632 | 164,841.229520328 | 133,057.229520368 | −161,806.770479632 | 133,057.229520368 |

In the before/after columns, threshold confirms in all cells; free seat confirms except
the trace at 80% at both depths. Quiet, 512 compounding and heavy orbits never confirm.
Signs are unchanged. Non-partial repricing remains OPEN in BridgeFits.
These five registries do not establish a free-seat claim at mainnet registry size.
The reserve split's composition/activation analysis qualifies that claim separately.
