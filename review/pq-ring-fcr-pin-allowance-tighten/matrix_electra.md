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
| Threshold | 4 | 4,900,043.610009600 | 4,900,043.610009600 | 8,674,917.210009600 | 8,674,917.210009600 | 4,887,751.500441600 | 8,662,625.100441600 |
| Threshold | 2 | 4,949,503.762001920 | 4,949,503.762001920 | 8,724,377.362001920 | 8,724,377.362001920 | 4,945,443.173652480 | 8,720,316.773652480 |
| Threshold + trace | 4 | 4,746,443.610009600 | 4,714,659.610009640 | 8,521,317.210009600 | 8,489,533.210009640 | 4,702,879.500441640 | 8,477,753.100441640 |
| Threshold + trace | 2 | 4,754,431.762001920 | 4,722,647.762001960 | 8,529,305.362001920 | 8,497,521.362001960 | 4,722,647.762001960 | 8,497,521.362001960 |
| Quiet | 4 | −106,181.199008160 | −106,181.199008160 | −47,198.799008160 | −47,198.799008160 | −133,830.001990928 | −74,847.601990928 |
| Quiet | 2 | −15,358.479801632 | −15,358.479801632 | 43,623.920198368 | 43,623.920198368 | −24,519.266648048 | 34,463.133351952 |
| Quiet + trace | 4 | −259,781.199008160 | −291,565.199008120 | −200,798.799008160 | −232,582.799008120 | −318,702.001990888 | −259,719.601990888 |
| Quiet + trace | 2 | −210,430.479801632 | −242,214.479801592 | −151,448.079801632 | −183,232.079801592 | −242,214.479801592 | −183,232.079801592 |
| 512 compounding | 4 | −155,362.020550560 | −155,362.020550560 | −96,379.620550560 | −96,379.620550560 | −183,019.469996048 | −124,037.069996048 |
| 512 compounding | 2 | −64,516.244110112 | −64,516.244110112 | −5,533.844110112 | −5,533.844110112 | −73,679.913110768 | −14,697.513110768 |
| 512 compounding + trace | 4 | −308,962.020550560 | −340,746.020550520 | −249,979.620550560 | −281,763.620550520 | −367,891.469996008 | −308,909.069996008 |
| 512 compounding + trace | 2 | −259,588.244110112 | −291,372.244110072 | −200,605.844110112 | −232,389.844110072 | −291,372.244110072 | −232,389.844110072 |
| Both orbits of 2,048 ETH | 4 | −159,441.409967520 | −159,441.409967520 | −100,459.009967520 | −100,459.009967520 | −195,800.123740688 | −136,817.723740688 |
| Both orbits of 2,048 ETH | 2 | −26,010.521993504 | −26,010.521993504 | 32,971.878006496 | 32,971.878006496 | −37,193.624255216 | 21,788.775744784 |
| Both orbits of 2,048 ETH + trace | 4 | −313,041.409967520 | −344,825.409967480 | −254,059.009967520 | −285,843.009967480 | −380,672.123740648 | −321,689.723740648 |
| Both orbits of 2,048 ETH + trace | 2 | −221,082.521993504 | −252,866.521993464 | −162,100.121993504 | −193,884.121993464 | −252,866.521993464 | −193,884.121993464 |
| Free seat | 4 | 267,212.137525320 | 267,212.137525320 | 562,076.137525320 | 562,076.137525320 | 257,660.424257972 | 552,524.424257972 |
| Free seat | 2 | 309,288.827505064 | 309,288.827505064 | 604,152.827505064 | 604,152.827505064 | 306,138.261928076 | 601,002.261928076 |
| Free seat + trace | 4 | 113,612.137525320 | 81,828.137525360 | 408,476.137525320 | 376,692.137525360 | 72,788.424258012 | 367,652.424258012 |
| Free seat + trace | 2 | 114,216.827505064 | 82,432.827505104 | 409,080.827505064 | 377,296.827505104 | 82,432.827505104 | 377,296.827505104 |

In the before/after columns, by row:
- Threshold: confirms in every cell.
- Threshold + trace: confirms in every cell.
- Quiet: confirms at d2 / 90%.
- Quiet + trace: confirms in no cell.
- 512 compounding: confirms in no cell.
- 512 compounding + trace: confirms in no cell.
- Both orbits of 2,048 ETH: confirms at d2 / 90%.
- Both orbits of 2,048 ETH + trace: confirms in no cell.
- Free seat: confirms in every cell.
- Free seat + trace: confirms in every cell.
Non-partial repricing remains OPEN in BridgeFits.
These five registries do not establish a free-seat claim at mainnet registry size.
Task 324's composition/activation analysis qualifies that claim separately.
