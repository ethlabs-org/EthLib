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
The 512-compounding reserve remains a lower bound.
So a positive margin on its rows is not a confirmation.

| Row | Depth | Before 80% | After 80% | Before 90% | After 90% | Projected 80% | Projected 90% |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Threshold | 4 | 5,733,770.373181440 | 5,733,770.373181440 | 10,137,789.573181440 | 10,137,789.573181440 | 5,719,941.236041728 | 10,123,960.436041728 |
| Threshold | 2 | 5,787,337.754636288 | 5,787,337.754636288 | 10,191,356.954636288 | 10,191,356.954636288 | 5,782,765.209638912 | 10,186,784.409638912 |
| Threshold + trace | 4 | 5,580,170.373181440 | 5,548,386.373181480 | 9,984,189.573181440 | 9,952,405.573181480 | 5,535,069.236041768 | 9,939,088.436041768 |
| Threshold + trace | 2 | 5,592,265.754636288 | 5,560,481.754636328 | 9,996,284.954636288 | 9,964,500.954636328 | 5,560,481.754636328 | 9,964,500.954636328 |
| Quiet | 4 | −93,073.999008160 | −93,073.999008160 | −24,261.199008160 | −24,261.199008160 | −120,722.801990928 | −51,910.001990928 |
| Quiet | 2 | −2,251.279801632 | −2,251.279801632 | 66,561.520198368 | 66,561.520198368 | −11,412.066648048 | 57,400.733351952 |
| Quiet + trace | 4 | −246,673.999008160 | −278,457.999008120 | −177,861.199008160 | −209,645.199008120 | −305,594.801990888 | −236,782.001990888 |
| Quiet + trace | 2 | −197,323.279801632 | −229,107.279801592 | −128,510.479801632 | −160,294.479801592 | −229,107.279801592 | −160,294.479801592 |
| 512 compounding | 4 | −142,283.642092960 | −142,283.642092960 | −73,470.842092960 | −73,470.842092960 | −169,949.738001168 | −101,136.938001168 |
| 512 compounding | 2 | −51,414.808418592 | −51,414.808418592 | 17,397.991581408 | 17,397.991581408 | −60,581.359573488 | 8,231.440426512 |
| 512 compounding + trace | 4 | −295,883.642092960 | −327,667.642092920 | −227,070.842092960 | −258,854.842092920 | −354,821.738001128 | −286,008.938001128 |
| 512 compounding + trace | 2 | −246,486.808418592 | −278,270.808418552 | −177,674.008418592 | −209,458.008418552 | −278,270.808418552 | −209,458.008418552 |
| Both orbits of 2,048 ETH | 4 | −137,905.578702240 | −137,905.578702240 | −69,092.778702240 | −69,092.778702240 | −171,359.238307344 | −102,546.438307344 |
| Both orbits of 2,048 ETH | 2 | −11,217.595740448 | −11,217.595740448 | 57,595.204259552 | 57,595.204259552 | −21,386.714517232 | 47,426.085482768 |
| Both orbits of 2,048 ETH + trace | 4 | −291,505.578702240 | −323,289.578702200 | −222,692.778702240 | −254,476.778702200 | −356,231.238307304 | −287,418.438307304 |
| Both orbits of 2,048 ETH + trace | 2 | −206,289.595740448 | −238,073.595740408 | −137,476.795740448 | −169,260.795740408 | −238,073.595740408 | −169,260.795740408 |
| Free seat | 4 | 332,345.680990440 | 332,345.680990440 | 676,361.680990440 | 676,361.680990440 | 322,674.114094484 | 666,690.114094484 |
| Free seat | 2 | 374,744.336198088 | 374,744.336198088 | 718,760.336198088 | 718,760.336198088 | 371,553.926482092 | 715,569.926482092 |
| Free seat + trace | 4 | 178,745.680990440 | 146,961.680990480 | 522,761.680990440 | 490,977.680990480 | 137,802.114094524 | 481,818.114094524 |
| Free seat + trace | 2 | 179,672.336198088 | 147,888.336198128 | 523,688.336198088 | 491,904.336198128 | 147,888.336198128 | 491,904.336198128 |

In the before/after columns, by row:
- Threshold: confirms in every cell.
- Threshold + trace: confirms in every cell.
- Quiet: confirms at d2 / 90%.
- Quiet + trace: confirms in no cell.
- 512 compounding: positive at d2 / 90%; not a confirmation, its reserve is a lower bound.
- 512 compounding + trace: confirms in no cell.
- Both orbits of 2,048 ETH: confirms at d2 / 90%.
- Both orbits of 2,048 ETH + trace: confirms in no cell.
- Free seat: confirms in every cell.
- Free seat + trace: confirms in every cell.
Non-partial repricing remains OPEN in BridgeFits.
These five registries do not establish a free-seat claim at mainnet registry size.
The reserve split's composition/activation analysis qualifies that claim separately.
