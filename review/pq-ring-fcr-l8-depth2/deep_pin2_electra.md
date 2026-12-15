# The PQ pin past depth 5 on the Threshold row, on the parts allowance in force

Output of `deep_pin2.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0 (5,033,164.800000000 ETH).

| Depth | Post-split envelope | Rise past the fixed epoch | Booking repricing | Parts form (in force) | Margin used | Former interim form | Margin used |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 0 | 0 | 0.000000000 | 168,568.742256640 | 3.35% | 169,782.531973120 | 3.37% |
| 6 | 24,320 | 2,484 | 0.000000000 | 235,817.621299200 | 4.69% | 241,643.721963520 | 4.80% |
| 7 | 28,160 | 4,968 | 0.000000000 | 282,586.500341760 | 5.61% | 284,627.873955840 | 5.66% |
| 8 | 32,000 | 7,452 | 0.000000000 | 329,355.379384320 | 6.54% | 336,009.063946240 | 6.68% |
| 12 | 47,360 | 17,388 | 0.000000000 | 516,430.895554560 | 10.26% | 524,739.747911680 | 10.43% |
| 16 | 62,720 | 27,324 | 0.000000000 | 703,506.411724800 | 13.98% | 713,470.431877120 | 14.18% |
| 24 | 93,440 | 47,196 | 0.000000000 | 1,077,657.444065280 | 21.41% | 1,090,931.799808000 | 21.67% |
| 32 | 124,160 | 67,068 | 0.000000000 | 1,451,808.476405760 | 28.84% | 1,468,393.167738880 | 29.17% |
| 36 | 139,520 | 77,004 | 0.000000000 | 1,638,883.992576000 | 32.56% | 1,657,123.851704320 | 32.92% |
| 40 | 154,880 | 86,940 | 0.000000000 | 1,825,959.508746240 | 36.28% | 1,845,854.535669760 | 36.67% |
| 41 | 158,720 | 89,424 | 0.000000000 | 1,872,728.387788800 | 37.21% | 1,888,838.687662080 | 37.53% |
| 42 | 162,560 | 91,908 | 0.000000000 | 1,919,497.266831360 | 38.14% | 1,940,219.877652480 | 38.55% |

The deepest depth below the margin:

| Form | With the rise charged | Without it |
|---|---:|---:|
| Parts | 108 | 114 |
| Former interim | 107 | 113 |

The booking repricing is `5 * F * (d - 1)` on rows whose falls per end `F` are not 0. The deepest depth below each row's 80% margin, with every charge:

| Row | Parts form (in force) | Former interim form |
|---|---:|---:|
| Threshold | 108 | 107 |
| Quiet | none from 5 | none from 5 |
| 512 compounding | none from 5 | none from 5 |
| Both orbits of 2,048 ETH | none from 5 | none from 5 |
| Free seat | 13 | 10 |

A check row with falls, not a steady row: the Threshold row with each key's balance 1 ETH below its effective balance. Its falls per end are F = 12,288.000000000 ETH.
The booking repricing matches `pinDeepAllowance`'s `5 * (pinDepth - 1) * F`:

| Depth | `5 * (d - 1) * F` | Script |
|---:|---:|---:|
| 5 | 245,760.000000000 | 245,760.000000000 |
| 6 | 307,200.000000000 | 307,200.000000000 |
| 40 | 2,396,160.000000000 | 2,396,160.000000000 |
