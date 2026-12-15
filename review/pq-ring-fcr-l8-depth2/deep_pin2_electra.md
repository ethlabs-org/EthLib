# The PQ pin past depth 5, on the parts allowance in force

Output of `deep_pin2.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0 (5,033,164.800000000 ETH).

## The capped ring, full core: the headline basis (2,048 ETH cap)

A full core of 7,168 keys at 2,048 ETH, each at its cap, so no key rises. The core charge, its opening bank and the exit envelope read the same cap. Its 80% margin is 5,872,025.600000000 ETH, of its core's 14,680,064 ETH.

| Depth | Post-split envelope | Rise past the fixed epoch | Parts form (in force) | Margin used |
|---:|---:|---:|---:|---:|
| 5 | 0 | 0 | 182,931.311468544 | 3.12% |
| 6 | 24,320 | 2,484 | 254,796.482551808 | 4.34% |
| 8 | 32,000 | 7,452 | 357,566.824718336 | 6.09% |
| 12 | 47,360 | 17,388 | 563,107.509051392 | 9.59% |
| 16 | 62,720 | 27,324 | 768,648.193384448 | 13.09% |
| 24 | 93,440 | 47,196 | 1,179,729.562050560 | 20.09% |
| 32 | 124,160 | 67,068 | 1,590,810.930716672 | 27.09% |
| 36 | 139,520 | 77,004 | 1,796,351.615049728 | 30.59% |
| 40 | 154,880 | 86,940 | 2,001,892.299382784 | 34.09% |
| 41 | 158,720 | 89,424 | 2,053,277.470466048 | 34.97% |

The deepest depth below the margin: 115.

With a consolidation queue, on the same row: the inflow term `9 * ((d - 2) * C + 2,048 + excess)`. C = 224 ETH is the row's total over 2^16; C = 256 ETH is the largest consolidation churn at the capped ring's largest total. The observed column is the mainnet window, as in the section below. The figures are conditional on the chained-inflow and booking invariant.

| Depth | C = 224 | Margin used | C = 256 | Margin used | Observed | Margin used |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 26,014.500000000 | 3.56% | 26,878.500000000 | 3.57% | 170,878.158580968 | 6.03% |
| 8 | 32,062.500000000 | 6.64% | 33,790.500000000 | 6.66% | 170,878.158580968 | 9.00% |
| 16 | 48,190.500000000 | 13.91% | 52,222.500000000 | 13.98% | 170,878.158580968 | 16.00% |
| 24 | 64,318.500000000 | 21.19% | 70,654.500000000 | 21.29% | 170,878.158580968 | 23.00% |
| 32 | 80,446.500000000 | 28.46% | 89,086.500000000 | 28.61% | 170,878.158580968 | 30.00% |
| 36 | 88,510.500000000 | 32.10% | 98,302.500000000 | 32.27% | 170,878.158580968 | 33.50% |
| 39 | 94,558.500000000 | 34.83% | 105,214.500000000 | 35.01% | 170,878.158580968 | 36.13% |
| 40 | 96,574.500000000 | 35.74% | 107,518.500000000 | 35.92% | 170,878.158580968 | 37.00% |

The deepest depth below the margin: 110 (C = 224), 110 (C = 256), 111 (observed).

## The shared rows at the 2,048 ETH cap

The shared Threshold row, whose keys hold 2,048 ETH under a 2,048 ETH cap.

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

With a consolidation queue, not a steady row: the Threshold row with the inflow term `9 * ((d - 2) * C + 2,048 + excess)`. Each source counts at min(max(effective, balance), cap) at the finalized state. No band bounds the excess over the effective balance, so it is measured: 170.500000000 ETH over the whole mainnet queue at slot 15,862,059. C = 192 ETH is the row's total over 2^16; C = 1,024 ETH is the largest PQ consolidation churn. The observed column charges 9 times 18,986.462064552 ETH, the largest measure of a 41-epoch window of the queue at slot 15,866,634. The figures are conditional on the chained-inflow and booking invariant.

| Depth | C = 192 | Margin used | C = 1,024 | Margin used | Observed | Margin used |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 25,150.500000000 | 3.85% | 47,614.500000000 | 4.30% | 170,878.158580968 | 6.74% |
| 8 | 30,334.500000000 | 7.15% | 75,262.500000000 | 8.04% | 170,878.158580968 | 9.94% |
| 16 | 44,158.500000000 | 14.85% | 148,990.500000000 | 16.94% | 170,878.158580968 | 17.37% |
| 24 | 57,982.500000000 | 22.56% | 222,718.500000000 | 25.84% | 170,878.158580968 | 24.81% |
| 32 | 71,806.500000000 | 30.27% | 296,446.500000000 | 34.73% | 170,878.158580968 | 32.24% |
| 36 | 78,718.500000000 | 34.13% | 333,310.500000000 | 39.18% | 170,878.158580968 | 35.96% |
| 39 | 83,902.500000000 | 37.02% | 360,958.500000000 | 42.52% | 170,878.158580968 | 38.74% |
| 40 | 85,630.500000000 | 37.98% | 370,174.500000000 | 43.63% | 170,878.158580968 | 39.67% |

The deepest depth below the margin: 104 (C = 192), 90 (C = 1,024), 104 (observed).
