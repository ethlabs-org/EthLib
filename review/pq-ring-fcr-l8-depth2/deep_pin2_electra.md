# The PQ pin past depth 5, on the parts allowance in force

Output of `deep_pin2.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0 (5,872,025.600000000 ETH).

## The capped ring, full core: the headline basis (2,048 ETH cap)

A full core of 7,168 keys at 2,048 ETH, each at its cap, so no key rises. The core charge, its opening bank and the exit envelope read the same cap. Its 80% margin is 5,872,025.600000000 ETH, of its core's 14,680,064 ETH.

| Depth | Post-split envelope | Departed rise, every end | Parts form (in force) | Margin used |
|---:|---:|---:|---:|---:|
| 5 | 0 | 9,936 | 192,867.311468544 | 3.28% |
| 6 | 24,320 | 12,420 | 264,732.482551808 | 4.51% |
| 8 | 32,000 | 17,388 | 367,502.824718336 | 6.26% |
| 12 | 47,360 | 27,324 | 573,043.509051392 | 9.76% |
| 16 | 62,720 | 37,260 | 778,584.193384448 | 13.26% |
| 24 | 93,440 | 57,132 | 1,189,665.562050560 | 20.26% |
| 32 | 124,160 | 77,004 | 1,600,746.930716672 | 27.26% |
| 36 | 139,520 | 86,940 | 1,806,287.615049728 | 30.76% |
| 40 | 154,880 | 96,876 | 2,011,828.299382784 | 34.26% |
| 41 | 158,720 | 99,360 | 2,063,213.470466048 | 35.14% |

The deepest depth below the margin: 115.

With a consolidation queue, on the same row: the inflow term `9 * ((d - 2) * C + 2,048 + excess)`. C = 224 ETH is the row's total over 2^16; C = 256 ETH is the largest consolidation churn at the capped ring's largest total. The observed column is the mainnet window, as in the section below. The figures are conditional on the chained-inflow and booking invariant.

| Depth | C = 224 | Margin used | C = 256 | Margin used | Observed | Margin used |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 26,014.500000000 | 3.73% | 26,878.500000000 | 3.74% | 170,878.158580968 | 6.19% |
| 8 | 32,062.500000000 | 6.80% | 33,790.500000000 | 6.83% | 170,878.158580968 | 9.17% |
| 16 | 48,190.500000000 | 14.08% | 52,222.500000000 | 14.15% | 170,878.158580968 | 16.17% |
| 24 | 64,318.500000000 | 21.36% | 70,654.500000000 | 21.46% | 170,878.158580968 | 23.17% |
| 32 | 80,446.500000000 | 28.63% | 89,086.500000000 | 28.78% | 170,878.158580968 | 30.17% |
| 36 | 88,510.500000000 | 32.27% | 98,302.500000000 | 32.43% | 170,878.158580968 | 33.67% |
| 39 | 94,558.500000000 | 35.00% | 105,214.500000000 | 35.18% | 170,878.158580968 | 36.30% |
| 40 | 96,574.500000000 | 35.91% | 107,518.500000000 | 36.09% | 170,878.158580968 | 37.17% |

The deepest depth below the margin: 110 (C = 224), 109 (C = 256), 111 (observed).

## The shared rows at the 2,048 ETH cap

The shared Threshold row, whose keys hold 2,048 ETH under a 2,048 ETH cap.

| Depth | Post-split envelope | Departed rise, every end | Booking repricing | Parts form (in force) | Margin used | Former interim form | Margin used |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 0 | 9,936 | 0.000000000 | 192,867.311468544 | 3.28% | 194,093.835091968 | 3.31% |
| 6 | 24,320 | 12,420 | 0.000000000 | 264,732.482551808 | 4.51% | 271,089.061910528 | 4.62% |
| 7 | 28,160 | 14,904 | 0.000000000 | 316,117.653635072 | 5.38% | 318,180.443365376 | 5.42% |
| 8 | 32,000 | 17,388 | 0.000000000 | 367,502.824718336 | 6.26% | 374,695.670183936 | 6.38% |
| 12 | 47,360 | 27,324 | 0.000000000 | 573,043.509051392 | 9.76% | 581,908.886730752 | 9.91% |
| 16 | 62,720 | 37,260 | 0.000000000 | 778,584.193384448 | 13.26% | 789,122.103277568 | 13.44% |
| 24 | 93,440 | 57,132 | 0.000000000 | 1,189,665.562050560 | 20.26% | 1,203,548.536371200 | 20.50% |
| 32 | 124,160 | 77,004 | 0.000000000 | 1,600,746.930716672 | 27.26% | 1,617,974.969464832 | 27.55% |
| 36 | 139,520 | 86,940 | 0.000000000 | 1,806,287.615049728 | 30.76% | 1,825,188.186011648 | 31.08% |
| 40 | 154,880 | 96,876 | 0.000000000 | 2,011,828.299382784 | 34.26% | 2,032,401.402558464 | 34.61% |
| 41 | 158,720 | 99,360 | 0.000000000 | 2,063,213.470466048 | 35.14% | 2,079,492.784013312 | 35.41% |
| 42 | 162,560 | 101,844 | 0.000000000 | 2,114,598.641549312 | 36.01% | 2,136,008.010831872 | 36.38% |

The deepest depth below the margin:

| Form | With the rise charged | Without it |
|---|---:|---:|
| Parts | 115 | 120 |
| Former interim | 114 | 119 |

The booking repricing is `5 * F * (d - 1)` on rows whose falls per end `F` are not 0. The deepest depth below each row's 80% margin, with every charge:

| Row | Parts form (in force) | Former interim form |
|---|---:|---:|
| Threshold | 115 | 114 |
| Quiet | none from 5 | none from 5 |
| 512 compounding | none from 5 | none from 5 |
| Both orbits of 2,048 ETH | none from 5 | none from 5 |
| Free seat | 14 | 12 |

A check row with falls, not a steady row: the Threshold row with each key's balance 1 ETH below its effective balance. Its falls per end are F = 14,336.000000000 ETH.
The booking repricing matches `pinDeepAllowance`'s `5 * (pinDepth - 1) * F`:

| Depth | `5 * (d - 1) * F` | Script |
|---:|---:|---:|
| 5 | 286,720.000000000 | 286,720.000000000 |
| 6 | 358,400.000000000 | 358,400.000000000 |
| 40 | 2,795,520.000000000 | 2,795,520.000000000 |

With a consolidation queue, not a steady row: the Threshold row with the inflow term `9 * ((d - 2) * C + 2,048 + excess)`. Each source counts at min(max(effective, balance), cap) at the finalized state. No band bounds the excess over the effective balance, so it is measured: 170.500000000 ETH over the whole mainnet queue at slot 15,862,059. C = 192 ETH is the row's total over 2^16; C = 1,024 ETH is the largest PQ consolidation churn. The observed column charges 9 times 18,986.462064552 ETH, the largest measure of a 41-epoch window of the queue at slot 15,866,634. The figures are conditional on the chained-inflow and booking invariant.

| Depth | C = 192 | Margin used | C = 1,024 | Margin used | Observed | Margin used |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 25,150.500000000 | 3.71% | 47,614.500000000 | 4.10% | 170,878.158580968 | 6.19% |
| 8 | 30,334.500000000 | 6.78% | 75,262.500000000 | 7.54% | 170,878.158580968 | 9.17% |
| 16 | 44,158.500000000 | 14.01% | 148,990.500000000 | 15.80% | 170,878.158580968 | 16.17% |
| 24 | 57,982.500000000 | 21.25% | 222,718.500000000 | 24.05% | 170,878.158580968 | 23.17% |
| 32 | 71,806.500000000 | 28.48% | 296,446.500000000 | 32.31% | 170,878.158580968 | 30.17% |
| 36 | 78,718.500000000 | 32.10% | 333,310.500000000 | 36.44% | 170,878.158580968 | 33.67% |
| 39 | 83,902.500000000 | 34.81% | 360,958.500000000 | 39.53% | 170,878.158580968 | 36.30% |
| 40 | 85,630.500000000 | 35.72% | 370,174.500000000 | 40.57% | 170,878.158580968 | 37.17% |

The deepest depth below the margin: 111 (C = 192), 97 (C = 1,024), 111 (observed).
