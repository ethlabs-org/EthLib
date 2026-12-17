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

With a consolidation queue, on the same row: the inflow term `9 * ((d - 2) * C + 2,048 + excess + 1.25 * entries)`, with `entries = (d - 2) * C / 17 + 1`, one upward band per charged entry. The entry counts, and so these depths, are conditional on cheap(p) = 0: a booking of at least 17 ETH per entry, which no invariant gives yet. C = 224 ETH is the row's total over 2^16; C = 256 ETH is the largest consolidation churn at the capped ring's largest total. The observed column is the mainnet window, as in the section below. The figures are conditional on the chained-inflow and booking invariant.

| Depth | C = 224 | Margin used | C = 256 | Margin used | Observed | Margin used |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 26,464.500000000 | 3.74% | 27,396.000000000 | 3.75% | 178,582.956735834 | 6.33% |
| 8 | 32,962.500000000 | 6.82% | 34,814.250000000 | 6.85% | 178,582.956735834 | 9.30% |
| 16 | 50,271.750000000 | 14.12% | 54,596.250000000 | 14.19% | 178,582.956735834 | 16.30% |
| 24 | 67,581.000000000 | 21.41% | 74,389.500000000 | 21.53% | 178,582.956735834 | 23.30% |
| 32 | 84,901.500000000 | 28.71% | 94,171.500000000 | 28.86% | 178,582.956735834 | 30.30% |
| 36 | 93,561.750000000 | 32.35% | 104,073.750000000 | 32.53% | 178,582.956735834 | 33.80% |
| 39 | 100,048.500000000 | 35.09% | 111,492.000000000 | 35.28% | 178,582.956735834 | 36.43% |
| 40 | 102,210.750000000 | 36.00% | 113,964.750000000 | 36.20% | 178,582.956735834 | 37.30% |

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

With a consolidation queue, not a steady row: the Threshold row with the inflow term `9 * ((d - 2) * C + 2,048 + excess + 1.25 * entries)`. Each source counts at min(max(effective, balance), cap) at the finalized state. No band bounds the excess over the effective balance, so it is measured: 170.500000000 ETH over the whole mainnet queue at slot 15,862,059. Each charged entry adds one upward band, 1.25 ETH: a window's entries are its booked churn at 17 ETH each and the spilled one, conditional on cheap(p) = 0, since no invariant yet bounds a booking below. C = 192 ETH is the row's total over 2^16; C = 1,024 ETH is the largest PQ consolidation churn. The observed column charges 9 times 19,171.300748426 ETH, the largest measure of a 41-epoch window of the queue at head slot 15,889,396, and 537 bands for its entries; the window maximizes its measure plus its bands. The figures are conditional on the chained-inflow and booking invariant.

| Depth | C = 192 | Margin used | C = 1,024 | Margin used | Observed | Margin used |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 25,533.000000000 | 3.72% | 49,650.750000000 | 4.13% | 178,582.956735834 | 6.33% |
| 8 | 31,099.500000000 | 6.79% | 79,335.000000000 | 7.61% | 178,582.956735834 | 9.30% |
| 16 | 45,947.250000000 | 14.04% | 158,485.500000000 | 15.96% | 178,582.956735834 | 16.30% |
| 24 | 60,783.750000000 | 21.30% | 237,636.000000000 | 24.31% | 178,582.956735834 | 23.30% |
| 32 | 75,620.250000000 | 28.55% | 316,786.500000000 | 32.66% | 178,582.956735834 | 30.30% |
| 36 | 83,049.750000000 | 32.18% | 356,361.750000000 | 36.83% | 178,582.956735834 | 33.80% |
| 39 | 88,605.000000000 | 34.90% | 386,034.750000000 | 39.96% | 178,582.956735834 | 36.43% |
| 40 | 90,468.000000000 | 35.80% | 395,925.750000000 | 41.00% | 178,582.956735834 | 37.30% |

The deepest depth below the margin: 110 (C = 192), 96 (C = 1,024), 111 (observed).
