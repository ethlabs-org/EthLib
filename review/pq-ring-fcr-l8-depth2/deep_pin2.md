# The PQ pin past depth 5, on the parts allowance in force

Output of `deep_pin2.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0 (5,033,164.800000000 ETH).

## The capped ring, full core: the headline basis (2,048 ETH cap)

A full core of 6,144 keys at 2,048 ETH, each at its cap, so no key rises. The core charge, its opening bank and the exit envelope read the same cap. Its 80% margin is 5,033,164.800000000 ETH, of its core's 12,582,912 ETH.

| Depth | Post-split envelope | Departed rise, every end | Parts form (in force) | Margin used |
|---:|---:|---:|---:|---:|
| 5 | 0 | 9,936 | 178,504.742256640 | 3.55% |
| 6 | 24,320 | 12,420 | 245,753.621299200 | 4.88% |
| 8 | 32,000 | 17,388 | 339,291.379384320 | 6.74% |
| 12 | 47,360 | 27,324 | 526,366.895554560 | 10.46% |
| 16 | 62,720 | 37,260 | 713,442.411724800 | 14.17% |
| 24 | 93,440 | 57,132 | 1,087,593.444065280 | 21.61% |
| 32 | 124,160 | 77,004 | 1,461,744.476405760 | 29.04% |
| 36 | 139,520 | 86,940 | 1,648,819.992576000 | 32.76% |
| 40 | 154,880 | 96,876 | 1,835,895.508746240 | 36.48% |
| 41 | 158,720 | 99,360 | 1,882,664.387788800 | 37.41% |

The deepest depth below the margin: 108.

With a consolidation queue, on the same row: the inflow term `9 * ((d - 2) * C + 2,048 + excess + 1.25 * entries)`, with `entries = 1 + (d - 2) * C / 15 + cheap`, one upward band per charged entry. The count is `Run.consolidationEntries_le_pq` (task 495) at `p = exitFloor` = 15 ETH: the 1 is the entry that consumed churn of earlier epochs, the carry is 0, and `cheap` is the run's observed count of bookings below 15 ETH. These rows take `cheap` = 0, an observed term owned by the row, not a protocol property. C = 192 ETH is the row's total over 2^16; C = 256 ETH is the largest consolidation churn at the capped ring's largest total. The observed column is the mainnet window, as in the section below. The figures are conditional on the chained-inflow and booking invariant.

| Depth | C = 192 | Margin used | C = 256 | Margin used | Observed | Margin used |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 25,589.250000000 | 4.05% | 27,463.500000000 | 4.09% | 178,582.956735834 | 7.09% |
| 8 | 31,200.750000000 | 7.36% | 34,949.250000000 | 7.44% | 178,582.956735834 | 10.29% |
| 16 | 46,183.500000000 | 15.09% | 54,911.250000000 | 15.27% | 178,582.956735834 | 17.72% |
| 24 | 61,155.000000000 | 22.82% | 74,884.500000000 | 23.10% | 178,582.956735834 | 25.16% |
| 32 | 76,137.750000000 | 30.55% | 94,857.750000000 | 30.93% | 178,582.956735834 | 32.59% |
| 36 | 83,623.500000000 | 34.42% | 104,838.750000000 | 34.84% | 178,582.956735834 | 36.31% |
| 39 | 89,235.000000000 | 37.32% | 112,324.500000000 | 37.78% | 178,582.956735834 | 39.09% |
| 40 | 91,109.250000000 | 38.29% | 114,819.750000000 | 38.76% | 178,582.956735834 | 40.02% |

The deepest depth below the margin: 103 (C = 192), 102 (C = 256), 104 (observed).

## The shared rows at the 8,192 ETH cap (the former basis, labelled)

The shared Threshold row, whose keys hold 2,048 ETH under a 8,192 ETH cap.

| Depth | Post-split envelope | Departed rise, every end | Booking repricing | Parts form (in force) | Margin used | Former interim form | Margin used |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 0 | 9,936 | 0.000000000 | 550,392.462794752 | 10.94% | 551,606.252511232 | 10.96% |
| 6 | 97,280 | 12,420 | 0.000000000 | 768,993.823438848 | 15.28% | 782,506.199836672 | 15.55% |
| 7 | 112,640 | 14,904 | 0.000000000 | 905,675.184082944 | 17.99% | 907,716.557697024 | 18.03% |
| 8 | 128,000 | 17,388 | 0.000000000 | 1,042,356.544727040 | 20.71% | 1,056,696.505022464 | 20.99% |
| 12 | 189,440 | 27,324 | 0.000000000 | 1,589,081.987303424 | 31.57% | 1,605,077.115394048 | 31.89% |
| 16 | 250,880 | 37,260 | 0.000000000 | 2,135,807.429879808 | 42.43% | 2,153,457.725765632 | 42.79% |
| 24 | 373,760 | 57,132 | 0.000000000 | 3,229,258.315032576 | 64.16% | 3,250,218.946508800 | 64.58% |
| 32 | 496,640 | 77,004 | 0.000000000 | 4,322,709.200185344 | 85.88% | 4,346,980.167251968 | 86.37% |
| 36 | 558,080 | 86,940 | 0.000000000 | 4,869,434.642761728 | 96.75% | 4,895,360.777623552 | 97.26% |
| 40 | 619,520 | 96,876 | 0.000000000 | 5,416,160.085338112 | 107.61% | 5,443,741.387995136 | 108.16% |
| 41 | 634,880 | 99,360 | 0.000000000 | 5,552,841.445982208 | 110.33% | 5,568,951.745855488 | 110.65% |
| 42 | 650,240 | 101,844 | 0.000000000 | 5,689,522.806626304 | 113.04% | 5,717,931.693180928 | 113.61% |

The deepest depth below the margin:

| Form | With the rise charged | Without it |
|---|---:|---:|
| Parts | 37 | 37 |
| Former interim | 37 | 37 |

The booking repricing is `5 * F * (d - 1)` on rows whose falls per end `F` are not 0. The deepest depth below each row's 80% margin, with every charge:

| Row | Parts form (in force) | Former interim form |
|---|---:|---:|
| Threshold | 37 | 37 |
| Quiet | 4 | 4 |
| 512 compounding | 4 | 4 |
| Both orbits of 8,192 ETH | 4 | 4 |
| Free seat | 4 | 4 |

A check row with falls, not a steady row: the Threshold row with each key's balance 1 ETH below its effective balance. Its falls per end are F = 12,288.000000000 ETH.
The booking repricing matches `pinDeepAllowance`'s `5 * (pinDepth - 1) * F`:

| Depth | `5 * (d - 1) * F` | Script |
|---:|---:|---:|
| 5 | 245,760.000000000 | 245,760.000000000 |
| 6 | 307,200.000000000 | 307,200.000000000 |
| 40 | 2,396,160.000000000 | 2,396,160.000000000 |

With a consolidation queue, not a steady row: the Threshold row with the inflow term `9 * ((d - 2) * C + 8,192 + excess + 1.25 * entries)`. Each source counts at min(max(effective, balance), cap) at the finalized state. No band bounds the excess over the effective balance, so it is measured: 170.500000000 ETH over the whole mainnet queue at slot 15,862,059. Each charged entry adds one upward band, 1.25 ETH. The window's entries are bounded by `Run.consolidationEntries_le_pq` (task 495) at `p = exitFloor` = 15 ETH: the one entry that consumed churn of earlier epochs, the window's booked churn over 15 ETH, and the run's observed count of bookings below 15 ETH, `cheap`, which these rows take as 0. C = 192 ETH is the row's total over 2^16; C = 1,024 ETH is the largest PQ consolidation churn. The observed column charges 9 times 19,171.300748426 ETH, the largest measure of a 41-epoch window of the queue at head slot 15,889,396, and 537 bands for its entries; the window maximizes its measure plus its bands. The figures are conditional on the chained-inflow and booking invariant.

| Depth | C = 192 | Margin used | C = 1,024 | Margin used | Observed | Margin used |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 80,885.250000000 | 12.54% | 105,216.750000000 | 13.03% | 178,582.956735834 | 14.48% |
| 8 | 86,496.750000000 | 22.43% | 135,171.000000000 | 23.40% | 178,582.956735834 | 24.26% |
| 16 | 101,479.500000000 | 44.45% | 215,041.500000000 | 46.71% | 178,582.956735834 | 45.98% |
| 24 | 116,451.000000000 | 66.47% | 294,912.000000000 | 70.02% | 178,582.956735834 | 67.71% |
| 32 | 131,433.750000000 | 88.50% | 374,793.750000000 | 93.33% | 178,582.956735834 | 89.43% |
| 36 | 138,919.500000000 | 99.51% | 414,729.000000000 | 104.99% | 178,582.956735834 | 100.30% |
| 39 | 144,531.000000000 | 107.77% | 444,672.000000000 | 113.73% | 178,582.956735834 | 108.44% |
| 40 | 146,405.250000000 | 110.52% | 454,664.250000000 | 116.64% | 178,582.956735834 | 111.16% |

The deepest depth below the margin: 36 (C = 192), 34 (C = 1,024), 35 (observed).
