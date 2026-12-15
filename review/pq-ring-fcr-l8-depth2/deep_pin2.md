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

With a consolidation queue, on the same row: the inflow term `9 * ((d - 2) * C + 2,048 + excess)`. C = 192 ETH is the row's total over 2^16; C = 256 ETH is the largest consolidation churn at the capped ring's largest total. The observed column is the mainnet window, as in the section below. The figures are conditional on the chained-inflow and booking invariant.

| Depth | C = 192 | Margin used | C = 256 | Margin used | Observed | Margin used |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 25,150.500000000 | 4.05% | 26,878.500000000 | 4.08% | 170,878.158580968 | 6.94% |
| 8 | 30,334.500000000 | 7.34% | 33,790.500000000 | 7.41% | 170,878.158580968 | 10.14% |
| 16 | 44,158.500000000 | 15.05% | 52,222.500000000 | 15.21% | 170,878.158580968 | 17.57% |
| 24 | 57,982.500000000 | 22.76% | 70,654.500000000 | 23.01% | 170,878.158580968 | 25.00% |
| 32 | 71,806.500000000 | 30.47% | 89,086.500000000 | 30.81% | 170,878.158580968 | 32.44% |
| 36 | 78,718.500000000 | 34.32% | 98,302.500000000 | 34.71% | 170,878.158580968 | 36.15% |
| 39 | 83,902.500000000 | 37.21% | 105,214.500000000 | 37.64% | 170,878.158580968 | 38.94% |
| 40 | 85,630.500000000 | 38.18% | 107,518.500000000 | 38.61% | 170,878.158580968 | 39.87% |

The deepest depth below the margin: 104 (C = 192), 102 (C = 256), 104 (observed).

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

With a consolidation queue, not a steady row: the Threshold row with the inflow term `9 * ((d - 2) * C + 8,192 + excess)`. Each source counts at min(max(effective, balance), cap) at the finalized state. No band bounds the excess over the effective balance, so it is measured: 170.500000000 ETH over the whole mainnet queue at slot 15,862,059. C = 192 ETH is the row's total over 2^16; C = 1,024 ETH is the largest PQ consolidation churn. The observed column charges 9 times 18,986.462064552 ETH, the largest measure of a 41-epoch window of the queue at slot 15,866,634. The figures are conditional on the chained-inflow and booking invariant.

| Depth | C = 192 | Margin used | C = 1,024 | Margin used | Observed | Margin used |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 80,446.500000000 | 12.53% | 102,910.500000000 | 12.98% | 170,878.158580968 | 14.33% |
| 8 | 85,630.500000000 | 22.41% | 130,558.500000000 | 23.30% | 170,878.158580968 | 24.10% |
| 16 | 99,454.500000000 | 44.41% | 204,286.500000000 | 46.49% | 170,878.158580968 | 45.83% |
| 24 | 113,278.500000000 | 66.41% | 278,014.500000000 | 69.68% | 170,878.158580968 | 67.55% |
| 32 | 127,102.500000000 | 88.41% | 351,742.500000000 | 92.87% | 170,878.158580968 | 89.28% |
| 36 | 134,014.500000000 | 99.41% | 388,606.500000000 | 104.47% | 170,878.158580968 | 100.14% |
| 39 | 139,198.500000000 | 107.66% | 416,254.500000000 | 113.16% | 170,878.158580968 | 108.29% |
| 40 | 140,926.500000000 | 110.41% | 425,470.500000000 | 116.06% | 170,878.158580968 | 111.00% |

The deepest depth below the margin: 36 (C = 192), 34 (C = 1,024), 35 (observed).
