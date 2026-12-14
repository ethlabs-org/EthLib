# The PQ pin past depth 5 on the Threshold row, on the parts allowance in force

Output of `deep_pin2.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0 (5,033,164.800000000 ETH).

| Depth | Post-split envelope | Rise past the fixed epoch | Booking repricing | Parts form (in force) | Margin used | Former interim form | Margin used |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 0 | 0 | 0.000000000 | 396,072.462794752 | 7.87% | 397,286.252511232 | 7.89% |
| 6 | 97,280 | 2,484 | 0.000000000 | 605,457.823438848 | 12.03% | 618,970.199836672 | 12.30% |
| 7 | 112,640 | 4,968 | 0.000000000 | 732,923.184082944 | 14.56% | 734,964.557697024 | 14.60% |
| 8 | 128,000 | 7,452 | 0.000000000 | 860,388.544727040 | 17.09% | 874,728.505022464 | 17.38% |
| 12 | 189,440 | 17,388 | 0.000000000 | 1,370,249.987303424 | 27.22% | 1,386,245.115394048 | 27.54% |
| 16 | 250,880 | 27,324 | 0.000000000 | 1,880,111.429879808 | 37.35% | 1,897,761.725765632 | 37.71% |
| 24 | 373,760 | 47,196 | 0.000000000 | 2,899,834.315032576 | 57.61% | 2,920,794.946508800 | 58.03% |
| 32 | 496,640 | 67,068 | 0.000000000 | 3,919,557.200185344 | 77.87% | 3,943,828.167251968 | 78.36% |
| 36 | 558,080 | 77,004 | 0.000000000 | 4,429,418.642761728 | 88.00% | 4,455,344.777623552 | 88.52% |
| 40 | 619,520 | 86,940 | 0.000000000 | 4,939,280.085338112 | 98.13% | 4,966,861.387995136 | 98.68% |
| 41 | 634,880 | 89,424 | 0.000000000 | 5,066,745.445982208 | 100.67% | 5,082,855.745855488 | 100.99% |
| 42 | 650,240 | 91,908 | 0.000000000 | 5,194,210.806626304 | 103.20% | 5,222,619.693180928 | 103.76% |

The deepest depth below the margin:

| Form | With the rise charged | Without it |
|---|---:|---:|
| Parts | 40 | 41 |
| Former interim | 40 | 41 |

The booking repricing is `5 * F * (d - 1)` on rows whose falls per end `F` are not 0. The deepest depth below each row's 80% margin, with every charge:

| Row | Parts form (in force) | Former interim form |
|---|---:|---:|
| Threshold | 40 | 40 |
| Quiet | 4 | 4 |
| 512 compounding | 4 | 4 |
| Both orbits of 8,192 ETH | 4 | 4 |
| Free seat | 5 | 5 |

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
| 5 | 80,446.500000000 | 9.47% | 102,910.500000000 | 9.91% | 170,878.158580968 | 11.26% |
| 8 | 85,630.500000000 | 18.80% | 130,558.500000000 | 19.69% | 170,878.158580968 | 20.49% |
| 16 | 99,454.500000000 | 39.33% | 204,286.500000000 | 41.41% | 170,878.158580968 | 40.75% |
| 24 | 113,278.500000000 | 59.87% | 278,014.500000000 | 63.14% | 170,878.158580968 | 61.01% |
| 32 | 127,102.500000000 | 80.40% | 351,742.500000000 | 84.86% | 170,878.158580968 | 81.27% |
| 36 | 134,014.500000000 | 90.67% | 388,606.500000000 | 95.73% | 170,878.158580968 | 91.40% |
| 39 | 139,198.500000000 | 98.37% | 416,254.500000000 | 103.87% | 170,878.158580968 | 99.00% |
| 40 | 140,926.500000000 | 100.93% | 425,470.500000000 | 106.59% | 170,878.158580968 | 101.53% |

The deepest depth below the margin: 39 (C = 192), 37 (C = 1,024), 39 (observed).
