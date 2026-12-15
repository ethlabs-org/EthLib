# The PQ pin past depth 5, on the parts allowance in force

Output of `deep_pin2.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0 (5,033,164.800000000 ETH).

## The capped ring, full core: the headline basis (2,048 ETH cap)

A full core of 6,144 keys at 2,048 ETH, each at its cap, so no key rises. The core charge, its opening bank and the exit envelope read the same cap. Its 80% margin is 5,033,164.800000000 ETH, of its core's 12,582,912 ETH.

| Depth | Post-split envelope | Rise past the fixed epoch | Parts form (in force) | Margin used |
|---:|---:|---:|---:|---:|
| 5 | 0 | 0 | 168,568.742256640 | 3.35% |
| 6 | 24,320 | 2,484 | 235,817.621299200 | 4.69% |
| 8 | 32,000 | 7,452 | 329,355.379384320 | 6.54% |
| 12 | 47,360 | 17,388 | 516,430.895554560 | 10.26% |
| 16 | 62,720 | 27,324 | 703,506.411724800 | 13.98% |
| 24 | 93,440 | 47,196 | 1,077,657.444065280 | 21.41% |
| 32 | 124,160 | 67,068 | 1,451,808.476405760 | 28.84% |
| 36 | 139,520 | 77,004 | 1,638,883.992576000 | 32.56% |
| 40 | 154,880 | 86,940 | 1,825,959.508746240 | 36.28% |
| 41 | 158,720 | 89,424 | 1,872,728.387788800 | 37.21% |

The deepest depth below the margin: 108.

With a consolidation queue, on the same row: the inflow term `9 * ((d - 2) * C + 2,048 + excess)`. C = 192 ETH is the row's total over 2^16; C = 256 ETH is the largest consolidation churn at the capped ring's largest total. The observed column is the mainnet window, as in the section below. The figures are conditional on the chained-inflow and booking invariant.

| Depth | C = 192 | Margin used | C = 256 | Margin used | Observed | Margin used |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 25,150.500000000 | 3.85% | 26,878.500000000 | 3.88% | 170,878.158580968 | 6.74% |
| 8 | 30,334.500000000 | 7.15% | 33,790.500000000 | 7.22% | 170,878.158580968 | 9.94% |
| 16 | 44,158.500000000 | 14.85% | 52,222.500000000 | 15.01% | 170,878.158580968 | 17.37% |
| 24 | 57,982.500000000 | 22.56% | 70,654.500000000 | 22.81% | 170,878.158580968 | 24.81% |
| 32 | 71,806.500000000 | 30.27% | 89,086.500000000 | 30.61% | 170,878.158580968 | 32.24% |
| 36 | 78,718.500000000 | 34.13% | 98,302.500000000 | 34.51% | 170,878.158580968 | 35.96% |
| 39 | 83,902.500000000 | 37.02% | 105,214.500000000 | 37.44% | 170,878.158580968 | 38.74% |
| 40 | 85,630.500000000 | 37.98% | 107,518.500000000 | 38.41% | 170,878.158580968 | 39.67% |

The deepest depth below the margin: 104 (C = 192), 103 (C = 256), 104 (observed).

## The shared rows at the 8,192 ETH cap (the former basis, labelled)

The shared Threshold row, whose keys hold 2,048 ETH under a 8,192 ETH cap.

| Depth | Post-split envelope | Rise past the fixed epoch | Booking repricing | Parts form (in force) | Margin used | Former interim form | Margin used |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 0 | 0 | 0.000000000 | 540,456.462794752 | 10.74% | 541,670.252511232 | 10.76% |
| 6 | 97,280 | 2,484 | 0.000000000 | 759,057.823438848 | 15.08% | 772,570.199836672 | 15.35% |
| 7 | 112,640 | 4,968 | 0.000000000 | 895,739.184082944 | 17.80% | 897,780.557697024 | 17.84% |
| 8 | 128,000 | 7,452 | 0.000000000 | 1,032,420.544727040 | 20.51% | 1,046,760.505022464 | 20.80% |
| 12 | 189,440 | 17,388 | 0.000000000 | 1,579,145.987303424 | 31.37% | 1,595,141.115394048 | 31.69% |
| 16 | 250,880 | 27,324 | 0.000000000 | 2,125,871.429879808 | 42.24% | 2,143,521.725765632 | 42.59% |
| 24 | 373,760 | 47,196 | 0.000000000 | 3,219,322.315032576 | 63.96% | 3,240,282.946508800 | 64.38% |
| 32 | 496,640 | 67,068 | 0.000000000 | 4,312,773.200185344 | 85.69% | 4,337,044.167251968 | 86.17% |
| 36 | 558,080 | 77,004 | 0.000000000 | 4,859,498.642761728 | 96.55% | 4,885,424.777623552 | 97.06% |
| 40 | 619,520 | 86,940 | 0.000000000 | 5,406,224.085338112 | 107.41% | 5,433,805.387995136 | 107.96% |
| 41 | 634,880 | 89,424 | 0.000000000 | 5,542,905.445982208 | 110.13% | 5,559,015.745855488 | 110.45% |
| 42 | 650,240 | 91,908 | 0.000000000 | 5,679,586.806626304 | 112.84% | 5,707,995.693180928 | 113.41% |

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
| 5 | 80,446.500000000 | 12.34% | 102,910.500000000 | 12.78% | 170,878.158580968 | 14.13% |
| 8 | 85,630.500000000 | 22.21% | 130,558.500000000 | 23.11% | 170,878.158580968 | 23.91% |
| 16 | 99,454.500000000 | 44.21% | 204,286.500000000 | 46.30% | 170,878.158580968 | 45.63% |
| 24 | 113,278.500000000 | 66.21% | 278,014.500000000 | 69.49% | 170,878.158580968 | 67.36% |
| 32 | 127,102.500000000 | 88.21% | 351,742.500000000 | 92.68% | 170,878.158580968 | 89.08% |
| 36 | 134,014.500000000 | 99.21% | 388,606.500000000 | 104.27% | 170,878.158580968 | 99.94% |
| 39 | 139,198.500000000 | 107.46% | 416,254.500000000 | 112.97% | 170,878.158580968 | 108.09% |
| 40 | 140,926.500000000 | 110.21% | 425,470.500000000 | 115.87% | 170,878.158580968 | 110.81% |

The deepest depth below the margin: 36 (C = 192), 34 (C = 1,024), 36 (observed).
