# The PQ pin past depth 5 on the Threshold row, on the parts allowance in force

Output of `deep_pin2.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0 (5,033,164.800000000 ETH).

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
