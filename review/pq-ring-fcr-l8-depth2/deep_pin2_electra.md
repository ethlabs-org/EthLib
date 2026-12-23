# The PQ pin past depth 5 on the Threshold row, on the parts allowance in force

Output of `deep_pin2.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0 (5,872,025.600000000 ETH).

| Depth | Post-split envelope | Rise past the fixed epoch | Booking repricing | Parts form (in force) | Margin used | Former interim form | Margin used |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 0 | 0 | 0.000000000 | 182,931.311468544 | 3.12% | 184,157.835091968 | 3.14% |
| 6 | 24,320 | 2,484 | 0.000000000 | 254,796.482551808 | 4.34% | 261,153.061910528 | 4.45% |
| 7 | 28,160 | 4,968 | 0.000000000 | 306,181.653635072 | 5.21% | 308,244.443365376 | 5.25% |
| 8 | 32,000 | 7,452 | 0.000000000 | 357,566.824718336 | 6.09% | 364,759.670183936 | 6.21% |
| 12 | 47,360 | 17,388 | 0.000000000 | 563,107.509051392 | 9.59% | 571,972.886730752 | 9.74% |
| 16 | 62,720 | 27,324 | 0.000000000 | 768,648.193384448 | 13.09% | 779,186.103277568 | 13.27% |
| 24 | 93,440 | 47,196 | 0.000000000 | 1,179,729.562050560 | 20.09% | 1,193,612.536371200 | 20.33% |
| 32 | 124,160 | 67,068 | 0.000000000 | 1,590,810.930716672 | 27.09% | 1,608,038.969464832 | 27.38% |
| 36 | 139,520 | 77,004 | 0.000000000 | 1,796,351.615049728 | 30.59% | 1,815,252.186011648 | 30.91% |
| 40 | 154,880 | 86,940 | 0.000000000 | 2,001,892.299382784 | 34.09% | 2,022,465.402558464 | 34.44% |
| 41 | 158,720 | 89,424 | 0.000000000 | 2,053,277.470466048 | 34.97% | 2,069,556.784013312 | 35.24% |
| 42 | 162,560 | 91,908 | 0.000000000 | 2,104,662.641549312 | 35.84% | 2,126,072.010831872 | 36.21% |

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
| Free seat | 15 | 12 |

A check row with falls, not a steady row: the Threshold row with each key's balance 1 ETH below its effective balance. Its falls per end are F = 14,336.000000000 ETH.
The booking repricing matches `pinDeepAllowance`'s `5 * (pinDepth - 1) * F`:

| Depth | `5 * (d - 1) * F` | Script |
|---:|---:|---:|
| 5 | 286,720.000000000 | 286,720.000000000 |
| 6 | 358,400.000000000 | 358,400.000000000 |
| 40 | 2,795,520.000000000 | 2,795,520.000000000 |
