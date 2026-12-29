# The PQ pin past depth 4 on mainnet rows

Output of `deep_pin.py`. ETH, exact to the Gwei, maximum-count, steady, at 80% of C0.

| Row | Depth | Interim form | Margin used | With the parts | Margin used |
|---|---:|---:|---:|---:|---:|
| Threshold | 5 | 397,286.252511232 | 7.89% | 396,072.462794752 | 7.87% |
| Threshold | 6 | 616,486.199836672 | 12.25% | 602,973.823438848 | 11.98% |
| Free seat, light orbit (32 ETH) | 5 | 337,126.132969232 | 85.75% | 254,101.193941776 | 64.63% |
| Free seat, light orbit (32 ETH) | 6 | 531,914.609029672 | 135.29% | 406,301.338636812 | 103.34% |

Depth 6 needs stage 2's post-split queue law; its rows show the charge, not a proof.
The free seat's slack at depth 6 with the reserve split's parts: −13,149.338636812.

Stage 2 on the threshold row, with the reserve split's parts:

| Depth | Total | Margin used |
|---:|---:|---:|
| 8 | 852,936.544727040 | 16.95% |
| 16 | 1,852,787.429879808 | 36.81% |
| 32 | 3,852,489.200185344 | 76.54% |
| 41 | 4,977,321.445982208 | 98.89% |
| 42 | 5,102,302.806626304 | 101.37% |
