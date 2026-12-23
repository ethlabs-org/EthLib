# The restated PQ pin allowance on the mainnet rows of EthLib PR 69

Output of `pin_allowance.py`. Amounts are in ETH, exact to the Gwei, maximum-count.
The pin reserve is the allowance, the core charge at an empty cohort and the turnover.
The slack is the vote margin `(3p − 2) · C0` less the pin reserve.
Nothing is queued in the steady rows, so the bridge and separator terms are 0.
The overlay queues the eight-validator trace: 1,984 ETH each in `fin`'s queue, due in E.
The overlay columns are the steady state plus the trace's additive terms, not a reachable state priced end to end.
`quorumReserve` reads partials due by E; the bridge and separator terms read those due by E + 1, as the Lean does.

| Row | Depth | Quorum reserve, full epoch | Allowance | Core charge + turnover | Slack 80% | Slack 90% | Overlay slack 80% | Overlay slack 90% |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Threshold | 4 | 9,423.845363712 | 47,119.226818560 | 91,136.000000000 | 5,733,770.373181440 | 10,137,789.573181440 | 5,580,170.373181440 | 9,984,189.573181440 |
| Threshold | 2 | 9,423.845363712 | 9,423.845363712 | 75,264.000000000 | 5,787,337.754636288 | 10,191,356.954636288 | 5,592,265.754636288 | 9,996,284.954636288 |
| Quiet | 4 | 18,737.679801632 | 93,688.399008160 | 91,136.000000000 | −93,073.999008160 | −24,261.199008160 | −246,673.999008160 | −177,861.199008160 |
| Quiet | 2 | 18,737.679801632 | 18,737.679801632 | 75,264.000000000 | −2,251.279801632 | 66,561.520198368 | −197,323.279801632 | −128,510.479801632 |
| 512 compounding | 4 | 18,749.208418592 | 93,746.042092960 | 140,288.000000000 | −142,283.642092960 | −73,470.842092960 | −295,883.642092960 | −227,070.842092960 |
| 512 compounding | 2 | 18,749.208418592 | 18,749.208418592 | 124,416.000000000 | −51,414.808418592 | 17,397.991581408 | −246,486.808418592 | −177,674.008418592 |
| Both orbits of 2,048 ETH | 4 | 27,703.995740448 | 138,519.978702240 | 91,136.000000000 | −137,905.578702240 | −69,092.778702240 | −291,505.578702240 | −222,692.778702240 |
| Both orbits of 2,048 ETH | 2 | 27,703.995740448 | 27,703.995740448 | 75,264.000000000 | −11,217.595740448 | 57,595.204259552 | −206,289.595740448 | −137,476.795740448 |
| Free seat | 4 | 6,631.663801912 | 33,158.319009560 | 93,184.000000000 | 332,345.680990440 | 676,361.680990440 | 178,745.680990440 | 522,761.680990440 |
| Free seat | 2 | 6,631.663801912 | 6,631.663801912 | 77,312.000000000 | 374,744.336198088 | 718,760.336198088 | 179,672.336198088 | 523,688.336198088 |
