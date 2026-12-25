import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ceil3 import real, longest, fix, sh, parts, charges, ex, co, G, K
# T-66581f0a, beacon state at slot 15,935,584 (epoch 497,987), Gwei.
def queue(W):
    if W <= 860: return 360490336198068
    if W <= 967: return 405328065761277
    if W <= 1100: return 461050297133128
    return 1530663322973807
now = 497987
landing = max(501384, now + 1 + 4) + 256 - now
seats = 1890731 * G
common = dict(queued=queue, landing=landing, con=378 * G, dep=1692775929,
              back=95971980690532, score=20)
rows = {
    'exact, held orbits at average candidate': real(**common),
    'exact, held orbits at 2 x seats': real(held=2 * seats, **common),
    'exact, held at 2 x seats, landing 261': real(held=2 * seats, **{**common, 'landing': 261}),
    'exact, held 2 x seats, whole queue, landing 261': real(held=2 * seats, **{**common, 'landing': 261, 'queued': lambda W: 1530663322973807}),
}
print('landing', landing)
for name, o in rows.items():
    w = longest(o)
    print(f'{name:50s} longest {w}, A {fix(o, w) // G}',
          [(W, fix(o, W) // G, round(sh(o, W), 2)) for W in (860, 967)])
for surplus in (35800, 71600):
    o = real(held=2 * seats, surplus=surplus * G, **common)
    w = longest(o)
    print(f'exact, held 2 x seats, surplus {surplus:6d} ETH            longest {w}, A {fix(o, w) // G}',
          [(W, fix(o, W) // G, round(sh(o, W), 2)) for W in (860, 967)])
for extra in (0, G // 4, G):
    o = real(held=2 * seats, surplus=35800 * G, steadyEff=41559499 * G + 605603 * extra, **common)
    w = longest(o)
    print(f'surplus 35800, steadyEffective = steady + {extra / G} ETH a key   longest {w}, A {fix(o, w) // G}',
          [(W, fix(o, W) // G, round(sh(o, W), 2)) for W in (860, 967)])
o = real(held=2 * seats, surplus=35800 * G, **common)
for W in (860, 967):
    a = fix(o, W); p, T = parts(o, W, a)
    print(W, {k: v // G for k, v in p.items()}, 'T', T // G, 'A', a // G,
          'charges', charges(W, a) // G, 'exit', ex(a) // G, 'cons', co(a) // G)
