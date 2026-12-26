# Goldberg Revisited Part V (DICTO, with Claude (Anthropic); method of the Part III and Part IV entries): cap how many modules Lake
# builds at once, so `lake build Solution` fits Palomar's default runner (16 cores, 28 GiB). Every library module in the import
# closure of Solution.lean is put in a lane; each module imports the module before it in its lane (earlier in a topological order
# of the imports, so no cycle), so at most LIGHT + 1 modules of the closure build together. The HEAVY modules (peak resident
# memory above 5 GB, more than 60 s to check alone, or more than 30 KB of source; measured one at a time, 24 Dec 2026: the
# light modules peak at 4.6 GB, about 3.7 GB of it the shared Mathlib import) share one lane and build one at a time. Only modules of the closure are
# chained, so the closure itself (the set of modules Lake builds for Solution) does not change. Imports only: no statement or
# proof changes. Idempotent. Usage: python3 scripts/chain_all.py [LIGHT_LANES]
import os, re, sys
LIGHT = int(sys.argv[1]) if len(sys.argv) > 1 else 4
lib = 'GoldbergRevisited'; TAG = '-- lane import (scripts/chain_all.py)'
HEAVY = ['P4Gable', 'P4HexPrisms', 'P4Join21i', 'P4Join21', 'P4Trap12V', 'P5Trap12z', 'P4Tod', 'P4Cell13',
         'Hepta7XXIX', 'Hepta7XXVIII', 'P5Cell13z', 'P4Cell16', 'P4Cell12Asym', 'P4TruncOct', 'Statement', 'P4Bee',
         'Hepta7XXVII', 'P4Cell16Twelfths', 'Hepta7XXII', 'P4Fused', 'Hepta7XXXIV', 'Hepta7XXXII', 'Penta5V', 'P4Pencil',
         'P5Join', 'P5Tri17', 'P5Tri18', 'P5Tri30',
         'P5C13', 'P5C13b', 'P5C130', 'P5C130b', 'P5K23', 'P5K23b', 'P5K24', 'P5K24b', 'P5K25', 'P5K25b', 'P5K25c', 'P5K25d', 'P5K25e', 'P5K25f', 'P5K25g', 'P5K26', 'P5K26b', 'P5K27', 'P5K27b', 'P5K27c', 'P5K27d', 'P5K27e', 'P5K27f', 'P5K27g', 'P5K27h', 'P5K27i', 'P5K27j', 'P5KA', 'P5KAb', 'P5KAc', 'P5KAd', 'P5KAe', 'P5KAf']
mods = sorted(f[:-5] for f in os.listdir(lib) if f.endswith('.lean'))
src = {}
for m in mods:
    s = open(os.path.join(lib, m + '.lean')).read()
    src[m] = re.sub(r'\npublic import [^\n]+  ' + re.escape(TAG), '', s)
imp = lambda s: set(re.findall(rf'^(?:public )?import {lib}\.(\w+)', s, re.M)) & set(mods)
deps = {m: imp(src[m]) for m in mods}
closure_set, stack = set(), list(imp(open('Solution.lean').read()))
while stack:
    m = stack.pop()
    if m not in closure_set: closure_set.add(m); stack += deps[m]
order, seen = [], set()
def visit(m, path=()):
    if m in seen: return
    assert m not in path, f'cycle at {m}'
    for d in sorted(deps[m]): visit(d, path + (m,))
    seen.add(m); order.append(m)
for m in sorted(closure_set): visit(m)
assert set(order) == closure_set and all(h in closure_set for h in HEAVY)
lanes = [[] for _ in range(LIGHT + 1)]; k = 0
for m in order:
    if m in HEAVY: lanes[0].append(m)
    else: lanes[1 + k % LIGHT].append(m); k += 1
added = 0
for lane in lanes:
    for a, b in zip(lane, lane[1:]):
        if a in deps[b]: continue
        lines = src[b].split('\n'); i = max(j for j, l in enumerate(lines) if re.match(r'(public )?import ', l))
        lines.insert(i + 1, f'public import {lib}.{a}  {TAG}'); src[b] = '\n'.join(lines); deps[b] = deps[b] | {a}; added += 1
for m in mods:
    p = os.path.join(lib, m + '.lean')
    if open(p).read() != src[m]: open(p, 'w').write(src[m])
print(len(closure_set), 'modules in the closure of Solution;', LIGHT, 'light lanes + 1 heavy lane of', len(lanes[0]),
      '; lane imports added', added, '; longest light lane', max(len(l) for l in lanes[1:]))
