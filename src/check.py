"""check.py [jobs] -- (1) checks the graphs data/g59.txt and data/lines63.txt; (2) recomputes the two case lists; (3) regenerates each of the 3603 formulas and compares
its hash with the one in data/results_*.txt, which must contain exactly one line per case, "rc=20 check=0 VERIFIED".  Exit status 1 if anything is wrong.
It does not repeat the solver runs, so it cannot detect invented results: run.py can."""
import itertools as it, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from run import D, cases, formula
jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 4; bad = 0
def fail(*m):
    global bad; bad += 1; print('ERROR:', *m)
E = [tuple(map(int, l.split())) for l in open(f'{D}/data/g59.txt')]; n = 59; A = [set() for _ in range(n)]
if any(len(e) != 2 or not all(0 <= x < n for x in e) for e in E): sys.exit('ERROR: g59: bad line or label')
for a, b in E: A[a].add(b); A[b].add(a)
if len({frozenset(e) for e in E}) != len(E) or any(a == b for a, b in E) or len(A) != n or min(map(len, A)) < 7: fail('g59: not simple or degree < 7')
if any(len(A[x] & A[y]) > 1 for x, y in it.combinations(range(n), 2)): fail('g59: contains a C4')
print('g59: vertices', n, 'edges', len(E), 'min degree', min(map(len, A)), 'max common neighbours', max(len(A[x] & A[y]) for x, y in it.combinations(range(n), 2)))
T = [tuple(map(int, l.split())) for l in open(f'{D}/data/lines63.txt')]
if any(len(t) != 3 or not all(0 <= x < 63 for x in t) for t in T): sys.exit('ERROR: lines63: bad line or label')
G = [[] for _ in range(63 + len(T))]
for i, t in enumerate(T):
    for x in t: G[x].append(63 + i); G[63 + i].append(x)
if len(T) != 84 or {len(set(G[x])) for x in range(63)} != {4} or {len(set(g)) for g in G[63:]} != {3}: fail('lines63: degrees')
girth = 99
for r in range(len(G)):                                                              # breadth-first search from every vertex
    d = {r: 0}; par = {r: -1}; Q = [r]
    for u in Q:
        for w in G[u]:
            if w not in d: d[w] = d[u] + 1; par[w] = u; Q.append(w)
            elif par[u] != w: girth = min(girth, d[u] + d[w] + 1)
if girth != 10: fail('lines63: girth', girth)
print('lines63: points 63 lines', len(T), 'incidence graph girth', girth)
P = {x: {y for t in T if x in t for y in t} - {x} - set(T[0]) for x in range(63) if x not in T[0]}      # the 63 points without those of the first line; adjacent = on a common line
if len(P) != 60 or min(map(len, P.values())) != 7 or any(len(P[x] & P[y]) > 1 for x, y in it.combinations(P, 2)): fail('lines63 without a line: not C4-free with minimum degree 7')
print('lines63 without the points of a line: vertices', len(P), 'min degree', min(map(len, P.values())))
for c in 'ab':
    new = subprocess.run([sys.executable, f'{D}/src/cases_{c}.py'], capture_output=True, text=True, check=True).stdout
    if new != open(f'{D}/data/cases_{c}.txt').read(): fail(f'cases_{c}.txt differs from the output of cases_{c}.py')
    rows = cases(c); f = f'{D}/data/results_{c}.txt'; got = {}
    if len({r[0] for r in rows}) != len(rows): fail('repeated case name')
    if len(rows) != {'a': 408, 'b': 3195}[c]: fail(f'case {c.upper()}: {len(rows)} cases')
    for l in open(f) if os.path.exists(f) else ():
        m = re.fullmatch(r'(\S+) rc=20 check=0 VERIFIED lemmas=\d+ .*sha=([0-9a-f]{16})\n', l)
        if not m: fail('bad line in results:', l.strip()[:100]); continue
        if m[1] in got: fail('repeated result', m[1])
        got[m[1]] = m[2]
    extra = set(got) - {r[0] for r in rows}; missing = [r[0] for r in rows if r[0] not in got]
    if extra: fail(len(extra), 'results for unknown cases')
    if missing: fail(f'case {c.upper()}: {len(missing)} of {len(rows)} formulas have no verified result, e.g. {missing[0]}')
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(jobs) as ex:
        def one(r):
            o = f'{d}/{r[0]}'; h = formula(c, r, o); os.remove(o); os.remove(o + '.map'); return r[0], h
        wrong = [x for x, h in ex.map(one, [r for r in rows if r[0] in got]) if h != got[x]]
    if wrong: fail(f'case {c.upper()}: {len(wrong)} hashes differ, e.g. {wrong[0]}')
    print(f'case {c.upper()}: {len(rows)} formulas, {len(got)} verified results, {len(wrong)} wrong hashes')
print('ALL OK' if not bad else f'{bad} PROBLEMS'); sys.exit(1 if bad else 0)
