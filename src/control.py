"""control.py [jobs] -- positive control of the two encoders.  They must not lose graphs that exist, so real C4-free regular graphs are given to them:
the 8-regular graph on 63 points of data/lines63.txt (every edge in one triangle: both encoders) and the 6-regular graph on 40 vertices of data/control40.txt
(vertices in 1, 2 and 3 triangles: encode_a.py).  For every root v, with random choices wherever PROOF.md says "without loss of generality", the graph is put into the
normal form, all edge variables are fixed to the graph, and bin/sat2 must answer "satisfiable".  Exit status 1 otherwise.  It is a test, not a part of the proof.  It
does not reach the fields MISS, P7, P8 of encode_a.py, which are specific to 60 vertices, nor the case lists."""
import itertools as it, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from run import D
def adjacency(E):
    A = [set() for _ in range(1 + max(map(max, E)))]
    for a, b in E: A[a].add(b); A[b].add(a)
    assert all(len(A[x] & A[y]) <= 1 for x, y in it.combinations(range(len(A)), 2)); return A
def normal_form(A, s, v, rnd):
    """numbering of the graph as in PROOF.md, section 1: v = 0, u_i = i, then B_1, ..., B_s, then R"""
    sh = lambda L: rnd.sample(list(L), len(L)); pairs = lambda X: sh([sh(p) for p in it.combinations(sorted(X), 2) if p[1] in A[p[0]]])
    P = pairs(A[v]); t = len(P); U = [x for p in P for x in p]; U += sh(A[v] - set(U)); B = [sh(A[u] - A[v] - {v}) for u in U]
    R = sh(set(range(len(A))) - {v} - A[v] - {x for b in B for x in b}); o = [x for p in pairs(B[0]) for x in p]; B[0] = o + [x for x in B[0] if x not in o]
    def align(j, i):                                                                 # the edges between B_j and B_i join equal labels
        new = [None] * len(B[j])
        for a, y in enumerate(B[i]):
            for x in A[y] & set(B[j]): new[a] = x
        rest = [x for x in B[j] if x not in new]; B[j] = [x if x is not None else rest.pop() for x in new]
    for j in range(2 if t else 1, s): align(j, 0)
    if t >= 2: align(1, 2)
    return t, B, R, {x: i for i, x in enumerate([v] + U + [x for b in B for x in b] + R)}
def test(enc, A, s, v):
    rnd = random.Random(1000 * s + v); t, B, R, num = normal_form(A, s, v, rnd); n = len(A); env = {k: x for k, x in os.environ.items() if k in ('PATH', 'HOME', 'LANG')}; args = [n, s, t]
    if enc == 'encode_b.py':                                                         # the case of section 3 that belongs to this root
        name = {x: f'g{j+1}' for j, b in enumerate(B) for x in b}; name.update({x: f'e{l}' for l, x in enumerate(R)}); args = [n, s]
        L = {frozenset((x, y, z)) for x in R for y in A[x] for z in A[x] & A[y]}
        o = rnd.choice([None, 0, 1]); L = [l for l in L if o is None or l & set(R) != {R[o]}]      # as in data/cases_b.txt, the lines of the open vertex are not given
        env.update(EV='0', TRI='R', OPEN='-' if o is None else str(o), LINES=';'.join('+'.join(sorted((name[x] for x in l), key=lambda q: (q[0] == 'e', int(q[1:])))) for l in L),
                   POS1=','.join(f'{l}:{a}' for l, r in enumerate(R) for a, x in enumerate(B[0]) if x in A[r]) or '-')
    with tempfile.TemporaryDirectory() as d:
        f = f'{d}/f.cnf'; subprocess.run([sys.executable, f'{D}/src/{enc}', *map(str, args), f], env=env, check=True, stdout=subprocess.DEVNULL)
        G = {tuple(sorted((num[a], num[b]))) for a in range(n) for b in A[a]}; M = [tuple(map(int, l.split())) for l in open(f + '.map')]
        if not G <= {(a, b) for _, a, b in M} or any(k == 0 and (a, b) not in G for k, a, b in M): return False   # the normal form forbids or forces a wrong pair
        U = [k if (a, b) in G else -k for k, a, b in M if k]; h, body = open(f).read().split('\n', 1); h = h.split()
        open(f, 'w').write(f'p cnf {h[2]} {int(h[3]) + len(U)}\n' + body + ''.join(f'{u} 0\n' for u in U))
        r = subprocess.run([f'{D}/bin/sat2', f, '-', '1', '600'], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        if r.returncode != 10: return False
        model = {int(x) for x in r.stdout.split('v', 1)[1].split()} - {0}                    # do not trust the solver: check the model it gives
        return all(-x not in model for x in model) and all(any(int(x) in model for x in l.split()[:-1]) for l in open(f) if l[0] != 'p')
g63 = adjacency([e for l in open(f'{D}/data/lines63.txt') for e in it.combinations(map(int, l.split()), 2)]); g40 = adjacency([tuple(map(int, l.split())) for l in open(f'{D}/data/control40.txt')])
bad = 0
for enc, A, s in (('encode_a.py', g40, 6), ('encode_a.py', g63, 8), ('encode_b.py', g63, 8)):
    assert {len(x) for x in A} == {s}
    with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as ex: r = list(ex.map(lambda v: test(enc, A, s, v), range(len(A))))
    bad += r.count(False); print(f'{enc}: graph on {len(A)} vertices accepted from {r.count(True)} of {len(A)} roots', flush=True)
print('CONTROL OK' if not bad else 'CONTROL FAILED'); sys.exit(1 if bad else 0)
