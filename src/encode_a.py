"""encode_a.py N s t out.cnf -- s-regular C4-free graph on N vertices, rooted at a vertex v lying in exactly t triangles.
Used in PROOF.md, section 2, as "encode_a.py 60 8 3 out.cnf" with the environment variables MISS, P7, P8 of data/cases_a.txt.
Neighbours u_1..u_s, (u_1u_2),...,(u_{2t-1}u_{2t}) adjacent; B_i = other neighbours of u_i (size s-2 if matched, else s-1); R = the rest,
|R| = N-1-s^2+2t.  No edge between B_i and B_j when u_i ~ u_j; at most one edge from any vertex into any B_i.
Labels: the matching B_1-B_j (j not the mate of 1) is a partial identity, and so is B_2-B_3 when t >= 2 (B_2 and B_3 then have equal size).
In the code the groups are numbered from 0.  Writes out.cnf and out.cnf.map (variable, edge).  (ALLT=1 is not used in the proof.)"""
import sys, os, itertools as it
N, s, t = map(int, sys.argv[1:4]); out = sys.argv[4]
mate = {}
for i in range(t): mate[2*i] = 2*i + 1; mate[2*i+1] = 2*i
B = [[(i, a) for a in range(s - 2 if i in mate else s - 1)] for i in range(s)]; r = N - 1 - s*s + 2*t; assert r >= 0
R = [('R', a) for a in range(r)]; V = [x for b in B for x in b] + R; assert 1 + s + len(V) == N
def allowed(x, y):
    if x[0] == 'R' or y[0] == 'R': return True
    if x[0] == y[0]:
        if x[0] == 0: return x[1] ^ 1 == y[1]                                      # matching inside B_1 on pairs 01, 23, 45
        return True
    if mate.get(x[0]) == y[0]: return False
    a, b = sorted((x, y))
    if a[0] == 0: return a[1] == b[1]                                               # B_1 - B_j partial identity
    if t >= 2 and a[0] == 1 and b[0] == 2: return a[1] == b[1]                      # B_2 - B_3 partial identity (needs |B_3| = |B_2|)
    return True
var = {}
for x, y in it.combinations(V, 2):
    if allowed(x, y): var[(x, y)] = var[(y, x)] = len(var)//2 + 1
nv = len(var)//2; C = []; nb = {x: [y for y in V if (x, y) in var] for x in V}
for b in B:                                                                          # two vertices of B_i share u_i already
    for x, y in it.combinations(b, 2):
        for z in nb[x]:
            if z != y and (y, z) in var: C.append((-var[(x, z)], -var[(y, z)]))
same = lambda x, y: x[0] == y[0] and x[0] != 'R'
for x, y in it.combinations(V, 2):
    if same(x, y): continue
    cm = [z for z in nb[x] if (y, z) in var]
    for z, w in it.combinations(cm, 2):
        if same(z, w): continue
        if x < y if isinstance(x[0], type(y[0])) else True:
            k = (str(x), str(y)); l = (str(z), str(w))
            if min(k) < min(l) : C.append((-var[(x, z)], -var[(z, y)], -var[(y, w)], -var[(w, x)]))
def count(L, k, atmost):                                                             # sequential counter: at most k of L true
    global nv
    prev = []
    for i, l in enumerate(L):
        cur = []
        for j in range(min(i + 1, k + 1)):
            nv += 1; cur.append(nv)
            if j < len(prev): C.append((-prev[j], nv))
            C.append((-l, nv) if j == 0 else (-l, -prev[j-1], nv))
        if len(cur) > k: C.append((-cur[k],))
        prev = cur
for x in V:
    L = [var[(x, y)] for y in nb[x]]; d = s - (0 if x[0] == 'R' else 1)
    if x[0] == 'R': count(L, d, True); count([-l for l in L], len(L) - d, True)
    else:                                                                           # at most one neighbour in each B_j: count groups
        groups = {}
        for y in nb[x]: groups.setdefault(y[0] if y[0] != 'R' else y, []).append(var[(x, y)])
        G = []
        for g, ls in groups.items():
            if len(ls) == 1: G.append(ls[0]); continue
            nv += 1; G.append(nv); C.append(tuple(ls) + (-nv,)); C += [(-l, nv) for l in ls]
        if len(G) < d: C.append(()); break
        count(G, d, True); count([-g for g in G], len(G) - d, True)
if os.environ.get('ALLT') == '1':
    assert 2*t == s
    for b in B:                                                                      # the edge x-u_i lies in a triangle: x has a partner in B_i
        for x in b: C.append(tuple(var[(x, y)] for y in b if (x, y) in var))
    tri = {}
    for x, y in it.combinations(V, 2):
        if (x, y) not in var or same(x, y): continue
        L = []
        for z in nb[x]:
            if (y, z) not in var or same(x, z) or same(y, z): continue            # x,z in one group already share u_i, so y cannot see both
            k = frozenset((x, y, z))
            if k not in tri:
                nv += 1; tri[k] = nv; C += [(-nv, var[(x, y)]), (-nv, var[(x, z)]), (-nv, var[(y, z)])]
            L.append(tri[k])
        C.append(tuple(L) + (-var[(x, y)],))
if 'MISS' in os.environ:
    # s = 8, N = 60, t = 3, R = {e}.  Counting facts (see PROOF.md, section 2): e has one neighbour x_i in every B_i; B_1..B_6 are perfectly
    # matched inside; in B_7, B_8 at most one vertex has no inner partner; x_i (i <= 6) sees every other group except its own miss[i].
    assert (N, s, t) == (60, 8, 3); e = ('R', 0); miss = dict((int(p.split(':')[0]), int(p.split(':')[1])) for p in os.environ['MISS'].split(','))
    for i, b in enumerate(B):
        C.append(tuple(var[(e, x)] for x in b)); own = lambda x: [var[(x, y)] for y in b if (x, y) in var]
        if i < 6:
            for x in b: C.append(tuple(own(x)))
            for x in b:
                for y in B[miss[i]]:
                    if (x, y) in var: C.append((-var[(e, x)], -var[(x, y)]))
        else:
            for x, y in it.combinations(b, 2): C.append(tuple(sorted(set(own(x) + own(y)))))
    if 6 not in miss.values():
        # pattern c0: every group B_1..B_6, the other unmatched group and "own" is missed by exactly one vertex of B_7 (and of B_8)
        for i, o in ((6, 7), (7, 6)):
            S = {g: (lambda x, g=g: [var[(x, y)] for y in B[g] if y != x and (x, y) in var]) for g in range(8)}; S = {('own' if g == i else 'other' if g == o else g): f for g, f in S.items()}
            for g, f in S.items():
                for x, y in it.combinations(B[i], 2): C.append(tuple(sorted(set(f(x) + f(y)))))
            P = os.environ.get('P7' if i == 6 else 'P8')
            if P:                                                                       # the two groups missed by the neighbour of e in B_i
                for g in P.split('+'):
                    g = g if g in ('own', 'other') else int(g)
                    for x in B[i]: C += [(-var[(e, x)], -l) for l in S[g](x)]
    C.append((var[(e, (0, 0))],))                                                  # x_1 gets label 0 (swap inner pairs / inside a pair)
# order the inner edges of B_1
inner = [var[((0, a), (0, a+1))] for a in range(0, len(B[0]) - 1, 2)]
for p, q in zip(inner, inner[1:]): C.append((-q, p))
# order R by its neighbour in B_1 where possible: R_a's index list is nondecreasing (no neighbour = last)
with open(out, 'w') as f:
    f.write(f"p cnf {nv} {len(C)}\n"); f.writelines(' '.join(map(str, c)) + ' 0\n' for c in C)
with open(out + '.map', 'w') as f:
    ids = {x: 1 + s + i for i, x in enumerate(V)}
    for (x, y), k in var.items():
        if ids[x] < ids[y]: f.write(f"{k} {ids[x]} {ids[y]}\n")
    for i in range(s): f.write(f"0 0 {1+i}\n"); f.writelines(f"0 {1+i} {ids[x]}\n" for x in B[i])
    for i in range(t): f.write(f"0 {1+2*i} {2+2*i}\n")
print(f"N={N} s={s} t={t} |R|={r} edge variables {len(var)//2} variables {nv} clauses {len(C)}")
