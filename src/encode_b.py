"""encode_b.py N s out.cnf -- s-regular C4-free graph on N vertices with every edge in exactly one triangle ("line").
Used in PROOF.md, section 3, as "encode_b.py 60 8 out.cnf" with EV=0, TRI=R and the variables LINES, OPEN, POS1 of data/cases_b.txt.
Rooted at vertex 0: neighbours 1..s, pairs (1,2),(3,4),..; B_i = the s-2 further neighbours of i, labels (i,a), inner pairs a^1 in B_1; R = the k last
vertices.  Normal form: B_1-B_j (j >= 3) partial identity; B_2-B_3 partial identity.  Degrees are counted by groups, since a vertex has at most
one neighbour in each B_j.  TRI=R: "every edge lies in a triangle" is imposed only on the edges meeting {0,..,s}, B_1 or R (a weaker formula).
Writes out.cnf and out.cnf.map (variable, edge).  The other environment variables were used in experiments and are not used in the proof."""
import sys, os, itertools as it
N, s = int(sys.argv[1]), int(sys.argv[2]); out = sys.argv[3]; k = N - 1 - s - s*(s-2); assert k >= 0 and N*s % 6 == 0
EV = os.environ.get('EV', '1') == '1'
B = {i: [1 + s + (i-1)*(s-2) + a for a in range(s-2)] for i in range(1, s+1)}; R = list(range(N-k, N)); lab = {x: (i, a) for i in B for a, x in enumerate(B[i])}
mate = lambda i: ((i-1) ^ 1) + 1
fixed = {}
def fix(x, y, v): fixed[(min(x, y), max(x, y))] = v
for x in range(1, N): fix(0, x, x <= s)
for i in range(1, s+1):
    for x in range(i+1, N): fix(i, x, x == mate(i) or x in B[i])
for i in B:
    if i == 1:                                                                       # only B_1: the inner matchings of the others are free
        for x, y in it.combinations(B[i], 2): fix(x, y, lab[x][1] ^ 1 == lab[y][1])
    for j in B:
        if i < j:
            for x in B[i]:
                for y in B[j]:
                    if j == mate(i): fix(x, y, False)
                    elif (i == 1 or (i, j) == (2, 3)) and lab[x][1] != lab[y][1]: fix(x, y, False)
nv = 0; C = []
def new():
    global nv; nv += 1; return nv
A = {}
for p in it.combinations(range(N), 2): A[p] = fixed[p] if p in fixed else new()
nA = nv
a = lambda x, y: A[(x, y) if x < y else (y, x)]
def add(*ls):
    c = []
    for l in ls:
        if l is True: return
        if l is not False: c.append(l)
    C.append(tuple(c))
neg = lambda l: (not l) if isinstance(l, bool) else -l
def card(L, m):                                                                      # exactly m of the literals L (sequential counter both ways)
    m -= sum(1 for l in L if l is True); L = [l for l in L if not isinstance(l, bool)]
    if m < 0 or m > len(L): C.append(()); return
    def atmost(L, m):
        prev = []
        for i, l in enumerate(L):
            cur = []
            for j in range(min(i+1, m+1)):
                v = new(); cur.append(v)
                if j < len(prev): add(-prev[j], v)
                if j == 0: add(-l, v)
                else: add(-l, -prev[j-1], v)
            if len(cur) > m: add(-cur[m])
            prev = cur
    atmost(L, m); atmost([-l for l in L], len(L) - m)
P = list(it.combinations(range(N), 2)); nb = {x: [y for y in range(N) if y != x and a(x, y) is not False] for x in range(N)}; ns = {x: set(nb[x]) for x in nb}
for x, y in P:                                                                       # C4-free
    cm = [z for z in nb[x] if z in ns[y]]
    for z, w in it.combinations(cm, 2):
        if (x, y) < (z, w): add(neg(a(x, z)), neg(a(z, y)), neg(a(y, w)), neg(a(w, x)))
T = {}
for x, y in P:                                                                       # every edge in a triangle
    if a(x, y) is False: continue
    if os.environ.get('TRI') == 'R' and x > s and y not in R and x not in B[1]: continue        # relaxed: triangles only on edges meeting 0..s, B_1 or R
    L = []
    for z in nb[x]:
        if z in ns[y]:
            q = tuple(sorted((x, y, z)))
            if q not in T:
                ls = [a(q[0], q[1]), a(q[0], q[2]), a(q[1], q[2])]
                if all(l is True for l in ls): T[q] = True
                else:
                    T[q] = new(); [add(-T[q], l) for l in ls]
            L.append(T[q])
    add(neg(a(x, y)), *L)
GR = {}                                                                              # degrees counted by groups: x has at most one neighbour in B_j
def exact(L, m):                                                                     # exactly m of L, written out as clauses
    m -= sum(1 for l in L if l is True); L = [l for l in L if not isinstance(l, bool)]; assert 0 <= m <= len(L)
    for q in it.combinations(L, len(L)-m+1): add(*q)
    for q in it.combinations(L, m+1): add(*[-l for l in q])
for x in range(s+1, N):
    items = []; fx = 0
    for j in B:
        if x in B[j]: fx += 1; add(*[a(x, y) for y in B[j] if y != x]); fx += 1; continue      # the neighbour j and the inner partner (every edge is in a triangle)
        g = [a(x, y) for y in B[j] if a(x, y) is not False]
        if not g: continue
        if any(l is True for l in g): fx += 1; continue
        if len(g) == 1: h = g[0]
        else: h = new(); add(-h, *g); [add(h, -l) for l in g]
        GR[(x, j)] = h; items.append(h)
    items += [a(x, r) for r in R if r != x]; exact(items, s - fx)
if os.environ.get('COL', '0') == '1':                                                # every group is missed by exactly k points (implied)
    for j in B:
        card([-GR[(x, j)] for x in range(s+1, N) if (x, j) in GR], k)
if EV:
    E = {}
    for x, y in P:
        if a(x, y) is True or any(a(x, z) is True and a(z, y) is True for z in range(N) if z not in (x, y)): E[(x, y)] = False
        elif x == 0: E[(x, y)] = y in R
        else: E[(x, y)] = new()
    e = lambda x, y: E[(x, y) if x < y else (y, x)]
    for x, y in P:
        if e(x, y) is False: continue
        add(neg(e(x, y)), neg(a(x, y)))
        for z in nb[x]:
            if z in ns[y]: add(neg(e(x, y)), neg(a(x, z)), neg(a(z, y)))
    for x in range(1, N): card([e(x, y) for y in range(N) if y != x], k)
    if os.environ.get('GLOBAL0') == '1':
        for x in range(N):
            F = [y for y in range(N) if y != x and e(x, y) is not False]
            for y, z in it.combinations(F, 2): add(neg(e(x, y)), neg(e(x, z)), neg(a(y, z)))
if os.environ.get('EV') in ('2', '3'):                                              # E only for the pairs (i,y), i = neighbour of the root:
    MI = {}                                                                          # y misses the group B_i; exactly k such y for every i
    for i in B:
        for y in range(s+1, N):
            if y in B[i] or y in B[mate(i)]: continue
            g = [a(x, y) for x in B[i] if a(x, y) is not False]; v = new(); MI[(i, y)] = v; add(v, *g); [add(-v, neg(l)) for l in g]
        card([MI[(i, y)] for y in range(s+1, N) if (i, y) in MI], k)
    if os.environ['EV'] == '3':                                                      # AE = EA at (i,y): misses of y's row against E of y is not used; use counts per pair of groups
        for i in B:                                                                  # each y outside B_i, B_mate(i) in some B_j: number of missed groups = number of neighbours in R
            for y in B[i]:
                Lm = [MI[(j, y)] for j in B if (j, y) in MI]; Lr = [a(y, r) for r in R]
                for m in range(k): 
                    for q in it.combinations(Lr, m+1):
                        for w in it.combinations(Lm, len(Lm)-m): add(*[-x for x in q], *w)
if 'RE' in os.environ:
    X = {tuple(sorted(map(int, p))) for p in os.environ['RE'].split(',') if p and p != '-'}
    for p in it.combinations(range(k), 2): l = a(R[p[0]], R[p[1]]); add(l if p in X else neg(l))
if 'SIG' in os.environ:
    # k = 3, no edges inside R: e_l = R[l] has one neighbour in every B_i; sigma_l pairs the groups (the 4 lines through e_l)
    # POS = label of the neighbour of e_l in B_1, MISS = the group which that point of B_1 misses on account of e_l
    assert k == 3 and s == 8
    for p in it.combinations(R, 2): add(neg(a(*p)))
    for l, sg in enumerate(os.environ['SIG'].split(';')):
        for p in sg.split(','):
            i, j = map(int, p.split(':'))
            for x in B[i]:
                for y in B[j]: add(neg(a(R[l], x)), neg(a(R[l], y)), a(x, y))
        for i in B: add(*[a(R[l], x) for x in B[i]])
if 'POS' in os.environ:
    pos = list(map(int, os.environ['POS'].split(',')))
    for l in range(3): add(a(R[l], B[1][pos[l]]))
if 'MISS' in os.environ:
    ms = list(map(int, os.environ['MISS'].split(','))); gone = {(pos[l], ms[l]) for l in range(3)}
    for c in range(s-2):
        for j in range(3, s+1): v = a(B[1][c], B[j][c]); add(neg(v) if (c, j) in gone else v)
if 'TAU' in os.environ:                                                              # "c=i:j,i:j,i:j;..." lines through point c of B_1
    for q in os.environ['TAU'].split(';'):
        c, ps = q.split('='); c = int(c)
        for p in ps.split(','): i, j = map(int, p.split(':')); add(a(B[i][c], B[j][c]))
if 'LINES' in os.environ:                                                            # a case of linecase.py
    import linecase
    S = linecase.parse(os.environ['LINES']); inR = set()
    for L in S:
        g = [x[1] for x in L if x[0] == 0]; q = [R[x[1]] for x in L if x[0] == 1]; inR |= {tuple(sorted(p)) for p in it.combinations(q, 2)}
        for r in q:
            for i in g: add(*[a(r, x) for x in B[i]])
        if len(q) == 1:
            for x in B[g[0]]:
                for y in B[g[1]]: add(neg(a(q[0], x)), neg(a(q[0], y)), a(x, y))
        elif len(q) == 2:
            for x in B[g[0]]: add(neg(a(q[0], x)), a(q[1], x)); add(neg(a(q[1], x)), a(q[0], x))
    for p in it.combinations(R, 2): add(a(*p) if p in inR else neg(a(*p)))
    for l in range(k):
        if str(l) in os.environ.get('OPEN', '').split(','): continue                   # lines of R[l] only partly prescribed
        got = {x[1] for L in S if (1, l) in L for x in L if x[0] == 0}
        for i in B:
            if i not in got: [add(neg(a(R[l], x))) for x in B[i]]
    if os.environ.get('POS1', '-') != '-':
        for q in os.environ['POS1'].split(','): l, c = map(int, q.split(':')); add(a(R[l], B[1][c]))
with open(out, 'w') as f: f.write(f"p cnf {nv} {len(C)}\n"); f.writelines(' '.join(map(str, c)) + ' 0\n' for c in C)
with open(out + '.map', 'w') as f:
    for (x, y), l in A.items():
        if l is not False: f.write(f"{0 if l is True else l} {x} {y}\n")
print(f"N={N} s={s} k={k} edge variables {nA} variables {nv} clauses {len(C)}")
