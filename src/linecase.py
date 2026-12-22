"""linecase.py -- case split for "s-regular, C4-free, every edge in exactly one triangle" (see encode_b.py) by the lines (triangles) through
the k vertices of R.  A structure is a set of lines; a line is a sorted tuple of items, item (0,i) = "a point of the group B_i",
(1,l) = "the vertex R[l]".  Facts used: each e in R lies on s/2 lines; two points of a line are adjacent; e has at most one neighbour in
each B_i, so every group occurs at most once among the lines of e; no line contains two points of the same group or of two mated groups;
two lines share at most one point.  (Lines of e and e' through the same group may or may not use the same point: not decided here.)
  linecase.py list s k      -> all structures up to the group of the mated groups x Sym(R), one per line, with orbit sizes checked"""
import sys, itertools as it
mate = lambda i: ((i-1) ^ 1) + 1
def structures(s, k):
    """all labelled structures"""
    G = range(1, s+1)
    def lines_of(l, inner):                                    # complete the lines of e_l: inner = lines of R-type containing e_l, given
        used = {x[1] for L in inner for x in L if x[0] == 0}; need = s//2 - len(inner); free = [g for g in G if g not in used]
        def rec(fr, m):
            if m == 0: yield (); return
            for a in range(len(fr)):
                for b in range(a+1, len(fr)):
                    if fr[b] != mate(fr[a]):
                        for r in rec([g for g in fr[a+1:] if g != fr[b]], m-1): yield (((0, fr[a]), (0, fr[b]), (1, l)),) + r
        return rec(free, need)
    # lines with at least two vertices of R: a partial linear space on R plus one-group extensions
    pairs = list(it.combinations(range(k), 2)); cand = [((1, a), (1, b), (1, c)) for a, b, c in it.combinations(range(k), 3)] + [((0, g), (1, a), (1, b)) for a, b in pairs for g in G]
    cov = [set(it.combinations([x[1] for x in L if x[0] == 1], 2)) for L in cand]; grp = [[(x[1], y[1]) for x in L if x[0] == 1 for y in L if y[0] == 0] for L in cand]
    def inner(i, chosen, cp, cg, deg):
        if i == len(cand): yield list(chosen); return
        yield from inner(i+1, chosen, cp, cg, deg)
        d = dict(deg)
        for x in cand[i]:
            if x[0] == 1: d[x[1]] = d.get(x[1], 0) + 1
        if not (cov[i] & cp) and not any(g in cg for g in grp[i]) and max(d.values()) <= s//2:
            yield from inner(i+1, chosen + [cand[i]], cp | cov[i], cg | set(grp[i]), d)
    for I in inner(0, [], frozenset(), frozenset(), {}):
        opts = [list(lines_of(l, [L for L in I if (1, l) in L])) for l in range(k)]
        for ch in it.product(*opts): yield frozenset(I) | frozenset(x for c in ch for x in c)
def group(s, k):
    h = s//2; out = []
    for p in it.permutations(range(h)):
        for f in it.product((0, 1), repeat=h):
            m = {2*i+1+e: 2*p[i]+1+(e ^ f[i]) for i in range(h) for e in (0, 1)}
            for q in it.permutations(range(k)): out.append((m, q))
    return out
def act(g, S): m, q = g; return frozenset(tuple(sorted((0, m[x[1]]) if x[0] == 0 else (1, q[x[1]]) for x in L)) for L in S)
key = lambda S: tuple(sorted(S))
def orbits(s, k):
    G = group(s, k); todo = set(structures(s, k)); total = len(todo); reps = []
    while todo:
        S = todo.pop(); O = {act(g, S) for g in G}; assert O - {S} <= todo; todo -= O; reps.append((min(map(key, O)), len(O)))
    assert sum(n for _, n in reps) == total
    return sorted(reps), total
hit = lambda S, i: sum(1 for L in S if (0, i) in L for x in L if x[0] == 1)
def best(s, k, S):
    """move the group met by most vertices of R to position 1 (ties: least key)"""
    return min((( -hit(T, 1), key(T)) for T in (act((m, q), frozenset(S)) for m, q in group(s, 0) for q in [tuple(range(k))])))[1]
def fmt(S): return ';'.join('+'.join(('g' if x[0] == 0 else 'e') + str(x[1]) for x in L) for L in S)
def parse(t): return tuple(tuple((0 if y[0] == 'g' else 1, int(y[1:])) for y in L.split('+')) for L in t.split(';'))
def positions(s, S):
    """labels in B_1 of the neighbours of the vertices of R that meet B_1, up to the group 2 wr S_{(s-2)/2} preserving the inner pairs a^1"""
    ls = sorted({x[1] for L in S if (0, 1) in L for x in L if x[0] == 1}); h = (s-2)//2; seen = {}; joint = [[x[1] for x in L if x[0] == 1] for L in S if (0, 1) in L]
    for p in it.product(range(s-2), repeat=len(ls)):
        d = dict(zip(ls, p))
        if any(len({d[l] for l in J}) > 1 for J in joint): continue
        c = min(tuple(2*q[x//2] + ((x & 1) ^ f[x//2]) for x in p) for q in it.permutations(range(h)) for f in it.product((0, 1), repeat=h)); seen[c] = seen.get(c, 0) + 1
    return [dict(zip(ls, c)) for c in sorted(seen)]
if __name__ == '__main__':
    s, k = map(int, sys.argv[2:4]); reps, total = orbits(s, k); n = 0
    for S, o in reps:
        T = best(s, k, S)
        for d in positions(s, T): print(n, fmt(T), ','.join(f'{l}:{c}' for l, c in d.items()) or '-'); n += 1
    print(f'structures {total} classes {len(reps)} cubes {n}', file=sys.stderr)
