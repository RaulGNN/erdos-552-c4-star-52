"""cases_b.py -- the complete list of cubes for case B of N = 60 (s = 8, k = 3).  Prints: name LINES OPEN POS1.
r = number of edges inside R = {e0,e1,e2}; the lines through e_l are the triangles containing it.  See linecase.py for the notation.
 r0: no edge inside R: all lines of e0,e1,e2 (each covers the 8 groups by 4 pairs), up to (mated groups) x Sym(R); then the labels in B_1.
 r1: only e0e1, on a line with a point of B_1 (label 0): all lines of e0 and e2.     [lines of e1 open]
 r2: e0e1 and e1e2, on lines with points of B_1 and B_b (b = 2 mated, b = 3 not mated): all lines of e0 and e1.     [e2 open]
 r3: the line e0e1e2: all lines of e0 and e1.     [e2 open]
(In r1..r3 two edges inside R cannot share their triangle unless all three are present, since a line has 3 points.)"""
import sys, itertools as it
from linecase import mate, group, act, key, positions, fmt, hit
G8 = range(1, 9)
def pairings(free, m, l):
    free = list(free)
    if m == 0: yield (); return
    for a in range(len(free)):
        for b in range(a+1, len(free)):
            if free[b] != mate(free[a]):
                for r in pairings([g for g in free[a+1:] if g != free[b]], m-1, l): yield (((0, free[a]), (0, free[b]), (1, l)),) + r
def orbits(X, gr):
    X = set(X); tot = len(X); reps = []
    while X:
        S = X.pop(); O = {act(g, S) for g in gr}; assert O - {S} <= X; X -= O; reps.append((min(map(key, O)), len(O)))
    assert sum(n for _, n in reps) == tot; return sorted(reps), tot
FULL = group(8, 3); idq = (0, 1, 2); PLAIN = [g for g in FULL if g[1] == idq]; info = []
def r0():
    A = [list(pairings(G8, 4, l)) for l in range(3)]; assert [len(a) for a in A] == [60]*3
    reps, tot = orbits((frozenset(x + y + z) for x in A[0] for y in A[1] for z in A[2]), FULL); info.append(('r0', tot, len(reps)))
    for S, _ in reps:                                                                # choose B_1 so that the lines through e0,e1,e2 leave it to different groups
        S = min((-len({x[1] for L in T if (0, 1) in L for x in L if x[0] == 0 and x[1] != 1}), key(T)) for T in (act(g, frozenset(S)) for g in PLAIN))[1]; yield S, '-', positions(8, S)
def r1():
    I = ((0, 1), (1, 0), (1, 1)); a = list(pairings(range(2, 9), 3, 0)); c = list(pairings(G8, 4, 2)); gr = [g for g in PLAIN if g[0][1] == 1]
    reps, tot = orbits((frozenset((I,) + x + y) for x in a for y in c), gr); info.append(('r1', tot, len(reps)))
    for S, _ in reps: yield S, '1', positions(8, S)
def r2():
    for b in (2, 3):
        I = (((0, 1), (1, 0), (1, 1)), ((0, b), (1, 1), (1, 2))); a = list(pairings(range(2, 9), 3, 0)); c = list(pairings([g for g in G8 if g not in (1, b)], 2, 1)); gr = [g for g in PLAIN if g[0][1] == 1 and g[0][b] == b]
        reps, tot = orbits((frozenset(I + x + y) for x in a for y in c), gr); info.append((f'r2 b={b}', tot, len(reps)))
        for S, _ in reps: yield S, '2', [{0: 0, 1: 0}]
def r3():
    I = (((1, 0), (1, 1), (1, 2)),); a, c = (list(pairings(G8, 3, l)) for l in (0, 1)); gr = [g for g in FULL if g[1][2] == 2]
    reps, tot = orbits((frozenset(I + x + y) for x in a for y in c), gr); info.append(('r3', tot, len(reps)))
    for S, _ in reps:
        S = min((-hit(T, 1), key(T)) for T in (act(g, frozenset(S)) for g in PLAIN))[1]; yield S, '2', positions(8, S)
if __name__ == '__main__':
    n = 0
    for nm, f in (('r0', r0), ('r1', r1), ('r2', r2), ('r3', r3)):
        i = 0
        for S, op, P in f():
            for d in P: print(f'{nm}_{i}', fmt(S), op, ','.join(f'{l}:{c}' for l, c in sorted(d.items())) or '-'); i += 1
        print(nm, 'cubes', i, file=sys.stderr)
    print(info, file=sys.stderr)
