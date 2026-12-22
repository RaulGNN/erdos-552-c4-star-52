# There is no C4-free graph on 60 vertices with minimum degree at least 8

Graphs are finite and simple; "C4-free" means that no 4-cycle occurs as a subgraph (not necessarily induced), i.e. any two distinct
vertices have at most one common neighbour.

**Consequence.** For N = n + 8, a graph on N vertices without a C4 whose complement has no K_{1,n} is a C4-free graph with minimum degree at
least N - n = 8. So the statement gives R(C4, K_{1,52}) <= 60. The graph `data/g59.txt` (59 vertices, C4-free, minimum degree 7) gives
R(C4, K_{1,52}) >= 60. Hence R(C4, K_{1,52}) = 60.

**In the notation of Problem #85** (f(n) is the least d such that every graph on n vertices with minimum degree >= d contains a C4) this is f(60) = 8. For f(60) >= 8 a C4-free graph on 60
vertices with minimum degree 7 is needed: take the 8-regular C4-free graph on the 63 points of `data/lines63.txt` (see the corollary) and delete the three points of one line. Two points of a line
have only its third point as a common neighbour, so every remaining point loses at most one neighbour.

**Corollary (a bipartite biregular cage).** The smallest bipartite graph of girth 10 in which all vertices of one side have degree 4 and all vertices of the other side
have degree 3 has 63 + 84 = 147 vertices. *Proof.* Let the sides have p vertices of degree 4 ("points") and l of degree 3 ("lines"), and girth >= 10. Join two points when they have a
common neighbour. As there are no cycles of length 4, 6 or 8, this graph is 8-regular, its only triangles are the lines, every edge lies in exactly one of them, and it has no C4. Indeed,
let a, b, c, d be the points of a C4. Two opposite sides are not on one line, which has only three points. If two consecutive sides are on one line, say ab and bc, then d is not on it, and
the lines of ab, cd, da give a 6-cycle through a, c, d, or a 4-cycle if cd and da are on one line. If the four lines are different, they give an 8-cycle. So the count of section 1 gives p >= 57, and 4p = 3l gives 3 | p.
p = 57: every two different points have exactly one common neighbour, so the adjacency matrix satisfies A^2 = 7I + J; its eigenvalues are 8 and, on the 56-dimensional space orthogonal to the
all-one vector, +-sqrt(7); the trace is 8 + m sqrt(7) with m an integer, which is not 0, a contradiction. p = 60 is excluded by the theorem. p = 63: `data/lines63.txt` lists 84 lines on 63 points
with incidence graph of girth 10 (`src/check.py` verifies it). Equivalently, the smallest 4-regular 3-uniform hypergraph of girth 5 (in the sense of Berge)
has 63 vertices.

## 1. Reduction to 8-regular graphs and the root

Let G be C4-free on 60 vertices with minimum degree >= 8. For a vertex v and distinct u, u' in N(v), the sets N(u)\{v} and N(u')\{v} are
disjoint (a common element would be a second common neighbour of u and u'). Hence sum_{u ~ v} (d(u) - 1) <= 59. As d(u) - 1 >= 7, d(v) <= 8.
So G is 8-regular.

Fix a root v with neighbours u_1, ..., u_8. The graph induced on N(v) has maximum degree <= 1 (if u_i had two neighbours in N(v), v and u_i would
have two common neighbours). Let t = t(v) be its number of edges, i.e. the number of triangles at v; label so that the edges are u_1u_2, ...,
u_{2t-1}u_{2t}, and call u_{2i-1}, u_{2i} *mates*. Let B_i = N(u_i) \ ({v} ∪ N(v)): |B_i| = 6 if u_i has a mate, 7 otherwise. The B_i are pairwise
disjoint. Let R be the set of the remaining vertices, |R| = 60 - 1 - 8 - (56 - 2t) = 2t - 5. As t <= 4, only t = 3, |R| = 1 and t = 4, |R| = 3
are possible.

Facts used below, all immediate from C4-freeness:
 (F1) every vertex other than u_i, v (and other than the mate of u_i) has at most one neighbour in B_i, because it must not share two neighbours with u_i;
      in particular the graph inside B_i is a matching ("inner partners");
 (F2) there is no edge between B_i and B_j if u_i, u_j are mates (x - y - u_j - u_i - x would be a C4).

**Normal form of labels.** B_i is labelled 0, 1, .... First label B_1; then every B_j, j not the mate of 1, so that the edges between B_1 and B_j join
equal labels (possible because they form a matching by F1 and |B_1| <= |B_j|); finally B_2 so that the edges between B_2 and B_3 join equal labels
(|B_2| = |B_3|, as t >= 2). No generality is lost.

## 2. Case A: some vertex lies in exactly 3 triangles

Take it as the root: |B_1| = ... = |B_6| = 6, |B_7| = |B_8| = 7, R = {e}. By F1 and since e has no neighbour in {v} ∪ N(v), e has exactly one
neighbour x_i in every B_i.

*Groups 1..6.* A vertex x in B_i (i <= 6) is adjacent to u_i, to at most one inner partner, to at most one vertex of each of the six groups other than
B_i and its mate group, and possibly to e: 1 + 1 + 6 = 8 without e. So each x != x_i has an inner partner and a neighbour in all six groups.
The five vertices x != x_i of B_i have inner partners, so one of them is matched to x_i. So x_i has an inner partner and misses exactly one of
the six groups; call it miss(i).

*Groups 7, 8.* For x in B_7 the possible places are: inner partner ("own"), the groups 1..6, the group 8 ("other"): 8 categories. Counting u_7,
x != x_7 misses exactly one category and x_7 exactly two; together 6 + 2 = 8 misses. Category "own": every vertex of G lies in >= 3 triangles, so
B_7 contains 3 inner edges and exactly one vertex misses "own". Category i <= 6: the number of edges between B_i and B_7 is 6 - [miss(i) = 7], so i is missed
by 1 + [miss(i) = 7] vertices of B_7. Category "other": missed by 7 - a vertices, a = number of edges between B_7 and B_8. The sum gives
  #{i : miss(i) = 7} + (7 - a) = 1, and in the same way #{i : miss(i) = 8} + (7 - a) = 1.
For i, j <= 6 the number of edges between B_i and B_j is 6 - [miss(i) = j] = 6 - [miss(j) = i], so miss(i) = j iff miss(j) = i; and miss(i) is neither i nor its mate.

So up to the symmetries that permute the three mate pairs, swap mates, and swap 7 and 8, `miss` is one of
 * c0: no i misses 7 or 8; miss is a fixed-point-free involution of {1..6} that never joins mates (all 8 of them are equivalent): 1-3, 2-5, 4-6;
 * c1a: mates 1, 2 miss 7, 8; then 3-5, 4-6;
 * c1b: non-mates 1, 3 miss 7, 8; then 2-5, 4-6. (2-4 would leave the mates 5-6; 2-5, 4-6 and 2-6, 4-5 are equivalent.)
In c0 every category is missed exactly once in B_7 and exactly once in B_8; the two categories missed by x_7 and the two missed by x_8 are two 2-subsets of
{own, other, 1..6}; swapping the groups 7 and 8 exchanges them, which leaves 28*29/2 = 406 unordered pairs. Total: 408 formulas (`src/encode_a.py`,
`data/cases_a.txt`; there the groups are numbered from 0). In all of them x_1 has label 0 and the inner pairs of B_1 are 01, 23, 45.

## 3. Case B: every vertex lies in exactly 4 triangles

Now all |B_i| = 6, R = {e0, e1, e2}, and every edge lies in exactly one triangle; call the triangles *lines* (60 points, 80 lines, 4 lines on each point;
two lines share at most one point). Every x in B_i has an inner partner (the line through u_i x). Label B_1 so that its inner pairs are 01, 23, 45.

A line through e in R does not contain v or any u_i, contains no two points of one B_i (that line contains u_i), and no two points of mate groups (F2).
So its other two points are: two points of different non-mate groups, or one point of a group and one of R, or two of R. No group occurs twice among the
lines of e: two different points of B_i are excluded by F1, and the same point on two lines of e is excluded because two lines share at most one point. Let r be the number of edges inside R.
 * r = 0: each e_l has 4 lines, each of them on two groups, so all 8 groups occur: 60 pairings for each e_l (perfect matchings of the 8 groups avoiding mates), 60^3 in total,
   modulo the group of order 384 of the mate structure and the permutations of R: 197 classes.
 * r = 1: e0 ~ e1. Their line has its third point in a group, without loss of generality B_1, with label 0. e0 has 3 more lines on two groups out of 2..8, e2 has 4 lines.
 * r = 2: e0 ~ e1 ~ e2, e0 not adjacent to e2. The lines of e0e1 and e1e2 have third points in B_a and B_b, a != b (if a = b, the two third points are different points of B_a, excluded by F1 for e1, or the same point,
   excluded because these two lines already share e1); without loss of generality a = 1 (label 0) and b = 2 or 3.
   e1 has 2 more lines, e0 has 3 more lines.
 * r = 3: {e0, e1, e2} is a line. e0 and e1 have 3 more lines each.
For r >= 1 the lines of one vertex of R are left free. In each class the labels in B_1 of the prescribed neighbours of R are fixed up to the
symmetries of the pairs 01, 23, 45. This gives 2167 + 264 + 341 + 423 = 3195 formulas (`src/cases_b.py`, `src/linecase.py`, `data/cases_b.txt`; encoder
`src/encode_b.py`, called with EV=0, TRI=R). The formulas contain: C4-freeness of all 60 vertices; for each vertex outside {v} ∪ N(v) that its number of neighbours is 8,
counted by groups; that every edge meeting {v} ∪ N(v) ∪ B_1 ∪ R lies in a triangle; the normal form; and the data of the case.

## 4. Computation

All 408 + 3195 formulas are unsatisfiable (runs completed on 22 December 2026). Each refutation was written by `src/sat2.c` as a DRUP proof and checked while it was produced by the
separate checker `src/rupcheck2.c`. `data/results_a.txt` and `data/results_b.txt` give for each formula the verdict of the checker and the first 16 hex digits of the
SHA-256 of the formula. `src/run.py` repeats the runs; `src/check.py` regenerates every formula, compares the hashes, and fails if anything is missing or wrong.

Meaning of the fields. `cases_a.txt`: name, MISS, P7, P8; the formula is the output of `MISS=.. P7=.. P8=.. encode_a.py 60 8 3 out`, where a field "-" means that the variable is
not set; groups are numbered from 0 there; MISS lists i:miss(i) (6 and 7 stand for the groups 7 and 8), P7 and P8 are the two categories missed by x_7 and x_8.
`cases_b.txt`: name, LINES, OPEN, POS1; the formula is the output of `EV=0 TRI=R LINES=.. OPEN=.. POS1=.. encode_b.py 60 8 out`. In LINES, g3+g5+e0 is a line through e0 and
points of B_3 and B_5; OPEN is the vertex of R whose lines are not all prescribed; POS1 lists l:c, "the neighbour of e_l in B_1 has label c". (LINES is a reserved
name in zsh; use `src/run.py`, which passes the variables directly.)
