/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Formula
import Star52.Data

/-!
# The list of cases

`cases` starts with the formulas used to show that the case lists are complete (`cover3`, `cover4`),
followed by the 408 cases with three triangles at the root and the 3195 cases with four triangles at
every vertex.  The main theorem (`graphRamsey_cycleFour_star52_of_unsat` in `Star52/Main.lean`) assumes
that the formulas of all these cases are unsatisfiable.
-/

namespace Star52

def line (a b c : Nat) : Nat := 144 * a + 12 * b + c

/-- All ways to choose `m` disjoint pairs of groups, never two mates, as lines through the class `e`. -/
def pairings (e : Nat) : Nat → Nat → List Nat → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, _ + 1, [] => []
  | f + 1, m + 1, a :: l =>
    (l.filter fun b => b != mate 4 a).flatMap (fun b =>
      (pairings e f m (l.filter (· != b))).map (line a b e :: ·)) ++ pairings e f (m + 1) l

/-- All possible lines with two groups through the far vertex `e`: with four pairs of groups; with three
pairs without the group 1; with two pairs without the groups 1 and `b`; with three pairs. -/
def full (e : Nat) : List (List Nat) := pairings e 8 4 groups
def three (e : Nat) : List (List Nat) := pairings e 8 3 (groups.filter (· != 1))
def two (e b : Nat) : List (List Nat) := pairings e 8 2 (groups.filter fun g => g != 1 && g != b)
def threeAny (e : Nat) : List (List Nat) := pairings e 8 3 groups

/-- Labels in `B_1` of the neighbours of the far vertices. -/
def labels3 : List (List Nat) :=
  [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 2, 0], [0, 2, 1], [0, 2, 2],
    [0, 2, 3], [0, 2, 4]]
def labels2 : List (List Nat) := [[0, 0], [0, 1], [0, 2]]

def at1 (l : List Nat) : List (Nat × Nat) := l.zipIdx.map fun (a, i) => (9 + a, 57 + i)

/-! ## Four triangles at every vertex -/

def cover4 : List Case := [
  { t := 4, nonedges := [(57, 58), (57, 59)], noLines := full 9, cyc := [57], deg := [57],
    at0 := [57] },
  { t := 4, nonedges := [(57, 58), (58, 59)], noLines := full 10, cyc := [58], deg := [58],
    at0 := [58] },
  { t := 4, nonedges := [(57, 59), (58, 59)], noLines := full 11, cyc := [59], deg := [59],
    at0 := [59] },
  { t := 4, lines := [line 1 9 10], nonedges := [(57, 59)], noLines := three 9, cyc := [57], deg := [57],
    at0 := [57] },
  { t := 4, lines := [line 1 9 10, line 2 10 11], noLines := three 9, cyc := [57], deg := [57],
    at0 := [57] },
  { t := 4, lines := [line 1 9 10, line 3 10 11], noLines := three 9, cyc := [57], deg := [57],
    at0 := [57] },
  { t := 4, lines := [line 1 9 10, line 2 10 11], noLines := two 10 2, cyc := [58], deg := [58],
    at0 := [58] },
  { t := 4, lines := [line 1 9 10, line 3 10 11], noLines := two 10 3, cyc := [58], deg := [58],
    at0 := [58] },
  { t := 4, lines := [line 9 10 11], noLines := threeAny 9, cyc := [57], deg := [57],
    at0 := [57] },
  { t := 4, lines := [line 9 10 11], noLines := threeAny 10, cyc := [58], deg := [58],
    at0 := [58] },
  { t := 4, lines := [line 1 9 10, line 1 10 11], cyc := [58], deg := [58],
    at0 := [58] }]

def main4 : List Case :=
  (reps0.flatMap fun s => labels3.map fun l => { t := 4, nf := true, lines := s, edges := at1 l }) ++
  (reps1.flatMap fun s => labels2.map fun l =>
    { t := 4, nf := true, lines := s, edges := at1 (0 :: l) }) ++
  (reps2.map fun s => { t := 4, nf := true, lines := s, edges := at1 [0, 0] }) ++
  (reps3.flatMap fun s => labels2.map fun l => { t := 4, nf := true, lines := s, edges := at1 l })

/-! ## Three triangles at the root -/

def mis (i j : Nat) : Nat := 12 * i + j

/-- All ways to pair the groups in the list, never two mates, as misses in both directions. -/
def involutions : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ => []
  | f + 1, a :: l => (l.filter fun b => b != mate 3 a).flatMap fun b =>
      (involutions f (l.filter (· != b))).map fun r => mis a b :: mis b a :: r

/-- The possible patterns of misses of `B_1, …, B_6`. -/
def patterns : List (List Nat) :=
  let g := [1, 2, 3, 4, 5, 6]
  involutions 6 g ++ g.flatMap fun a => (g.filter (· != a)).flatMap fun b =>
    (involutions 6 (g.filter fun c => c != a && c != b)).map fun r => mis a 7 :: mis b 8 :: r

def pat0 : List Nat := [mis 1 3, mis 3 1, mis 2 5, mis 5 2, mis 4 6, mis 6 4]
def pat1 : List Nat := [mis 1 7, mis 2 8, mis 3 5, mis 5 3, mis 4 6, mis 6 4]
def pat2 : List Nat := [mis 1 7, mis 3 8, mis 2 5, mis 5 2, mis 4 6, mis 6 4]

/-- The two classes missed in `B_i`, `i = 7, 8`. -/
def twoOf (i : Nat) : List (List Nat) := (pairs groups).map fun (a, b) => [mis i a, mis i b]

def cover3 : List Case :=
  ((List.range 36).map fun k =>
    let b := members 3 (cls 3 (9 + k))
    { t := 3, pt := false, nonedges := (b.filter (· != 9 + k)).map (9 + k, ·), cyc := [], deg := b }) ++
  [{ t := 3, noMiss := patterns, cyc := [], at0 := [59] },
    { t := 3, miss := pat0, noMiss := twoOf 7, cyc := [], deg := 59 :: members 3 7, at0 := [59] },
    { t := 3, miss := pat0, noMiss := twoOf 8, cyc := [], deg := 59 :: members 3 8, at0 := [59] }]

/-- Swap the groups 7 and 8. -/
def swap78 (j : Nat) : Nat := if j = 7 then 8 else if j = 8 then 7 else j

def ends : List (List Nat) :=
  let p := (pairs groups).map fun (a, b) => [a, b]
  p.zipIdx.flatMap fun (x, i) => (p.zipIdx.filter fun q => i ≤ q.2).map fun (y, _) =>
    x.map (mis 7) ++ (y.map swap78).map (mis 8)

def main3 : List Case :=
  ([pat1, pat2] ++ ends.map (pat0 ++ ·)).map fun m =>
    { t := 3, nf := true, miss := m, edges := [(9, 59)] }

def cases : List Case := cover3 ++ cover4 ++ main3 ++ main4

end Star52
