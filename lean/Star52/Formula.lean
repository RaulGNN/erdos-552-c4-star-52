/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Sat

/-!
# The formulas

Vertices are `0, …, 59`.  `t` is the number of triangles at the root `0` (`3` or `4`).  The neighbours
of the root are `1, …, 8`; `mate t i` is the neighbour adjacent to `i` (for `i ≤ 2 t`).  The other
vertices have a class: `cls t x = i ≤ 8` if `x` is a further neighbour of `i` (the group `B_i`), and
`cls t x = 9, 10, 11` for the vertices at distance more than two from the root.  The class `c` starts at
`st t c`.

A `Case` lists assumptions on a graph; `Case.formula` is satisfiable if there is a graph with them
(`Case.sat` in `Star52/Sound.lean`).  This file does not use Mathlib.
-/

namespace Star52

def st (t c : Nat) : Nat :=
  if c ≤ 7 then 3 + 6 * c
  else if t = 4 then (if c = 8 then 51 else 48 + c) else (if c = 8 then 52 else 50 + c)

def cls (t x : Nat) : Nat :=
  if x < 9 then 0 else if x < 45 then (x - 3) / 6
  else if t = 4 then (if x < 51 then 7 else if x < 57 then 8 else x - 48)
  else (if x < 52 then 7 else if x < 59 then 8 else x - 50)

/-- The label of a vertex in its class. -/
def lab (t x : Nat) : Nat := x - st t (cls t x)

def mate (t i : Nat) : Nat := if 1 ≤ i ∧ i ≤ 2 * t then (if i % 2 = 1 then i + 1 else i - 1) else 0

/-- Pairs decided by the normal form of the labels: classes `a`, `b` and labels `p`, `q`. -/
def nfKnown (a p b q : Nat) : Option Bool :=
  if a = 1 ∧ b = 1 then some (p / 2 == q / 2)
  else if (a = 1 ∧ 3 ≤ b ∧ b ≤ 8 ∨ b = 1 ∧ 3 ≤ a ∧ a ≤ 8 ∨ a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) ∧ p ≠ q then
    some false
  else none

/-- Pairs whose adjacency is fixed by the choice of the root and the names of the vertices. -/
def known (t : Nat) (nf : Bool) (x y : Nat) : Option Bool :=
  if x = y then some false
  else if x = 0 then some (y ≤ 8)
  else if y = 0 then some (x ≤ 8)
  else if x ≤ 8 then some (y == mate t x || cls t y == x)
  else if y ≤ 8 then some (x == mate t y || cls t x == y)
  else if nf then nfKnown (cls t x) (lab t x) (cls t y) (lab t y)
  else none

/-! Variables.  `H x j`: `x` has a neighbour in the class `j`.  `L n`: the line with code `n` exists.
`M n`: the miss with code `n` occurs.  `T x y z`: `x y z` is a triangle. -/

def vE (x y : Nat) : Nat := if x < y then 60 * x + y else 60 * y + x
def vH (x j : Nat) : Nat := 3600 + 12 * x + j
def vL (n : Nat) : Nat := 4320 + n
def vM (n : Nat) : Nat := 6048 + n
def vT (x y z : Nat) : Nat := 6192 + 3600 * x + 60 * y + z

/-- Positive and negative literal of a variable. -/
def pos (v : Nat) : Nat := 2 * v
def nega (v : Nat) : Nat := 2 * v + 1

/-- The clause "not all these pairs are edges", simplified; `[]` as a list of clauses if it is true. -/
def notAll (t : Nat) (nf : Bool) (ps : List (Nat × Nat)) : List (List Nat) :=
  if ps.any (fun p => known t nf p.1 p.2 == some false) then []
  else [(ps.filter (fun p => known t nf p.1 p.2 != some true)).map fun p => nega (vE p.1 p.2)]

/-- All sublists with `k` elements. -/
def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: l => (choose k l).map (a :: ·) ++ choose (k + 1) l

/-- Exactly `m` of the variables are true. -/
def exactly (m : Nat) (vs : List Nat) : List (List Nat) :=
  (choose (vs.length - m + 1) vs).map (·.map pos) ++ (choose (m + 1) vs).map (·.map nega)

def verts : List Nat := List.range 60
def outer : List Nat := verts.filter (9 ≤ ·)
/-- The vertices of a class. -/
def members (t c : Nat) : List Nat := outer.filter (cls t · == c)
def groups : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]
def far (t : Nat) : List Nat := outer.filter (9 ≤ cls t ·)

def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | a :: l => l.map (a, ·) ++ pairs l

/-- No 4-cycle `x z y w`; only the cycles meeting `{0, …, 8}` or `cyc` are written. -/
def fourCycles (t : Nat) (nf : Bool) (cyc : List Nat) : List (List Nat) :=
  (pairs verts).flatMap fun (x, y) =>
    (pairs (verts.filter fun z =>
      known t nf x z != some false && known t nf z y != some false)).flatMap fun (z, w) =>
        if 60 * x + y < 60 * z + w ∧ (x ≤ 8 ∨ [x, y, z, w].any cyc.contains) then
          notAll t nf [(x, z), (z, y), (y, w), (w, x)]
        else []

/-- No loops, and the values of the pairs outside `{0, …, 8}` that are fixed by the normal form. -/
def fixedPairs (t : Nat) (nf : Bool) : List (List Nat) :=
  (outer.map fun x => [nega (vE x x)]) ++ (pairs outer).flatMap fun (x, y) =>
    match known t nf x y with
    | some true => [[pos (vE x y)]]
    | some false => [[nega (vE x y)]]
    | none => []

def hasNbr (t : Nat) (deg : List Nat) : List (List Nat) :=
  (outer.filter deg.contains).flatMap fun x => groups.flatMap fun j =>
    (nega (vH x j) :: (members t j).map fun y => pos (vE x y)) ::
      (members t j).map fun y => [nega (vE x y), pos (vH x j)]

def degrees (t : Nat) (deg : List Nat) : List (List Nat) :=
  (outer.filter deg.contains).flatMap fun x =>
    exactly (if cls t x ≤ 8 then 7 else 8) (groups.map (vH x) ++ (far t).map (vE x))

/-- Vertices of `B_i`, `i ≤ 2 t`, have a neighbour in `B_i`. -/
def partners (t : Nat) : List (List Nat) :=
  (outer.filter (cls t · ≤ 2 * t)).map fun x => [pos (vH x (cls t x))]

/-- Every edge at a vertex of `B_1` or at a far vertex lies in a triangle. -/
def triangles (t : Nat) (nf : Bool) (deg : List Nat) : List (List Nat) :=
  ((members t 1 ++ far t).filter deg.contains).flatMap fun x => (outer.filter fun y =>
      cls t y != cls t x && known t nf x y != some false).flatMap fun y =>
    let zs := outer.filter fun z => known t nf x z != some false && known t nf y z != some false
    (nega (vE x y) :: zs.map fun z => pos (vT x y z)) ::
      zs.flatMap fun z => [[nega (vT x y z), pos (vE x z)], [nega (vT x y z), pos (vE y z)]]

/-! A line is a triangle outside `{0, …, 8}`, recorded by the classes `a`, `b`, `c` of its points;
its code is `144 a + 12 b + c`, and `9 ≤ c`. -/

def lineAssumed (t n : Nat) : List (List Nat) :=
  let a := members t (n / 144); let b := members t (n / 12 % 12)
  (members t (n % 12)).flatMap fun e =>
    [a.map fun x => pos (vE x e), b.map fun y => pos (vE y e)] ++
      a.flatMap fun x => b.map fun y => [nega (vE x e), nega (vE y e), pos (vE x y)]

/-- If there is a line with these classes then `L n`. -/
def lineSeen (t n : Nat) : List (List Nat) :=
  (members t (n % 12)).flatMap fun e => (members t (n / 144)).flatMap fun x =>
    (members t (n / 12 % 12)).map fun y =>
      [nega (vE x e), nega (vE y e), nega (vE x y), pos (vL n)]

/-! A miss `12 i + j` says that the neighbour of `59` in `B_i` has no neighbour in `B_j` (`t = 3`). -/

def missAssumed (t n : Nat) : List (List Nat) :=
  (members t (n / 12)).map fun x => [nega (vE x 59), nega (vH x (n % 12))]

def missSeen (t n : Nat) : List (List Nat) :=
  (members t (n / 12)).map fun x => [nega (vE x 59), pos (vH x (n % 12)), pos (vM n)]

/-- Pairs that are not edges if the neighbours of `e` in the groups have the label 0. -/
def first (t e : Nat) : List (Nat × Nat) :=
  (outer.filter fun x => cls t x ≤ 8 && lab t x != 0).map fun x => (x, e)

structure Case where
  t : Nat
  /-- the labels are in normal form -/
  nf : Bool := false
  /-- `partners` is assumed -/
  pt : Bool := true
  /-- lines that exist -/
  lines : List Nat := []
  /-- misses that occur -/
  miss : List Nat := []
  /-- edges, as pairs -/
  edges : List (Nat × Nat) := []
  /-- pairs that are not edges -/
  nonedges : List (Nat × Nat) := []
  /-- the neighbours of these vertices in the groups have the label 0 -/
  at0 : List Nat := []
  /-- lists of lines that do not exist together -/
  noLines : List (List Nat) := []
  /-- lists of misses that do not occur together -/
  noMiss : List (List Nat) := []
  /-- only 4-cycles meeting this list or `{0, …, 8}` are used -/
  cyc : List Nat := outer
  /-- only degrees and triangles of these vertices are used -/
  deg : List Nat := outer

def Case.formula (c : Case) : List (List Nat) :=
  fixedPairs c.t c.nf ++ fourCycles c.t c.nf c.cyc ++ hasNbr c.t c.deg ++ degrees c.t c.deg ++
  (if c.pt then partners c.t else []) ++
  (if c.t = 4 then triangles c.t c.nf c.deg else []) ++
  c.lines.flatMap (lineAssumed c.t) ++ c.miss.flatMap (missAssumed c.t) ++
  c.edges.map (fun p => [pos (vE p.1 p.2)]) ++
  (c.nonedges ++ c.at0.flatMap (first c.t)).map (fun p => [nega (vE p.1 p.2)]) ++
  c.noLines.flatten.eraseDups.flatMap (lineSeen c.t) ++ c.noLines.map (·.map fun n => nega (vL n)) ++
  c.noMiss.flatten.eraseDups.flatMap (missSeen c.t) ++ c.noMiss.map (·.map fun n => nega (vM n))

end Star52
