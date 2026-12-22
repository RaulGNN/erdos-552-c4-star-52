/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Table
import Std.Data.HashMap

/-!
`lake exe gen > Star52/Witness.lean` writes the tables of witnesses.  Nothing here needs to be trusted:
the tables are checked in `Star52/Three.lean` and `Star52/Four.lean`.
-/

open Star52

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => (perms l).flatMap fun p => (List.range (p.length + 1)).map fun i => p.take i ++ a :: p.drop i

def code (l : List Nat) : Nat := l.zipIdx.foldl (fun s (a, i) => s + a * 16 ^ i) 0

/-- All permutations of the classes; the groups after the first `2 t` are permuted among themselves. -/
def group (t : Nat) (far : List (List Nat)) : List Nat :=
  let m := if t = 4 then 4 else 3
  let flips := (List.range (2 ^ m)).map fun f => (List.range m).map fun i => f / 2 ^ i % 2
  let rest := if t = 4 then [[]] else [[7, 8], [8, 7]]
  (perms (List.range m)).flatMap fun p => flips.flatMap fun f => rest.flatMap fun r => far.map fun e =>
    code (0 :: ((p.zip f).flatMap fun (a, b) => [2 * a + 1 + b, 2 * a + 2 - b]) ++ r ++ e)

abbrev Tab := Std.HashMap (List Nat) Nat

def sorted (l : List Nat) : List Nat := (l.toArray.qsort (· < ·)).toList

def table (to : Nat → Nat → Nat) (G : List Nat) (reps : List (List Nat)) : Tab := Id.run do
  let mut T : Tab := {}
  for (s, i) in reps.zipIdx do
    for P in G do
      T := T.insertIfNew (sorted (s.map (to P))) (4096 * P + i)
  return T

def out (name : String) (l : List Nat) : IO Unit := do
  IO.println s!"def {name} : List Nat := ["
  let mut line := " "
  for (a, i) in l.zipIdx do
    let s := toString a ++ (if i + 1 = l.length then "]" else ",")
    if line.length + s.length > 98 then
      IO.println line
      line := " "
    line := line ++ " " ++ s
  IO.println (line ++ "\n")

def look (T : Tab) (name : String) (Ls : List (List Nat)) : IO Unit := do
  for L in Ls do
    if !T.contains (sorted L) then throw (IO.userError s!"{name}: {L} not found")
  out name (Ls.map fun L => T.getD (sorted L) 0)

def types (to : Nat → Nat → Nat) (G : List Nat) (Ls : List (List Nat)) : List (List Nat) := Id.run do
  let mut T : Tab := {}
  let mut r := []
  for L in Ls do
    if !T.contains (sorted L) then
      r := r ++ [L]
      for P in G do T := T.insertIfNew (sorted (L.map (to P))) 0
  return r

def main : IO Unit := do
  let G := group 4 (perms [9, 10, 11])
  let G0 := group 4 [[9, 10, 11]]
  let H := group 3 [[9, 10, 11]]
  IO.println "/-\nCopyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.\nWritten by `lake exe gen`.\n-/\nimport Star52.Table\n\n/-! Tables of witnesses; see `Star52/Table.lean`. -/\n\nset_option maxRecDepth 100000\n\nnamespace Star52\n"
  let t0 := types lineTo G0 (full 9)
  let t3 := (types lineTo G0 ((threeAny 9).map ([1427] ++ ·)))
  IO.println s!"/-- The lines at the first far vertex, up to the names. -/\ndef type0 : List (List Nat) := {t0}\n"
  IO.println s!"def type3 : List (List Nat) := {t3}\n"
  look (table lineTo G0 t0) "wit0" (full 9)
  for (T, i) in t0.zipIdx do
    look (table lineTo G reps0) s!"wit0_{i}" (joins (joins [T] (full 10)) (full 11))
  look (table lineTo G reps1) "wit1" (joins (joins [[262]] (three 9)) (full 11))
  look (table lineTo G reps2) "wit2" (joins (joins [[262, 419]] (three 9)) (two 10 2))
  look (table lineTo G reps2) "wit2b" (joins (joins [[262, 563]] (three 9)) (two 10 3))
  look (table lineTo G0 t3) "wit3" (joins [[1427]] (threeAny 9))
  look (table lineTo G reps3) "wit3b" (joins t3 (threeAny 10))
  look (table missTo H [pat0, pat1, pat2]) "witP" patterns
  look (table missTo H (ends.map (pat0 ++ ·))) "witE" (joins (joins [pat0] (twoOf 7)) (twoOf 8))
  look (table lineTo G [[262]]) "witL" linesOne
  look (table lineTo G [[262, 419], [262, 563], [262, 275]]) "witM" linesTwo
  IO.println "end Star52"
