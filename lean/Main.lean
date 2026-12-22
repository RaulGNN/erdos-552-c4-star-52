/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Cases

/-!
The program `star52`:

* `star52 count` prints the numbers of cases;
* `star52 dimacs i` writes the formula of the case `i` in DIMACS format (the variable `v` as `v + 1`);
* `star52 check i` reads proof steps for the case `i` from the standard input and applies `St.step`.  It
  prints `VERIFIED i` only through `verified`, which asks for a proof of `Unsat c.formula`; that proof
  comes from the state of the checker (`St.unsat`).

So `VERIFIED i` means that the formula of the case `i` is unsatisfiable, whatever the input was, if the
Lean compiler and runtime work correctly.
-/

open Star52

def dimacs (F : List (List Nat)) : String := Id.run do
  let mut s := s!"p cnf 230000 {F.length}\n"
  for c in F do
    for l in c do
      if l % 2 = 1 then s := s.push '-'
      s := (s ++ toString (l / 2 + 1)).push ' '
    s := s ++ "0\n"
  return s

/-- Buffered input. -/
structure Input where
  h : IO.FS.Stream
  buf : ByteArray := .empty
  pos : Nat := 0

@[inline] def Input.byte (r : Input) : IO (Option UInt8 × Input) := do
  if h : r.pos < r.buf.size then return (some r.buf[r.pos], { r with pos := r.pos + 1 })
  let buf ← r.h.read 1048576
  if h : 0 < buf.size then return (some buf[0], { r with buf := buf, pos := 1 })
  return (none, { r with buf := buf, pos := 0 })

/-- A number in base 128, lowest digit first. -/
partial def Input.num (r : Input) (shift : UInt64 := 0) (acc : UInt64 := 0) :
    IO (Option Nat × Input) := do
  match ← r.byte with
  | (none, r) => return (none, r)
  | (some b, r) =>
    let acc := acc ||| ((b &&& 127).toUInt64 <<< shift)
    if b < 128 then return (some acc.toNat, r) else r.num (shift + 7) acc

/-- A list of `n` numbers, in reverse order in `acc`. -/
def Input.nums (r : Input) (acc : List Nat) : Nat → IO (List Nat × Input)
  | 0 => return (acc.reverse, r)
  | n + 1 => do
    match ← r.num with
    | (none, r) => return ([], r)
    | (some a, r) => r.nums (a :: acc) n

/-- Apply all steps of the input. -/
partial def run {F : List (List Nat)} (s : St F) (r : Input) : IO (St F) := do
  if s.done then return s
  match ← r.num with
  | (none, _) => return s
  | (some slot, r) =>
    let (some n, r) ← r.num | return s
    let (c, r) ← r.nums [] n
    let (some m, r) ← r.num | return s
    let (hints, r) ← r.nums [] m
    run (s.step slot c hints) r

/-- The only place that prints `VERIFIED`. -/
def verified (i steps : Nat) {c : Case} (_ : cases[i]? = some c) (_ : Unsat c.formula) : IO Unit :=
  IO.println s!"VERIFIED {i} steps={steps}"

def check (i : Nat) : IO UInt32 := do
  match h : cases[i]? with
  | none => IO.println s!"FAILED {i}: no such case"; return 1
  | some c =>
    let s ← run (St.init c.formula 460000) { h := ← IO.getStdin }
    if hd : s.done = true then
      verified i s.k h (s.unsat hd)
      return 0
    IO.println s!"FAILED {i} steps={s.k}"
    return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["count"] =>
    IO.println s!"{cases.length} = {cover3.length} + {cover4.length} + {main3.length} + {main4.length}"
    return 0
  | ["dimacs", i] =>
    match cases[i.toNat!]? with
    | some c => (← IO.getStdout).putStr (dimacs c.formula); return 0
    | none => return 1
  | ["check", i] => check i.toNat!
  | _ => IO.eprintln "usage: star52 count | dimacs i | check i"; return 2
