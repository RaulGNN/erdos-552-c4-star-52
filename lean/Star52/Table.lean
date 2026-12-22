/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Cases

/-!
# Tables of witnesses

A permutation `p` of the classes is a number: `p i` is the digit `i` in base 16.  The tables of
`Star52/Witness.lean` say how each combination of lines (or misses) is carried to a listed case; the
functions here check them.  This file does not use Mathlib.
-/

namespace Star52

def pm (P i : Nat) : Nat := P / 16 ^ i % 16

/-- `P` permutes the classes and respects mates and sizes. -/
def okP (t P : Nat) : Bool :=
  pm P 0 == 0 &&
  (List.range 9).all (fun i => i == 0 ||
    (Nat.ble 1 (pm P i) && Nat.ble (pm P i) 8 && pm P (mate t i) == mate t (pm P i))) &&
  [9, 10, 11].all (fun i => Nat.ble 9 (pm P i) && Nat.ble (pm P i) 11 &&
    (Nat.ble i (2 * t + 3) == Nat.ble (pm P i) (2 * t + 3))) &&
  (List.range 12).all fun i => (List.range i).all fun j => !(pm P i == pm P j)

/-- The code of the line with the classes `a`, `b`, `c`. -/
def sort3 (a b c : Nat) : Nat :=
  if a ≤ b then (if b ≤ c then line a b c else if a ≤ c then line a c b else line c a b)
  else (if a ≤ c then line b a c else if b ≤ c then line b c a else line c b a)

def lineTo (P n : Nat) : Nat := sort3 (pm P (n / 144)) (pm P (n / 12 % 12)) (pm P (n % 12))
def missTo (P n : Nat) : Nat := 12 * pm P (n / 12) + pm P (n % 12)

/-- A list of numbers as a bit mask. -/
def mask : List Nat → Nat
  | [] => 0
  | n :: l => 2 ^ n ||| mask l

/-- `P` carries the lines of `s` to lines of `L`. -/
def carries (P : Nat) (s L : List Nat) : Bool :=
  let m := mask L
  s.all fun n => m.testBit (lineTo P n)

def carriesMiss (P : Nat) (s L : List Nat) : Bool :=
  let m := mask L
  s.all fun n => m.testBit (missTo P n)

/-- Every entry of the first list passes the check with the entry of the second list beside it. -/
def beside {α β : Type} (chk : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: r => chk a b && beside chk l r

/-- A long table can be checked in parts. -/
theorem beside_split {α β : Type} {chk : α → β → Bool} : ∀ (n : Nat) {l : List α} {r : List β},
    beside chk (l.take n) r = true → beside chk (l.drop n) (r.drop n) = true → beside chk l r = true
  | 0, _, _, _, h => by simpa using h
  | _ + 1, [], _, _, _ => rfl
  | _ + 1, _ :: _, [], h, _ => by simp [beside] at h
  | n + 1, _ :: _, _ :: _, h, h' => by
    simp only [List.take_succ_cons, List.drop_succ_cons, beside, Bool.and_eq_true] at h h' ⊢
    exact ⟨h.1, beside_split n h.2 h'⟩

/-- All concatenations. -/
def joins (X Y : List (List Nat)) : List (List Nat) := X.flatMap fun x => Y.map (x ++ ·)

/-- The witness `4096 P + i` for the combination `L`: `P` carries the entry `i` of `reps` to `L`. -/
def chkLines (reps : List (List Nat)) (L : List Nat) (w : Nat) : Bool :=
  okP 4 (w / 4096) && match reps[w % 4096]? with
    | some s => carries (w / 4096) s L
    | none => false

def chkMiss (reps : List (List Nat)) (L : List Nat) (w : Nat) : Bool :=
  okP 3 (w / 4096) && match reps[w % 4096]? with
    | some s => carriesMiss (w / 4096) s L
    | none => false

/-- A line with one group and two far vertices. -/
def linesOne : List (List Nat) :=
  groups.flatMap fun i => [[line i 9 10], [line i 9 11], [line i 10 11]]

/-- The line `1 9 10` and another line with one group and two far vertices. -/
def linesTwo : List (List Nat) :=
  groups.flatMap fun i => [[line 1 9 10, line i 9 11], [line 1 9 10, line i 10 11]]

end Star52
