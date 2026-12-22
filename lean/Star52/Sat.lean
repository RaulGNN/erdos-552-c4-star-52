/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/

/-!
# Formulas and a proved checker for clausal proofs

A literal is a natural number: `2 * v` is the variable `v` and `2 * v + 1` its negation.  A clause is a
list of literals and a formula is a list of clauses.

`St F` is the state of the checker for the formula `F`.  It carries the proof that every stored clause
follows from `F`, and that `F` is unsatisfiable once `done` is true.  `St.step` stores a new clause if it
follows by unit propagation along the given hints (positions of stored clauses), and otherwise stores
nothing.  So whatever steps are given, `done = true` can only be reached if `F` is unsatisfiable:
the solver and the reader of the proof need not be trusted.  This file does not use Mathlib.
-/

namespace Star52

/-- Truth of a literal. -/
def litTrue (τ : Nat → Bool) (l : Nat) : Bool := if l % 2 = 0 then τ (l / 2) else !τ (l / 2)

/-- The negation of a literal. -/
def neg (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

def clauseTrue (τ : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litTrue τ l = true

def Sat (τ : Nat → Bool) (F : List (List Nat)) : Prop := ∀ c ∈ F, clauseTrue τ c

def Unsat (F : List (List Nat)) : Prop := ∀ τ, ¬ Sat τ F

theorem litTrue_neg (τ : Nat → Bool) (l : Nat) : litTrue τ (neg l) = !litTrue τ l := by
  unfold neg litTrue
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) % 2 ≠ 0 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]

/-- `mark[l] = k` means: at step `k` the literal `l` is known to be false. -/
@[inline] def isMarked (mark : Array Nat) (k l : Nat) : Bool := mark.getD l 0 == k

/-- Result of reading a clause: all literals marked, exactly one literal left, or more. -/
inductive Scan where
  | conflict
  | unit (l : Nat)
  | none

def scan1 (mark : Array Nat) (k u : Nat) : List Nat → Scan
  | [] => .unit u
  | l :: c => if isMarked mark k l || l == u then scan1 mark k u c else .none

def scan (mark : Array Nat) (k : Nat) : List Nat → Scan
  | [] => .conflict
  | l :: c => if isMarked mark k l then scan mark k c else scan1 mark k l c

/-- Follow the hints; `true` means that a contradiction was reached. -/
def follow (db : Array (List Nat)) (k : Nat) : List Nat → Array Nat → Bool × Array Nat
  | [], mark => (false, mark)
  | h :: hs, mark =>
    match db[h]? with
    | .none => (false, mark)
    | .some c =>
      match scan mark k c with
      | .conflict => (true, mark)
      | .none => (false, mark)
      | .unit l => follow db k hs (mark.setIfInBounds (neg l) k)

def markAll (k : Nat) : List Nat → Array Nat → Array Nat
  | [], mark => mark
  | l :: c, mark => markAll k c (mark.setIfInBounds l k)

/-- All literals marked at step `k` are false. -/
def MarkOK (τ : Nat → Bool) (mark : Array Nat) (k : Nat) : Prop :=
  ∀ l, isMarked mark k l = true → litTrue τ l = false

/-- All marks are at most `k`. -/
def Below (mark : Array Nat) (k : Nat) : Prop := ∀ l, mark.getD l 0 ≤ k

theorem getD_set (mark : Array Nat) (i k l : Nat) :
    (mark.setIfInBounds i k).getD l 0 = k ∧ i = l ∨
      (mark.setIfInBounds i k).getD l 0 = mark.getD l 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = l
  · subst h
    by_cases h2 : i < mark.size
    · left; simp [h2]
    · right; simp [h2]
  · right; simp [h]

theorem Below.set {mark : Array Nat} {k : Nat} (h : Below mark k) (i : Nat) :
    Below (mark.setIfInBounds i k) k := by
  intro l
  rcases getD_set mark i k l with ⟨h1, _⟩ | h1
  · omega
  · rw [h1]; exact h l

theorem MarkOK.set {τ : Nat → Bool} {mark : Array Nat} {k : Nat} (h : MarkOK τ mark k) {i : Nat}
    (hi : litTrue τ i = false) : MarkOK τ (mark.setIfInBounds i k) k := by
  intro l hl
  rcases getD_set mark i k l with ⟨_, h2⟩ | h1
  · exact h2 ▸ hi
  · apply h l
    unfold isMarked at hl ⊢
    rwa [h1] at hl

theorem scan1_sound {τ : Nat → Bool} {mark : Array Nat} {k u l : Nat} (hm : MarkOK τ mark k) :
    ∀ c, scan1 mark k u c = .unit l → (litTrue τ u = true ∨ clauseTrue τ c) → litTrue τ l = true
  | [], h, hc => by
    simp only [scan1, Scan.unit.injEq] at h
    subst h
    rcases hc with h | ⟨_, h, _⟩
    · exact h
    · cases h
  | a :: c, h, hc => by
    unfold scan1 at h
    split at h
    · rename_i ha
      refine scan1_sound hm c h ?_
      rcases hc with h1 | ⟨x, hx, hxt⟩
      · exact .inl h1
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases Bool.or_eq_true _ _ ▸ ha with h1 | h1
          · rw [hm _ h1] at hxt; cases hxt
          · exact .inl (by rw [← beq_iff_eq.mp h1]; exact hxt)
        · exact .inr ⟨x, hx, hxt⟩
    · cases h

theorem scan_unit {τ : Nat → Bool} {mark : Array Nat} {k l : Nat} (hm : MarkOK τ mark k) :
    ∀ c, scan mark k c = .unit l → clauseTrue τ c → litTrue τ l = true
  | [], h, _ => by cases h
  | a :: c, h, hc => by
    unfold scan at h
    split at h
    · rename_i ha
      refine scan_unit hm c h ?_
      obtain ⟨x, hx, hxt⟩ := hc
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hm _ ha] at hxt; cases hxt
      · exact ⟨x, hx, hxt⟩
    · refine scan1_sound hm c h ?_
      obtain ⟨x, hx, hxt⟩ := hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl hxt
      · exact .inr ⟨x, hx, hxt⟩

theorem scan1_ne_conflict {mark : Array Nat} {k u : Nat} : ∀ c, scan1 mark k u c ≠ .conflict
  | [] => by simp [scan1]
  | a :: c => by
    unfold scan1
    split
    · exact scan1_ne_conflict c
    · simp

theorem scan_conflict {τ : Nat → Bool} {mark : Array Nat} {k : Nat} (hm : MarkOK τ mark k) :
    ∀ c, scan mark k c = .conflict → ¬ clauseTrue τ c
  | [], _, ⟨_, h, _⟩ => by cases h
  | a :: c, h, ⟨x, hx, hxt⟩ => by
    unfold scan at h
    split at h
    · rename_i ha
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hm _ ha] at hxt; cases hxt
      · exact scan_conflict hm c h ⟨x, hx, hxt⟩
    · exact scan1_ne_conflict c h

theorem follow_sound {τ : Nat → Bool} {db : Array (List Nat)} {k : Nat}
    (hdb : ∀ (i : Nat) (c : List Nat), db[i]? = some c → clauseTrue τ c) :
    ∀ hs mark, MarkOK τ mark k → (follow db k hs mark).1 = false
  | [], _, _ => rfl
  | h :: hs, mark, hm => by
    unfold follow
    split
    · rfl
    · rename_i c hc
      split
      · rename_i hs'
        exact absurd (hdb _ _ hc) (scan_conflict hm c hs')
      · rfl
      · rename_i l hl
        refine follow_sound hdb hs _ (hm.set ?_)
        rw [litTrue_neg, scan_unit hm c hl (hdb _ _ hc)]; rfl

theorem follow_below {db : Array (List Nat)} {k : Nat} :
    ∀ hs mark, Below mark k → Below (follow db k hs mark).2 k
  | [], _, h => h
  | h :: hs, mark, hm => by
    unfold follow
    split
    · exact hm
    · split
      · exact hm
      · exact hm
      · exact follow_below hs _ (hm.set _)

theorem markAll_below {k : Nat} : ∀ c mark, Below mark k → Below (markAll k c mark) k
  | [], _, h => h
  | _ :: c, _, h => markAll_below c _ (h.set _)

theorem markAll_ok {τ : Nat → Bool} {k : Nat} : ∀ c mark, MarkOK τ mark k → ¬ clauseTrue τ c →
    MarkOK τ (markAll k c mark) k
  | [], _, h, _ => h
  | l :: c, _, h, hc => by
    refine markAll_ok c _ (h.set ?_) fun ⟨x, hx, hxt⟩ => hc ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
    exact Bool.eq_false_iff.mpr fun hl => hc ⟨l, List.mem_cons_self, hl⟩

/-- State of the checker for the formula `F`. -/
structure St (F : List (List Nat)) where
  db : Array (List Nat)
  mark : Array Nat
  k : Nat
  done : Bool
  sound : ∀ τ, Sat τ F → ∀ (i : Nat) (c : List Nat), db[i]? = some c → clauseTrue τ c
  below : Below mark k
  unsat : done = true → Unsat F

/-- Initial state; `n` is the number of literals (only the speed and success depend on it). -/
def St.init (F : List (List Nat)) (n : Nat) : St F where
  db := F.toArray
  mark := Array.replicate n 0
  k := 0
  done := false
  sound τ h i c hc := h c (by
    rw [List.getElem?_toArray] at hc
    exact List.mem_of_getElem? hc)
  below l := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> simp
  unsat h := by cases h

/-- Store the clause `c` at position `slot` if it follows along the hints. -/
def St.step {F : List (List Nat)} (s : St F) (slot : Nat) (c hints : List Nat) : St F :=
  match s with
  | ⟨db, mark, k, done, sound, below, unsat⟩ =>
    have below0 : Below (markAll (k + 1) c mark) (k + 1) :=
      markAll_below c mark fun l => Nat.le_succ_of_le (below l)
    have good : ∀ τ, Sat τ F → (follow db (k + 1) hints (markAll (k + 1) c mark)).1 = true →
        clauseTrue τ c := by
      intro τ hτ h
      apply Classical.byContradiction
      intro hc
      have h0 : MarkOK τ mark (k + 1) := by
        intro l hl
        have h1 := below l
        have h2 : mark.getD l 0 = k + 1 := beq_iff_eq.mp hl
        omega
      rw [follow_sound (sound τ hτ) hints _ (markAll_ok c mark h0 hc)] at h
      cases h
    have below1 := follow_below (db := db) hints _ below0
    match h : follow db (k + 1) hints (markAll (k + 1) c mark) with
    | (false, mark') => ⟨db, mark', k + 1, done, sound, by rw [h] at below1; exact below1, unsat⟩
    | (true, mark') =>
      have good' : ∀ τ, Sat τ F → clauseTrue τ c := fun τ hτ => good τ hτ (by rw [h])
      ⟨if slot < db.size then db.setIfInBounds slot c else db.push c, mark', k + 1,
        done || c.isEmpty,
        by
          intro τ hτ i d hd
          split at hd
          · rw [Array.getElem?_setIfInBounds] at hd
            split at hd
            · cases hd; exact good' τ hτ
            · exact sound τ hτ i d hd
          · rw [Array.getElem?_push] at hd
            split at hd
            · cases hd; exact good' τ hτ
            · exact sound τ hτ i d hd,
        by rw [h] at below1; exact below1,
        by
          intro hd τ hτ
          rcases Bool.or_eq_true _ _ ▸ hd with hd | hd
          · exact unsat hd τ hτ
          · obtain ⟨l, hl, _⟩ := good' τ hτ
            rw [List.isEmpty_iff.mp hd] at hl
            cases hl⟩

end Star52
