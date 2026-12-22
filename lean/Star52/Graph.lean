/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Mathlib
import Star52.Formula

/-!
# Graphs on `{0, …, 59}` as Boolean functions, and changes of names

`Good A`: `A` is the adjacency of an 8-regular graph without 4-cycles on the numbers below 60.
-/

namespace Star52

open Finset

structure Good (A : ℕ → ℕ → Bool) : Prop where
  lt : ∀ x y, A x y = true → x < 60 ∧ y < 60
  symm : ∀ x y, A x y = A y x
  irr : ∀ x, A x x = false
  c4 : ∀ x y z w, A x z = true → A z y = true → A y w = true → A w x = true → x = y ∨ z = w
  deg : ∀ x < 60, ((range 60).filter fun y => A x y = true).card = 8

/-- Every edge lies in a triangle. -/
def Tri (A : ℕ → ℕ → Bool) : Prop := ∀ x y, A x y = true → ∃ z, A x z = true ∧ A y z = true

/-- The graph with the names changed by `f`. -/
def rel (A : ℕ → ℕ → Bool) (f : ℕ → ℕ) (x y : ℕ) : Bool :=
  decide (x < 60) && decide (y < 60) && A (f x) (f y)

theorem rel_true {A : ℕ → ℕ → Bool} {f : ℕ → ℕ} {x y : ℕ} :
    rel A f x y = true ↔ x < 60 ∧ y < 60 ∧ A (f x) (f y) = true := by
  simp [rel, and_assoc]

theorem rel_eq {A : ℕ → ℕ → Bool} {f : ℕ → ℕ} {x y : ℕ} (hx : x < 60) (hy : y < 60) :
    rel A f x y = A (f x) (f y) := by
  simp [rel, hx, hy]

/-- `f` permutes the numbers below 60. -/
structure Perm60 (f : ℕ → ℕ) : Prop where
  lt : ∀ x < 60, f x < 60
  inj : ∀ x < 60, ∀ y < 60, f x = f y → x = y

theorem Perm60.surj {f : ℕ → ℕ} (h : Perm60 f) (y : ℕ) (hy : y < 60) : ∃ x < 60, f x = y := by
  have h1 : Set.InjOn f (range 60 : Finset ℕ) := by
    intro a ha b hb
    simp only [coe_range, Set.mem_Iio] at ha hb
    exact h.inj a ha b hb
  have h2 := Finset.surjOn_of_injOn_of_card_le f (s := range 60) (t := range 60)
    (fun a ha => by simpa using h.lt a (by simpa using ha)) h1 le_rfl
  obtain ⟨x, hx, hxy⟩ := h2 (by simpa using hy : y ∈ ((range 60 : Finset ℕ) : Set ℕ))
  exact ⟨x, by simpa using hx, hxy⟩

theorem Good.rel {A : ℕ → ℕ → Bool} (h : Good A) {f : ℕ → ℕ} (hf : Perm60 f) :
    Good (Star52.rel A f) where
  lt x y hxy := by rw [rel_true] at hxy; exact ⟨hxy.1, hxy.2.1⟩
  symm x y := by
    unfold Star52.rel
    rw [h.symm (f x), Bool.and_comm (decide (x < 60))]
  irr x := by simp [Star52.rel, h.irr]
  c4 x y z w h1 h2 h3 h4 := by
    rw [rel_true] at h1 h2 h3 h4
    rcases h.c4 _ _ _ _ h1.2.2 h2.2.2 h3.2.2 h4.2.2 with h5 | h5
    · exact .inl (hf.inj _ h1.1 _ h2.2.1 h5)
    · exact .inr (hf.inj _ h1.2.1 _ h3.2.1 h5)
  deg x hx := by
    rw [← h.deg (f x) (hf.lt x hx)]
    refine Finset.card_bij (fun y _ => f y) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_range, rel_true] at hy ⊢
      exact ⟨hf.lt y hy.1, hy.2.2.2⟩
    · intro y hy z hz hyz
      simp only [mem_filter, mem_range] at hy hz
      exact hf.inj y hy.1 z hz.1 hyz
    · intro y hy
      simp only [mem_filter, mem_range] at hy
      obtain ⟨z, hz, rfl⟩ := hf.surj y hy.1
      exact ⟨z, by simp [rel_true, hx, hz, hy.2], rfl⟩

theorem Tri.rel {A : ℕ → ℕ → Bool} (hA : Good A) (h : Tri A) {f : ℕ → ℕ} (hf : Perm60 f) :
    Tri (Star52.rel A f) := by
  intro x y hxy
  rw [rel_true] at hxy
  obtain ⟨z, h1, h2⟩ := h _ _ hxy.2.2
  obtain ⟨w, hw, rfl⟩ := hf.surj z (hA.lt _ _ h1).2
  exact ⟨w, rel_true.mpr ⟨hxy.1, hw, h1⟩, rel_true.mpr ⟨hxy.2.1, hw, h2⟩⟩

/-- Two neighbours of `u` have no other common neighbour. -/
theorem Good.uniq {A : ℕ → ℕ → Bool} (h : Good A) {u x a b : ℕ} (hux : u ≠ x)
    (h1 : A u a = true) (h2 : A x a = true) (h3 : A u b = true) (h4 : A x b = true) : a = b := by
  rcases h.c4 u x a b h1 (h.symm a x ▸ h2) h4 (h.symm b u ▸ h3) with h5 | h5
  · exact absurd h5 hux
  · exact h5

/-- The names of the vertices fit the root `0` with `t` triangles. -/
def Lay (t : ℕ) (A : ℕ → ℕ → Bool) : Prop :=
  ∀ x < 60, ∀ y < 60, ∀ b, x ≤ 8 → known t false x y = some b → A x y = b

/-- The labels are in normal form. -/
def NF (t : ℕ) (A : ℕ → ℕ → Bool) : Prop :=
  ∀ x < 60, ∀ y < 60, x ≠ y → 9 ≤ x → 9 ≤ y → ∀ b,
    nfKnown (cls t x) (lab t x) (cls t y) (lab t y) = some b → A x y = b

theorem known_true {t : ℕ} {nf : Bool} {A : ℕ → ℕ → Bool} (hA : Good A) (hL : Lay t A)
    (hN : nf = true → NF t A) {x y : ℕ} (hx : x < 60) (hy : y < 60) {b : Bool}
    (h : known t nf x y = some b) : A x y = b := by
  by_cases h8 : x ≤ 8
  · refine hL x hx y hy b h8 ?_
    unfold known at h ⊢
    split_ifs at h ⊢ <;> simp_all
  by_cases h8' : y ≤ 8
  · rw [hA.symm]
    refine hL y hy x hx b h8' ?_
    unfold known at h ⊢
    have h0 : x ≠ 0 := by omega
    have h1 : x ≠ y := by omega
    simp only [h1, h0, h1.symm, h8, h8', ite_false, ite_true] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  · unfold known at h
    have h0 : x ≠ 0 := by omega
    have h0' : y ≠ 0 := by omega
    simp only [h0, h0', h8, h8', ite_false] at h
    split_ifs at h with h1 h2
    · cases h; rw [h1]; exact hA.irr y
    · exact hN h2 x hx y hy h1 (by omega) (by omega) b h

end Star52
