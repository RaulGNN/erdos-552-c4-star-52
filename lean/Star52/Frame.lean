/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Names

/-!
# Every graph can be named so that a given vertex is the root
-/

namespace Star52

open Finset

variable {A : ℕ → ℕ → Bool}

/-- An enumeration of a finite set. -/
theorem enum (S : Finset ℕ) {n : ℕ} (h : S.card = n) :
    ∃ g : ℕ → ℕ, (∀ i < n, g i ∈ S) ∧ ∀ i < n, ∀ j < n, g i = g j → i = j := by
  subst h
  let e := S.equivFin.symm
  refine ⟨fun i => if hi : i < S.card then e ⟨i, hi⟩ else 0, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_eq_left]
    exact (e ⟨i, hi⟩).2
  · intro i hi j hj hij
    simp only [hi, hj, dite_eq_left] at hij
    simpa using e.injective (Subtype.ext hij)

/-- A set with a partner function is enumerated by pairs of partners. -/
theorem enum_pairs (f : ℕ → ℕ) : ∀ (n : ℕ) (S : Finset ℕ), S.card = n →
    (∀ x ∈ S, f x ∈ S ∧ f x ≠ x ∧ f (f x) = x) →
    ∃ k, n = 2 * k ∧ ∃ g : ℕ → ℕ, (∀ i < n, g i ∈ S) ∧ (∀ i < n, ∀ j < n, g i = g j → i = j) ∧
      ∀ i < k, f (g (2 * i)) = g (2 * i + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hf
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [card_empty] at hS
      subst hS
      exact ⟨0, rfl, id, by simp, by simp, by simp⟩
    · obtain ⟨h1, h2, h3⟩ := hf a ha
      have hsub : ({a, f a} : Finset ℕ) ⊆ S := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact h1
      have hc : ({a, f a} : Finset ℕ).card = 2 := card_pair h2.symm
      have hc2 := card_sdiff_add_card_eq_card hsub
      have hmem : ∀ x, x ∈ S \ {a, f a} ↔ x ∈ S ∧ x ≠ a ∧ x ≠ f a := by
        intro x; simp
      obtain ⟨k, hk, g, g1, g2, g3⟩ := ih (S \ {a, f a}).card (by omega) _ rfl (by
        intro x hx
        rw [hmem] at hx
        obtain ⟨h4, h5, h6⟩ := hf x hx.1
        refine ⟨(hmem _).mpr ⟨h4, ?_, ?_⟩, h5, h6⟩
        · intro h7; exact hx.2.2 (by rw [← h7, h6])
        · intro h7; exact hx.2.1 (by rw [← h6, h7, h3]))
      have hn : n = 2 * k + 2 := by omega
      refine ⟨k + 1, by omega, fun i => if i < 2 * k then g i else if i = 2 * k then a else f a,
        ?_, ?_, ?_⟩
      · intro i hi
        dsimp only
        split_ifs with h4 h5
        · exact ((hmem _).mp (g1 i (by omega))).1
        · exact ha
        · exact h1
      · intro i hi j hj hij
        dsimp only at hij
        have q1 : ∀ i < 2 * k, g i ≠ a ∧ g i ≠ f a := fun i hi =>
          ((hmem _).mp (g1 i (by omega))).2
        split_ifs at hij with h4 h5 h6 h7 h8 h9 h10
        · exact g2 i (by omega) j (by omega) hij
        · exact absurd hij (q1 i h4).1
        · exact absurd hij (q1 i h4).2
        · exact absurd hij.symm (q1 j (by assumption)).1
        · omega
        · exact absurd hij.symm h2
        · exact absurd hij.symm (q1 j (by assumption)).2
        · exact absurd hij h2
        · omega
      · intro i hi
        dsimp only
        by_cases h4 : i < k
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          exact g3 i h4
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Neighbours. -/
def nb (A : ℕ → ℕ → Bool) (v : ℕ) : Finset ℕ := (range 60).filter fun y => A v y = true

theorem mem_nb (hA : Good A) {v y : ℕ} : y ∈ nb A v ↔ A v y = true := by
  simp only [nb, mem_filter, mem_range, and_iff_right_iff_imp]
  exact fun h => (hA.lt _ _ h).2

/-- Neighbours of `v` that lie in a triangle with `v`. -/
def paired (A : ℕ → ℕ → Bool) (v : ℕ) : Finset ℕ := (nb A v).filter fun x => ∃ y ∈ nb A v, A x y = true

/-- The common neighbour of `v` and `x`. -/
noncomputable def par (A : ℕ → ℕ → Bool) (v x : ℕ) : ℕ :=
  open Classical in if h : ∃ y, A v y = true ∧ A x y = true then h.choose else 0

theorem par_spec {v x : ℕ} (h : ∃ y, A v y = true ∧ A x y = true) :
    A v (par A v x) = true ∧ A x (par A v x) = true := by
  unfold par; rw [dite_eq_left h]; exact h.choose_spec

theorem ne_of_adj (hA : Good A) {x y : ℕ} (h : A x y = true) : x ≠ y := by
  rintro rfl; rw [hA.irr] at h; cases h

theorem mem_paired (hA : Good A) {v x : ℕ} :
    x ∈ paired A v ↔ A v x = true ∧ ∃ y, A v y = true ∧ A x y = true := by
  simp only [paired, mem_filter, mem_nb hA]

theorem par_inv (hA : Good A) {v x : ℕ} (hx : x ∈ paired A v) :
    par A v x ∈ paired A v ∧ par A v x ≠ x ∧ par A v (par A v x) = x := by
  rw [mem_paired hA] at hx
  obtain ⟨h1, h2⟩ := par_spec hx.2
  have h3 : ∃ y, A v y = true ∧ A (par A v x) y = true := ⟨x, hx.1, by rw [hA.symm]; exact h2⟩
  refine ⟨(mem_paired hA).mpr ⟨h1, h3⟩, (ne_of_adj hA h2).symm, ?_⟩
  obtain ⟨h4, h5⟩ := par_spec h3
  exact hA.uniq (ne_of_adj hA h1) h4 h5 hx.1 (by rw [hA.symm]; exact h2)

/-- The group of `u` with respect to the root `v`. -/
def grpOf (A : ℕ → ℕ → Bool) (v u : ℕ) : Finset ℕ := (nb A u).filter fun y => y ≠ v ∧ A v y = false

theorem mem_grpOf (hA : Good A) {v u y : ℕ} :
    y ∈ grpOf A v u ↔ A u y = true ∧ y ≠ v ∧ A v y = false := by
  simp only [grpOf, mem_filter, mem_nb hA]

theorem card_nb (hA : Good A) {v : ℕ} (hv : v < 60) : (nb A v).card = 8 := hA.deg v hv

theorem card_grpOf (hA : Good A) {v u : ℕ} (hu : A v u = true) :
    (grpOf A v u).card = if u ∈ paired A v then 6 else 7 := by
  have hv := hA.lt _ _ hu
  have h1 : (nb A u).card = 8 := card_nb hA hv.2
  have h2 := card_filter_add_card_filter_not (s := nb A u) fun y => y ≠ v ∧ A v y = false
  have h3 : ((nb A u).filter fun y => ¬ (y ≠ v ∧ A v y = false)) =
      if u ∈ paired A v then {v, par A v u} else {v} := by
    ext y
    rw [mem_filter, mem_nb hA]
    split_ifs with h
    · have hp := (mem_paired hA).mp h
      obtain ⟨h4, h5⟩ := par_spec hp.2
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨h6, h7⟩
        by_cases hy : y = v
        · exact .inl hy
        · right
          have h8 : A v y = true := by by_contra h8; exact h7 ⟨hy, by simpa using h8⟩
          exact hA.uniq (ne_of_adj hA hu) h8 h6 h4 h5
      · rintro (rfl | rfl)
        · exact ⟨by rw [hA.symm]; exact hu, by simp⟩
        · exact ⟨h5, by simp [h4]⟩
    · simp only [mem_singleton]
      constructor
      · rintro ⟨h6, h7⟩
        by_contra hy
        have h8 : A v y = true := by by_contra h8; exact h7 ⟨hy, by simpa using h8⟩
        exact h ((mem_paired hA).mpr ⟨hu, y, h8, h6⟩)
      · rintro rfl
        exact ⟨by rw [hA.symm]; exact hu, by simp⟩
  rw [h3] at h2
  change (grpOf A v u).card + _ = _ at h2
  split_ifs at h2 ⊢ with h
  · have hp := (mem_paired hA).mp h
    rw [card_pair (ne_of_adj hA (par_spec hp.2).1)] at h2
    omega
  · rw [card_singleton] at h2
    omega

theorem grpOf_disj (hA : Good A) {v u w y : ℕ} (hu : A v u = true) (hw : A v w = true)
    (h1 : y ∈ grpOf A v u) (h2 : y ∈ grpOf A v w) : u = w := by
  rw [mem_grpOf hA] at h1 h2
  exact hA.uniq h1.2.1.symm hu (by rw [hA.symm]; exact h1.1) hw (by rw [hA.symm]; exact h2.1)

/-- The vertices at distance more than two from `v`. -/
def rest (A : ℕ → ℕ → Bool) (v : ℕ) : Finset ℕ :=
  (range 60).filter fun y => y ≠ v ∧ A v y = false ∧ ∀ u ∈ nb A v, A u y = false

theorem card_rest (hA : Good A) {v : ℕ} (hv : v < 60) :
    (rest A v).card + 5 = (paired A v).card := by
  have h1 : range 60 = insert v (nb A v ∪ ((nb A v).biUnion (grpOf A v) ∪ rest A v)) := by
    ext y
    simp only [mem_range, mem_insert, mem_union, mem_biUnion, mem_nb hA, mem_grpOf hA, rest, mem_filter]
    constructor
    · intro hy
      by_cases h1 : y = v
      · exact .inl h1
      right
      by_cases h2 : A v y = true
      · exact .inl h2
      right
      have h2' : A v y = false := by simpa using h2
      by_cases h3 : ∃ u, A v u = true ∧ A u y = true
      · obtain ⟨u, h3, h4⟩ := h3
        exact .inl ⟨u, h3, h4, h1, h2'⟩
      · refine .inr ⟨hy, h1, h2', fun u hu => ?_⟩
        by_contra h4
        exact h3 ⟨u, hu, by simpa using h4⟩
    · rintro (rfl | h | ⟨u, _, h, _⟩ | h)
      · exact hv
      · exact (hA.lt _ _ h).2
      · exact (hA.lt _ _ h).2
      · exact h.1
  have h2 := congrArg card h1
  rw [card_range, card_insert_of_notMem, card_union_of_disjoint, card_union_of_disjoint, card_nb hA hv,
    card_biUnion, sum_congr rfl fun u hu => card_grpOf hA ((mem_nb hA).mp hu), sum_ite, sum_const,
    sum_const] at h2
  · have h3 := card_filter_add_card_filter_not (s := nb A v) fun u => u ∈ paired A v
    have h4 : (nb A v).filter (fun u => u ∈ paired A v) = paired A v := by
      ext u; simp only [mem_filter, paired, and_self_left]
    rw [h4, card_nb hA hv] at h3
    rw [h4] at h2
    simp only [smul_eq_mul] at h2
    omega
  · intro u hu w hw huw
    rw [Function.onFun, Finset.disjoint_left]
    exact fun y h3 h4 => huw (grpOf_disj hA ((mem_nb hA).mp hu) ((mem_nb hA).mp hw) h3 h4)
  · rw [Finset.disjoint_left]
    intro y h3 h4
    simp only [mem_biUnion, mem_grpOf hA] at h3
    obtain ⟨u, hu, h3⟩ := h3
    simp only [rest, mem_filter] at h4
    rw [h4.2.2.2 u hu] at h3
    exact absurd h3.1 (by simp)
  · rw [Finset.disjoint_left]
    intro y h3 h4
    rw [mem_nb hA] at h3
    simp only [mem_union, mem_biUnion, mem_grpOf hA, rest, mem_filter] at h4
    rcases h4 with ⟨u, _, h4⟩ | h4
    · rw [h3] at h4; exact absurd h4.2.2 (by simp)
    · rw [h3] at h4; exact absurd h4.2.2.1 (by simp)
  · simp only [mem_union, mem_biUnion, mem_nb hA, mem_grpOf hA, rest, mem_filter, hA.irr]
    simp

end Star52
