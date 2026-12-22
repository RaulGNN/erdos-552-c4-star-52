/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Frame

/-!
# The names of the vertices around a root
-/

namespace Star52

open Finset

variable {A : ℕ → ℕ → Bool}

def size (t c : ℕ) : ℕ := (members t c).length

theorem slot (ht : t = 3 ∨ t = 4) {x : ℕ} (hx : x < 60) (h9 : 9 ≤ x) :
    lab t x < size t (cls t x) ∧ st t (cls t x) + lab t x = x := by
  rcases ht with rfl | rfl <;> · revert x; decide +kernel

theorem slot_inv (ht : t = 3 ∨ t = 4) {c l : ℕ} (hc : c < 12) (h1 : 1 ≤ c) (hl : l < size t c) :
    st t c + l < 60 ∧ 9 ≤ st t c + l ∧ cls t (st t c + l) = c ∧ lab t (st t c + l) = l := by
  have h7 : ∀ c < 12, size t c ≤ 7 := by rcases ht with rfl | rfl <;> decide +kernel
  have key : ∀ c < 12, ∀ l < 7, ¬ (1 ≤ c ∧ l < size t c) ∨ (st t c + l < 60 ∧ 9 ≤ st t c + l ∧
      cls t (st t c + l) = c ∧ lab t (st t c + l) = l) := by
    rcases ht with rfl | rfl <;> decide +kernel
  exact (key c hc l (by have := h7 c hc; omega)).resolve_left fun h => h ⟨h1, hl⟩

theorem size_grp (ht : t = 3 ∨ t = 4) {c : ℕ} (h1 : 1 ≤ c) (h8 : c ≤ 8) :
    size t c = if c ≤ 2 * t then 6 else 7 := by
  have key : ∀ c < 9, 1 ≤ c → size t c = if c ≤ 2 * t then 6 else 7 := by
    rcases ht with rfl | rfl <;> decide +kernel
  exact key c (by omega) h1

theorem size_far (ht : t = 3 ∨ t = 4) {c : ℕ} (h1 : 9 ≤ c) (h12 : c < 12) :
    size t c = if c - 9 < 2 * t - 5 then 1 else 0 := by
  have key : ∀ c < 12, 9 ≤ c → size t c = if c - 9 < 2 * t - 5 then 1 else 0 := by
    rcases ht with rfl | rfl <;> decide +kernel
  exact key c h12 h1

/-- Names for the neighbours of `v`: partners are mates. -/
theorem neighbours (hA : Good A) {v t : ℕ} (hv : v < 60) (hp : (paired A v).card = 2 * t) :
    ∃ N : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ 8 → N i ∈ nb A v) ∧
      (∀ i, 1 ≤ i → i ≤ 8 → ∀ j, 1 ≤ j → j ≤ 8 → N i = N j → i = j) ∧
      (∀ i, 1 ≤ i → i ≤ 8 → (N i ∈ paired A v ↔ i ≤ 2 * t)) ∧
      ∀ i, 1 ≤ i → i ≤ 2 * t → par A v (N i) = N (mate t i) := by
  obtain ⟨k, hk, g, g1, g2, g3⟩ := enum_pairs (par A v) (2 * t) (paired A v) hp
    fun x hx => par_inv hA hx
  obtain rfl : t = k := by omega
  have h0 : (nb A v \ paired A v).card = 8 - 2 * t := by
    have h1 : paired A v ⊆ nb A v := filter_subset _ _
    have := card_sdiff_add_card_eq_card h1
    rw [card_nb hA hv] at this
    omega
  obtain ⟨h, h1, h2⟩ := enum _ h0
  have h1' : ∀ i < 8 - 2 * t, h i ∈ nb A v ∧ h i ∉ paired A v := fun i hi =>
    mem_sdiff.mp (h1 i hi)
  refine ⟨fun i => if i ≤ 2 * t then g (i - 1) else h (i - 2 * t - 1), ?_, ?_, ?_, ?_⟩
  · intro i hi hi8
    dsimp only
    split_ifs with h3
    · exact filter_subset _ _ (g1 _ (by omega))
    · exact (h1' _ (by omega)).1
  · intro i hi hi8 j hj hj8 hij
    dsimp only at hij
    split_ifs at hij with h3 h4 h4
    · have := g2 _ (by omega) _ (by omega) hij; omega
    · exact absurd (hij ▸ g1 (i - 1) (by omega)) (h1' _ (by omega)).2
    · exact absurd (hij ▸ g1 (j - 1) (by omega)) (h1' _ (by omega)).2
    · have := h2 _ (by omega) _ (by omega) hij; omega
  · intro i hi hi8
    dsimp only
    split_ifs with h3
    · exact iff_of_true (g1 _ (by omega)) h3
    · exact iff_of_false (h1' _ (by omega)).2 h3
  · intro i hi hi2
    dsimp only
    have hm : mate t i = if i % 2 = 1 then i + 1 else i - 1 := by
      unfold mate; rw [ite_eq_left ⟨hi, hi2⟩]
    by_cases ho : i % 2 = 1
    · rw [hm, ite_eq_left ho, ite_eq_left hi2, ite_eq_left (by omega)]
      have := g3 (i / 2) (by omega)
      rwa [show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i + 1 - 1 by omega] at this
    · rw [hm, ite_eq_right ho, ite_eq_left hi2, ite_eq_left (by omega)]
      have := g3 (i / 2 - 1) (by omega)
      rw [show 2 * (i / 2 - 1) = i - 1 - 1 by omega, show i - 1 - 1 + 1 = i - 1 by omega] at this
      rw [← this]
      exact (par_inv hA (g1 _ (by omega))).2.2

theorem triangles_card (hA : Good A) {v : ℕ} (hv : v < 60) :
    ∃ t, (t = 3 ∨ t = 4) ∧ (paired A v).card = 2 * t := by
  obtain ⟨k, hk, _⟩ := enum_pairs (par A v) _ (paired A v) rfl fun x hx => par_inv hA hx
  have h1 := card_rest hA hv
  have h2 : (paired A v).card ≤ 8 := by
    rw [← card_nb hA hv]; exact card_le_card (filter_subset _ _)
  exact ⟨k, by omega, hk⟩

/-- Names for all vertices, with the root `v`. -/
theorem layout (hA : Good A) {v t : ℕ} (hv : v < 60) (hp : (paired A v).card = 2 * t)
    (ht : t = 3 ∨ t = 4) : ∃ f, Perm60 f ∧ f 0 = v ∧ Lay t (rel A f) := by
  obtain ⟨N, N1, N2, N3, N4⟩ := neighbours hA hv hp
  have hNv : ∀ i, 1 ≤ i → i ≤ 8 → A v (N i) = true := fun i h1 h8 => (mem_nb hA).mp (N1 i h1 h8)
  have hG : ∀ c, ∃ g : ℕ → ℕ, 1 ≤ c → c ≤ 8 → (∀ l < size t c, g l ∈ grpOf A v (N c)) ∧
      ∀ l < size t c, ∀ m < size t c, g l = g m → l = m := by
    intro c
    by_cases hc : 1 ≤ c ∧ c ≤ 8
    · have h1 : (grpOf A v (N c)).card = size t c := by
        rw [card_grpOf hA (hNv c hc.1 hc.2), size_grp ht hc.1 hc.2]
        simp only [N3 c hc.1 hc.2]
      obtain ⟨g, g1, g2⟩ := enum _ h1
      exact ⟨g, fun _ _ => ⟨g1, g2⟩⟩
    · exact ⟨id, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose G hG using hG
  obtain ⟨R, R1, R2⟩ := enum (rest A v) (n := 2 * t - 5) (by have := card_rest hA hv; omega)
  have hR : ∀ i < 2 * t - 5, R i < 60 ∧ R i ≠ v ∧ A v (R i) = false ∧
      ∀ u ∈ nb A v, A u (R i) = false := fun i hi => by
    have := R1 i hi
    simpa only [rest, mem_filter, mem_range] using this
  let f : ℕ → ℕ := fun x => if x = 0 then v else if x ≤ 8 then N x else
    if cls t x ≤ 8 then G (cls t x) (lab t x) else R (cls t x - 9)
  have f0 : f 0 = v := rfl
  have fN : ∀ x, 1 ≤ x → x ≤ 8 → f x = N x := by
    intro x h1 h8
    change (if x = 0 then v else _) = _
    rw [ite_eq_right (by omega), ite_eq_left h8]
  have fG : ∀ x < 60, 9 ≤ x → cls t x ≤ 8 → f x ∈ grpOf A v (N (cls t x)) ∧
      f x = G (cls t x) (lab t x) := by
    intro x hx h9 hc
    have h1 : f x = G (cls t x) (lab t x) := by
      change (if x = 0 then v else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc]
    refine ⟨?_, h1⟩
    rw [h1]
    exact (hG _ (cls_pos ht hx h9) hc).1 _ (slot ht hx h9).1
  have fR : ∀ x < 60, 9 ≤ x → ¬ cls t x ≤ 8 → f x = R (cls t x - 9) ∧ cls t x - 9 < 2 * t - 5 := by
    intro x hx h9 hc
    refine ⟨?_, ?_⟩
    · change (if x = 0 then v else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hc]
    · have h1 := (slot ht hx h9).1
      rw [size_far ht (by omega) (cls_lt ht hx)] at h1
      split_ifs at h1 with h2
      · exact h2
      · omega
  have adjN : ∀ i, 1 ≤ i → i ≤ 8 → ∀ x < 60, 9 ≤ x → A (N i) (f x) = (cls t x == i) := by
    intro i hi hi8 x hx h9
    by_cases hc : cls t x ≤ 8
    · have h1 := (fG x hx h9 hc).1
      have h2 := (mem_grpOf hA).mp h1
      by_cases h3 : cls t x = i
      · rw [h3] at h2; rw [h2.1, h3]; simp
      · have h4 : A (N i) (f x) = false := by
          by_contra h4
          have h5 : f x ∈ grpOf A v (N i) := (mem_grpOf hA).mpr ⟨by simpa using h4, h2.2⟩
          exact h3 (N2 _ (cls_pos ht hx h9) hc _ hi hi8
            (grpOf_disj hA (hNv _ (cls_pos ht hx h9) hc) (hNv i hi hi8) h1 h5))
        rw [h4]; symm; simpa using h3
    · obtain ⟨h1, h2⟩ := fR x hx h9 hc
      rw [h1, (hR _ h2).2.2.2 _ (N1 i hi hi8)]
      symm
      rw [beq_eq_false_iff_ne]
      omega
  have adj0 : ∀ x < 60, 9 ≤ x → A v (f x) = false ∧ f x ≠ v := by
    intro x hx h9
    by_cases hc : cls t x ≤ 8
    · have h2 := (mem_grpOf hA).mp (fG x hx h9 hc).1
      exact ⟨h2.2.2, h2.2.1⟩
    · obtain ⟨h1, h2⟩ := fR x hx h9 hc
      rw [h1]
      exact ⟨(hR _ h2).2.2.1, (hR _ h2).2.1⟩
  have flt : ∀ x < 60, f x < 60 := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, f0]; exact hv
    by_cases h8 : x ≤ 8
    · rw [fN x (by omega) h8]; exact (hA.lt _ _ (hNv x (by omega) h8)).2
    by_cases hc : cls t x ≤ 8
    · exact (hA.lt _ _ ((mem_grpOf hA).mp (fG x hx (by omega) hc).1).1).2
    · obtain ⟨h1, h2⟩ := fR x hx (by omega) hc
      rw [h1]; exact (hR _ h2).1
  have fne : ∀ x < 60, x ≠ 0 → f x ≠ v := by
    intro x hx h0
    by_cases h8 : x ≤ 8
    · rw [fN x (by omega) h8]; exact (ne_of_adj hA (hNv x (by omega) h8)).symm
    · exact (adj0 x hx (by omega)).2
  have finj : ∀ x < 60, ∀ y < 60, f x = f y → x = y := by
    intro x hx y hy hxy
    by_cases h0 : x = 0
    · subst h0
      by_contra h1
      exact fne y hy (Ne.symm h1) hxy.symm
    by_cases h0' : y = 0
    · subst h0'
      exact absurd hxy (fne x hx h0)
    by_cases h8 : x ≤ 8 <;> by_cases h8' : y ≤ 8
    · rw [fN x (by omega) h8, fN y (by omega) h8'] at hxy
      exact N2 x (by omega) h8 y (by omega) h8' hxy
    · have h1 := (adj0 y hy (by omega)).1
      rw [← hxy, fN x (by omega) h8, hNv x (by omega) h8] at h1
      cases h1
    · have h1 := (adj0 x hx (by omega)).1
      rw [hxy, fN y (by omega) h8', hNv y (by omega) h8'] at h1
      cases h1
    · have key : cls t x = cls t y → lab t x = lab t y → x = y := by
        intro h1 h2
        rw [← (slot ht hx (by omega)).2, ← (slot ht hy (by omega)).2, h1, h2]
      by_cases hc : cls t x ≤ 8
      · have h1 := adjN _ (cls_pos ht hx (by omega)) hc y hy (by omega)
        rw [← hxy, ((mem_grpOf hA).mp (fG x hx (by omega) hc).1).1] at h1
        have h2 : cls t y = cls t x := by simpa using h1.symm
        refine key h2.symm ?_
        rw [(fG x hx (by omega) hc).2, (fG y hy (by omega) (by omega)).2, h2] at hxy
        exact (hG _ (cls_pos ht hx (by omega)) hc).2 _ (slot ht hx (by omega)).1 _
          (h2 ▸ (slot ht hy (by omega)).1) hxy
      · by_cases hc' : cls t y ≤ 8
        · have h1 := adjN _ (cls_pos ht hy (by omega)) hc' x hx (by omega)
          rw [hxy, ((mem_grpOf hA).mp (fG y hy (by omega) hc').1).1] at h1
          have h2 : cls t x = cls t y := by simpa using h1.symm
          omega
        · obtain ⟨h1, h2⟩ := fR x hx (by omega) hc
          obtain ⟨h3, h4⟩ := fR y hy (by omega) hc'
          rw [h1, h3] at hxy
          have h5 := R2 _ h2 _ h4 hxy
          have h6 : cls t x = cls t y := by omega
          exact far_one ht (c := cls t x) (by omega)
            (mem_members.mpr ⟨⟨hx, by omega⟩, rfl⟩) (mem_members.mpr ⟨⟨hy, by omega⟩, h6.symm⟩)
  refine ⟨f, ⟨flt, finj⟩, f0, ?_⟩
  intro x hx y hy b h8 hk
  rw [rel_eq hx hy]
  by_cases hxy : x = y
  · subst hxy
    simp only [known, ite_true, Option.some.injEq] at hk
    rw [← hk, hA.irr]
  by_cases h0 : x = 0
  · subst h0
    simp only [known, hxy, ite_false, ite_true, Option.some.injEq] at hk
    rw [f0, ← hk]
    by_cases hy8 : y ≤ 8
    · rw [fN y (by omega) hy8, hNv y (by omega) hy8]; simp [hy8]
    · rw [(adj0 y hy (by omega)).1]; simp [hy8]
  by_cases hy0 : y = 0
  · subst hy0
    simp only [known, hxy, ite_false, ite_true, Option.some.injEq] at hk
    rw [f0, ← hk, hA.symm, fN x (by omega) h8, hNv x (by omega) h8]; simp [h8]
  simp only [known, hxy, h0, hy0, h8, ite_false, ite_true, Option.some.injEq] at hk
  rw [← hk, fN x (by omega) h8]
  by_cases hy8 : y ≤ 8
  · rw [fN y (by omega) hy8]
    have h5 : cls t y = 0 := by unfold cls; rw [ite_eq_left (by omega)]
    have h7 : (0 == x) = false := by simpa using fun h => h0 h.symm
    rw [h5, h7, Bool.or_false]
    by_cases hx2 : x ≤ 2 * t
    · have hxp := (N3 x (by omega) h8).mpr hx2
      have h9 := par_spec ((mem_paired hA).mp hxp).2
      rw [N4 x (by omega) hx2] at h9
      by_cases h10 : y = mate t x
      · rw [← h10] at h9; rw [h9.2, ← h10]; simp
      · have h11 : A (N x) (N y) = false := by
          by_contra h11
          have h12 := hA.uniq (ne_of_adj hA (hNv x (by omega) h8)) (hNv y (by omega) hy8)
            (by simpa using h11) h9.1 h9.2
          refine h10 (N2 y (by omega) hy8 _ ?_ (mate_le t x h8 ht) h12)
          unfold mate; rw [ite_eq_left ⟨by omega, hx2⟩]; split_ifs <;> omega
        rw [h11]; symm; simpa using h10
    · have h10 : mate t x = 0 := by unfold mate; rw [ite_eq_right (by omega)]
      have h11 : A (N x) (N y) = false := by
        by_contra h11
        exact hx2 ((N3 x (by omega) h8).mp ((mem_paired hA).mpr
          ⟨hNv x (by omega) h8, N y, hNv y (by omega) hy8, by simpa using h11⟩))
      rw [h11, h10]; symm; simpa using hy0
  · rw [adjN x (by omega) h8 y hy (by omega)]
    have h2 : (y == mate t x) = false := by
      have := mate_le t x h8 ht
      simpa using fun h => by omega
    rw [h2, Bool.false_or]

/-- If every vertex has four triangles then every edge lies in a triangle. -/
theorem tri_of_four (hA : Good A) (h : ∀ v < 60, (paired A v).card = 8) : Tri A := by
  intro x y hxy
  have hx := (hA.lt _ _ hxy).1
  have h1 : paired A x = nb A x := eq_of_subset_of_card_le (filter_subset _ _)
    (by rw [h x hx, card_nb hA hx])
  have h2 : y ∈ paired A x := h1 ▸ (mem_nb hA).mpr hxy
  exact ((mem_paired hA).mp h2).2

end Star52
