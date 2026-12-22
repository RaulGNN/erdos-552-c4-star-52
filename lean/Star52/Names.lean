/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Sound

/-!
# Changes of names

`Ren t p f`: the permutation `f` of the vertices follows the permutation `p` of the classes.  Lines and
misses are carried along.  With `p = id` only the labels inside the groups change.
-/

namespace Star52

open Finset

variable {t : ℕ} {A : ℕ → ℕ → Bool}

structure Ren (t : ℕ) (p f : ℕ → ℕ) : Prop where
  perm : Perm60 f
  small : ∀ x ≤ 8, f x = p x
  zero : p 0 = 0
  grp : ∀ i, 1 ≤ i → i ≤ 8 → 1 ≤ p i ∧ p i ≤ 8 ∧ p (mate t i) = mate t (p i)
  big : ∀ x < 60, 9 ≤ x → 9 ≤ f x
  cls : ∀ x < 60, 9 ≤ x → cls t (f x) = p (cls t x)
  pinj : ∀ i < 12, ∀ j < 12, p i = p j → i = j

theorem mate_le (t i : ℕ) (hi : i ≤ 8) (ht : t = 3 ∨ t = 4) : mate t i ≤ 8 := by
  unfold mate; rcases ht with rfl | rfl <;> split_ifs <;> omega

theorem Lay.ren (hA : Good A) (hL : Lay t A) (ht : t = 3 ∨ t = 4) {p f : ℕ → ℕ}
    (h : Ren t p f) : Lay t (rel A f) := by
  intro x hx y hy b h8 hk
  rw [rel_eq hx hy]
  have hfx : f x = p x := h.small x h8
  by_cases hxy : x = y
  · subst hxy
    simp only [known, ite_true, Option.some.injEq] at hk
    rw [← hk, hA.irr]
  by_cases h0 : x = 0
  · subst h0
    simp only [known, hxy, ite_false, ite_true, Option.some.injEq] at hk
    rw [hfx, h.zero]
    by_cases hy8 : y ≤ 8
    · have h1 := h.grp y (by omega) hy8
      rw [h.small y hy8]
      refine (hL 0 (by omega) (p y) (by omega) _ (by omega) ?_).trans hk
      have : 0 ≠ p y := by omega
      simp [known, this, hy8, h1.2.1]
    · rw [root_iff hL (h.perm.lt y hy) (h.big y hy (by omega)), ← hk]
      simpa using hy8
  have h1 := h.grp x (by omega) h8
  have hpx0 : p x ≠ 0 := by omega
  by_cases hy0 : y = 0
  · subst hy0
    simp only [known, hxy, ite_false, ite_true, Option.some.injEq] at hk
    rw [h.small 0 (by omega), h.zero, hfx]
    refine (hL (p x) (by omega) 0 (by omega) _ (by omega) ?_).trans hk
    simp [known, hpx0, h8, h1.2.1]
  simp only [known, hxy, h0, hy0, h8, ite_false, ite_true, Option.some.injEq] at hk
  by_cases hy8 : y ≤ 8
  · have h2 := h.grp y (by omega) hy8
    rw [hfx, h.small y hy8]
    refine (hL (p x) (by omega) (p y) (by omega) _ (by omega) ?_).trans hk
    have h3 : p x ≠ p y := fun h3 => hxy (h.pinj x (by omega) y (by omega) h3)
    have h4 : p y ≠ 0 := by omega
    have h5 : Star52.cls t y = 0 := by unfold Star52.cls; rw [ite_eq_left (by omega)]
    have h6 : Star52.cls t (p y) = 0 := by unfold Star52.cls; rw [ite_eq_left (by omega)]
    have h7 : (0 == x) = false := by simpa using fun h => h0 h.symm
    have h7' : (0 == p x) = false := by simpa using fun h => hpx0 h.symm
    simp only [known, h3, hpx0, h4, h1.2.1, ite_false, ite_true, h5, h6, h7, h7', Bool.or_false,
      Option.some.injEq, ← h1.2.2]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h8'
      exact h.pinj y (by omega) _ (by have := mate_le t x h8 ht; omega) h8'
    · rintro rfl; rfl
  · rw [hfx, nbr_iff hL h1.1 h1.2.1 (h.perm.lt y hy) (h.big y hy (by omega)),
      h.cls y hy (by omega), ← hk]
    have h2 : (y == mate t x) = false := by
      have := mate_le t x h8 ht
      simpa using fun h => by omega
    rw [h2, Bool.false_or, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · exact h.pinj _ (cls_lt ht hy) _ (by omega)
    · rintro h3; rw [h3]

/-- `f` maps the class `c` onto the class `p c`. -/
theorem Ren.members (h : Ren t p f) (ht : t = 3 ∨ t = 4) {c y : ℕ} (hc : c < 12)
    (hy : y ∈ members t (p c)) : ∃ x ∈ members t c, f x = y := by
  rw [mem_members] at hy
  obtain ⟨x, hx, rfl⟩ := h.perm.surj y hy.1.1
  have h9 : 9 ≤ x := by
    by_contra h9
    have h1 := h.small x (by omega)
    by_cases h0 : x = 0
    · subst h0; rw [h.zero] at h1; omega
    · have := h.grp x (by omega) (by omega); omega
  refine ⟨x, mem_members.mpr ⟨⟨hx, h9⟩, ?_⟩, rfl⟩
  exact h.pinj _ (cls_lt ht hx) _ hc ((h.cls x hx h9).symm.trans hy.2)

theorem line_ren (ht : t = 3 ∨ t = 4) {p f : ℕ → ℕ} (h : Ren t p f)
    {a b c : ℕ} (ha : a < 12) (hb : b < 12) (hc : c < 12)
    (hl : ∃ x ∈ members t (p a), ∃ y ∈ members t (p b), ∃ z ∈ members t (p c),
      A x y = true ∧ A x z = true ∧ A y z = true) :
    ∃ x ∈ members t a, ∃ y ∈ members t b, ∃ z ∈ members t c,
      rel A f x y = true ∧ rel A f x z = true ∧ rel A f y z = true := by
  obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3⟩ := hl
  obtain ⟨u, hu, rfl⟩ := h.members ht ha hx
  obtain ⟨v, hv, rfl⟩ := h.members ht hb hy
  obtain ⟨w, hw, rfl⟩ := h.members ht hc hz
  have hx' := (mem_members.mp hu).1.1
  have hy' := (mem_members.mp hv).1.1
  have hz' := (mem_members.mp hw).1.1
  exact ⟨u, hu, v, hv, w, hw, rel_true.mpr ⟨hx', hy', h1⟩, rel_true.mpr ⟨hx', hz', h2⟩,
    rel_true.mpr ⟨hy', hz', h3⟩⟩

theorem hasN_ren (ht : t = 3 ∨ t = 4) {p f : ℕ → ℕ} (h : Ren t p f)
    {x j : ℕ} (hx : x < 60) (hj : j < 12) : hasN t (rel A f) x j = hasN t A (f x) (p j) := by
  rw [Bool.eq_iff_iff]
  unfold hasN
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hy' := mem_members.mp hy
    refine ⟨f y, mem_members.mpr ⟨⟨h.perm.lt y hy'.1.1, h.big y hy'.1.1 hy'.1.2⟩, ?_⟩,
      (rel_true.mp hxy).2.2⟩
    rw [h.cls y hy'.1.1 hy'.1.2, hy'.2]
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨w, hw, rfl⟩ := h.members ht hj hy
    exact ⟨w, hw, rel_true.mpr ⟨hx, (mem_members.mp hw).1.1, hxy⟩⟩

/-- The code of a line after renaming the classes. -/
def lineImg (p : ℕ → ℕ) (n : ℕ) : ℕ × ℕ × ℕ := (p (n / 144), p (n / 12 % 12), p (n % 12))

/-- The triple of classes `q` is the line with code `m`, up to the order. -/
def sameLine (q : ℕ × ℕ × ℕ) (m : ℕ) : Bool :=
  let a := m / 144; let b := m / 12 % 12; let c := m % 12
  q == (a, b, c) || q == (b, a, c) || q == (a, c, b) || q == (b, c, a) || q == (c, a, b) ||
    q == (c, b, a)

theorem LineP.ren (hA : Good A) (ht : t = 3 ∨ t = 4) {p f : ℕ → ℕ} (h : Ren t p f) {n m : ℕ}
    (hn : n < 1728) (hs : sameLine (lineImg p n) m = true) (hm : LineP t A m) :
    LineP t (rel A f) n := by
  refine line_ren ht h (by omega) (by omega) (by omega) ?_
  obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3⟩ := hm
  have h1' := hA.symm x y ▸ h1
  have h2' := hA.symm x z ▸ h2
  have h3' := hA.symm y z ▸ h3
  simp only [sameLine, lineImg, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hs
  rcases hs with ((((⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩) | ⟨e1, e2, e3⟩) | ⟨e1, e2, e3⟩) | ⟨e1, e2, e3⟩) |
    ⟨e1, e2, e3⟩ <;> rw [e1, e2, e3]
  · exact ⟨x, hx, y, hy, z, hz, h1, h2, h3⟩
  · exact ⟨y, hy, x, hx, z, hz, h1', h3, h2⟩
  · exact ⟨x, hx, z, hz, y, hy, h2, h1, h3'⟩
  · exact ⟨y, hy, z, hz, x, hx, h3, h1', h2'⟩
  · exact ⟨z, hz, x, hx, y, hy, h2', h3', h1⟩
  · exact ⟨z, hz, y, hy, x, hx, h3', h2', h1'⟩

theorem MissP.ren {p f : ℕ → ℕ} (h : Ren 3 p f) (h59 : p 9 = 9) {n m : ℕ}
    (hn : n < 144) (h1 : p (n / 12) = m / 12) (h2 : p (n % 12) = m % 12) (hm : MissP 3 A m) :
    MissP 3 (rel A f) n := by
  have ht : 3 = 3 ∨ 3 = 4 := .inl rfl
  obtain ⟨x, hx, h3, h4⟩ := hm
  rw [← h1] at hx
  obtain ⟨u, hu, rfl⟩ := h.members ht (by omega) hx
  have hx' := (mem_members.mp hu).1
  have h5 : f 59 = 59 := by
    have h6 : cls 3 (f 59) = 9 := by rw [h.cls 59 (by omega) (by omega)]; exact h59
    have key : ∀ y < 60, cls 3 y = 9 → y = 59 := by decide
    exact key _ (h.perm.lt 59 (by omega)) h6
  refine ⟨u, hu, rel_true.mpr ⟨hx'.1, by omega, by rw [h5]; exact h3⟩, ?_⟩
  rw [hasN_ren ht h hx'.1 (by omega), h2]
  exact h4

end Star52
