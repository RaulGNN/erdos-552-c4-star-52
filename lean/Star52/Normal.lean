/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Root

/-!
# Renamings by classes and labels, and the normal form
-/

namespace Star52

open Finset

variable {t : ℕ} {A : ℕ → ℕ → Bool}

/-- `p` permutes the classes and respects mates and sizes. -/
structure ClassPerm (t : ℕ) (p : ℕ → ℕ) : Prop where
  zero : p 0 = 0
  grp : ∀ i < 9, 1 ≤ i → 1 ≤ p i ∧ p i ≤ 8 ∧ p (mate t i) = mate t (p i)
  far : ∀ i < 12, 9 ≤ i → 9 ≤ p i ∧ p i < 12
  size : ∀ i < 12, 1 ≤ i → size t (p i) = size t i
  inj : ∀ i < 12, ∀ j < 12, p i = p j → i = j

/-- `s` permutes the numbers below `n`. -/
structure PermN (n : ℕ) (s : ℕ → ℕ) : Prop where
  lt : ∀ i < n, s i < n
  inj : ∀ i < n, ∀ j < n, s i = s j → i = j

theorem PermN.id (n : ℕ) : PermN n id := ⟨fun _ h => h, fun _ _ _ _ h => h⟩

theorem ClassPerm.id (t : ℕ) : ClassPerm t id where
  zero := rfl
  grp _ h h1 := ⟨h1, Nat.le_of_lt_succ h, rfl⟩
  far _ h h1 := ⟨h1, h⟩
  size _ _ _ := rfl
  inj _ _ _ _ h := h

def ren (t : ℕ) (p : ℕ → ℕ) (s : ℕ → ℕ → ℕ) (x : ℕ) : ℕ :=
  if x ≤ 8 then p x else st t (p (cls t x)) + s (cls t x) (lab t x)

theorem ren_spec (ht : t = 3 ∨ t = 4) {p : ℕ → ℕ} {s : ℕ → ℕ → ℕ} (hp : ClassPerm t p)
    (hs : ∀ c < 12, 1 ≤ c → PermN (size t c) (s c)) {x : ℕ} (hx : x < 60) (h9 : 9 ≤ x) :
    ren t p s x < 60 ∧ 9 ≤ ren t p s x ∧ cls t (ren t p s x) = p (cls t x) ∧
      lab t (ren t p s x) = s (cls t x) (lab t x) := by
  have h1 := cls_lt ht hx
  have h2 := cls_pos ht hx h9
  have h3 : ren t p s x = st t (p (cls t x)) + s (cls t x) (lab t x) := by
    unfold ren; rw [ite_eq_right (by omega)]
  have h4 : 1 ≤ p (cls t x) ∧ p (cls t x) < 12 := by
    by_cases h5 : cls t x ≤ 8
    · have := hp.grp _ (by omega) h2; omega
    · have := hp.far _ h1 (by omega); omega
  rw [h3]
  refine slot_inv ht h4.2 h4.1 ?_
  rw [hp.size _ h1 h2]
  exact (hs _ h1 h2).lt _ (slot ht hx h9).1

theorem ren_ren (ht : t = 3 ∨ t = 4) {p : ℕ → ℕ} {s : ℕ → ℕ → ℕ} (hp : ClassPerm t p)
    (hs : ∀ c < 12, 1 ≤ c → PermN (size t c) (s c)) : Ren t p (ren t p s) := by
  have small : ∀ x ≤ 8, ren t p s x = p x := fun x hx => by unfold ren; rw [ite_eq_left hx]
  have p8 : ∀ x ≤ 8, p x ≤ 8 := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, hp.zero]; omega
    · exact (hp.grp x (by omega) (by omega)).2.1
  refine ⟨⟨?_, ?_⟩, small, hp.zero, fun i h1 h8 => hp.grp i (by omega) h1, ?_, ?_, hp.inj⟩
  · intro x hx
    by_cases h8 : x ≤ 8
    · rw [small x h8]; have := p8 x h8; omega
    · exact (ren_spec ht hp hs hx (by omega)).1
  · intro x hx y hy hxy
    by_cases h8 : x ≤ 8 <;> by_cases h8' : y ≤ 8
    · rw [small x h8, small y h8'] at hxy
      exact hp.inj x (by omega) y (by omega) hxy
    · have h1 := (ren_spec ht hp hs hy (by omega)).2.1
      rw [← hxy, small x h8] at h1
      have := p8 x h8; omega
    · have h1 := (ren_spec ht hp hs hx (by omega)).2.1
      rw [hxy, small y h8'] at h1
      have := p8 y h8'; omega
    · obtain ⟨_, _, h1, h2⟩ := ren_spec ht hp hs hx (by omega)
      obtain ⟨_, _, h3, h4⟩ := ren_spec ht hp hs hy (by omega)
      rw [hxy, h3] at h1
      rw [hxy, h4] at h2
      have h5 := hp.inj _ (cls_lt ht hy) _ (cls_lt ht hx) h1
      rw [h5] at h2
      have h6 := (hs _ (cls_lt ht hx) (cls_pos ht hx (by omega))).inj _
        (h5 ▸ (slot ht hy (by omega)).1) _ (slot ht hx (by omega)).1 h2
      rw [← (slot ht hx (by omega)).2, ← (slot ht hy (by omega)).2, h5, h6]
  · exact fun x hx h9 => (ren_spec ht hp hs hx h9).2.1
  · exact fun x hx h9 => (ren_spec ht hp hs hx h9).2.2.1

/-- A partial matching extends to a permutation. -/
theorem extend (n : ℕ) (R : ℕ → ℕ → Prop) (h1 : ∀ i < n, ∀ j < n, ∀ k < n, R i j → R i k → j = k)
    (h2 : ∀ i < n, ∀ j < n, ∀ k < n, R i k → R j k → i = j) :
    ∃ s, PermN n s ∧ ∀ i < n, ∀ j < n, R i j → s i = j := by
  classical
  let S : Finset (Fin n) := univ.filter fun i => ∃ j : Fin n, R i j
  let g : Fin n → ℕ := fun i => if h : ∃ j : Fin n, R i j then (h.choose : ℕ) else 0
  have hg : ∀ i ∈ S, g i < n ∧ R i (g i) := by
    intro i hi
    have h : ∃ j : Fin n, R i j := (mem_filter.mp hi).2
    have : g i = (h.choose : ℕ) := dite_eq_left h
    rw [this]
    exact ⟨h.choose.2, h.choose_spec⟩
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n) (t := range n) (by simp)
    (s := S) (f := g) (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (hg i hi).1) (by
      intro i hi j hj hij
      have h3 := hg i (by simpa using hi)
      have h4 := hg j (by simpa using hj)
      rw [← hij] at h4
      exact Fin.ext (h2 i i.2 j j.2 _ h3.1 h3.2 h4.2))
  refine ⟨fun i => if h : i < n then (e ⟨i, h⟩ : ℕ) else 0, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    simp only [hi, dite_eq_left]
    exact mem_range.mp (e ⟨i, hi⟩).2
  · intro i hi j hj hij
    simp only [hi, hj, dite_eq_left] at hij
    simpa using e.injective (Subtype.ext hij)
  · intro i hi j hj hij
    simp only [hi, dite_eq_left]
    have h3 : (⟨i, hi⟩ : Fin n) ∈ S := mem_filter.mpr ⟨mem_univ _, ⟨j, hj⟩, hij⟩
    rw [he _ h3]
    exact h1 i hi _ (hg _ h3).1 j hj (hg _ h3).2 hij

/-- Bring the neighbours of a far vertex to the label 0. -/
theorem to_zero (hA : Good A) (hL : Lay t A) (ht : t = 3 ∨ t = 4) {e : ℕ} (he : e < 60)
    (hc : 9 ≤ cls t e) : ∃ f, Ren t id f ∧
      ∀ x < 60, 9 ≤ x → cls t x ≤ 8 → rel A f x e = true → lab t x = 0 := by
  have he9 : 9 ≤ e := by
    by_contra h
    unfold cls at hc
    rw [ite_eq_left (by omega)] at hc
    omega
  have h1 : ∀ c, ∃ s, PermN (size t c) s ∧ (9 ≤ c → s = id) ∧
      ∀ l < size t c, 1 ≤ c → c ≤ 8 → A (st t c + l) e = true → s 0 = l := by
    intro c
    by_cases h : 1 ≤ c ∧ c ≤ 8 ∧ ∃ l < size t c, A (st t c + l) e = true
    · obtain ⟨h1, h8, l, hl, h2⟩ := h
      obtain ⟨s, s1, s2⟩ := extend (size t c) (fun i j => i = 0 ∧ j = l)
        (fun i _ j _ k _ h3 h4 => h3.2.trans h4.2.symm) (fun i _ j _ k _ h3 h4 => h3.1.trans h4.1.symm)
      refine ⟨s, s1, fun h => by omega, fun m hm _ _ h3 => ?_⟩
      have a1 := slot_inv ht (by omega) h1 hl
      have a2 := slot_inv ht (by omega) h1 hm
      have h4 := class_uniq hA hL ht he9 (mem_members.mpr ⟨⟨a1.1, a1.2.1⟩, a1.2.2.1⟩)
        (mem_members.mpr ⟨⟨a2.1, a2.2.1⟩, a2.2.2.1⟩) h2 h3
      rw [s2 0 (by omega) l hl ⟨rfl, rfl⟩]
      omega
    · exact ⟨id, PermN.id _, fun _ => rfl, fun l hl h1 h8 h2 => absurd ⟨h1, h8, l, hl, h2⟩ h⟩
  choose s s1 s2 s3 using h1
  have hr := ren_ren ht (ClassPerm.id t) (s := s) fun c _ _ => s1 c
  refine ⟨_, hr, fun x hx h9 h8 h => ?_⟩
  rw [rel_eq hx he] at h
  have hfe : ren t id s e = e := by
    unfold ren
    rw [ite_eq_right (by omega), s2 _ hc]
    exact (slot ht he he9).2
  rw [hfe] at h
  have h2 : ren t id s x = st t (cls t x) + s (cls t x) (lab t x) := by
    unfold ren; rw [ite_eq_right (by omega)]; rfl
  rw [h2] at h
  have h5 := (slot ht hx h9).1
  have h3 := s3 _ _ ((s1 _).lt _ h5) (cls_pos ht hx h9) h8 h
  exact ((s1 _).inj 0 (by omega) _ h5 h3).symm

/-- A vertex outside has at most one neighbour in each class. -/
theorem one_nbr (hA : Good A) (hL : Lay t A) (ht : t = 3 ∨ t = 4) {c e l m : ℕ} (hc : c < 12)
    (h1 : 1 ≤ c) (he : 9 ≤ e) (hl : l < size t c) (hm : m < size t c)
    (h2 : A (st t c + l) e = true) (h3 : A (st t c + m) e = true) : l = m := by
  have a1 := slot_inv ht hc h1 hl
  have a2 := slot_inv ht hc h1 hm
  have h4 := class_uniq hA hL ht he (mem_members.mpr ⟨⟨a1.1, a1.2.1⟩, a1.2.2.1⟩)
    (mem_members.mpr ⟨⟨a2.1, a2.2.1⟩, a2.2.2.1⟩) h2 h3
  omega

/-- The labels of a class can be chosen to agree with a given labelling of another class. -/
theorem align (hA : Good A) (hL : Lay t A) (ht : t = 3 ∨ t = 4) {a b : ℕ} (ha : 1 ≤ a) (ha8 : a ≤ 8)
    (hb : 1 ≤ b) (hb8 : b ≤ 8) (h6 : size t a ≤ size t b) {r : ℕ → ℕ} (hr : PermN (size t a) r) :
    ∃ s, PermN (size t b) s ∧ ∀ i < size t a, ∀ j < size t b,
      A (st t a + r i) (st t b + s j) = true → i = j := by
  obtain ⟨s, s1, s2⟩ := extend (size t b)
    (fun i j => i < size t a ∧ A (st t a + r i) (st t b + j) = true)
    (fun i _ j hj k hk h1 h2 => by
      have a1 := slot_inv ht (by omega) ha (hr.lt i h1.1)
      refine one_nbr hA hL ht (by omega) hb a1.2.1 hj hk (e := st t a + r i) ?_ ?_
      · rw [hA.symm]; exact h1.2
      · rw [hA.symm]; exact h2.2)
    (fun i _ j _ k hk h1 h2 => by
      have a1 := slot_inv ht (by omega) hb hk
      exact hr.inj i h1.1 j h2.1 (one_nbr hA hL ht (by omega) ha a1.2.1 (hr.lt i h1.1) (hr.lt j h2.1)
        h1.2 h2.2))
  refine ⟨s, s1, fun i hi j hj h => ?_⟩
  exact s1.inj i (by omega) j hj (s2 i (by omega) _ (s1.lt j hj) ⟨hi, h⟩)

/-- The labels of `B_1` can be chosen so that the pairs are `01`, `23`, `45`. -/
theorem pairs_one (hA : Good A) (hL : Lay t A) (ht : t = 3 ∨ t = 4)
    (hpt : ∀ x < 60, 9 ≤ x → cls t x ≤ 2 * t → hasN t A x (cls t x) = true) :
    ∃ r, PermN 6 r ∧ ∀ i < 6, ∀ j < 6, i ≠ j → A (9 + r i) (9 + r j) = (i / 2 == j / 2) := by
  have hs : size t 1 = 6 := by rcases ht with rfl | rfl <;> decide
  have hst : st t 1 = 9 := by rcases ht with rfl | rfl <;> decide
  have h1 : ∀ i < 6, ∃ j < 6, A (9 + i) (9 + j) = true := by
    intro i hi
    have a1 := slot_inv ht (c := 1) (by omega) (by omega) (hs ▸ hi)
    rw [hst] at a1
    have h2 := hpt (9 + i) a1.1 a1.2.1 (by rw [a1.2.2.1]; omega)
    rw [a1.2.2.1] at h2
    obtain ⟨y, hy, h3⟩ := List.any_eq_true.mp h2
    rw [mem_members] at hy
    have a2 := slot ht hy.1.1 hy.1.2
    rw [hy.2, hs, hst] at a2
    exact ⟨lab t y, a2.1, by rw [a2.2]; exact h3⟩
  have h1' : ∀ i, ∃ j, i < 6 → j < 6 ∧ A (9 + i) (9 + j) = true := by
    intro i
    by_cases hi : i < 6
    · obtain ⟨j, hj⟩ := h1 i hi; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using h1'
  have uniq : ∀ i < 6, ∀ j < 6, ∀ k < 6, A (9 + i) (9 + j) = true → A (9 + i) (9 + k) = true →
      j = k := by
    intro i hi j hj k hk h2 h3
    refine one_nbr hA hL ht (c := 1) (e := 9 + i) (by omega) (by omega) (by omega) (hs ▸ hj) (hs ▸ hk)
      ?_ ?_
    · rw [hst, hA.symm]; exact h2
    · rw [hst, hA.symm]; exact h3
  have hff : ∀ i < 6, f (f i) = i := by
    intro i hi
    have h2 := hf i hi
    have h3 := hf (f i) h2.1
    exact uniq (f i) h2.1 _ h3.1 i hi h3.2 (by rw [hA.symm]; exact h2.2)
  obtain ⟨k, hk, g, g1, g2, g3⟩ := enum_pairs f 6 (range 6) (by simp) (by
    intro i hi
    rw [mem_range] at hi ⊢
    refine ⟨(hf i hi).1, fun h => ?_, hff i hi⟩
    have := (hf i hi).2
    rw [h, hA.irr] at this
    cases this)
  obtain rfl : k = 3 := by omega
  have g1' : ∀ i < 6, g i < 6 := fun i hi => mem_range.mp (g1 i hi)
  refine ⟨g, ⟨g1', g2⟩, ?_⟩
  have key : ∀ i < 6, ∀ j < 6, i ≠ j → i / 2 = j / 2 → f (g i) = g j := by
    intro i hi j hj hij h2
    by_cases ho : i % 2 = 0
    · have := g3 (i / 2) (by omega)
      rwa [show 2 * (i / 2) = i by omega, show i + 1 = j by omega] at this
    · have := g3 (j / 2) (by omega)
      rw [show 2 * (j / 2) = j by omega, show j + 1 = i by omega] at this
      rw [← this]; exact hff _ (g1' j hj)
  intro i hi j hj hij
  by_cases h2 : i / 2 = j / 2
  · rw [← key i hi j hj hij h2, (hf _ (g1' i hi)).2]; simpa using h2
  · have h3 : A (9 + g i) (9 + g j) = false := by
      by_contra h3
      have h4 := uniq _ (g1' i hi) _ (g1' j hj) _ (hf _ (g1' i hi)).1 (by simpa using h3)
        (hf _ (g1' i hi)).2
      let j' := if i % 2 = 0 then i + 1 else i - 1
      have h5 : j' < 6 ∧ i ≠ j' ∧ i / 2 = j' / 2 := by simp only [j']; split_ifs <;> omega
      rw [key i hi j' h5.1 h5.2.1 h5.2.2] at h4
      have := g2 j hj j' h5.1 h4
      omega
    rw [h3]; symm; simpa using h2

/-- The normal form, starting from labels of `B_1` in which the pairs are `01`, `23`, `45`. -/
theorem normal (hA : Good A) (hL : Lay t A) (ht : t = 3 ∨ t = 4) {r : ℕ → ℕ} (hr : PermN 6 r)
    (h2 : ∀ i < 6, ∀ j < 6, i ≠ j → A (9 + r i) (9 + r j) = (i / 2 == j / 2)) :
    ∃ f, Ren t id f ∧ NF t (rel A f) ∧ (∀ i < 6, f (9 + i) = 9 + r i) ∧
      ∀ x < 60, 9 ≤ cls t x → f x = x := by
  have hs : ∀ a ≤ 6, 1 ≤ a → size t a = 6 := fun a h h' => by
    rw [size_grp ht h' (by omega), ite_eq_left (by omega)]
  have hs' : ∀ a ≤ 8, 1 ≤ a → 6 ≤ size t a := fun a h h' => by
    rw [size_grp ht h' h]; split_ifs <;> omega
  have hst : st t 1 = 9 := by rcases ht with rfl | rfl <;> decide
  have hr1 : PermN (size t 1) r := by rw [hs 1 (by omega) (by omega)]; exact hr
  have h3 : ∀ b, ∃ s, PermN (size t b) s ∧ (1 ≤ b → b ≤ 8 → ∀ i < size t 1, ∀ j < size t b,
      A (st t 1 + r i) (st t b + s j) = true → i = j) := by
    intro b
    by_cases hb : 1 ≤ b ∧ b ≤ 8
    · obtain ⟨s, s1, s2⟩ := align hA hL ht (a := 1) (by omega) (by omega) hb.1 hb.2
        (by rw [hs 1 (by omega) (by omega)]; exact hs' b hb.2 hb.1) hr1
      exact ⟨s, s1, fun _ _ => s2⟩
    · exact ⟨id, PermN.id _, fun h h' => absurd ⟨h, h'⟩ hb⟩
  choose s s1 s2 using h3
  obtain ⟨q, q1, q2⟩ := align hA hL ht (a := 3) (b := 2) (by omega) (by omega) (by omega) (by omega)
    (by rw [hs 3 (by omega) (by omega), hs 2 (by omega) (by omega)]) (s1 3)
  let σ : ℕ → ℕ → ℕ := fun c => if c = 1 then r else if c = 2 then q else if c ≤ 8 then s c else id
  have hσ : ∀ c < 12, 1 ≤ c → PermN (size t c) (σ c) := by
    intro c _ _
    simp only [σ]
    split_ifs with h4 h5
    · rw [h4]; exact hr1
    · rw [h5]; exact q1
    · exact s1 c
    · exact PermN.id _
  have hR := ren_ren ht (ClassPerm.id t) hσ
  have hf : ∀ x, 9 ≤ x → ren t id σ x = st t (cls t x) + σ (cls t x) (lab t x) := by
    intro x hx; unfold ren; rw [ite_eq_right (by omega)]; rfl
  refine ⟨_, hR, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hx9 hy9 b hk
    rw [rel_eq hx hy, hf x hx9, hf y hy9]
    have ax := slot ht hx hx9
    have ay := slot ht hy hy9
    generalize cls t x = a at *
    generalize cls t y = c at *
    generalize lab t x = p at *
    generalize lab t y = q' at *
    unfold nfKnown at hk
    split_ifs at hk with h4 h5
    · obtain ⟨rfl, rfl⟩ := h4
      rw [hs 1 (by omega) (by omega)] at ax ay
      simp only [Option.some.injEq] at hk
      simp only [σ, ite_eq_left, hst]
      rw [h2 p ax.1 q' ay.1 (by omega), hk]
    · simp only [Option.some.injEq] at hk
      rw [← hk]
      by_contra h6
      rw [Bool.not_eq_false] at h6
      obtain ⟨h5, hne⟩ := h5
      rcases h5 with ⟨rfl, h5⟩ | ⟨rfl, h5⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have : σ c = s c := by
          simp only [σ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [this] at h6
        exact hne (s2 c (by omega) (by omega) p ax.1 q' ay.1 h6)
      · have : σ a = s a := by
          simp only [σ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [this, hA.symm] at h6
        exact hne (s2 a (by omega) (by omega) q' ay.1 p ax.1 h6).symm
      · rw [hA.symm] at h6
        exact hne (q2 q' ay.1 p ax.1 h6).symm
      · exact hne (q2 p ax.1 q' ay.1 h6)
  · intro i hi
    have a1 := slot_inv ht (c := 1) (l := i) (by omega) (by omega)
      (by rw [hs 1 (by omega) (by omega)]; exact hi)
    rw [hst] at a1
    rw [hf _ (by omega), a1.2.2.1, a1.2.2.2, hst]
    rfl
  · intro x hx hc
    have h9 : 9 ≤ x := by
      by_contra h
      unfold cls at hc
      rw [ite_eq_left (by omega)] at hc
      omega
    rw [hf x h9]
    have : σ (cls t x) = id := by
      simp only [σ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]
    exact (slot ht hx h9).2

end Star52
