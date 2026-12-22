/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Graph

/-!
# A graph with the assumptions of a case satisfies the formula of the case
-/

namespace Star52

open Finset

/-! ## Meaning of the variables -/

def hasN (t : ℕ) (A : ℕ → ℕ → Bool) (x j : ℕ) : Bool := (members t j).any fun y => A x y

/-- The line with code `n` exists. -/
def LineP (t : ℕ) (A : ℕ → ℕ → Bool) (n : ℕ) : Prop :=
  ∃ x ∈ members t (n / 144), ∃ y ∈ members t (n / 12 % 12), ∃ z ∈ members t (n % 12),
    A x y = true ∧ A x z = true ∧ A y z = true

/-- The miss with code `n` occurs. -/
def MissP (t : ℕ) (A : ℕ → ℕ → Bool) (n : ℕ) : Prop :=
  ∃ x ∈ members t (n / 12), A x 59 = true ∧ hasN t A x (n % 12) = false

open Classical in
noncomputable def asg (t : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ) : Bool :=
  if v < 3600 then A (v / 60) (v % 60)
  else if v < 4320 then hasN t A ((v - 3600) / 12) ((v - 3600) % 12)
  else if v < 6048 then decide (LineP t A (v - 4320))
  else if v < 6192 then decide (MissP t A (v - 6048))
  else A ((v - 6192) / 3600) ((v - 6192) / 60 % 60) && A ((v - 6192) / 3600) ((v - 6192) % 60) &&
    A ((v - 6192) / 60 % 60) ((v - 6192) % 60)

theorem lit_pos (τ : ℕ → Bool) (v : ℕ) : litTrue τ (pos v) = τ v := by
  unfold litTrue pos
  rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem lit_nega (τ : ℕ → Bool) (v : ℕ) : litTrue τ (nega v) = !τ v := by
  unfold litTrue nega
  rw [ite_eq_right (by omega)]
  congr 2
  omega

variable {t : ℕ} {A : ℕ → ℕ → Bool}

theorem asg_E (hA : Good A) {x y : ℕ} (hx : x < 60) (hy : y < 60) : asg t A (vE x y) = A x y := by
  have key : ∀ a < 60, ∀ b < 60, asg t A (60 * a + b) = A a b := by
    intro a ha b hb
    unfold asg
    rw [ite_eq_left (by omega), show (60 * a + b) / 60 = a by omega, show (60 * a + b) % 60 = b by omega]
  unfold vE
  by_cases h : x < y
  · rw [ite_eq_left h, key x hx y hy]
  · rw [ite_eq_right h, key y hy x hx, hA.symm]

theorem asg_H {x j : ℕ} (hx : x < 60) (hj : j < 12) : asg t A (vH x j) = hasN t A x j := by
  unfold vH asg
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (3600 + 12 * x + j - 3600) / 12 = x by omega,
    show (3600 + 12 * x + j - 3600) % 12 = j by omega]

theorem asg_L {n : ℕ} (hn : n < 1728) : asg t A (vL n) = true ↔ LineP t A n := by
  unfold vL asg
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 4320 + n - 4320 = n by omega]
  simp

theorem asg_M {n : ℕ} (hn : n < 144) : asg t A (vM n) = true ↔ MissP t A n := by
  unfold vM asg
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 6048 + n - 6048 = n by omega]
  simp

theorem asg_T {x y z : ℕ} (hy : y < 60) (hz : z < 60) :
    asg t A (vT x y z) = (A x y && A x z && A y z) := by
  unfold vT asg
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show (6192 + 3600 * x + 60 * y + z - 6192) / 3600 = x by omega,
    show (6192 + 3600 * x + 60 * y + z - 6192) / 60 % 60 = y by omega,
    show (6192 + 3600 * x + 60 * y + z - 6192) % 60 = z by omega]

/-! ## Lists -/

theorem mem_verts {x : ℕ} : x ∈ verts ↔ x < 60 := by simp [verts]

theorem mem_outer {x : ℕ} : x ∈ outer ↔ x < 60 ∧ 9 ≤ x := by simp [outer, mem_verts]

theorem mem_members {x c : ℕ} : x ∈ members t c ↔ (x < 60 ∧ 9 ≤ x) ∧ cls t x = c := by
  simp [members, mem_outer]

theorem mem_far {x : ℕ} : x ∈ far t ↔ (x < 60 ∧ 9 ≤ x) ∧ 9 ≤ cls t x := by
  simp [far, mem_outer]

theorem mem_pairs : ∀ {l : List ℕ} {a b : ℕ}, l.Pairwise (· < ·) → (a, b) ∈ pairs l →
    a ∈ l ∧ b ∈ l ∧ a < b
  | [], _, _, _, h => by simp [pairs] at h
  | c :: l, a, b, hl, h => by
    rw [List.pairwise_cons] at hl
    simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨d, hd, rfl, rfl⟩ | h
    · exact ⟨by simp, by simp [hd], hl.1 d hd⟩
    · obtain ⟨h1, h2, h3⟩ := mem_pairs hl.2 h
      exact ⟨by simp [h1], by simp [h2], h3⟩

theorem verts_sorted : verts.Pairwise (· < ·) := List.pairwise_lt_range

theorem outer_sorted : outer.Pairwise (· < ·) := verts_sorted.filter _

theorem mem_choose : ∀ {k : ℕ} {l s : List ℕ}, s ∈ choose k l → s.length = k ∧ s.Sublist l
  | 0, _, _, h => by
    simp only [choose, List.mem_singleton] at h
    subst h
    simp
  | _ + 1, [], _, h => by simp [choose] at h
  | k + 1, a :: l, s, h => by
    simp only [choose, List.mem_append, List.mem_map] at h
    rcases h with ⟨r, hr, rfl⟩ | h
    · obtain ⟨h1, h2⟩ := mem_choose hr
      exact ⟨by simp [h1], h2.cons_cons a⟩
    · obtain ⟨h1, h2⟩ := mem_choose h
      exact ⟨h1, h2.cons a⟩

theorem exactly_true {τ : ℕ → Bool} {m : ℕ} {vs : List ℕ} (h : vs.countP τ = m) :
    ∀ c ∈ exactly m vs, clauseTrue τ c := by
  intro c hc
  simp only [exactly, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · obtain ⟨h1, h2⟩ := mem_choose hs
    by_contra hn
    have h3 : ∀ v ∈ s, (fun v => !τ v) v = true := by
      intro v hv
      by_contra hv'
      exact hn ⟨pos v, List.mem_map_of_mem hv, by rw [lit_pos]; simpa using hv'⟩
    have h4 := List.countP_eq_length.mpr h3
    have h5 := h2.countP_le (p := fun v => !τ v)
    have h6 := List.length_eq_countP_add_countP τ (l := vs)
    simp only [Bool.not_eq_true, ← Bool.not_eq_true'] at h6
    have h7 : vs.countP (fun a => decide ((!τ a) = true)) = vs.countP (fun v => !τ v) := by
      congr 1
    omega
  · obtain ⟨h1, h2⟩ := mem_choose hs
    by_contra hn
    have h3 : ∀ v ∈ s, τ v = true := by
      intro v hv
      by_contra hv'
      exact hn ⟨nega v, List.mem_map_of_mem hv, by rw [lit_nega]; simpa using hv'⟩
    have h4 := List.countP_eq_length.mpr h3
    have h5 := h2.countP_le (p := τ)
    omega

theorem countP_le_one {p : ℕ → Bool} : ∀ {l : List ℕ}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) →
    l.countP p = if l.any p then 1 else 0
  | [], _, _ => by simp
  | a :: l, hl, h => by
    rw [List.nodup_cons] at hl
    have ih := countP_le_one hl.2 fun x hx y hy => h x (by simp [hx]) y (by simp [hy])
    rw [List.countP_cons, ih, List.any_cons]
    cases ha : p a
    · simp
    · have : l.any p = false := by
        rw [List.any_eq_false]
        intro b hb hpb
        exact hl.1 (h a (by simp) b (by simp [hb]) ha hpb ▸ hb)
      simp [this]

/-! ## Facts on the classes -/

theorem cls_lt (ht : t = 3 ∨ t = 4) {x : ℕ} (hx : x < 60) : cls t x < 12 := by
  rcases ht with rfl | rfl <;> · revert x; decide

theorem cls_pos (ht : t = 3 ∨ t = 4) {x : ℕ} (hx : x < 60) (h9 : 9 ≤ x) : 1 ≤ cls t x := by
  rcases ht with rfl | rfl <;> · revert x; decide

theorem far_one (ht : t = 3 ∨ t = 4) {c x y : ℕ} (hc : 9 ≤ c) (hx : x ∈ members t c)
    (hy : y ∈ members t c) : x = y := by
  rw [mem_members] at hx hy
  have key : ∀ x < 60, ∀ y < 60, 9 ≤ cls t x → cls t x = cls t y → x = y := by
    rcases ht with rfl | rfl <;> decide
  exact key x hx.1.1 y hy.1.1 (by omega) (by omega)

/-- The edges at `1, …, 8`. -/
theorem nbr_iff (hL : Lay t A) {i x : ℕ} (hi : 1 ≤ i) (hi8 : i ≤ 8) (hx : x < 60)
    (h9 : 9 ≤ x) : A i x = (cls t x == i) := by
  refine hL i (by omega) x hx _ hi8 ?_
  have h1 : i ≠ x := by omega
  have h2 : i ≠ 0 := by omega
  have h3 : x ≠ 0 := by omega
  have h4 : (x == mate t i) = false := by
    have : mate t i ≤ 9 - 1 + 1 := by unfold mate; split_ifs <;> omega
    have h5 : mate t i ≠ x := by unfold mate; split_ifs <;> omega
    simpa using h5.symm
  simp [known, h1, h2, h3, hi8, h4]

theorem root_iff (hL : Lay t A) {x : ℕ} (hx : x < 60) (h9 : 9 ≤ x) : A 0 x = false := by
  refine hL 0 (by omega) x hx _ (by omega) ?_
  have h1 : 0 ≠ x := by omega
  have h2 : ¬ x ≤ 8 := by omega
  simp [known, h1, h2]

/-- A vertex has at most one neighbour in a class. -/
theorem class_uniq (hA : Good A) (hL : Lay t A) (ht : t = 3 ∨ t = 4) {c e x y : ℕ}
    (he : 9 ≤ e) (hx : x ∈ members t c) (hy : y ∈ members t c) (h1 : A x e = true)
    (h2 : A y e = true) : x = y := by
  by_cases hc : 9 ≤ c
  · exact far_one ht hc hx hy
  · rw [mem_members] at hx hy
    have hc1 : 1 ≤ c := hx.2 ▸ cls_pos ht hx.1.1 hx.1.2
    refine hA.uniq (u := c) (x := e) (by omega) ?_ (hA.symm e x ▸ h1) ?_ (hA.symm e y ▸ h2)
    · rw [nbr_iff hL hc1 (by omega) hx.1.1 hx.1.2]; simp [hx.2]
    · rw [nbr_iff hL hc1 (by omega) hy.1.1 hy.1.2]; simp [hy.2]

theorem split_range (ht : t = 3 ∨ t = 4) : List.range 60 = List.range 9 ++
    (groups.flatMap fun j => members t j) ++ far t := by
  rcases ht with rfl | rfl <;> decide

theorem count_groups {p : ℕ → Bool} {f : ℕ → List ℕ} {q : ℕ → Bool} : ∀ l : List ℕ,
    (∀ j ∈ l, (f j).countP p = if q j then 1 else 0) → (l.flatMap f).countP p = l.countP q
  | [], _ => by simp
  | j :: l, h => by
    rw [List.flatMap_cons, List.countP_append, h j (by simp),
      count_groups l fun i hi => h i (by simp [hi]), List.countP_cons]
    cases q j <;> simp [Nat.add_comm]

/-- The degree of a vertex, counted by groups. -/
theorem degree_count (hA : Good A) (hL : Lay t A) (ht : t = 3 ∨ t = 4) {x : ℕ} (hx : x < 60)
    (h9 : 9 ≤ x) : groups.countP (hasN t A x) + (far t).countP (A x ·) =
      if cls t x ≤ 8 then 7 else 8 := by
  have h1 : (List.range 60).countP (A x ·) = 8 := by
    rw [← hA.deg x hx, Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter]
    simp [Finset.range, Multiset.range, Multiset.coe_countP]
  rw [split_range ht, List.countP_append, List.countP_append, count_groups (q := hasN t A x)] at h1
  · have h2 : (List.range 9).countP (A x ·) = (List.range 9).countP fun y => y != 0 && cls t x == y := by
      refine List.countP_congr fun y hy => ?_
      rw [List.mem_range] at hy
      rw [hA.symm x y]
      by_cases h0 : y = 0
      · subst h0; simp [root_iff hL hx h9]
      · rw [nbr_iff hL (by omega) (by omega) hx h9]; simp [h0]
    have h3 : (List.range 9).countP (fun y => y != 0 && cls t x == y) =
        if cls t x ≤ 8 then 1 else 0 := by
      have h4 := cls_lt ht hx
      have h5 := cls_pos ht hx h9
      generalize cls t x = c at h4 h5 ⊢
      interval_cases c <;> decide
    rw [h2, h3] at h1
    split_ifs at h1 ⊢ <;> omega
  · intro j _
    refine countP_le_one ((List.nodup_range.filter _).filter _) fun a ha b hb h2 h3 => ?_
    exact class_uniq hA hL ht h9 ha hb (hA.symm a x ▸ h2) (hA.symm b x ▸ h3)

/-! ## The formula -/

theorem true_of_pos {τ : ℕ → Bool} {c : List ℕ} {v : ℕ} (h : pos v ∈ c) (hv : τ v = true) :
    clauseTrue τ c := ⟨_, h, by rw [lit_pos, hv]⟩

theorem true_of_nega {τ : ℕ → Bool} {c : List ℕ} {v : ℕ} (h : nega v ∈ c) (hv : τ v = false) :
    clauseTrue τ c := ⟨_, h, by rw [lit_nega, hv]; rfl⟩

/-- The assumptions of a case. -/
structure Case.Holds (c : Case) (A : ℕ → ℕ → Bool) : Prop where
  good : Good A
  lay : Lay c.t A
  ht : c.t = 3 ∨ c.t = 4
  nf : c.nf = true → NF c.t A
  pt : c.pt = true → ∀ x < 60, 9 ≤ x → cls c.t x ≤ 2 * c.t → hasN c.t A x (cls c.t x) = true
  tri : c.t = 4 → Tri A
  lines : ∀ n ∈ c.lines, LineP c.t A n
  miss : ∀ n ∈ c.miss, MissP c.t A n
  edges : ∀ p ∈ c.edges, A p.1 p.2 = true
  nonedges : ∀ p ∈ c.nonedges, A p.1 p.2 = false
  at0 : ∀ e ∈ c.at0, ∀ x < 60, 9 ≤ x → cls c.t x ≤ 8 → A x e = true → lab c.t x = 0
  noLines : ∀ l ∈ c.noLines, ¬ ∀ n ∈ l, LineP c.t A n
  noMiss : ∀ l ∈ c.noMiss, ¬ ∀ n ∈ l, MissP c.t A n

/-- The codes and the vertices of a case are in the right range. -/
def Case.wf (c : Case) : Bool :=
  c.lines.all (fun n => 9 ≤ n % 12 && n < 1728) && c.miss.all (fun n => n < 144) &&
  (c.edges ++ c.nonedges).all (fun p => p.1 < 60 && p.2 < 60) && c.at0.all (fun e => 9 ≤ e && e < 60) &&
  c.noLines.all (·.all fun n => 9 ≤ n % 12 && n < 1728) && c.noMiss.all (·.all fun n => n < 144) &&
  (c.t == 3 || c.miss.isEmpty)

theorem notAll_true (hA : Good A) (hL : Lay t A) {nf : Bool} (hN : nf = true → NF t A)
    {ps : List (ℕ × ℕ)} (hps : ∀ p ∈ ps, p.1 < 60 ∧ p.2 < 60) (h : ∃ p ∈ ps, A p.1 p.2 = false) :
    ∀ c ∈ notAll t nf ps, clauseTrue (asg t A) c := by
  intro c hc
  unfold notAll at hc
  split_ifs at hc
  · simp at hc
  · rw [List.mem_singleton] at hc
    subst hc
    obtain ⟨p, hp, hpA⟩ := h
    refine true_of_nega (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩)
      ((asg_E hA (hps p hp).1 (hps p hp).2).trans hpA)
    rw [bne_iff_ne]
    intro h1
    rw [known_true hA hL hN (hps p hp).1 (hps p hp).2 h1] at hpA
    cases hpA

theorem fourCycles_true (hA : Good A) (hL : Lay t A) {nf : Bool} (hN : nf = true → NF t A)
    (cyc : List ℕ) : Sat (asg t A) (fourCycles t nf cyc) := by
  intro c hc
  simp only [fourCycles, List.mem_flatMap, Prod.exists] at hc
  obtain ⟨x, y, hxy, z, w, hzw, hc⟩ := hc
  obtain ⟨hx, hy, hlt⟩ := mem_pairs verts_sorted hxy
  obtain ⟨hz, hw, hlt'⟩ := mem_pairs (verts_sorted.filter _) hzw
  rw [List.mem_filter, mem_verts] at hz hw
  rw [mem_verts] at hx hy
  split_ifs at hc
  · refine notAll_true hA hL hN (by simp [hx, hy, hz.1, hw.1]) ?_ c hc
    by_contra hn
    push Not at hn
    simp only [Bool.not_eq_false] at hn
    have h1 := hn (x, z) (by simp)
    have h2 := hn (z, y) (by simp)
    have h3 := hn (y, w) (by simp)
    have h4 := hn (w, x) (by simp)
    rcases hA.c4 x y z w h1 h2 h3 h4 with h | h <;> omega
  · simp at hc

theorem fixedPairs_true (hA : Good A) (hL : Lay t A) {nf : Bool} (hN : nf = true → NF t A) :
    Sat (asg t A) (fixedPairs t nf) := by
  intro c hc
  simp only [fixedPairs, List.mem_append, List.mem_map, List.mem_flatMap, Prod.exists] at hc
  rcases hc with ⟨x, hx, rfl⟩ | ⟨x, y, hxy, hc⟩
  · rw [mem_outer] at hx
    exact true_of_nega (by simp) ((asg_E hA hx.1 hx.1).trans (hA.irr x))
  · obtain ⟨hx, hy, _⟩ := mem_pairs outer_sorted hxy
    rw [mem_outer] at hx hy
    split at hc
    · rename_i h
      rw [List.mem_singleton] at hc
      subst hc
      exact true_of_pos (by simp) ((asg_E hA hx.1 hy.1).trans (known_true hA hL hN hx.1 hy.1 h))
    · rename_i h
      rw [List.mem_singleton] at hc
      subst hc
      exact true_of_nega (by simp) ((asg_E hA hx.1 hy.1).trans (known_true hA hL hN hx.1 hy.1 h))
    · simp at hc

theorem hasNbr_true (hA : Good A) (deg : List ℕ) : Sat (asg t A) (hasNbr t deg) := by
  intro c hc
  simp only [hasNbr, List.mem_flatMap, List.mem_filter, List.mem_cons, List.mem_map] at hc
  obtain ⟨x, ⟨hx, _⟩, j, hj, hc⟩ := hc
  rw [mem_outer] at hx
  have hj8 : j < 12 := by
    simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  rcases hc with rfl | ⟨y, hy, rfl⟩
  · by_cases h : hasN t A x j = true
    · obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp h
      refine true_of_pos (List.mem_cons_of_mem _ (List.mem_map_of_mem hy)) ?_
      rw [asg_E hA hx.1 (mem_members.mp hy).1.1, hxy]
    · exact true_of_nega List.mem_cons_self ((asg_H hx.1 hj8).trans (by simpa using h))
  · by_cases h : A x y = true
    · refine true_of_pos (v := vH x j) (by simp) ((asg_H hx.1 hj8).trans ?_)
      exact List.any_eq_true.mpr ⟨y, hy, h⟩
    · exact true_of_nega (v := vE x y) (by simp)
        ((asg_E hA hx.1 (mem_members.mp hy).1.1).trans (by simpa using h))

theorem degrees_true (hA : Good A) (hL : Lay t A) (ht : t = 3 ∨ t = 4) (deg : List ℕ) :
    Sat (asg t A) (degrees t deg) := by
  intro c hc
  simp only [degrees, List.mem_flatMap, List.mem_filter] at hc
  obtain ⟨x, ⟨hx, _⟩, hc⟩ := hc
  rw [mem_outer] at hx
  refine exactly_true ?_ c hc
  rw [← degree_count hA hL ht hx.1 hx.2, List.countP_append, List.countP_map, List.countP_map]
  congr 1
  · refine List.countP_congr fun j hj => ?_
    have hj8 : j < 12 := by
      simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hj
      omega
    simp [asg_H hx.1 hj8]
  · refine List.countP_congr fun y hy => ?_
    simp [asg_E hA hx.1 (mem_far.mp hy).1.1]

theorem triangles_true (hA : Good A) (hL : Lay t A) {nf : Bool}
    (hN : nf = true → NF t A) (hT : Tri A) (deg : List ℕ) :
    Sat (asg t A) (triangles t nf deg) := by
  intro c hc
  simp only [triangles, List.mem_flatMap, List.mem_filter, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hc
  obtain ⟨x, ⟨hx, _⟩, y, ⟨hy, hxy⟩, hc⟩ := hc
  have hx' : x < 60 ∧ 9 ≤ x := by
    rcases hx with hx | hx
    · exact (mem_members.mp hx).1
    · exact (mem_far.mp hx).1
  rw [mem_outer] at hy
  rw [Bool.and_eq_true, bne_iff_ne] at hxy
  rcases hc with rfl | ⟨z, ⟨hz, _⟩, hc⟩
  · by_cases h : A x y = true
    · obtain ⟨z, h1, h2⟩ := hT x y h
      have hz := (hA.lt _ _ h1).2
      have h9 : 9 ≤ z := by
        by_contra h9
        by_cases h0 : z = 0
        · subst h0
          rw [hA.symm, root_iff hL hx'.1 hx'.2] at h1
          cases h1
        · rw [hA.symm, nbr_iff hL (by omega) (by omega) hx'.1 hx'.2] at h1
          rw [hA.symm, nbr_iff hL (by omega) (by omega) hy.1 hy.2] at h2
          exact hxy.1 ((beq_iff_eq.mp h2).trans (beq_iff_eq.mp h1).symm)
      refine true_of_pos (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, List.mem_filter.mpr
        ⟨mem_outer.mpr ⟨hz, h9⟩, ?_⟩, rfl⟩)) (by rw [asg_T hy.1 hz, h, h1, h2]; rfl)
      rw [Bool.and_eq_true, bne_iff_ne, bne_iff_ne]
      constructor
      · intro hk
        rw [known_true hA hL hN hx'.1 hz hk] at h1
        cases h1
      · intro hk
        rw [known_true hA hL hN hy.1 hz hk] at h2
        cases h2
    · exact true_of_nega List.mem_cons_self
        ((asg_E hA hx'.1 hy.1).trans (by simpa using h))
  · rw [mem_outer] at hz
    by_cases h : asg t A (vT x y z) = true
    · have h' := h
      rw [asg_T hy.1 hz.1, Bool.and_eq_true, Bool.and_eq_true] at h'
      rcases hc with rfl | rfl
      · exact true_of_pos (v := vE x z) (by simp) ((asg_E hA hx'.1 hz.1).trans h'.1.2)
      · exact true_of_pos (v := vE y z) (by simp) ((asg_E hA hy.1 hz.1).trans h'.2)
    · rcases hc with rfl | rfl <;> exact true_of_nega (v := vT x y z) (by simp) (by simpa using h)

theorem lineAssumed_true (hA : Good A) (hL : Lay t A) (ht : t = 3 ∨ t = 4) {n : ℕ}
    (hn : 9 ≤ n % 12) (h : LineP t A n) : Sat (asg t A) (lineAssumed t n) := by
  intro c hc
  simp only [lineAssumed, List.mem_flatMap, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false] at hc
  obtain ⟨e, he, hc⟩ := hc
  obtain ⟨x0, hx0, y0, hy0, z0, hz0, h1, h2, h3⟩ := h
  obtain rfl := far_one ht hn he hz0
  have he' := (mem_members.mp he).1
  rcases hc with (rfl | rfl) | ⟨x, hx, y, hy, rfl⟩
  · exact true_of_pos (List.mem_map_of_mem hx0)
      ((asg_E hA (mem_members.mp hx0).1.1 he'.1).trans h2)
  · exact true_of_pos (List.mem_map_of_mem hy0)
      ((asg_E hA (mem_members.mp hy0).1.1 he'.1).trans h3)
  · have hx' := (mem_members.mp hx).1
    have hy' := (mem_members.mp hy).1
    by_cases h4 : A x e = true
    · by_cases h5 : A y e = true
      · obtain rfl := class_uniq hA hL ht he'.2 hx hx0 h4 h2
        obtain rfl := class_uniq hA hL ht he'.2 hy hy0 h5 h3
        exact true_of_pos (v := vE x y) (by simp) ((asg_E hA hx'.1 hy'.1).trans h1)
      · exact true_of_nega (v := vE y e) (by simp) ((asg_E hA hy'.1 he'.1).trans (by simpa using h5))
    · exact true_of_nega (v := vE x e) (by simp) ((asg_E hA hx'.1 he'.1).trans (by simpa using h4))

theorem lineSeen_true (hA : Good A) {n : ℕ} (hn : n < 1728) :
    Sat (asg t A) (lineSeen t n) := by
  intro c hc
  simp only [lineSeen, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨e, he, x, hx, y, hy, rfl⟩ := hc
  have he' := (mem_members.mp he).1
  have hx' := (mem_members.mp hx).1
  have hy' := (mem_members.mp hy).1
  by_cases h1 : A x e = true
  · by_cases h2 : A y e = true
    · by_cases h3 : A x y = true
      · exact true_of_pos (v := vL n) (by simp) ((asg_L hn).mpr ⟨x, hx, y, hy, e, he, h3, h1, h2⟩)
      · exact true_of_nega (v := vE x y) (by simp) ((asg_E hA hx'.1 hy'.1).trans (by simpa using h3))
    · exact true_of_nega (v := vE y e) (by simp) ((asg_E hA hy'.1 he'.1).trans (by simpa using h2))
  · exact true_of_nega (v := vE x e) (by simp) ((asg_E hA hx'.1 he'.1).trans (by simpa using h1))

theorem missAssumed_true (hA : Good A) (hL : Lay t A) (ht : t = 3 ∨ t = 4) {n : ℕ}
    (h : MissP t A n) : Sat (asg t A) (missAssumed t n) := by
  intro c hc
  simp only [missAssumed, List.mem_map] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨x0, hx0, h1, h2⟩ := h
  have hx' := (mem_members.mp hx).1
  by_cases h3 : A x 59 = true
  · obtain rfl := class_uniq hA hL ht (by omega) hx hx0 h3 h1
    exact true_of_nega (v := vH x (n % 12)) (by simp) ((asg_H hx'.1 (by omega)).trans h2)
  · exact true_of_nega (v := vE x 59) (by simp)
      ((asg_E hA hx'.1 (by omega)).trans (by simpa using h3))

theorem missSeen_true (hA : Good A) {n : ℕ} (hn : n < 144) :
    Sat (asg t A) (missSeen t n) := by
  intro c hc
  simp only [missSeen, List.mem_map] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  have hx' := (mem_members.mp hx).1
  by_cases h3 : A x 59 = true
  · by_cases h4 : hasN t A x (n % 12) = true
    · exact true_of_pos (v := vH x (n % 12)) (by simp) ((asg_H hx'.1 (by omega)).trans h4)
    · exact true_of_pos (v := vM n) (by simp) ((asg_M hn).mpr ⟨x, hx, h3, by simpa using h4⟩)
  · exact true_of_nega (v := vE x 59) (by simp)
      ((asg_E hA hx'.1 (by omega)).trans (by simpa using h3))

theorem Case.sat (c : Case) (hw : c.wf = true) (h : c.Holds A) : Sat (asg c.t A) c.formula := by
  simp only [Case.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append] at hw
  obtain ⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, _⟩ := hw
  intro d hd
  simp only [Case.formula, List.mem_append] at hd
  rcases hd with ((((((((((((hd | hd) | hd) | hd) | hd) | hd) | hd) | hd) | hd) | hd) | hd) | hd) |
    hd) | hd
  · exact fixedPairs_true h.good h.lay h.nf d hd
  · exact fourCycles_true h.good h.lay h.nf _ d hd
  · exact hasNbr_true h.good _ d hd
  · exact degrees_true h.good h.lay h.ht _ d hd
  · split_ifs at hd with h1
    · simp only [partners, List.mem_map, List.mem_filter, mem_outer, decide_eq_true_eq] at hd
      obtain ⟨x, ⟨hx, hx2⟩, rfl⟩ := hd
      exact true_of_pos (v := vH x (cls c.t x)) (by simp)
        ((asg_H hx.1 (cls_lt h.ht hx.1)).trans (h.pt h1 x hx.1 hx.2 hx2))
    · simp at hd
  · split_ifs at hd with h1
    · exact triangles_true h.good h.lay h.nf (h.tri h1) _ d hd
    · simp at hd
  · obtain ⟨n, hn, hd⟩ := List.mem_flatMap.mp hd
    exact lineAssumed_true h.good h.lay h.ht (w1 n hn).1 (h.lines n hn) d hd
  · obtain ⟨n, hn, hd⟩ := List.mem_flatMap.mp hd
    exact missAssumed_true h.good h.lay h.ht (h.miss n hn) d hd
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact true_of_pos (by simp) ((asg_E h.good (w3 p (.inl hp)).1 (w3 p (.inl hp)).2).trans
      (h.edges p hp))
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    rcases List.mem_append.mp hp with hp | hp
    · exact true_of_nega (by simp) ((asg_E h.good (w3 p (.inr hp)).1 (w3 p (.inr hp)).2).trans
        (h.nonedges p hp))
    · simp only [first, List.mem_flatMap, List.mem_map, List.mem_filter, mem_outer,
        Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
      obtain ⟨e, he, x, ⟨hx, hx2⟩, rfl⟩ := hp
      refine true_of_nega (by simp) ((asg_E h.good hx.1 (w4 e he).2).trans ?_)
      by_contra h1
      exact hx2.2 (h.at0 e he x hx.1 hx.2 hx2.1 (by simpa using h1))
  · obtain ⟨n, hn, hd⟩ := List.mem_flatMap.mp hd
    rw [List.mem_eraseDups, List.mem_flatten] at hn
    obtain ⟨l, hl, hn⟩ := hn
    exact lineSeen_true h.good (w5 l hl n hn).2 d hd
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hd
    have h1 := h.noLines l hl
    push Not at h1
    obtain ⟨n, hn, h2⟩ := h1
    refine true_of_nega (List.mem_map_of_mem hn) ?_
    rw [← asg_L (w5 l hl n hn).2] at h2
    simpa using h2
  · obtain ⟨n, hn, hd⟩ := List.mem_flatMap.mp hd
    rw [List.mem_eraseDups, List.mem_flatten] at hn
    obtain ⟨l, hl, hn⟩ := hn
    exact missSeen_true h.good (w6 l hl n hn) d hd
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hd
    have h1 := h.noMiss l hl
    push Not at h1
    obtain ⟨n, hn, h2⟩ := h1
    refine true_of_nega (List.mem_map_of_mem hn) ?_
    rw [← asg_M (w6 l hl n hn)] at h2
    simpa using h2

end Star52
