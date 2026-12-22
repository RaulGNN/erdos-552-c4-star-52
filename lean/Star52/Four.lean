/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Three

/-!
# Four triangles at every vertex
-/

namespace Star52

open Finset

variable {A : ℕ → ℕ → Bool}

/-- Every vertex of a group has a neighbour in its group. -/
theorem partner4 (hA : Good A) (hL : Lay 4 A) (hT : Tri A) :
    ∀ x < 60, 9 ≤ x → cls 4 x ≤ 2 * 4 → hasN 4 A x (cls 4 x) = true := by
  intro x hx h9 hc
  have h1 := cls_pos (.inr rfl) hx h9 (t := 4)
  have h2 : A (cls 4 x) x = true := by rw [nbr_iff hL h1 (by omega) hx h9]; simp
  obtain ⟨z, h3, h4⟩ := hT _ _ h2
  have hz := (hA.lt _ _ h3).2
  have hz9 : 9 ≤ z := by
    by_contra h5
    by_cases h0 : z = 0
    · subst h0
      rw [hA.symm, root_iff hL hx h9] at h4
      cases h4
    · rw [hA.symm, nbr_iff hL (by omega) (by omega) hx h9, beq_iff_eq] at h4
      rw [h4, hA.irr] at h3
      cases h3
  rw [nbr_iff hL h1 (by omega) hz hz9, beq_iff_eq] at h3
  exact List.any_eq_true.mpr ⟨z, mem_members.mpr ⟨⟨hz, hz9⟩, h3⟩, h4⟩

theorem mem_e (i : ℕ) (hi : i < 3) : 57 + i ∈ members 4 (9 + i) := by
  interval_cases i <;> decide

theorem eq_e {i x : ℕ} (hi : i < 3) (hx : x ∈ members 4 (9 + i)) : x = 57 + i :=
  far_one (.inr rfl) (by omega) hx (mem_e i hi)

/-- The neighbour in `B_1` of a far vertex, read off from a line. -/
theorem nbr_of_line {n i : ℕ} (hi : i < 3) (h : LineP 4 A n)
    (h1 : n / 144 = 1) (h2 : n % 12 = 9 + i ∨ n / 12 % 12 = 9 + i) :
    ∃ a < 6, A (9 + a) (57 + i) = true := by
  obtain ⟨x, hx, y, hy, z, hz, h3, h4, h5⟩ := h
  have key : A x (57 + i) = true := by
    rcases h2 with h2 | h2
    · rw [h2] at hz; rw [← eq_e hi hz]; exact h4
    · rw [h2] at hy; rw [← eq_e hi hy]; exact h3
  rw [h1] at hx
  have h6 := mem_members.mp hx
  have h7 := slot (t := 4) (.inr rfl) h6.1.1 h6.1.2
  rw [h6.2, show size 4 1 = 6 by decide, show st 4 1 = 9 by decide] at h7
  exact ⟨lab 4 x, h7.1, by rw [h7.2]; exact key⟩

theorem inv6 {r : ℕ → ℕ} (hr : PermN 6 r) {a : ℕ} (ha : a < 6) : ∃ b < 6, r b = a := by
  have h2 := Finset.surjOn_of_injOn_of_card_le r (s := range 6) (t := range 6)
    (fun a ha => by simpa using hr.lt a (by simpa using ha))
    (fun a ha b hb => hr.inj a (by simpa using ha) b (by simpa using hb)) le_rfl
  obtain ⟨x, hx, hxy⟩ := h2 (by simpa using ha : a ∈ ((range 6 : Finset ℕ) : Set ℕ))
  exact ⟨x, by simpa using hx, hxy⟩

theorem lab3 : ∀ a < 6, ∀ b < 6, ∀ c < 6, ∃ q ∈ pairPerms, ∃ l ∈ labels3,
    q.getD (l.getD 0 0) 0 = a ∧ q.getD (l.getD 1 0) 0 = b ∧ q.getD (l.getD 2 0) 0 = c := by
  decide +kernel

theorem lab2 : ∀ a < 6, ∀ b < 6, ∃ q ∈ pairPerms, ∃ l ∈ labels2,
    q.getD (l.getD 0 0) 0 = a ∧ q.getD (l.getD 1 0) 0 = b := by
  decide +kernel

theorem labels3_ok : ∀ l ∈ labels3, at1 l = [(9 + l.getD 0 0, 57), (9 + l.getD 1 0, 58),
    (9 + l.getD 2 0, 59)] ∧ l.getD 0 0 < 6 ∧ l.getD 1 0 < 6 ∧ l.getD 2 0 < 6 := by decide

theorem labels2_ok : ∀ l ∈ labels2, at1 l = [(9 + l.getD 0 0, 57), (9 + l.getD 1 0, 58)] ∧
    at1 (0 :: l) = [(9, 57), (9, 58), (9 + l.getD 1 0, 59)] ∧ l.getD 0 0 = 0 ∧ l.getD 1 0 < 6 := by
  decide

/-- A graph with a listed system of lines and listed labels does not exist. -/
theorem end4 (H : AllUnsat) (hS : State 4 A) {s : List ℕ} {ed : List (ℕ × ℕ)}
    (hc : ({ t := 4, nf := true, lines := s, edges := ed } : Case) ∈ cases)
    (h : ∀ n ∈ s, LineP 4 A n) {r : ℕ → ℕ} (hr : PermN 6 r)
    (hr2 : ∀ i < 6, ∀ j < 6, i ≠ j → A (9 + r i) (9 + r j) = (i / 2 == j / 2)) {q : List ℕ}
    (hq : q ∈ pairPerms) (hed : ∀ p ∈ ed, ∃ a < 6, ∃ i < 3, p = (9 + a, 57 + i) ∧
      A (9 + r (q.getD a 0)) (57 + i) = true) : False := by
  refine finish hS _ rfl (H _ hc) (wf_of hc) rfl rfl rfl rfl h (by simp) hr hr2 hq ?_
  intro p hp
  obtain ⟨a, ha, i, hi, rfl, h1⟩ := hed p hp
  refine ⟨by simp, by simp; omega, ?_, by simpa using h1⟩
  have key : ∀ i < 3, 9 ≤ cls 4 (57 + i) := by decide
  exact key i hi

theorem reps0_ok : ∀ s ∈ reps0, ∀ i < 3, ∃ n ∈ s, n / 144 = 1 ∧ (n % 12 = 9 + i ∨ n / 12 % 12 = 9 + i) := by
  decide +kernel
theorem reps1_ok : ∀ s ∈ reps1, 262 ∈ s ∧ ∃ n ∈ s, n / 144 = 1 ∧ (n % 12 = 9 + 2 ∨ n / 12 % 12 = 9 + 2) := by
  decide +kernel
theorem reps2_ok : ∀ s ∈ reps2, 262 ∈ s := by decide +kernel
theorem reps3_ok : ∀ s ∈ reps3, ∀ i < 2, ∃ n ∈ s, n / 144 = 1 ∧ (n % 12 = 9 + i ∨ n / 12 % 12 = 9 + i) := by
  decide +kernel

theorem end0 (H : AllUnsat) (hS : State 4 A) {s : List ℕ} (hs : s ∈ reps0)
    (h : ∀ n ∈ s, LineP 4 A n) : False := by
  obtain ⟨r, hr, hr2⟩ := pairs_one hS.good hS.lay hS.ht hS.pt
  have key : ∀ i < 3, ∃ b < 6, A (9 + r b) (57 + i) = true := by
    intro i hi
    obtain ⟨n, hn, h1, h2⟩ := reps0_ok s hs i hi
    obtain ⟨a, ha, h3⟩ := nbr_of_line hi (h n hn) h1 h2
    obtain ⟨b, hb, rfl⟩ := inv6 hr ha
    exact ⟨b, hb, h3⟩
  obtain ⟨a, ha, h1⟩ := key 0 (by omega)
  obtain ⟨b, hb, h2⟩ := key 1 (by omega)
  obtain ⟨c, hc, h3⟩ := key 2 (by omega)
  obtain ⟨q, hq, l, hl, e1, e2, e3⟩ := lab3 a ha b hb c hc
  obtain ⟨l1, l2, l3, l4⟩ := labels3_ok l hl
  refine end4 H hS (s := s) (ed := at1 l) (mem_main4 ?_) h hr hr2 hq ?_
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
  · rw [l1]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨_, l2, 0, by omega, rfl, by rw [e1]; exact h1⟩
    · exact ⟨_, l3, 1, by omega, rfl, by rw [e2]; exact h2⟩
    · exact ⟨_, l4, 2, by omega, rfl, by rw [e3]; exact h3⟩

/-- The line `1 9 10`: a common neighbour of `57` and `58` in `B_1`. -/
theorem common (h : LineP 4 A 262) : ∃ a < 6, A (9 + a) 57 = true ∧ A (9 + a) 58 = true := by
  obtain ⟨x, hx, y, hy, z, hz, h3, h4, h5⟩ := h
  have hy' := eq_e (i := 0) (by omega) hy
  have hz' := eq_e (i := 1) (by omega) hz
  subst hy' hz'
  have h6 := mem_members.mp hx
  have h7 := slot (t := 4) (.inr rfl) h6.1.1 h6.1.2
  rw [h6.2, show size 4 (262 / 144) = 6 by decide, show st 4 (262 / 144) = 9 by decide] at h7
  exact ⟨lab 4 x, h7.1, by rw [h7.2]; exact h3, by rw [h7.2]; exact h4⟩

theorem end1 (H : AllUnsat) (hS : State 4 A) {s : List ℕ} (hs : s ∈ reps1)
    (h : ∀ n ∈ s, LineP 4 A n) : False := by
  obtain ⟨r, hr, hr2⟩ := pairs_one hS.good hS.lay hS.ht hS.pt
  obtain ⟨h0, n, hn, h1, h2⟩ := reps1_ok s hs
  obtain ⟨a, ha, h3, h4⟩ := common (h _ h0)
  obtain ⟨c, hc, h5⟩ := nbr_of_line (by omega) (h n hn) h1 h2
  obtain ⟨b, hb, rfl⟩ := inv6 hr ha
  obtain ⟨d, hd, rfl⟩ := inv6 hr hc
  obtain ⟨q, hq, l, hl, e1, e2⟩ := lab2 b hb d hd
  obtain ⟨_, l1, l2, l3⟩ := labels2_ok l hl
  rw [l2] at e1
  refine end4 H hS (s := s) (ed := at1 (0 :: l)) (mem_main4 ?_) h hr hr2 hq ?_
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
  · rw [l1]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by omega, 0, by omega, rfl, by rw [e1]; exact h3⟩
    · exact ⟨0, by omega, 1, by omega, rfl, by rw [e1]; exact h4⟩
    · exact ⟨_, l3, 2, by omega, rfl, by rw [e2]; exact h5⟩

theorem end2 (H : AllUnsat) (hS : State 4 A) {s : List ℕ} (hs : s ∈ reps2)
    (h : ∀ n ∈ s, LineP 4 A n) : False := by
  obtain ⟨r, hr, hr2⟩ := pairs_one hS.good hS.lay hS.ht hS.pt
  obtain ⟨a, ha, h3, h4⟩ := common (h _ (reps2_ok s hs))
  obtain ⟨b, hb, rfl⟩ := inv6 hr ha
  obtain ⟨q, hq, e1⟩ := zero_label b hb
  refine end4 H hS (s := s) (ed := at1 [0, 0]) (mem_main4 ?_) h hr hr2 hq ?_
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  · rw [show at1 [0, 0] = [(9, 57), (9, 58)] by decide]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨0, by omega, 0, by omega, rfl, by rw [e1]; exact h3⟩
    · exact ⟨0, by omega, 1, by omega, rfl, by rw [e1]; exact h4⟩

theorem end5 (H : AllUnsat) (hS : State 4 A) {s : List ℕ} (hs : s ∈ reps3)
    (h : ∀ n ∈ s, LineP 4 A n) : False := by
  obtain ⟨r, hr, hr2⟩ := pairs_one hS.good hS.lay hS.ht hS.pt
  have key : ∀ i < 2, ∃ b < 6, A (9 + r b) (57 + i) = true := by
    intro i hi
    obtain ⟨n, hn, h1, h2⟩ := reps3_ok s hs i hi
    obtain ⟨a, ha, h3⟩ := nbr_of_line (by omega) (h n hn) h1 h2
    obtain ⟨b, hb, rfl⟩ := inv6 hr ha
    exact ⟨b, hb, h3⟩
  obtain ⟨a, ha, h1⟩ := key 0 (by omega)
  obtain ⟨b, hb, h2⟩ := key 1 (by omega)
  obtain ⟨q, hq, l, hl, e1, e2⟩ := lab2 a ha b hb
  obtain ⟨l1, _, l2, l3⟩ := labels2_ok l hl
  refine end4 H hS (s := s) (ed := at1 l) (mem_main4 ?_) h hr hr2 hq ?_
  · refine List.mem_append_right _ ?_
    exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨l, hl, rfl⟩⟩
  · rw [l1]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, by rw [l2]; omega, 0, by omega, rfl, by rw [e1]; exact h1⟩
    · exact ⟨_, l3, 1, by omega, rfl, by rw [e2]; exact h2⟩

/-! ## The four situations -/

theorem codes : (∀ s ∈ type0, ∀ n ∈ s, n < 1728) ∧ (∀ s ∈ type3, ∀ n ∈ s, n < 1728) ∧
    (∀ s ∈ reps0, ∀ n ∈ s, n < 1728) ∧ (∀ s ∈ reps1, ∀ n ∈ s, n < 1728) ∧
    (∀ s ∈ reps2, ∀ n ∈ s, n < 1728) ∧ (∀ s ∈ reps3, ∀ n ∈ s, n < 1728) := by decide +kernel

theorem all_append {p : ℕ → Prop} {a b : List ℕ} (ha : ∀ n ∈ a, p n) (hb : ∀ n ∈ b, p n) :
    ∀ n ∈ a ++ b, p n := fun n hn => (List.mem_append.mp hn).elim (ha n) (hb n)

/-- The cover `k` of `cover4` applied to a graph. -/
theorem cov (H : AllUnsat) (hS : State 4 A) (c : Case) (hc : c ∈ cover4) (hct : c.t = 4)
    (hnf : c.nf = false) {e : ℕ} (hat : c.at0 = [e]) (he : e < 60) (hec : 9 ≤ cls 4 e)
    (hm : c.miss = []) (hed : c.edges = []) (hnm : c.noMiss = [])
    (hl : ∀ n ∈ c.lines, LineP 4 A n)
    (hne : ∀ p ∈ c.nonedges, 9 ≤ cls 4 p.1 ∧ 9 ≤ cls 4 p.2 ∧ A p.1 p.2 = false) :
    ∃ l ∈ c.noLines, ∀ n ∈ l, LineP 4 A n :=
  (cover hS c hct (H c (mem_cover4 hc)) (wf_of (mem_cover4 hc)) hnf hat he hec hl (by rw [hm]; simp)
    hed hne).resolve_right (by rw [hnm]; simp)

theorem farc : 9 ≤ cls 4 57 ∧ 9 ≤ cls 4 58 ∧ 9 ≤ cls 4 59 := by decide

/-- No edge between the far vertices. -/
theorem no_edges (H : AllUnsat) (hS : State 4 A)
    (h1 : ∀ x y, 9 ≤ cls 4 x → 9 ≤ cls 4 y → A x y = false) : False := by
  obtain ⟨f1, f2, f3⟩ := farc
  obtain ⟨l0, hl0, h2⟩ := cov H hS (cover4[0]) (List.getElem_mem _) rfl rfl (e := 57) rfl (by omega) f1
    rfl rfl rfl (by simp [cover4]) (by simp [cover4, f1, f2, f3, h1])
  obtain ⟨w, hw⟩ := beside_spec tab0 l0 hl0
  obtain ⟨B, hB, h3, T, hT, h4⟩ := move_lines hS hw h2 codes.1
  have h3 := h3 h1
  obtain ⟨l1, hl1, h5⟩ := cov H hB (cover4[1]) (List.getElem_mem _) rfl rfl (e := 58) rfl (by omega) f2
    rfl rfl rfl (by simp [cover4]) (by simp [cover4, f1, f2, f3, h3])
  obtain ⟨l2, hl2, h6⟩ := cov H hB (cover4[2]) (List.getElem_mem _) rfl rfl (e := 59) rfl (by omega) f3
    rfl rfl rfl (by simp [cover4]) (by simp [cover4, f1, f2, f3, h3])
  have h7 := all_append (all_append h4 h5) h6
  have key : ∃ w, chkLines reps0 (T ++ l1 ++ l2) w = true := by
    simp only [type0, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact beside_spec tab0_0 _ (mem_joins (mem_joins (List.mem_singleton.mpr rfl) hl1) hl2)
    · exact beside_spec tab0_1 _ (mem_joins (mem_joins (List.mem_singleton.mpr rfl) hl1) hl2)
  obtain ⟨w, hw⟩ := key
  obtain ⟨D, hD, _, s, hs, h8⟩ := move_lines hB hw h7 codes.2.2.1
  exact end0 H hD hs h8

/-- The three far vertices form a line. -/
theorem all_edges (H : AllUnsat) (hS : State 4 A) (h1 : LineP 4 A 1427) : False := by
  obtain ⟨f1, f2, f3⟩ := farc
  obtain ⟨l0, hl0, h2⟩ := cov H hS (cover4[8]) (List.getElem_mem _) rfl rfl (e := 57) rfl (by omega) f1
    rfl rfl rfl (by intro n hn; obtain rfl := List.mem_singleton.mp hn; exact h1) (by simp [cover4])
  obtain ⟨w, hw⟩ := beside_spec tab3 _ (mem_joins (List.mem_singleton.mpr rfl) hl0)
  obtain ⟨B, hB, _, T, hT, h4⟩ := move_lines hS hw (all_append (by simpa using h1) h2) codes.2.1
  have h5 : 1427 ∈ T := by
    have key : ∀ T ∈ type3, 1427 ∈ T := by decide
    exact key T hT
  obtain ⟨l1, hl1, h6⟩ := cov H hB (cover4[9]) (List.getElem_mem _) rfl rfl (e := 58) rfl (by omega) f2
    rfl rfl rfl (by intro n hn; obtain rfl := List.mem_singleton.mp hn; exact h4 _ h5)
    (by simp [cover4])
  obtain ⟨w, hw⟩ := beside_spec tab3b _ (mem_joins hT hl1)
  obtain ⟨D, hD, _, s, hs, h8⟩ := move_lines hB hw (all_append h4 h6) codes.2.2.2.2.2
  exact end5 H hD hs h8

/-- The line `1 9 10` and another edge between far vertices. -/
theorem two_edges (H : AllUnsat) (hS : State 4 A) {L : List ℕ} (hL : L ∈ linesTwo)
    (h1 : ∀ n ∈ L, LineP 4 A n) : False := by
  obtain ⟨f1, f2, f3⟩ := farc
  obtain ⟨w, hw⟩ := beside_spec tabM L hL
  obtain ⟨B, hB, _, T, hT, h2⟩ := move_lines hS hw h1 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · obtain ⟨l0, hl0, h3⟩ := cov H hB (cover4[4]) (List.getElem_mem _) rfl rfl (e := 57) rfl (by omega)
      f1 rfl rfl rfl h2 (by simp [cover4])
    obtain ⟨l1, hl1, h4⟩ := cov H hB (cover4[6]) (List.getElem_mem _) rfl rfl (e := 58) rfl (by omega)
      f2 rfl rfl rfl h2 (by simp [cover4])
    obtain ⟨w, hw⟩ := beside_spec tab2 _ (mem_joins (mem_joins (List.mem_singleton.mpr rfl) hl0) hl1)
    obtain ⟨D, hD, _, s, hs, h8⟩ := move_lines hB hw (all_append (all_append h2 h3) h4)
      codes.2.2.2.2.1
    exact end2 H hD hs h8
  · obtain ⟨l0, hl0, h3⟩ := cov H hB (cover4[5]) (List.getElem_mem _) rfl rfl (e := 57) rfl (by omega)
      f1 rfl rfl rfl h2 (by simp [cover4])
    obtain ⟨l1, hl1, h4⟩ := cov H hB (cover4[7]) (List.getElem_mem _) rfl rfl (e := 58) rfl (by omega)
      f2 rfl rfl rfl h2 (by simp [cover4])
    obtain ⟨w, hw⟩ := beside_spec tab2b _ (mem_joins (mem_joins (List.mem_singleton.mpr rfl) hl0) hl1)
    obtain ⟨D, hD, _, s, hs, h8⟩ := move_lines hB hw (all_append (all_append h2 h3) h4)
      codes.2.2.2.2.1
    exact end2 H hD hs h8
  · obtain ⟨l0, hl0, _⟩ := cov H hB (cover4[10]) (List.getElem_mem _) rfl rfl (e := 58) rfl (by omega)
      f2 rfl rfl rfl h2 (by simp [cover4])
    simp [cover4] at hl0

/-- The line `1 9 10` and no other edge between far vertices. -/
theorem one_edge (H : AllUnsat) (hS : State 4 A) (h1 : LineP 4 A 262) (h2 : A 57 59 = false)
    (h3 : A 58 59 = false) : False := by
  obtain ⟨f1, f2, f3⟩ := farc
  obtain ⟨l0, hl0, h4⟩ := cov H hS (cover4[3]) (List.getElem_mem _) rfl rfl (e := 57) rfl (by omega) f1
    rfl rfl rfl (by intro n hn; obtain rfl := List.mem_singleton.mp hn; exact h1)
    (by simp [cover4, f1, f3, h2])
  obtain ⟨l2, hl2, h5⟩ := cov H hS (cover4[2]) (List.getElem_mem _) rfl rfl (e := 59) rfl (by omega) f3
    rfl rfl rfl (by simp [cover4]) (by simp [cover4, f1, f2, f3, h2, h3])
  obtain ⟨w, hw⟩ := beside_spec tab1 _ (mem_joins (mem_joins (List.mem_singleton.mpr rfl) hl0) hl2)
  obtain ⟨D, hD, _, s, hs, h8⟩ := move_lines hS hw (all_append (all_append (by simpa using h1) h4) h5)
    codes.2.2.2.1
  exact end1 H hD hs h8

/-- An edge between far vertices lies on a line. -/
theorem far_edge (hS : State 4 A) {i j : ℕ} (hij : i < j) (hj : j < 3)
    (h : A (57 + i) (57 + j) = true) :
    (∃ k ∈ groups, LineP 4 A (line k (9 + i) (9 + j))) ∨ LineP 4 A 1427 := by
  obtain ⟨z, h1, h2⟩ := hS.tri rfl _ _ h
  have hz := (hS.good.lt _ _ h1).2
  have hc : ∀ i < 3, cls 4 (57 + i) = 9 + i := by decide
  have hz9 : 9 ≤ z := by
    by_contra h5
    by_cases h0 : z = 0
    · subst h0
      rw [hS.good.symm, root_iff hS.lay (by omega) (by omega)] at h1
      cases h1
    · rw [hS.good.symm, nbr_iff hS.lay (by omega) (by omega) (by omega) (by omega), beq_iff_eq,
        hc i (by omega)] at h1
      omega
  by_cases h8 : cls 4 z ≤ 8
  · left
    have h3 := cls_pos (.inr rfl) hz hz9 (t := 4)
    refine ⟨cls 4 z, by simp only [groups, List.mem_cons, List.not_mem_nil, or_false]; omega, ?_⟩
    refine ⟨z, ?_, 57 + i, ?_, 57 + j, ?_, by rw [hS.good.symm]; exact h1,
      by rw [hS.good.symm]; exact h2, h⟩
    · rw [show line (cls 4 z) (9 + i) (9 + j) / 144 = cls 4 z by unfold line; omega]
      exact mem_members.mpr ⟨⟨hz, hz9⟩, rfl⟩
    · rw [show line (cls 4 z) (9 + i) (9 + j) / 12 % 12 = 9 + i by unfold line; omega]
      exact mem_e i (by omega)
    · rw [show line (cls 4 z) (9 + i) (9 + j) % 12 = 9 + j by unfold line; omega]
      exact mem_e j hj
  · right
    have h3 := cls_lt (t := 4) (.inr rfl) hz
    obtain ⟨k, hk, rfl⟩ : ∃ k < 3, z = 57 + k :=
      ⟨cls 4 z - 9, by omega, eq_e (by omega) (mem_members.mpr ⟨⟨hz, hz9⟩, by omega⟩)⟩
    have h4 := ne_of_adj hS.good h1
    have h5 := ne_of_adj hS.good h2
    have key : ∀ x y, x < 3 → y < 3 → x ≠ y → A (57 + x) (57 + y) = true := by
      intro x y hx hy hxy
      have s1 := h; have s2 := h1; have s3 := h2
      rw [hS.good.symm] at s1 s2 s3
      have : (x = i ∧ y = j) ∨ (x = j ∧ y = i) ∨ (x = i ∧ y = k) ∨ (x = k ∧ y = i) ∨
        (x = j ∧ y = k) ∨ (x = k ∧ y = j) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        assumption
    exact ⟨57, mem_e 0 (by omega), 58, mem_e 1 (by omega), 59, mem_e 2 (by omega),
      key 0 1 (by omega) (by omega) (by omega), key 0 2 (by omega) (by omega) (by omega),
      key 1 2 (by omega) (by omega) (by omega)⟩

/-- There is no graph in which every vertex is in four triangles. -/
theorem no_four (H : AllUnsat) (hA : Good A) (hL : Lay 4 A) (hT : Tri A) : False := by
  have hS : State 4 A := ⟨hA, hL, .inr rfl, partner4 hA hL hT, fun _ => hT⟩
  have hfar : ∀ x < 60, 9 ≤ cls 4 x → ∃ i < 3, x = 57 + i := by decide
  by_cases h : ∀ x y, 9 ≤ cls 4 x → 9 ≤ cls 4 y → A x y = false
  · exact no_edges H hS h
  push Not at h
  obtain ⟨x, y, hx, hy, h1⟩ := h
  rw [ne_eq, Bool.not_eq_false] at h1
  obtain ⟨i, hi, rfl⟩ := hfar x (hA.lt _ _ h1).1 hx
  obtain ⟨j, hj, rfl⟩ := hfar y (hA.lt _ _ h1).2 hy
  have h2 : ∃ i j, i < j ∧ j < 3 ∧ A (57 + i) (57 + j) = true := by
    rcases Nat.lt_trichotomy i j with h3 | h3 | h3
    · exact ⟨i, j, h3, hj, h1⟩
    · rw [h3, hA.irr] at h1; cases h1
    · exact ⟨j, i, h3, hi, by rw [hA.symm]; exact h1⟩
  obtain ⟨i, j, hij, hj, h1⟩ := h2
  rcases far_edge hS hij hj h1 with ⟨k, hk, h3⟩ | h3
  · have h4 : [line k (9 + i) (9 + j)] ∈ linesOne := by
      refine List.mem_flatMap.mpr ⟨k, hk, ?_⟩
      have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    obtain ⟨w, hw⟩ := beside_spec tabL _ h4
    obtain ⟨B, hB, _, T, hT, h5⟩ := move_lines hS hw (by simpa using h3) (by decide)
    obtain rfl : T = [262] := by simpa using hT
    have h5 : LineP 4 B 262 := h5 _ (by simp)
    by_cases h6 : B 57 59 = true
    · rcases far_edge hB (i := 0) (j := 2) (by omega) (by omega) h6 with ⟨k, hk, h7⟩ | h7
      · refine two_edges H hB (L := [line 1 9 10, line k 9 11])
          (List.mem_flatMap.mpr ⟨k, hk, by simp⟩) ?_
        intro n hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact h5
        · exact h7
      · exact all_edges H hB h7
    · by_cases h6' : B 58 59 = true
      · rcases far_edge hB (i := 1) (j := 2) (by omega) (by omega) h6' with ⟨k, hk, h7⟩ | h7
        · refine two_edges H hB (L := [line 1 9 10, line k 10 11])
            (List.mem_flatMap.mpr ⟨k, hk, by simp⟩) ?_
          intro n hn
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl
          · exact h5
          · exact h7
        · exact all_edges H hB h7
      · exact one_edge H hB h5 (by simpa using h6) (by simpa using h6')
  · exact all_edges H hS h3

/-- If all formulas are unsatisfiable, there is no 8-regular graph on 60 vertices without 4-cycles. -/
theorem no_good (H : AllUnsat) (hA : Good A) : False := by
  by_cases h : ∀ v < 60, (paired A v).card = 8
  · obtain ⟨f, hf, _, hL⟩ := layout hA (v := 0) (t := 4) (by omega) (h 0 (by omega)) (.inr rfl)
    exact no_four H (hA.rel hf) hL ((tri_of_four hA h).rel hA hf)
  · push Not at h
    obtain ⟨v, hv, h1⟩ := h
    obtain ⟨t, ht, h2⟩ := triangles_card hA hv
    have h3 : t = 3 := by omega
    subst h3
    obtain ⟨f, hf, _, hL⟩ := layout hA hv h2 (.inl rfl)
    exact no_three H (hA.rel hf) hL

end Star52
