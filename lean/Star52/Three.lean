/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Apply
import Star52.Tables

/-!
# A root with three triangles
-/

namespace Star52

open Finset

variable {A : ℕ → ℕ → Bool}

/-- All formulas of the list are unsatisfiable. -/
def AllUnsat : Prop := ∀ c ∈ cases, Unsat c.formula

theorem wf_all : (cases.all Case.wf) = true := by decide +kernel

theorem wf_of {c : Case} (h : c ∈ cases) : c.wf = true := List.all_eq_true.mp wf_all c h

theorem mem_cover3 {c : Case} (h : c ∈ cover3) : c ∈ cases := by simp [cases, h]
theorem mem_cover4 {c : Case} (h : c ∈ cover4) : c ∈ cases := by simp [cases, h]
theorem mem_main3 {c : Case} (h : c ∈ main3) : c ∈ cases := by simp [cases, h]
theorem mem_main4 {c : Case} (h : c ∈ main4) : c ∈ cases := by simp [cases, h]

/-- Every vertex of `B_1, …, B_6` has a neighbour in its group. -/
theorem partner3 (H : AllUnsat) (hA : Good A) (hL : Lay 3 A) :
    ∀ x < 60, 9 ≤ x → cls 3 x ≤ 2 * 3 → hasN 3 A x (cls 3 x) = true := by
  intro x hx h9 hc
  by_contra hn
  rw [Bool.not_eq_true, hasN, List.any_eq_false] at hn
  have h45 : x < 45 := by
    have key : ∀ x < 60, cls 3 x ≤ 6 → x < 45 := by decide
    exact key x hx hc
  let c : Case := {
    t := 3, pt := false,
    nonedges := ((members 3 (cls 3 (9 + (x - 9)))).filter (· != 9 + (x - 9))).map (9 + (x - 9), ·),
    cyc := [], deg := members 3 (cls 3 (9 + (x - 9))) }
  have hc : c ∈ cases := mem_cover3 (List.mem_append_left _
    (List.mem_map.mpr ⟨x - 9, List.mem_range.mpr (by omega), rfl⟩))
  refine H c hc _ (c.sat (wf_of hc) (A := A) ⟨hA, hL, .inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · simp [c]
  · simp [c]
  · simp [c]
  · intro p hp
    simp only [c, show 9 + (x - 9) = x by omega, List.mem_map, List.mem_filter] at hp
    obtain ⟨y, ⟨hy, _⟩, rfl⟩ := hp
    simpa using hn y hy
  · simp [c]
  · simp [c]
  · simp [c]

/-- With three triangles at the root, `59` has a neighbour in every group. -/
theorem nbr59 (hS : State 3 A) : ∃ a < 6, A (9 + a) 59 = true := by
  have h1 := degree_count hS.good hS.lay hS.ht (x := 59) (by omega) (by omega)
  have h2 : (far 3).countP (A 59 ·) = 0 := by
    rw [show far 3 = [59] by decide]
    simp [hS.good.irr]
  have h3 := List.countP_le_length (p := hasN 3 A 59) (l := groups)
  rw [h2, show (if cls 3 59 ≤ 8 then 7 else 8) = 8 by decide] at h1
  have h4 := List.countP_eq_length.mp (show groups.countP (hasN 3 A 59) = groups.length by
    rw [show groups.length = 8 by rfl] at h3 ⊢; omega) 1 (by decide)
  obtain ⟨y, hy, h5⟩ := List.any_eq_true.mp h4
  have h6 := mem_members.mp hy
  have h7 := slot (.inl rfl) h6.1.1 h6.1.2
  rw [h6.2, show size 3 1 = 6 by decide, show st 3 1 = 9 by decide] at h7
  exact ⟨lab 3 y, h7.1, by rw [h7.2, hS.good.symm]; exact h5⟩

theorem zero_label : ∀ a < 6, ∃ q ∈ pairPerms, q.getD 0 0 = a := by decide +kernel

/-- No graph has one of the listed systems of misses. -/
theorem end3 (H : AllUnsat) (hS : State 3 A) {m : List ℕ}
    (hm : m ∈ [pat1, pat2] ++ ends.map (pat0 ++ ·)) (h : ∀ n ∈ m, MissP 3 A n) : False := by
  let c : Case := { t := 3, nf := true, miss := m, edges := [(9, 59)] }
  have hc : c ∈ cases := mem_main3 (List.mem_map.mpr ⟨m, hm, rfl⟩)
  obtain ⟨r, hr, hr2⟩ := pairs_one hS.good hS.lay hS.ht hS.pt
  obtain ⟨a, ha, h1⟩ := nbr59 hS
  obtain ⟨b, hb, rfl⟩ : ∃ b < 6, r b = a := by
    have h2 := Finset.surjOn_of_injOn_of_card_le r (s := range 6) (t := range 6)
      (fun a ha => by simpa using hr.lt a (by simpa using ha))
      (fun a ha b hb => hr.inj a (by simpa using ha) b (by simpa using hb)) le_rfl
    obtain ⟨x, hx, hxy⟩ := h2 (by simpa using ha : a ∈ ((range 6 : Finset ℕ) : Set ℕ))
    exact ⟨x, by simpa using hx, hxy⟩
  obtain ⟨q, hq, h3⟩ := zero_label b hb
  refine finish hS c rfl (H c hc) (wf_of hc) rfl rfl rfl rfl (by simp [c]) h hr hr2 hq ?_
  intro p hp
  simp only [c, List.mem_singleton] at hp
  subst hp
  refine ⟨by omega, by omega, by decide, ?_⟩
  rw [show ((9 : ℕ), (59 : ℕ)).1 - 9 = 0 by rfl, h3]
  exact h1

/-- There is no graph with a vertex in exactly three triangles. -/
theorem no_three (H : AllUnsat) (hA : Good A) (hL : Lay 3 A) : False := by
  have hS : State 3 A := ⟨hA, hL, .inl rfl, partner3 H hA hL, fun h => by cases h⟩
  have hz : (59 : ℕ) < 60 ∧ 9 ≤ cls 3 59 := by decide
  let c : Case := { t := 3, noMiss := patterns, cyc := [], at0 := [59] }
  have hc : c ∈ cases := mem_cover3 (List.mem_append_right _ (by simp [c]))
  obtain ⟨l, hl, h1⟩ := (cover hS c rfl (H c hc) (wf_of hc) rfl (e := 59) rfl hz.1 hz.2 (by simp [c])
    (by simp [c]) rfl (by simp [c])).resolve_left (by simp [c])
  obtain ⟨w, hw⟩ := beside_spec tabP l hl
  obtain ⟨B, hB, s, hs, h2⟩ := move_miss hS hw h1 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · let c7 : Case := {
      t := 3, miss := pat0, noMiss := twoOf 7, cyc := [], deg := 59 :: members 3 7,
      at0 := [59] }
    let c8 : Case := {
      t := 3, miss := pat0, noMiss := twoOf 8, cyc := [], deg := 59 :: members 3 8,
      at0 := [59] }
    have hc7 : c7 ∈ cases := mem_cover3 (List.mem_append_right _ (by simp [c7]))
    have hc8 : c8 ∈ cases := mem_cover3 (List.mem_append_right _ (by simp [c8]))
    obtain ⟨l7, hl7, h7⟩ := (cover hB c7 rfl (H c7 hc7) (wf_of hc7) rfl (e := 59) rfl hz.1 hz.2
      (by simp [c7]) h2 rfl (by simp [c7])).resolve_left (by simp [c7])
    obtain ⟨l8, hl8, h8⟩ := (cover hB c8 rfl (H c8 hc8) (wf_of hc8) rfl (e := 59) rfl hz.1 hz.2
      (by simp [c8]) h2 rfl (by simp [c8])).resolve_left (by simp [c8])
    obtain ⟨w, hw⟩ := beside_spec tabE (pat0 ++ l7 ++ l8)
      (mem_joins (mem_joins (List.mem_singleton.mpr rfl) hl7) hl8)
    have hr : ∀ s ∈ ends.map (pat0 ++ ·), ∀ n ∈ s, n < 144 := by decide +kernel
    obtain ⟨D, hD, s, hs, h3⟩ := move_miss hB hw (by
      intro n hn
      simp only [List.mem_append] at hn
      rcases hn with (hn | hn) | hn
      · exact h2 n hn
      · exact h7 n hn
      · exact h8 n hn) hr
    exact end3 H hD (List.mem_append_right _ hs) h3
  · exact end3 H hB (by simp) h2
  · exact end3 H hB (by simp) h2

end Star52
