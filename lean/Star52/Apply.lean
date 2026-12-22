/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
-/
import Star52.Normal
import Star52.Table

/-!
# Applying the unsatisfiable formulas to a graph
-/

namespace Star52

open Finset

variable {t : ℕ} {A : ℕ → ℕ → Bool}

/-! ## The permutations of the tables -/

theorem okP_spec (ht : t = 3 ∨ t = 4) {P : ℕ} (h : okP t P = true) : ClassPerm t (pm P) := by
  simp only [okP, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Nat.ble_eq, List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have hg : ∀ i < 9, 1 ≤ i → 1 ≤ pm P i ∧ pm P i ≤ 8 ∧ pm P (mate t i) = mate t (pm P i) := by
    intro i hi hi1
    rcases h1 i hi with h | h
    · omega
    · exact ⟨h.1.1, h.1.2, h.2⟩
  have hf : ∀ i < 12, 9 ≤ i → 9 ≤ pm P i ∧ pm P i < 12 ∧ (i ≤ 2 * t + 3 ↔ pm P i ≤ 2 * t + 3) := by
    intro i hi hi9
    have h := h2 i (by omega)
    refine ⟨h.1.1, by omega, ?_⟩
    have h4 := h.2
    rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq] at h4
    exact h4
  have hj : ∀ i < 12, ∀ j < 12, pm P i = pm P j → i = j := by
    intro i hi j hj h
    rcases Nat.lt_trichotomy i j with h4 | h4 | h4
    · exact absurd h.symm (h3 j hj i h4)
    · exact h4
    · exact absurd h (h3 i hi j h4)
  have hm : ∀ i, 1 ≤ i → i ≤ 8 → (mate t i = 0 ↔ ¬ i ≤ 2 * t) := by
    intro i hi hi8
    rcases ht with rfl | rfl <;> interval_cases i <;> decide
  refine ⟨h0, hg, fun i hi hi9 => ⟨(hf i hi hi9).1, (hf i hi hi9).2.1⟩, ?_, hj⟩
  intro i hi hi1
  by_cases h8 : i ≤ 8
  · have h4 := hg i (by omega) hi1
    rw [size_grp ht hi1 h8, size_grp ht h4.1 h4.2.1]
    have h5 : i ≤ 2 * t ↔ pm P i ≤ 2 * t := by
      rw [← not_iff_not, ← hm i hi1 h8, ← hm _ h4.1 h4.2.1, ← h4.2.2]
      constructor
      · intro h6; rw [h6, h0]
      · intro h6
        exact hj _ (by have := mate_le t i h8 ht; omega) 0 (by omega) (h6.trans h0.symm)
    simp only [h5]
  · have h4 := hf i hi (by omega)
    rw [size_far ht (by omega) hi, size_far ht h4.1 h4.2.1]
    have h5 : i - 9 < 2 * t - 5 ↔ pm P i - 9 < 2 * t - 5 := by omega
    simp only [h5]

theorem ClassPerm.lt {p : ℕ → ℕ} (h : ClassPerm t p) {i : ℕ} (hi : i < 12) : p i < 12 := by
  by_cases h0 : i = 0
  · rw [h0, h.zero]; omega
  by_cases h8 : i ≤ 8
  · have := h.grp i (by omega) (by omega); omega
  · exact (h.far i hi (by omega)).2

theorem sort3_same {a b c : ℕ} (ha : a < 12) (hb : b < 12) (hc : c < 12) :
    sameLine (a, b, c) (sort3 a b c) = true := by
  have key : ∀ x y z, x < 12 → y < 12 → z < 12 → line x y z / 144 = x ∧ line x y z / 12 % 12 = y ∧
      line x y z % 12 = z := by
    intro x y z _ _ _; unfold line; omega
  unfold sort3
  split_ifs <;> simp [sameLine, key, ha, hb, hc]

theorem mask_spec {L : List ℕ} {n : ℕ} (h : (mask L).testBit n = true) : n ∈ L := by
  induction L with
  | nil => simp [mask] at h
  | cons a l ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · simp only [decide_eq_true_eq] at h; simp [h]
    · exact List.mem_cons_of_mem _ (ih h)

theorem beside_spec {α β : Type} {chk : α → β → Bool} : ∀ {l : List α} {r : List β},
    beside chk l r = true → ∀ a ∈ l, ∃ b, chk a b = true
  | [], _, _, a, ha => by simp at ha
  | _ :: _, [], h, _, _ => by simp [beside] at h
  | x :: l, b :: r, h, a, ha => by
    rw [beside, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, h.1⟩
    · exact beside_spec h.2 a ha

theorem mem_joins {X Y : List (List ℕ)} {x y : List ℕ} (hx : x ∈ X) (hy : y ∈ Y) :
    x ++ y ∈ joins X Y := List.mem_flatMap.mpr ⟨x, hx, List.mem_map_of_mem hy⟩

/-! ## Graphs with a root -/

structure State (t : ℕ) (A : ℕ → ℕ → Bool) : Prop where
  good : Good A
  lay : Lay t A
  ht : t = 3 ∨ t = 4
  pt : ∀ x < 60, 9 ≤ x → cls t x ≤ 2 * t → hasN t A x (cls t x) = true
  tri : t = 4 → Tri A

theorem State.ren (hS : State t A) {p f : ℕ → ℕ} (h : Ren t p f) : State t (rel A f) where
  good := hS.good.rel h.perm
  lay := hS.lay.ren hS.good hS.ht h
  ht := hS.ht
  tri ht := (hS.tri ht).rel hS.good h.perm
  pt x hx h9 hc := by
    rw [hasN_ren hS.ht h hx (cls_lt hS.ht hx), ← h.cls x hx h9]
    refine hS.pt _ (h.perm.lt x hx) (h.big x hx h9) ?_
    have h1 := cls_pos hS.ht hx h9
    have h8 : cls t x ≤ 8 := by rcases hS.ht with rfl | rfl <;> omega
    have h2 := h.grp _ h1 h8
    rw [h.cls x hx h9]
    by_contra h3
    have h4 : mate t (p (cls t x)) = 0 := by unfold mate; rw [ite_eq_right (by omega)]
    rw [h4, ← h.zero] at h2
    have h5 := h.pinj _ (by have := mate_le t _ h8 hS.ht; omega) 0 (by omega) h2.2.2
    have h6 : mate t (cls t x) ≠ 0 := by
      unfold mate; rw [ite_eq_left ⟨h1, hc⟩]; split_ifs <;> omega
    exact h6 h5

theorem line_self {n : ℕ} : sameLine (lineImg id n) n = true := by simp [sameLine, lineImg]

/-- A line of the graph with new names is a line of the old one. -/
theorem line_back {p f : ℕ → ℕ} (h : Ren t p f) (hp : ∀ i, p i = i) {n : ℕ}
    (hl : LineP t (rel A f) n) : LineP t A n := by
  obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3⟩ := hl
  have key : ∀ {x c}, x ∈ members t c → f x ∈ members t c := by
    intro x c hx
    rw [mem_members] at hx ⊢
    exact ⟨⟨h.perm.lt x hx.1.1, h.big x hx.1.1 hx.1.2⟩, by rw [h.cls x hx.1.1 hx.1.2, hp, hx.2]⟩
  exact ⟨f x, key hx, f y, key hy, f z, key hz, (rel_true.mp h1).2.2, (rel_true.mp h2).2.2,
    (rel_true.mp h3).2.2⟩

theorem fix_far (ht : t = 3 ∨ t = 4) {f : ℕ → ℕ} (h : Ren t id f) {x : ℕ} (hx : x < 60)
    (hc : 9 ≤ cls t x) : f x = x := by
  have h9 : 9 ≤ x := by
    by_contra h
    unfold cls at hc
    rw [ite_eq_left (by omega)] at hc
    omega
  exact far_one ht (c := cls t x) hc
    (mem_members.mpr ⟨⟨h.perm.lt x hx, h.big x hx h9⟩, h.cls x hx h9⟩)
    (mem_members.mpr ⟨⟨hx, h9⟩, rfl⟩)

theorem cls59 (ht : t = 3 ∨ t = 4) : 9 ≤ cls t 59 := by rcases ht with rfl | rfl <;> decide

theorem miss_back (ht : t = 3 ∨ t = 4) {f : ℕ → ℕ} (h : Ren t id f) {n : ℕ}
    (hl : MissP t (rel A f) n) : MissP t A n := by
  obtain ⟨x, hx, h1, h2⟩ := hl
  have hx' := mem_members.mp hx
  rw [rel_true, fix_far ht h (x := 59) (by omega) (cls59 ht)] at h1
  rw [hasN_ren ht h hx'.1.1 (by omega)] at h2
  exact ⟨f x, mem_members.mpr ⟨⟨h.perm.lt x hx'.1.1, h.big x hx'.1.1 hx'.1.2⟩, by
    rw [h.cls x hx'.1.1 hx'.1.2]; exact hx'.2⟩, h1.2.2, h2⟩

theorem miss_id (ht : t = 3 ∨ t = 4) {f : ℕ → ℕ} (h : Ren t id f) {n : ℕ}
    (hl : MissP t A n) : MissP t (rel A f) n := by
  obtain ⟨x, hx, h1, h2⟩ := hl
  by_cases hn : n / 12 < 12
  · obtain ⟨u, hu, rfl⟩ := h.members ht (c := n / 12) hn hx
    have hu' := mem_members.mp hu
    refine ⟨u, hu, rel_true.mpr ⟨hu'.1.1, by omega, ?_⟩, ?_⟩
    · rw [fix_far ht h (x := 59) (by omega) (cls59 ht)]; exact h1
    · rw [hasN_ren ht h hu'.1.1 (by omega)]; exact h2
  · have hx' := mem_members.mp hx
    have := cls_lt ht hx'.1.1
    omega

/-- A cover: one of the listed systems of lines or misses occurs. -/
theorem cover (hS : State t A) (c : Case) (hct : c.t = t) (hU : Unsat c.formula) (hw : c.wf = true)
    (hnf : c.nf = false) {e : ℕ} (hat : c.at0 = [e]) (he : e < 60) (hec : 9 ≤ cls t e)
    (hl : ∀ n ∈ c.lines, LineP t A n) (hm : ∀ n ∈ c.miss, MissP t A n) (hed : c.edges = [])
    (hne : ∀ p ∈ c.nonedges, 9 ≤ cls t p.1 ∧ 9 ≤ cls t p.2 ∧ A p.1 p.2 = false) :
    (∃ l ∈ c.noLines, ∀ n ∈ l, LineP t A n) ∨ ∃ l ∈ c.noMiss, ∀ n ∈ l, MissP t A n := by
  subst hct
  by_contra hn
  push Not at hn
  obtain ⟨f, hf, h0⟩ := to_zero hS.good hS.lay hS.ht he hec
  have hw' := hw
  simp only [Case.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append] at hw'
  have hS' := hS.ren hf
  refine hU _ (c.sat hw (A := rel A f) ⟨hS'.good, hS'.lay, hS'.ht, ?_, fun _ => hS'.pt, hS'.tri, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩)
  · intro h; rw [hnf] at h; cases h
  · intro n hn'
    exact (hl n hn').ren hS.good hS.ht hf (hw'.1.1.1.1.1.1 n hn').2 line_self
  · exact fun n hn' => miss_id hS.ht hf (hm n hn')
  · intro p hp; rw [hed] at hp; simp at hp
  · intro p hp
    have h1 := hne p hp
    have h2 := hw'.1.1.1.1.2 p (.inr hp)
    rw [rel_eq h2.1 h2.2, fix_far hS.ht hf h2.1 h1.1, fix_far hS.ht hf h2.2 h1.2.1]
    exact h1.2.2
  · intro e' he' x hx h9 h8 h
    rw [hat, List.mem_singleton] at he'
    subst he'
    exact h0 x hx h9 h8 h
  · intro l hl' h
    obtain ⟨n, hn1, hn2⟩ := hn.1 l hl'
    exact hn2 (line_back hf (fun _ => rfl) (h n hn1))
  · intro l hl' h
    obtain ⟨n, hn1, hn2⟩ := hn.2 l hl'
    exact hn2 (miss_back hS.ht hf (h n hn1))

/-! ## Labels of `B_1` -/

/-- The 48 permutations of `0, …, 5` that respect the pairs `01`, `23`, `45`. -/
def pairPerms : List (List ℕ) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]].flatMap fun q =>
    (List.range 8).map fun f => (List.range 6).map fun i =>
      2 * q.getD (i / 2) 0 + (i + f / 2 ^ (i / 2)) % 2

theorem pairPerms_ok : ∀ q ∈ pairPerms, (∀ i < 6, q.getD i 0 < 6) ∧
    ∀ i < 6, ∀ j < 6, (q.getD i 0 = q.getD j 0 → i = j) ∧
      (i / 2 == j / 2) = (q.getD i 0 / 2 == q.getD j 0 / 2) := by
  decide +kernel

/-- A graph with a listed system in normal form does not exist. -/
theorem finish (hS : State t A) (c : Case) (hct : c.t = t) (hU : Unsat c.formula) (hw : c.wf = true)
    (hat : c.at0 = []) (hne : c.nonedges = []) (hnl : c.noLines = []) (hnm : c.noMiss = [])
    (hl : ∀ n ∈ c.lines, LineP t A n) (hm : ∀ n ∈ c.miss, MissP t A n) {r : ℕ → ℕ} (hr : PermN 6 r)
    (hr2 : ∀ i < 6, ∀ j < 6, i ≠ j → A (9 + r i) (9 + r j) = (i / 2 == j / 2)) {q : List ℕ}
    (hq : q ∈ pairPerms) (hed : ∀ p ∈ c.edges, 9 ≤ p.1 ∧ p.1 < 15 ∧ 9 ≤ cls t p.2 ∧
      A (9 + r (q.getD (p.1 - 9) 0)) p.2 = true) : False := by
  subst hct
  obtain ⟨q1, q2⟩ := pairPerms_ok q hq
  obtain ⟨f, hf, h1, h2, h3⟩ := normal hS.good hS.lay hS.ht (r := fun i => r (q.getD i 0))
    ⟨fun i hi => hr.lt _ (q1 i hi), fun i hi j hj h =>
      (q2 i hi j hj).1 (hr.inj _ (q1 i hi) _ (q1 j hj) h)⟩
    (by
      intro i hi j hj hij
      rw [(q2 i hi j hj).2]
      exact hr2 _ (q1 i hi) _ (q1 j hj) fun h => hij ((q2 i hi j hj).1 h))
  have hw' := hw
  simp only [Case.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_append] at hw'
  have hS' := hS.ren hf
  refine hU _ (c.sat hw (A := rel A f) ⟨hS'.good, hS'.lay, hS'.ht, fun _ => h1, fun _ => hS'.pt, hS'.tri,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · intro n hn'
    exact (hl n hn').ren hS.good hS.ht hf (hw'.1.1.1.1.1.1 n hn').2 line_self
  · exact fun n hn' => miss_id hS.ht hf (hm n hn')
  · intro p hp
    obtain ⟨h4, h5, h6, h7⟩ := hed p hp
    have h8 := hw'.1.1.1.1.2 p (.inl hp)
    rw [rel_eq h8.1 h8.2, h3 _ h8.2 h6]
    have h9 := h2 (p.1 - 9) (by omega)
    rw [show 9 + (p.1 - 9) = p.1 by omega] at h9
    rw [h9]
    exact h7
  · rw [hne]; simp
  · rw [hat]; simp
  · rw [hnl]; simp
  · rw [hnm]; simp

/-- Change the names of the classes by a permutation of a table; the listed lines are carried along. -/
theorem move_lines (hS : State 4 A) {reps : List (List ℕ)} {L : List ℕ} {w : ℕ}
    (h : chkLines reps L w = true) (hL : ∀ n ∈ L, LineP 4 A n)
    (hr : ∀ s ∈ reps, ∀ n ∈ s, n < 1728) :
    ∃ B, State 4 B ∧ ((∀ x y, 9 ≤ cls 4 x → 9 ≤ cls 4 y → A x y = false) →
      ∀ x y, 9 ≤ cls 4 x → 9 ≤ cls 4 y → B x y = false) ∧ ∃ s ∈ reps, ∀ n ∈ s, LineP 4 B n := by
  unfold chkLines at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · rename_i s hs
    have hp := okP_spec (.inr rfl) h1
    have hR := ren_ren (.inr rfl) hp (s := fun _ => id) fun c _ _ => PermN.id _
    refine ⟨_, hS.ren hR, ?_, s, List.mem_of_getElem? hs, fun n hn => ?_⟩
    · intro h0 x y hx hy
      by_contra h3
      rw [Bool.not_eq_false, rel_true] at h3
      have key : ∀ x < 60, 9 ≤ cls 4 x →
          9 ≤ cls 4 (Star52.ren 4 (pm (w / 4096)) (fun _ => id) x) := by
        intro x hx hc
        have h9 : 9 ≤ x := by
          by_contra h
          unfold cls at hc
          rw [ite_eq_left (by omega)] at hc
          omega
        rw [hR.cls x hx h9]
        exact (hp.far _ (cls_lt (.inr rfl) hx) hc).1
      rw [h0 _ _ (key x h3.1 hx) (key y h3.2.1 hy)] at h3
      exact absurd h3.2.2 (by simp)
    simp only [carries, List.all_eq_true] at h2
    have h3 := hr s (List.mem_of_getElem? hs) n hn
    exact (hL _ (mask_spec (h2 n hn))).ren hS.good (.inr rfl) hR h3
      (sort3_same (hp.lt (by omega)) (hp.lt (by omega)) (hp.lt (by omega)))
  · cases h2

theorem move_miss (hS : State 3 A) {reps : List (List ℕ)} {L : List ℕ} {w : ℕ}
    (h : chkMiss reps L w = true) (hL : ∀ n ∈ L, MissP 3 A n)
    (hr : ∀ s ∈ reps, ∀ n ∈ s, n < 144) :
    ∃ B, State 3 B ∧ ∃ s ∈ reps, ∀ n ∈ s, MissP 3 B n := by
  unfold chkMiss at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · rename_i s hs
    have hp := okP_spec (.inl rfl) h1
    have hR := ren_ren (.inl rfl) hp (s := fun _ => id) fun c _ _ => PermN.id _
    have h59 : pm (w / 4096) 9 = 9 := by
      have h4 := hp.far 9 (by omega) (by omega)
      have h5 := hp.size 9 (by omega) (by omega)
      rw [size_far (.inl rfl) h4.1 h4.2, size_far (.inl rfl) (by omega) (by omega)] at h5
      split_ifs at h5 <;> omega
    refine ⟨_, hS.ren hR, s, List.mem_of_getElem? hs, fun n hn => ?_⟩
    simp only [carriesMiss, List.all_eq_true] at h2
    have h3 := hr s (List.mem_of_getElem? hs) n hn
    have h4 : pm (w / 4096) (n % 12) < 12 := hp.lt (by omega)
    refine (hL _ (mask_spec (h2 n hn))).ren hR h59 h3 ?_ ?_ <;> unfold missTo <;> omega
  · cases h2

end Star52
