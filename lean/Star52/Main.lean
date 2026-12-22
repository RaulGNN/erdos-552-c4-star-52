/-
Copyright (c) 2026 Raul Gonzalez-Nicolas. Released under the MIT license.
The definition `SimpleGraph.graphRamsey` is copied from google-deepmind/formal-conjectures
(FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean), Copyright 2026 The Formal
Conjectures Authors, Apache License 2.0.
-/
import Star52.Four

/-!
# R(C₄, K₁,₅₂) = 60 if the listed formulas are unsatisfiable

`graphRamsey_cycleFour_star52_of_unsat` assumes `AllUnsat`: the formulas of the 3653 cases of `Star52/Cases.lean`
are unsatisfiable.  That is checked by the program `star52` with the proved checker of `Star52/Sat.lean`.
The value is stated with the definition used for Erdős Problem 552 in google-deepmind/formal-conjectures.
The questions of Problem 552 are not addressed.
-/

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

end SimpleGraph

namespace Star52

open SimpleGraph Finset

/-! ## Four-cycles and stars -/

/-- A graph contains a 4-cycle iff two distinct vertices have two distinct common neighbours. -/
theorem cycleFour_isContained_iff {V : Type*} (G : SimpleGraph V) :
    (cycleGraph 4).IsContained G ↔
      ∃ a b u v, a ≠ b ∧ u ≠ v ∧ G.Adj a u ∧ G.Adj a v ∧ G.Adj b u ∧ G.Adj b v := by
  constructor
  · rintro ⟨f⟩
    have hf := f.injective
    have h : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := fun i j hij =>
      f.toHom.map_adj hij
    exact ⟨f 0, f 2, f 1, f 3, hf.ne (by decide), hf.ne (by decide), h 0 1 (by decide),
      h 0 3 (by decide), h 2 1 (by decide), h 2 3 (by decide)⟩
  · rintro ⟨a, b, u, v, hab, huv, hau, hav, hbu, hbv⟩
    refine ⟨⟨⟨![a, u, b, v], ?_⟩, ?_⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd hij (by decide)
          | simp [hau, hav, hbu, hbv, hau.symm, hav.symm, hbu.symm, hbv.symm]
    · intro i j hij
      have := hau.ne; have := hav.ne; have := hbu.ne; have := hbv.ne
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- The complement contains `K₁,ₙ` iff some vertex has at least `n` non-neighbours. -/
theorem star_isContained_compl_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (n : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ ↔ ∃ v, n ≤ Gᶜ.degree v := by
  rw [completeBipartiteGraph_isContained_iff]
  simp only [Fintype.card_fin, card_eq_one]
  constructor
  · rintro ⟨_, right, ⟨v, rfl⟩, hr, h⟩
    refine ⟨v, ?_⟩
    rw [← hr, ← card_neighborFinset_eq_degree]
    exact card_le_card fun w hw => (mem_neighborFinset _ _ _).mpr (h (by simp) (by simpa using hw))
  · rintro ⟨v, hv⟩
    rw [← card_neighborFinset_eq_degree] at hv
    obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq hv
    refine ⟨{v}, s, ⟨v, rfl⟩, hsc, ?_⟩
    intro x hx w hw
    obtain rfl : x = v := by simpa using hx
    exact (mem_neighborFinset _ _ _).mp (hs (by simpa using hw))

/-! ## Upper bound -/

/-- A graph on 60 vertices without 4-cycles and with minimum degree at least 8 is 8-regular. -/
theorem regular (G : SimpleGraph (Fin 60)) [DecidableRel G.Adj]
    (hG : ¬ (cycleGraph 4).IsContained G) (hd : ∀ v, 8 ≤ G.degree v) (v : Fin 60) : G.degree v = 8 := by
  rw [cycleFour_isContained_iff] at hG
  have uniq : ∀ a b u w, a ≠ b → G.Adj a u → G.Adj a w → G.Adj b u → G.Adj b w → u = w := by
    intro a b u w hab h1 h2 h3 h4
    by_contra h
    exact hG ⟨a, b, u, w, hab, h, h1, h2, h3, h4⟩
  let S : Fin 60 → Finset (Fin 60) := fun u => (G.neighborFinset u).filter fun y => y ≠ v ∧ ¬ G.Adj v y
  have hS : ∀ u ∈ G.neighborFinset v, 6 ≤ (S u).card := by
    intro u hu
    rw [mem_neighborFinset] at hu
    have h1 := card_filter_add_card_filter_not (s := G.neighborFinset u) fun y => y ≠ v ∧ ¬ G.Adj v y
    rw [card_neighborFinset_eq_degree] at h1
    have h2 : ((G.neighborFinset u).filter fun y => ¬ (y ≠ v ∧ ¬ G.Adj v y)) ⊆
        insert v ((G.neighborFinset u).filter fun y => G.Adj v y) := by
      intro y hy
      rw [mem_filter] at hy
      rw [mem_insert, mem_filter]
      by_cases h3 : y = v
      · exact .inl h3
      · exact .inr ⟨hy.1, by by_contra h4; exact hy.2 ⟨h3, h4⟩⟩
    have h3 : ((G.neighborFinset u).filter fun y => G.Adj v y).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      rw [mem_filter, mem_neighborFinset] at ha hb
      exact uniq u v a b hu.ne' ha.1 hb.1 ha.2 hb.2
    have h4 := (card_le_card h2).trans (card_insert_le _ _)
    have h5 := hd u
    change (S u).card + _ = _ at h1
    omega
  have hdisj : ∀ u ∈ G.neighborFinset v, ∀ w ∈ G.neighborFinset v, u ≠ w → Disjoint (S u) (S w) := by
    intro u hu w hw huw
    rw [mem_neighborFinset] at hu hw
    rw [Finset.disjoint_left]
    intro y h1 h2
    rw [mem_filter, mem_neighborFinset] at h1 h2
    exact huw (uniq v y u w h1.2.1.symm hu hw h1.1.symm h2.1.symm)
  have h1 : (G.neighborFinset v).card * 6 ≤ ((G.neighborFinset v).biUnion S).card := by
    rw [card_biUnion hdisj, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hS
  have h2 : Disjoint (G.neighborFinset v) ((G.neighborFinset v).biUnion S) := by
    rw [Finset.disjoint_left]
    intro y h3 h4
    rw [mem_neighborFinset] at h3
    obtain ⟨u, _, h4⟩ := mem_biUnion.mp h4
    exact (mem_filter.mp h4).2.2 h3
  have h3 : v ∉ G.neighborFinset v ∪ (G.neighborFinset v).biUnion S := by
    rw [mem_union, mem_neighborFinset, mem_biUnion]
    rintro (h | ⟨u, _, h⟩)
    · exact G.loopless.irrefl v h
    · exact (mem_filter.mp h).2.1 rfl
  have h4 := card_le_univ (insert v (G.neighborFinset v ∪ (G.neighborFinset v).biUnion S))
  rw [card_insert_of_notMem h3, card_union_of_disjoint h2, Fintype.card_fin] at h4
  rw [card_neighborFinset_eq_degree] at h1 h4
  have := hd v
  omega

/-- The graph as a Boolean function. -/
def adj (G : SimpleGraph (Fin 60)) [DecidableRel G.Adj] (x y : ℕ) : Bool :=
  if h : x < 60 ∧ y < 60 then decide (G.Adj ⟨x, h.1⟩ ⟨y, h.2⟩) else false

theorem adj_iff (G : SimpleGraph (Fin 60)) [DecidableRel G.Adj] {x y : ℕ} :
    adj G x y = true ↔ ∃ (hx : x < 60) (hy : y < 60), G.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  unfold adj
  split_ifs with h
  · simp [h.1, h.2]
  · simp only [false_iff, not_exists]
    exact fun hx hy => absurd ⟨hx, hy⟩ h

theorem good_of_graph (G : SimpleGraph (Fin 60)) [DecidableRel G.Adj]
    (hG : ¬ (cycleGraph 4).IsContained G) (hd : ∀ v, 8 ≤ G.degree v) : Good (adj G) where
  lt x y h := by obtain ⟨hx, hy, _⟩ := (adj_iff G).mp h; exact ⟨hx, hy⟩
  symm x y := by
    rw [Bool.eq_iff_iff, adj_iff, adj_iff]
    exact ⟨fun ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩, fun ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩
  irr x := by
    by_contra h
    rw [Bool.not_eq_false, adj_iff] at h
    obtain ⟨_, _, h⟩ := h
    exact G.loopless.irrefl _ h
  c4 x y z w h1 h2 h3 h4 := by
    obtain ⟨hx, hz, h1⟩ := (adj_iff G).mp h1
    obtain ⟨_, hy, h2⟩ := (adj_iff G).mp h2
    obtain ⟨_, hw, h3⟩ := (adj_iff G).mp h3
    obtain ⟨_, _, h4⟩ := (adj_iff G).mp h4
    by_contra hn
    push Not at hn
    refine hG ((cycleFour_isContained_iff G).mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨w, hw⟩, ?_, ?_, h1, h4.symm,
      h2.symm, h3⟩)
    · exact fun h => hn.1 (congrArg Fin.val h)
    · exact fun h => hn.2 (congrArg Fin.val h)
  deg x hx := by
    rw [← regular G hG hd ⟨x, hx⟩, ← card_neighborFinset_eq_degree]
    symm
    refine card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      rw [mem_neighborFinset] at hy
      rw [mem_filter, mem_range, adj_iff]
      exact ⟨y.2, hx, y.2, hy⟩
    · exact fun a _ b _ h => Fin.ext h
    · intro y hy
      rw [mem_filter, mem_range, adj_iff] at hy
      obtain ⟨_, _, hy, h⟩ := hy
      exact ⟨⟨y, hy⟩, (mem_neighborFinset _ _ _).mpr h, rfl⟩

/-! ## Lower bound: the graph on 59 vertices -/

/-- The adjacency matrix of the graph `data/g59.txt`: bit `v` of the `u`-th number is set iff `u` and `v`
are adjacent. -/
def masks : List ℕ := [
  504403188330266640, 1927903445008, 63065787945975824, 469876752, 239, 123145303228432, 7354384,
  985162477207568, 140883584878080, 281526650668288, 563023236563712, 299490509359939648,
  94575935839273024, 181270572330647616, 290687685754888, 565741683212296, 146320947937288,
  80264484094496, 20066357740576, 40132245717280, 2203888812096, 4407718903872, 8815437692992,
  306807725287800960, 108227129891618944, 153403864522948736, 292733975813165320,
  73183493953298952, 146366987906583560, 20301520143646722, 40602799769124866, 10150760104853506,
  289360674106131457, 74318189946765569, 148620986730742273, 18313466746014208,
  36626933492028416, 9218306024169728, 72341268038176770, 144682536076353538, 288379909733287938,
  36029089078083588, 9007753308209156, 18015506615386116, 19281072412164128, 38562141066231840,
  14073887348359200, 18829153468800, 35493643305600, 70987227890816, 6772998203777024,
  5664693301544960, 3448086785429504, 72132500448610308, 144141611259924484, 288267829357060100,
  9007482873581569, 18014965747163137, 36029900901058561]

/-- The neighbours of `u`, as a bit mask. -/
def nbrs (u : Fin 59) : ℕ := masks.getD u 0

theorem nbrs_symm : ∀ u v : Fin 59, (nbrs u).testBit v = (nbrs v).testBit u := by decide +kernel

/-- The graph with the adjacency matrix `masks`. -/
def G59 : SimpleGraph (Fin 59) where
  Adj u v := (nbrs u).testBit v = true
  symm := ⟨fun u v h => (nbrs_symm v u).trans h⟩
  loopless := ⟨by decide +kernel⟩

theorem G59_adj_iff (u v : Fin 59) : G59.Adj u v ↔ (nbrs u).testBit v = true := Iff.rfl

instance : DecidableRel G59.Adj := fun _ _ => inferInstanceAs (Decidable (_ = _))

/-- The common neighbours of two distinct vertices form a mask with at most one bit. -/
theorem nbrs_inter : ∀ u v : Fin 59, u ≠ v →
    nbrs u &&& nbrs v = 0 ∨ nbrs u &&& nbrs v = 2 ^ (nbrs u &&& nbrs v).log2 := by
  decide +kernel

theorem G59_free : ¬ (cycleGraph 4).IsContained G59 := by
  rw [cycleFour_isContained_iff]
  rintro ⟨a, b, u, v, hab, huv, hau, hav, hbu, hbv⟩
  rw [G59_adj_iff] at hau hav hbu hbv
  have hu : (nbrs a &&& nbrs b).testBit u = true := by simp [Nat.testBit_and, hau, hbu]
  have hv : (nbrs a &&& nbrs b).testBit v = true := by simp [Nat.testBit_and, hav, hbv]
  rcases nbrs_inter a b hab with h | h
  · simp [h] at hu
  · rw [h, Nat.testBit_two_pow] at hu hv
    simp only [decide_eq_true_eq] at hu hv
    exact huv (Fin.ext (hu.symm.trans hv))

theorem G59_compl_degree : ∀ v, G59ᶜ.degree v ≤ 51 := by
  decide +kernel

theorem G59_compl_free : ¬ (completeBipartiteGraph (Fin 1) (Fin 52)).IsContained G59ᶜ := by
  rw [star_isContained_compl_iff]
  rintro ⟨v, hv⟩
  have := G59_compl_degree v
  omega

/-! ## The value -/

/-- `R(C₄, K₁,₅₂) ≥ 60`, without assumptions. -/
theorem lower {n : ℕ} (hlt : n < 60) : ∃ C : SimpleGraph (Fin n), ¬ (cycleGraph 4).IsContained C ∧
    ¬ (completeBipartiteGraph (Fin 1) (Fin 52)).IsContained Cᶜ := by
  have hle : n ≤ 59 := by omega
  let e : Fin n ↪ Fin 59 := Fin.castLEEmb hle
  refine ⟨G59.comap e, fun h => ?_, fun h => ?_⟩
  · exact G59_free (h.trans ⟨(Embedding.comap e G59).toCopy⟩)
  · refine G59_compl_free (h.trans ⟨⟨⟨e, ?_⟩, e.injective⟩⟩)
    intro a b hab
    rw [compl_adj] at hab ⊢
    exact ⟨e.injective.ne hab.1, hab.2⟩

/-- **R(C₄, K₁,₅₂) = 60** if the formulas of all cases are unsatisfiable. -/
theorem graphRamsey_cycleFour_star52_of_unsat (H : ∀ c ∈ cases, Unsat c.formula) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin 52)) = 60 := by
  classical
  have hmem : (60 : ℕ) ∈ { n : ℕ | ∀ (C : SimpleGraph (Fin n)),
      (cycleGraph 4).IsContained C ∨
        (completeBipartiteGraph (Fin 1) (Fin 52)).IsContained Cᶜ } := by
    intro C
    by_cases hC : (cycleGraph 4).IsContained C
    · exact Or.inl hC
    · right
      rw [star_isContained_compl_iff]
      by_contra hn
      push Not at hn
      refine no_good H (good_of_graph C hC fun v => ?_)
      have h1 := hn v
      rw [degree_compl, Fintype.card_fin] at h1
      omega
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨60, hmem⟩ fun n hn => ?_)
  by_contra! hlt
  obtain ⟨C, h1, h2⟩ := lower hlt
  exact (hn C).elim h1 h2

end Star52
