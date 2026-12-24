import conjectures.torus_grid_crossing.Statement
import conjectures.torus_grid_crossing.Bound
import Mathlib.Analysis.Complex.Basic

/-!
# From drawings to systems: the lower bound for the crossing number
-/

namespace TorusGridCrossing

open Finset

section general

variable {V : Type*} {G : SimpleGraph V} (D : Drawing G)

/-- Two different edges whose interiors meet. -/
def Meet (e f : G.edgeSet) : Prop := e ≠ f ∧ ∃ p, p ∈ edgeInterior D e ∧ p ∈ edgeInterior D f

lemma Meet.symm {D : Drawing G} {e f : G.edgeSet} (h : Meet D e f) : Meet D f e :=
  ⟨h.1.symm, h.2.imp fun _ hp => hp.symm⟩

open Classical in
/-- `1` if the two edges are different and meet, else `0`. -/
noncomputable def mt (e f : G.edgeSet) : ℤ := if Meet D e f then 1 else 0

lemma mt_nonneg (e f : G.edgeSet) : 0 ≤ mt D e f := by unfold mt; split_ifs <;> decide

lemma mt_comm (e f : G.edgeSet) : mt D e f = mt D f e := by
  have : Meet D e f ↔ Meet D f e := ⟨Meet.symm, Meet.symm⟩
  unfold mt
  by_cases h : Meet D e f
  · rw [ite_eq_left h, ite_eq_left (this.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.2 h'))]

/-- A point of a drawn edge is an end of the edge or an interior point. -/
lemma end_or_interior (e : G.edgeSet) (t : unitInterval) :
    (∃ a ∈ e.1, D.pos a = D.curve e t) ∨ t ∈ Set.Ioo (0 : unitInterval) 1 := by
  have h := D.curve_ends e
  rcases eq_or_ne t 0 with rfl | h0
  · left
    have : D.curve e 0 ∈ e.1.map D.pos := by rw [← h]; exact Sym2.mem_mk_left _ _
    exact Sym2.mem_map.1 this
  rcases eq_or_ne t 1 with rfl | h1
  · left
    have : D.curve e 1 ∈ e.1.map D.pos := by rw [← h]; exact Sym2.mem_mk_right _ _
    exact Sym2.mem_map.1 this
  · right
    exact ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩

/-- Edges without a common end that share a point share an interior point. -/
lemma meet_of_disjoint {e f : G.edgeSet} (h : ∀ a, a ∈ e.1 → a ∉ f.1) {p : ℝ × ℝ}
    (h1 : p ∈ Set.range (D.curve e)) (h2 : p ∈ Set.range (D.curve f)) : Meet D e f := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  refine ⟨?_, ?_⟩
  · rintro rfl
    rcases end_or_interior D e 0 with ⟨a, ha, -⟩ | h0
    · exact h a ha ha
    · exact lt_irrefl _ h0.1
  rcases end_or_interior D e s with ⟨a, ha, ha'⟩ | hs'
  · rcases end_or_interior D f t with ⟨b, hb, hb'⟩ | ht'
    · have : a = b := D.pos_injective (by rw [ha', hb', hs, ht])
      exact absurd hb (this ▸ h a ha)
    · exact absurd (by rw [ha', hs, ht]) (D.interior_avoids_vertices f t ht' a)
  · rcases end_or_interior D f t with ⟨b, hb, hb'⟩ | ht'
    · exact absurd (by rw [hb', hs, ht]) (D.interior_avoids_vertices e s hs' b)
    · exact ⟨p, ⟨s, hs', hs⟩, ⟨t, ht', ht⟩⟩

/-- Among any family of different edges, the ordered pairs that meet are at most twice the
crossing points. -/
lemma pairs_le {ι : Type*} [Fintype ι] (D : AdmissibleDrawing G) (φ : ι → G.edgeSet)
    (hφ : Function.Injective φ) (Q : Finset (ι × ι))
    (hQ : ∀ p ∈ Q, Meet D.toDrawing (φ p.1) (φ p.2)) : #Q ≤ 2 * crossingCount D := by
  classical
  have h : ∀ p : ι × ι, ∃ z, p ∈ Q → z ∈ edgeInterior D.toDrawing (φ p.1) ∧
      z ∈ edgeInterior D.toDrawing (φ p.2) := fun p => by
    by_cases hp : p ∈ Q
    · exact (hQ p hp).2.imp fun z hz _ => hz
    · exact ⟨0, fun h => absurd h hp⟩
  choose z hz using h
  refine card_le_mul_card_image_of_maps_to (f := z) ?_ 2 ?_
  · intro p hp
    rw [Set.Finite.mem_toFinset]
    exact ⟨φ p.1, φ p.2, (hQ p hp).1, hz p hp⟩
  · intro b _
    rcases (Q.filter fun a => z a = b).eq_empty_or_nonempty with h | ⟨⟨i, j⟩, hij⟩
    · rw [h]; simp
    · have : (Q.filter fun a => z a = b) ⊆ {(i, j), (j, i)} := by
        rintro ⟨k, l⟩ hkl
        rw [mem_filter] at hij hkl
        have a1 := hz _ hij.1
        have a2 := hz _ hkl.1
        rw [hij.2] at a1
        rw [hkl.2] at a2
        have n1 := (hQ _ hij.1).1
        have n2 := (hQ _ hkl.1).1
        simp only at a1 a2 n1 n2
        have key : ∀ x, b ∈ edgeInterior D.toDrawing (φ x) → x = i ∨ x = j := by
          intro x hx
          by_contra hcon
          push Not at hcon
          have := D.no_triples (φ i) (φ j) (φ x) n1 (fun h => hcon.1 (hφ h).symm)
            (fun h => hcon.2 (hφ h).symm)
          exact Set.eq_empty_iff_forall_notMem.1 this b ⟨⟨a1.1, a1.2⟩, hx⟩
        have n2' : k ≠ l := fun h => n2 (by rw [h])
        rw [mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
        rcases key k a2.1 with rfl | rfl <;> rcases key l a2.2 with rfl | rfl <;> simp_all
      exact (card_le_card this).trans card_le_two

end general

variable {m n : ℕ} {G : SimpleGraph (ZMod m × ZMod n)}

/-- The red edge at `v`. -/
def eR (hR : ∀ v, G.Adj v (v + (1, 0))) (v : ZMod m × ZMod n) : G.edgeSet :=
  ⟨s(v, v + (1, 0)), hR v⟩

/-- The blue edge at `v`. -/
def eB (hB : ∀ v, G.Adj v (v + (0, 1))) (v : ZMod m × ZMod n) : G.edgeSet :=
  ⟨s(v, v + (0, 1)), hB v⟩

/-- The plane as the complex numbers. -/
noncomputable def toC (p : ℝ × ℝ) : ℂ := Complex.equivRealProdCLM.symm p

lemma toC_cont : Continuous toC := Complex.equivRealProdCLM.symm.continuous
lemma toC_inj : Function.Injective toC := Complex.equivRealProdCLM.symm.injective

lemma joined_edge (D : Drawing G) (e : G.edgeSet) (v w : ZMod m × ZMod n)
    (h : e.1 = s(v, w)) :
    JoinedIn (toC '' Set.range (D.curve e)) (toC (D.pos v)) (toC (D.pos w)) := by
  have j : JoinedIn (toC '' Set.range (D.curve e)) (toC (D.curve e 0)) (toC (D.curve e 1)) :=
    ⟨⟨⟨fun t => toC (D.curve e t), toC_cont.comp (D.curve_continuous e)⟩, rfl, rfl⟩,
      fun t => ⟨_, ⟨t, rfl⟩, rfl⟩⟩
  have h' := D.curve_ends e
  rw [h, Sym2.map_mk, Sym2.eq_iff] at h'
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [h1, h2] at j
  · rw [h1, h2] at j; exact j.symm

/-- The system of a drawing. -/
noncomputable def sys (D : Drawing G) (hR : ∀ v, G.Adj v (v + (1, 0)))
    (hB : ∀ v, G.Adj v (v + (0, 1))) : Sys m n where
  P v := toC (D.pos v)
  R v := toC '' Set.range (D.curve (eR hR v))
  B v := toC '' Set.range (D.curve (eB hB v))
  hR v := joined_edge D _ _ _ rfl
  hB v := joined_edge D _ _ _ rfl
  rb v w := mt D (eR hR v) (eB hB w)
  bb v w := mt D (eB hB v) (eB hB w)
  rr v w := mt D (eR hR v) (eR hR w)
  rb0 _ _ := mt_nonneg D _ _
  bb0 _ _ := mt_nonneg D _ _
  rr0 _ _ := mt_nonneg D _ _
  rb1 v w h1 h2 h3 h4 := by
    rintro ⟨z, ⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩
    obtain rfl := toC_inj hpq
    rw [mt, ite_eq_left (meet_of_disjoint D ?_ hp hq)]
    intro a ha hb
    simp only [eR, eB, Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb <;> contradiction
  bb1 v w h1 h2 h3 := by
    rintro ⟨z, ⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩
    obtain rfl := toC_inj hpq
    rw [mt, ite_eq_left (meet_of_disjoint D ?_ hp hq)]
    intro a ha hb
    simp only [eB, Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb <;>
      first | contradiction | exact h1 (add_right_cancel hb)
  rr1 v w h1 h2 h3 := by
    rintro ⟨z, ⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩
    obtain rfl := toC_inj hpq
    rw [mt, ite_eq_left (meet_of_disjoint D ?_ hp hq)]
    intro a ha hb
    simp only [eR, Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb <;>
      first | contradiction | exact h1 (add_right_cancel hb)

lemma two_ne {N : ℕ} (hN : 3 ≤ N) : (1 + 1 : ZMod N) ≠ 0 := by
  have := cast_ne (N := N) 2 0 (by decide) (by omega) (by omega)
  intro h; apply this; push_cast; linear_combination h

lemma family_inj (hm : 3 ≤ m) (hn : 3 ≤ n) (hR : ∀ v, G.Adj v (v + (1, 0)))
    (hB : ∀ v, G.Adj v (v + (0, 1))) : Function.Injective (Sum.elim (eR hR) (eB hB)) := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  have a1 := one_ne hm
  have a2 := one_ne hn
  have b1 := two_ne hm
  have b2 := two_ne hn
  rintro (v | v) (w | w) h <;> replace h := congrArg Subtype.val h <;>
    simp only [Sum.elim_inl, Sum.elim_inr, eR, eB] at h <;> rw [Sym2.eq_iff] at h <;>
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at h
  · rcases h with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rw [Sum.inl.injEq]; exact Prod.ext h1 h2
    · exact absurd (by linear_combination h3 - h1) b1
  · rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · exact absurd (by linear_combination h3 - h1) a1
    · exact absurd (by linear_combination h3 - h1) a1
  · rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · exact absurd (by linear_combination h4 - h2) a2
    · exact absurd (by linear_combination h4 - h2) a2
  · rcases h with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rw [Sum.inr.injEq]; exact Prod.ext h1 h2
    · exact absurd (by linear_combination h4 - h2) b2

theorem count_ge (hm : 3 ≤ m) (hmn : m ≤ n) (hR : ∀ v, G.Adj v (v + (1, 0)))
    (hB : ∀ v, G.Adj v (v + (0, 1))) (D : AdmissibleDrawing G) :
    (m - 2) * n ≤ crossingCount D := by
  classical
  have hn := hm.trans hmn
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  have h1 := lower_bound (sys D.toDrawing hR hB) hm hmn
  set φ := Sum.elim (eR hR) (eB hB) with hφ
  have h2 := pairs_le D φ (family_inj hm hn hR hB)
    (univ.filter fun p => Meet D.toDrawing (φ p.1) (φ p.2)) (fun p hp => (mem_filter.1 hp).2)
  have h3 : ((#(univ.filter fun p : (_ ⊕ _) × (_ ⊕ _) =>
      Meet D.toDrawing (φ p.1) (φ p.2)) : ℕ) : ℤ) =
      ∑ a, ∑ b, mt D.toDrawing (φ a) (φ b) := by
    rw [← Fintype.sum_prod_type' (fun a b => mt D.toDrawing (φ a) (φ b)), card_filter]
    push_cast
    exact sum_congr rfl fun p _ => by unfold mt; congr
  have h4 : ∑ v, ∑ w, mt D.toDrawing (eB hB v) (eR hR w) =
      ∑ v, ∑ w, mt D.toDrawing (eR hR v) (eB hB w) := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => mt_comm _ _ _
  have h5 : ∑ a, ∑ b, mt D.toDrawing (φ a) (φ b) ≤ 2 * crossingCount D := by
    rw [← h3]; exact_mod_cast h2
  simp only [Fintype.sum_sum_type, hφ, Sum.elim_inl, Sum.elim_inr, sum_add_distrib, h4] at h5
  simp only [sys] at h1
  zify [show 2 ≤ m by omega]
  linarith

/-- The edges of the torus grid, over `ZMod`. -/
lemma torus_adj {M N : ℕ} (hm : 3 ≤ M + 1) (hn : 3 ≤ N + 1) :
    (∀ v : ZMod (M + 1) × ZMod (N + 1),
      (SimpleGraph.cycleGraph (M + 1) □ SimpleGraph.cycleGraph (N + 1)).Adj v
        (v + (1, 0) : ZMod (M + 1) × ZMod (N + 1))) ∧
    (∀ v : ZMod (M + 1) × ZMod (N + 1),
      (SimpleGraph.cycleGraph (M + 1) □ SimpleGraph.cycleGraph (N + 1)).Adj v
        (v + (0, 1) : ZMod (M + 1) × ZMod (N + 1))) := by
  have adj : ∀ K : ℕ, 3 ≤ K + 1 → ∀ a : ZMod (K + 1),
      (SimpleGraph.cycleGraph (K + 1)).Adj a (a + 1 : ZMod (K + 1)) := by
    intro K hK a
    have : (a + 1 - a : ZMod (K + 1)).val = 1 := by rw [add_sub_cancel_left]; exact val_one' hK
    exact (SimpleGraph.cycleGraph_adj' (n := K + 1) (u := a) (v := (a + 1 : ZMod (K + 1)))).2
      (Or.inr this)
  exact ⟨fun v => Or.inl ⟨adj M hm v.1, (add_zero v.2).symm⟩,
    fun v => Or.inr ⟨adj N hn v.2, (add_zero v.1).symm⟩⟩

/-- **The lower bound.** Every admissible drawing of `C_m □ C_n`, `3 ≤ m ≤ n`, has at least
`(m - 2) n` crossing points. -/
theorem torus_lower (hm : 3 ≤ m) (hmn : m ≤ n)
    (D : AdmissibleDrawing (SimpleGraph.cycleGraph m □ SimpleGraph.cycleGraph n)) :
    (m - 2) * n ≤ crossingCount D := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  exact count_ge (m := M + 1) (n := N + 1)
    (G := SimpleGraph.cycleGraph (M + 1) □ SimpleGraph.cycleGraph (N + 1)) hm hmn
    (torus_adj hm (hm.trans hmn)).1 (torus_adj hm (hm.trans hmn)).2 D

end TorusGridCrossing
