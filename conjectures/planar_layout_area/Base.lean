import conjectures.planar_layout_area.Fits

/-! Rule 1: a set of nodes always fits in a region of quadratic area. -/

namespace PlanarLayout

open Reg Classical

variable {N : Type*} [Fintype N] {G : SimpleGraph N}

theorem numbering' {α : Type*} (A : Finset α) : ∃ f : α → ℕ, (∀ a ∈ A, f a < A.card) ∧ ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b := by
  refine ⟨fun a => A.toList.idxOf a, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · rw [← Finset.length_toList]; exact List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 ha)
  · exact (List.idxOf_inj (Finset.mem_toList.2 ha)).1 hab

theorem tch_card (hdeg : ∀ v : N, {e | e ∈ G.edgeSet ∧ v ∈ e}.ncard ≤ 4) (S : Finset N) : (tch (.plain G) S).card ≤ 4 * S.card := by
  have h : tch (.plain G) S ⊆ S.biUnion fun v => Finset.univ.filter fun e => e ∈ G.edgeSet ∧ v ∈ e := by
    intro e he
    simp only [tch, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨u, v, rfl, h1, h2⟩ := he
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, h2, h1, Sym2.mem_mk_left _ _⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
  have := hdeg v
  rw [Set.ncard_eq_toFinset_card'] at this
  refine le_trans (Finset.card_le_card ?_) this
  intro e he; simpa using he

/-- Rule 1. -/
theorem rule1 {c r s' : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (hr : 0 < r) (hs' : 0 < s') (hdeg : ∀ v : N, {e | e ∈ G.edgeSet ∧ v ∈ e}.ncard ≤ 4) (S : Finset N) {s : ℝ} (hs : (S.card : ℝ) + 1 ≤ s) :
    Fits (.plain G) c r s' ∅ S (4 / c * (200 * s) ^ 2) := by
  intro V hV _ hA π hπ
  obtain ⟨W, x0, x1, y0, y1, η, T⟩ := hV.tight hc hc' hr hs'
  have hB := T.hB
  have hs1 : 1 ≤ s := by have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
                         linarith
  have hη : 0 ≤ η := by have := hB.hl 0; linarith
  have c2 : c ^ 2 ≤ 1 / 16 := by nlinarith
  have ex : 1600 * η ≤ x1 - x0 := by linarith [T.ex, mul_le_mul_of_nonneg_right c2 T.hx.le]
  have ey : 1600 * η ≤ y1 - y0 := by linarith [T.ey, mul_le_mul_of_nonneg_right c2 T.hy.le]
  have areaW : W.area = V.area := by unfold area; rw [T.pts]
  have up := hB.area_le (by linarith [T.hx]) (by linarith [T.hy])
  rw [areaW] at up
  have key : ∀ {u v : ℝ}, 0 < u → 0 < v → c * v ≤ 2 * (1 + c / 4) * u → 4 / c * (200 * s) ^ 2 ≤ u * v → 200 * s ≤ u := by
    intro u v hu hv h1 h2
    have h3 : c * v ≤ 4 * u := h1.trans (by gcongr; linarith)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h2
    have h4 : (200 * s) ^ 2 ≤ u ^ 2 := by nlinarith
    exact le_of_sq_le_sq h4 hu.le
  have wx := key T.hx T.hy T.ry (hA.trans up)
  have wy := key T.hy T.hx T.rx (by rw [mul_comm (y1 - y0)]; exact hA.trans up)
  -- tracks
  obtain ⟨hπ1, r, hr1, hr2⟩ := hπ
  obtain ⟨f, f1, f2⟩ := numbering' (tch (.plain G) S)
  obtain ⟨g, g1, g2⟩ := numbering' S
  let C := cut (.plain G) S
  let t : Sym2 N → ℕ := fun e => if e ∈ C then r e else C.card + f e
  have hC : C ⊆ tch (.plain G) S := cut_sub_tch
  have hr3 : ∀ e ∈ C, r e < C.card := fun e h => (hr2 e h).1
  have cT : ((tch (.plain G) S).card : ℝ) ≤ 4 * S.card := by exact_mod_cast tch_card hdeg S
  have cC : (C.card : ℝ) ≤ (tch (.plain G) S).card := by exact_mod_cast Finset.card_le_card hC
  have tt : ∀ e ∈ tch (.plain G) S, (t e : ℝ) + 1 ≤ 8 * s := by
    intro e he
    by_cases h : e ∈ C
    · simp only [t, if_pos h]
      have : (r e : ℝ) + 1 ≤ C.card := by exact_mod_cast (hr2 e h).1
      linarith
    · simp only [t, if_neg h]
      have : (f e : ℝ) + 1 ≤ (tch (.plain G) S).card := by exact_mod_cast f1 e he
      push_cast; linarith
  let m : ℤ := ⌈(y0 + y1) / 2⌉
  have m0 : (y0 + y1) / 2 ≤ m := Int.le_ceil _
  have m1 : (m : ℝ) < (y0 + y1) / 2 + 1 := Int.ceil_lt_add_one _
  let O : Sym2 N → Pin → Prop := fun e q => e ∈ C ∧ q = π e
  let I : Sym2 N → Pin → Prop := fun e q => ∃ u ∈ S, u ∈ e ∧ q = (.L, m + g u)
  have R : RingHyp W (24 * s) (tch (.plain G) S) t O I (lamOf c) x0 x1 y0 y1 η :=
    { hB := hB, h0 := lamOf_nonneg hc
      h1 := by
        unfold lamOf
        have : c ^ 3 ≤ 1 := pow_le_one₀ hc.le (by linarith)
        linarith
      hw := by linarith
      hh := by linarith
      hT := by
        intro e he e' he' h
        by_cases h1 : e ∈ C <;> by_cases h2 : e' ∈ C
        · simp only [t, if_pos h1, if_pos h2] at h; exact hr1 e h1 e' h2 h
        · simp only [t, if_pos h1, if_neg h2] at h; have := hr3 e h1; omega
        · simp only [t, if_neg h1, if_pos h2] at h; have := hr3 e' h2; omega
        · simp only [t, if_neg h1, if_neg h2] at h; exact f2 e he e' he' (by omega)
      hrho := fun e he => by linarith [tt e he]
      hO := by
        rintro e he q ⟨h, rfl⟩
        simp only [t, if_pos h]
        exact (T.far _ _ (by positivity) (hr2 e h).2).1
      hI := by
        rintro e he q ⟨u, hu, -, rfl⟩
        have : (g u : ℝ) + 1 ≤ S.card := by exact_mod_cast g1 u hu
        have g0 : (0 : ℝ) ≤ g u := Nat.cast_nonneg _
        have t1 := tt e he
        have t0 : (0 : ℝ) ≤ t e := Nat.cast_nonneg _
        have far : W.Far (.L, m + g u) (2 * (24 * s) + 10) := ?_
        exact ⟨far.mono (by linarith), far.mono (by linarith)⟩
        constructor
        · have h1 := (hB.hb (W.l ((m + g u : ℤ) : ℝ))).2
          change W.b (W.l ((m + g u : ℤ) : ℝ)) + _ ≤ ((m + g u : ℤ) : ℝ)
          have h2 : ((m + g u : ℤ) : ℝ) = m + g u := by push_cast; rfl
          linarith
        · have h1 := (hB.ht (W.l ((m + g u : ℤ) : ℝ))).1
          change ((m + g u : ℤ) : ℝ) ≤ W.t (W.l ((m + g u : ℤ) : ℝ)) - _
          have h2 : ((m + g u : ℤ) : ℝ) = m + g u := by push_cast; rfl
          linarith }
  have finA : ∀ P : Sym2 N → Prop, {e | P e}.Finite := fun P => Set.toFinite _
  refine ⟨fun u => (W.shrink (24 * s)).pt (.L, m + g u), fun e => {p | e ∈ tch (.plain G) S ∧ p ∈ ringSet W (24 * s) t O I e}, fun e p hp => ?_, fun p => ?_, ?_, ?_⟩
  · rw [← T.lat]; exact R.sub hp.1 hp.2
  · refine (R.load (a := 1) (b := 4) (fun q => ?_) (fun q => ?_) p).trans (by norm_num [Load])
    · rw [Set.ncard_le_one (finA _)]
      rintro e ⟨-, he, h⟩ e' ⟨-, he', h'⟩
      exact hπ1 e he e' he' (h.symm.trans h')
    · by_cases hq : ∃ u ∈ S, q = (.L, m + g u)
      · obtain ⟨u, hu, rfl⟩ := hq
        refine (Set.ncard_le_ncard ?_ (finA _)).trans (hdeg u)
        rintro e ⟨he, u', hu', h1, h2⟩
        have : u' = u := g2 u' hu' u hu (by have := congrArg Prod.snd h2; simp only at this; omega)
        subst this
        refine ⟨?_, h1⟩
        induction e with
        | _ a b => exact (mem_tch.1 he).1
      · have : {e | e ∈ tch (.plain G) S ∧ I e q} = ∅ := by
          ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨-, u, hu, -, h⟩; exact hq ⟨u, hu, h⟩
        rw [this]; simp
  · intro u hu v hv huv
    have he := mem_tch.2 ⟨huv, Or.inl hu⟩
    obtain ⟨p0, -, h⟩ := R.joined he
    have := (h _ ⟨u, hu, Sym2.mem_mk_left _ _, rfl⟩).symm.trans (h _ ⟨v, hv, Sym2.mem_mk_right _ _, rfl⟩)
    exact Joined.mono (T := {p | s(u, v) ∈ tch (.plain G) S ∧ p ∈ ringSet W (24 * s) t O I s(u, v)}) (fun p hp => ⟨he, hp⟩) this
  · intro u hu v hv huv
    have he : s(u, v) ∈ C := mem_cut.2 ⟨huv, Or.inl ⟨hu, hv⟩⟩
    obtain ⟨p0, h', h⟩ := R.joined (hC he)
    rw [← (T.far _ _ (by positivity) (hr2 _ he).2).2]
    have := (h _ ⟨u, hu, Sym2.mem_mk_left _ _, rfl⟩).symm.trans (h' _ ⟨he, rfl⟩)
    exact Joined.mono (T := {p | s(u, v) ∈ tch (.plain G) S ∧ p ∈ ringSet W (24 * s) t O I s(u, v)}) (fun p hp => ⟨hC he, hp⟩) this

end PlanarLayout
