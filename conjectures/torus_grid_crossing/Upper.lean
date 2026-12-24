import conjectures.torus_grid_crossing.Curves
import conjectures.torus_grid_crossing.Link

/-!
# The drawing with `(m - 2) n` crossings
-/

namespace TorusGridCrossing

open Set

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The interior of an edge, as a set in the plane. -/
def inner (a : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n)) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ cyl n (lift m n a t) = p}

/-- A closing arc and a circle cross transversally. -/
lemma proper (hm : 3 ≤ m) {a c : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n)} {p : ℝ × ℝ}
    (h : IsX a c p) : ProperCrossing (inner c) (inner a) p := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨v, w, rfl, rfl, hv, hwv, i0, i1, rfl⟩ := h
  set j : ℝ := (w.2.val : ℝ) with hj
  set i : ℝ := (w.1.val : ℝ) with hi
  have hvj : (v.2.val : ℝ) = j := by rw [hj, hwv]
  have hi0 : 1 ≤ i := by rw [hi]; exact_mod_cast i0
  have hi1 : i + 1 ≤ m - 1 := by
    have : ((w.1.val + 1 + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast i1
    push_cast at this; linarith
  have bc := bump_cont m
  let S : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p => (j + p.1 + bump m (i + p.2), i + p.2)
      invFun := fun q => (q.1 - j - bump m q.2, q.2 - i)
      left_inv := fun p => by ext <;> simp; ring
      right_inv := fun q => by ext <;> simp; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hS : ∀ p, S p = (j + (p.1 + bump m (i + p.2)), i + p.2) := fun p => by
    change (j + p.1 + bump m (i + p.2), i + p.2) = _
    rw [add_assoc]
  let r : Set (ℝ × ℝ) := {p | (-1 / 2 < p.2 ∧ p.2 < 1 / 2) ∧
    (0 < p.1 + bump m (i + p.2) ∧ p.1 + bump m (i + p.2) < 1)}
  have hr : IsOpen r := by
    have c2 : Continuous fun p : ℝ × ℝ => p.1 + bump m (i + p.2) := by fun_prop
    have o1 : IsOpen {p : ℝ × ℝ | -1 / 2 < p.2} := isOpen_lt continuous_const continuous_snd
    have o2 : IsOpen {p : ℝ × ℝ | p.2 < 1 / 2} := isOpen_lt continuous_snd continuous_const
    have o3 : IsOpen {p : ℝ × ℝ | 0 < p.1 + bump m (i + p.2)} := isOpen_lt continuous_const c2
    have o4 : IsOpen {p : ℝ × ℝ | p.1 + bump m (i + p.2) < 1} := isOpen_lt c2 continuous_const
    exact (o1.inter o2).inter (o3.inter o4)
  have hb : ∀ h, 0 < h → h < (m : ℝ) - 1 → 0 < bump m h ∧ bump m h < 1 := fun h h0 h1 =>
    ⟨bump_pos hm h0 h1, bump_lt hm h⟩
  have e0 : cyl n (j + bump m i, i) = (cyl n ∘ S) (0, 0) := by
    simp only [Function.comp_apply, hS, zero_add, add_zero]
  rw [e0]
  refine proper_of_map (cyl n ∘ S) ((cyl_cont n).comp S.continuous) ((cyl_open hn).comp S.isOpenMap) r hr
    ?_ _ _ ?_ ?_ ?_
  · rintro ⟨u, y⟩ ⟨-, h1, h2⟩ ⟨u', y'⟩ ⟨-, h1', h2'⟩ h
    simp only at h1 h2 h1' h2'
    simp only [Function.comp_apply, hS] at h
    rw [cyl_eq hn] at h
    obtain ⟨hy, k, hk⟩ := h
    have hy' : y = y' := by linarith
    subst hy'
    have := (coord (ZMod.val_lt w.2) (ZMod.val_lt w.2) (by linarith) (by linarith) hk).2
    rw [Prod.mk.injEq]; exact ⟨by linarith, rfl⟩
  · have := hb i (by linarith) (by linarith)
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    simpa using this
  · rintro ⟨u, y⟩ ⟨⟨y0, y1⟩, h1, h2⟩
    simp only at y0 y1 h1 h2
    simp only [Function.comp_apply, hS]
    constructor
    · rintro ⟨t, t0, t1, ht⟩
      rw [lift_circle, cyl_eq hn] at ht
      linarith [ht.1]
    · intro hy
      subst hy
      refine ⟨u + bump m (i + 0), h1, h2, ?_⟩
      rw [lift_circle, add_zero]
  · rintro ⟨u, y⟩ ⟨⟨y0, y1⟩, h1, h2⟩
    simp only at y0 y1 h1 h2
    simp only [Function.comp_apply, hS]
    have hb' := hb (i + y) (by linarith) (by linarith)
    constructor
    · rintro ⟨t, t0, t1, ht⟩
      rw [lift_arc hv, cyl_eq hn, hvj] at ht
      obtain ⟨hy, k, hk⟩ := ht
      rw [hy] at hk
      have := (coord (ZMod.val_lt w.2) (ZMod.val_lt w.2) (by linarith) (by linarith) hk).2
      linarith
    · intro hu
      subst hu
      have hm1 : (0 : ℝ) < m - 1 := by linarith
      have e : ((m : ℝ) - 1) * ((i + y) / (m - 1)) = i + y := by field_simp
      refine ⟨(i + y) / (m - 1), div_pos (by linarith) hm1, ?_, ?_⟩
      · rw [div_lt_one hm1]; linarith
      · rw [lift_arc hv, hvj, e, zero_add]

variable {G : SimpleGraph (ZMod m × ZMod n)}

lemma val_succ {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a : ZMod N) :
    (a + 1).val = if a.val + 1 < N then a.val + 1 else 0 := by
  have h := ZMod.val_lt a
  rw [ZMod.val_add, val_one' hN]
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · have : a.val + 1 = N := by omega
    rw [this, Nat.mod_self]

/-- The ends of the curves are the ends of the edges. -/
lemma ends (hm : 3 ≤ m) (hn : 3 ≤ n) (hR : ∀ v, G.Adj v (v + (1, 0)))
    (hB : ∀ v, G.Adj v (v + (0, 1))) (a : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n)) :
    s(cyl n (lift m n a 0), cyl n (lift m n a 1)) =
      (Sum.elim (eR hR) (eB hB) a).1.map fun v => cyl n (v.2.val, v.1.val) := by
  have hn0 : 0 < n := by omega
  rcases a with v | v
  · simp only [Sum.elim_inl, eR, Sym2.map_mk, Prod.fst_add, Prod.snd_add, add_zero, val_succ hm]
    by_cases hv : v.1.val + 1 < m
    · rw [lift_path hv, lift_path hv]
      simp [hv]
    · rw [lift_arc hv, lift_arc hv, Sym2.eq_swap]
      have : (v.1.val : ℝ) = m - 1 := by
        rw [last hv, Nat.cast_sub (by omega)]; simp
      simp [hv, this, bump_zero, bump_end]
  · simp only [Sum.elim_inr, eB, Sym2.map_mk, Prod.fst_add, Prod.snd_add, add_zero, val_succ hn]
    rw [lift_circle, lift_circle, add_zero]
    by_cases hv : v.2.val + 1 < n
    · simp [hv]
    · have h1 : (v.2.val : ℝ) + 1 = n := by
        have := ZMod.val_lt v.2
        exact_mod_cast (by omega : v.2.val + 1 = n)
      have h2 : cyl n ((n : ℝ), (v.1.val : ℝ)) = cyl n (0, (v.1.val : ℝ)) :=
        (cyl_eq hn0 _ _ _ _).2 ⟨rfl, 1, by simp⟩
      simp only [hv, ite_false, Nat.cast_zero, h1, h2]

/-- The drawing, given that `G` has no other edges. -/
noncomputable def base (hm : 3 ≤ m) (hn : 3 ≤ n) (hR : ∀ v, G.Adj v (v + (1, 0)))
    (hB : ∀ v, G.Adj v (v + (0, 1)))
    (φ : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n) ≃ G.edgeSet)
    (hφ : ∀ a, φ a = Sum.elim (eR hR) (eB hB) a) : Drawing G where
  pos v := cyl n (v.2.val, v.1.val)
  pos_injective v w h := by
    have hn0 : 0 < n := by omega
    rw [cyl_eq hn0] at h
    obtain ⟨h1, k, hk⟩ := h
    have := (coord (ZMod.val_lt v.2) (ZMod.val_lt w.2) (s := 0) (t := 0) (by norm_num)
      (by norm_num) (k := k) (by linarith)).1
    exact ext_val (by exact_mod_cast h1) this
  curve e t := cyl n (lift m n (φ.symm e) t)
  curve_continuous e := (cyl_cont n).comp ((lift_cont _).comp continuous_subtype_val)
  curve_injective e s t h := Subtype.ext (lift_inj hm hn _ s.2.1 s.2.2 t.2.1 t.2.2 h)
  curve_ends e := by
    have := ends hm hn hR hB (φ.symm e)
    rw [← hφ, φ.apply_symm_apply] at this
    simpa using this
  interior_avoids_vertices e t ht v := avoid hm _ ht.1 ht.2 v

section count

variable (hm : 3 ≤ m) (hn : 3 ≤ n) (hR : ∀ v, G.Adj v (v + (1, 0)))
  (hB : ∀ v, G.Adj v (v + (0, 1))) (φ : (ZMod m × ZMod n) ⊕ (ZMod m × ZMod n) ≃ G.edgeSet)
  (hφ : ∀ a, φ a = Sum.elim (eR hR) (eB hB) a)

lemma inner_eq (e : G.edgeSet) :
    edgeInterior (base hm hn hR hB φ hφ) e = inner (φ.symm e) := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht.1, ht.2, rfl⟩
  · rintro ⟨t, t0, t1, rfl⟩; exact ⟨⟨t, t0.le, t1.le⟩, ⟨t0, t1⟩, rfl⟩

/-- Two edges with a common interior point are a closing arc and a circle. -/
lemma cross' {e f : G.edgeSet} (hne : e ≠ f) {p : ℝ × ℝ}
    (h1 : p ∈ edgeInterior (base hm hn hR hB φ hφ) e)
    (h2 : p ∈ edgeInterior (base hm hn hR hB φ hφ) f) :
    IsX (φ.symm e) (φ.symm f) p ∨ IsX (φ.symm f) (φ.symm e) p := by
  rw [inner_eq] at h1 h2
  obtain ⟨s, s0, s1, rfl⟩ := h1
  obtain ⟨t, t0, t1, ht⟩ := h2
  exact cross hm _ _ (fun h => hne (φ.symm.injective h)) s0 s1 t0 t1 ht.symm

/-- The crossing points of the drawing. -/
noncomputable def pts (m n : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact (Finset.Icc 1 (m - 2) ×ˢ Finset.range n).image
    fun q => cyl n ((q.2 : ℝ) + bump m q.1, q.1)

omit [NeZero m] [NeZero n] in
lemma card_pts (hm : 3 ≤ m) (hn : 3 ≤ n) : (pts m n).card = (m - 2) * n := by
  classical
  unfold pts
  rw [Finset.card_image_of_injOn]
  · simp
  · rintro ⟨i, j⟩ h ⟨i', j'⟩ h' he
    simp only [Finset.coe_product, Finset.coe_Icc, Finset.coe_range, mem_prod, mem_Icc,
      mem_Iio] at h h'
    simp only at he
    rw [cyl_eq (by omega)] at he
    obtain ⟨h1, k, hk⟩ := he
    rw [h1] at hk
    rw [Prod.mk.injEq]
    exact ⟨by exact_mod_cast h1, (coord h.2 h'.2 (by linarith) (by linarith) hk).1⟩

lemma crossingPoints_eq : crossingPoints (base hm hn hR hB φ hφ) = (pts m n : Set (ℝ × ℝ)) := by
  classical
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have key : ∀ a c p, IsX (m := m) (n := n) a c p → p ∈ (pts m n : Set (ℝ × ℝ)) := by
    rintro a c p ⟨v, w, -, -, -, -, i0, i1, rfl⟩
    unfold pts
    rw [Finset.coe_image]
    refine ⟨(w.1.val, w.2.val), ?_, rfl⟩
    simp only [Finset.coe_product, Finset.coe_Icc, Finset.coe_range, mem_prod, mem_Icc, mem_Iio]
    exact ⟨⟨i0, by omega⟩, ZMod.val_lt _⟩
  ext p
  constructor
  · rintro ⟨e, f, hne, h1, h2⟩
    rcases cross' hm hn hR hB φ hφ hne h1 h2 with h | h
    · exact key _ _ _ h
    · exact key _ _ _ h
  · intro hp
    unfold pts at hp
    rw [Finset.coe_image] at hp
    obtain ⟨⟨i, j⟩, hq, rfl⟩ := hp
    simp only [Finset.coe_product, Finset.coe_Icc, Finset.coe_range, mem_prod, mem_Icc,
      mem_Iio] at hq
    obtain ⟨⟨i0, i1⟩, hj⟩ := hq
    have i0' : (1 : ℝ) ≤ i := by exact_mod_cast i0
    have i1' : (i : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : i + 2 ≤ m)
    have ej : ((j : ZMod n)).val = j := ZMod.val_natCast_of_lt hj
    have ei : ((i : ZMod m)).val = i := ZMod.val_natCast_of_lt (by omega)
    have el : ((m - 1 : ℕ) : ZMod m).val = m - 1 := ZMod.val_natCast_of_lt (by omega)
    refine ⟨φ (.inl (((m - 1 : ℕ) : ZMod m), (j : ZMod n))), φ (.inr ((i : ZMod m), (j : ZMod n))),
      fun h => by simpa using φ.injective h, ?_, ?_⟩
    · rw [inner_eq, φ.symm_apply_apply]
      have hm1 : (0 : ℝ) < m - 1 := by linarith
      have e : ((m : ℝ) - 1) * (i / (m - 1)) = i := by field_simp
      refine ⟨i / (m - 1), div_pos (by linarith) hm1, ?_, ?_⟩
      · rw [div_lt_one hm1]; linarith
      · rw [lift_arc (by simp only [el]; omega), e]; simp only [ej]
    · rw [inner_eq, φ.symm_apply_apply]
      refine ⟨bump m i, bump_pos hm (by linarith) (by linarith), bump_lt hm _, ?_⟩
      rw [lift_circle]; simp only [ej, ei]

/-- The drawing is admissible. -/
noncomputable def good : AdmissibleDrawing G where
  toDrawing := base hm hn hR hB φ hφ
  crossings_finite := by rw [crossingPoints_eq]; exact Finset.finite_toSet _
  crossings_proper e f hne p h1 h2 := by
    rw [inner_eq, inner_eq]
    rcases cross' hm hn hR hB φ hφ hne h1 h2 with h | h
    · exact (proper hm h).symm
    · exact proper hm h
  no_triples e f g hef heg hfg := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨⟨h1, h2⟩, h3⟩
    rcases cross' hm hn hR hB φ hφ hef h1 h2 with ⟨v, w, a1, a2, -⟩ | ⟨v, w, a1, a2, -⟩ <;>
      rcases cross' hm hn hR hB φ hφ heg h1 h3 with ⟨v', w', b1, b2, -⟩ | ⟨v', w', b1, b2, -⟩ <;>
      rcases cross' hm hn hR hB φ hφ hfg h2 h3 with ⟨v'', w'', c1, c2, -⟩ | ⟨v'', w'', c1, c2, -⟩ <;>
      simp_all

lemma good_count : crossingCount (good hm hn hR hB φ hφ) = (m - 2) * n := by
  rw [← card_pts hm hn]
  unfold crossingCount
  congr 1
  ext p
  rw [Set.Finite.mem_toFinset]
  change p ∈ crossingPoints (base hm hn hR hB φ hφ) ↔ _
  rw [crossingPoints_eq]; rfl

end count

end TorusGridCrossing
