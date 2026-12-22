import conjectures.steinitz_polynomial_grid.Count

/-! A convex polyhedron with triangular faces gives a triangulated sphere (section 1 of `PROOF.md`): existence of the
facets, two at every edge, connected links, connected graph. -/

namespace PolyhedraGrid

open Finset Classical Sphere

variable {n : ℕ} {p : Fin n → Fin 3 → ℝ}

theorem af_const {u : Fin 3 → ℝ} (H : IsTriangulatedPolyhedron p) {x : Fin n} (h : ∀ i, af u p x i = 0) (k : Fin 3) : u k = 0 := by
  have key : ∀ q : Fin 3 → ℝ, u ⬝ᵥ q = u ⬝ᵥ p x := by
    intro q
    have hq : q ∈ affineSpan ℝ (Set.range p) := by rw [H.solid]; exact AffineSubspace.mem_top _ _ _
    refine affineSpan_induction (p := fun q => u ⬝ᵥ q = u ⬝ᵥ p x) hq ?_ ?_
    · rintro _ ⟨i, rfl⟩; have := h i; rw [af_dot] at this; linarith
    · intro c a b d ha hb hd
      simp only [vsub_eq_sub, vadd_eq_add, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      rw [ha, hb, hd]; ring
  have e1 := key 0; have e2 := key (Pi.single k 1)
  rw [dotProduct_zero] at e1; rw [dotProduct_single, mul_one] at e2
  rw [e2, ← e1]

theorem corner_af (H : IsTriangulatedPolyhedron p) (x : Fin n) : ∃ g : Fin 3 → ℝ, ∀ v, v ≠ x → 0 < af g p x v := by
  obtain ⟨u, -, h⟩ := (H.corner x).af (mem_singleton_self x)
  exact ⟨u, fun v hv => h v (by simpa using hv)⟩

theorem ne_coord (H : IsTriangulatedPolyhedron p) {x y : Fin n} (h : x ≠ y) : ∃ k, p y k - p x k ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g, hg⟩ := corner_af H x
  have := hg y h.symm
  unfold af at this; rw [hcon, hcon, hcon] at this; linarith

theorem nondeg (H : IsTriangulatedPolyhedron p) {x y : Fin n} (h : x ≠ y) : ∃ v w, 0 < vol p x y v w := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ v w, vol p x y v w = 0 := fun v w => le_antisymm (hcon v w) (by have := hcon w v; rw [vol_swap'] at this; linarith)
  have h1 : ∀ v k, nrm p x y v k = 0 := fun v k => af_const H (x := x) (fun w => by rw [af_nrm]; exact h0 v w) k
  obtain ⟨k, hk⟩ := ne_coord H h
  have e0 : ∀ v, af (fun j => if j = 0 then 0 else if j = 1 then -(p y 2 - p x 2) else p y 1 - p x 1) p x v = 0 := fun v => by
    have := h1 v 0; unfold nrm at this; simp only [if_true] at this
    unfold af; simp only [Fin.isValue, if_true, one_ne_zero, if_false, Fin.reduceEq]; linarith
  have e1 : ∀ v, af (fun j => if j = 0 then p y 2 - p x 2 else if j = 1 then 0 else -(p y 0 - p x 0)) p x v = 0 := fun v => by
    have := h1 v 1; unfold nrm at this; simp only [Fin.isValue, one_ne_zero, if_false, if_true] at this
    unfold af; simp only [Fin.isValue, if_true, one_ne_zero, if_false, Fin.reduceEq]; linarith
  have z2 := af_const H e0 1; have z1 := af_const H e0 2; have z0 := af_const H e1 2
  simp only [Fin.isValue, if_true, one_ne_zero, if_false, Fin.reduceEq] at z0 z1 z2
  fin_cases k
  · exact hk (by show p y 0 - p x 0 = 0; linarith)
  · exact hk (by show p y 1 - p x 1 = 0; linarith)
  · exact hk (by show p y 2 - p x 2 = 0; linarith)

/-- a plane through three corners with all others on one side, possibly on it: then none is on it -/
theorem fac_of (H : IsTriangulatedPolyhedron p) {x y w : Fin n} (h1 : x ≠ y) (h2 : y ≠ w) (h3 : w ≠ x)
    (h : ∀ v, 0 ≤ vol p x y w v) (h' : ∃ v, 0 < vol p x y w v) : Fac p x y w := by
  let Q : Finset (Fin n) := {v | vol p x y w v = 0}
  have hQ : IsFace p Q := by
    refine isFace_of (u := nrm p x y w) (x := x) (fun i hi => ?_) (fun i hi => ?_)
    · rw [af_nrm]; simpa [Q] using hi
    · rw [af_nrm]; simp only [Q, mem_filter, mem_univ, true_and] at hi; exact lt_of_le_of_ne (h i) (Ne.symm hi)
  have hne : Q ≠ univ := by
    intro he
    obtain ⟨v, hv⟩ := h'
    have : v ∈ Q := by rw [he]; exact mem_univ _
    simp only [Q, mem_filter, mem_univ, true_and] at this; linarith
  have hsub : ({x, y, w} : Finset (Fin n)) ⊆ Q := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi
    simp only [Q, mem_filter, mem_univ, true_and]
    rcases hi with rfl | rfl | rfl
    exacts [vol_1 _ _ _ _, vol_2 _ _ _ _, vol_3 _ _ _ _]
  have hc : #({x, y, w} : Finset (Fin n)) = 3 := by simp [h1, h2, h3.symm]
  have he := eq_of_subset_of_card_le hsub (by rw [hc]; exact H.triangle Q hQ hne)
  refine ⟨h1, h2, h3, fun v v1 v2 v3 => lt_of_le_of_ne (h v) fun h0 => ?_⟩
  have : v ∈ ({x, y, w} : Finset (Fin n)) := by rw [he]; simpa [Q] using h0.symm
  simp only [mem_insert, mem_singleton] at this
  tauto

/-- a supporting plane through `x y`, not containing `w0`, is turned around `x y` until it meets another corner -/
theorem turn (H : IsTriangulatedPolyhedron p) {x y w0 : Fin n} (hxy : x ≠ y) {u : Fin 3 → ℝ} (h0 : af u p x y = 0)
    (hn : ∀ v, 0 ≤ af u p x v) (hw : 0 < af u p x w0) (hM : ∀ v, af u p x v = 0 → 0 ≤ vol p x y v w0) :
    ∃ w, 0 < af u p x w ∧ Fac p y x w := by
  obtain ⟨w, hwm, hmin⟩ := exists_min_image ({w | 0 < af u p x w} : Finset (Fin n)) (fun w => vol p x y w w0 / af u p x w)
    ⟨w0, by simpa using hw⟩
  simp only [mem_filter, mem_univ, true_and] at hwm hmin
  have key : ∀ v, vol p y x w v * af u p x w0 = af u p x w * vol p x y v w0 - vol p x y w w0 * af u p x v := by
    intro v
    have := four u p x y v w w0
    rw [h0] at this
    have e : vol p y x w v = vol p x y v w := by unfold vol; ring
    rw [e]; linarith
  have hnn : ∀ v, 0 ≤ vol p y x w v := by
    intro v
    refine nonneg_of_mul_nonneg_left (b := af u p x w0) ?_ hw
    rw [key]
    rcases (hn v).lt_or_eq with h | h
    · have := (div_le_div_iff₀ hwm h).1 (hmin v h); linarith
    · rw [← h, mul_zero, sub_zero]; exact mul_nonneg hwm.le (hM v h.symm)
  refine ⟨w, hwm, fac_of H hxy.symm ?_ ?_ hnn ?_⟩
  · rintro rfl; rw [af_self] at hwm; exact lt_irrefl _ hwm
  · rintro rfl; rw [h0] at hwm; exact lt_irrefl _ hwm
  · by_contra hcon
    push Not at hcon
    have hz : ∀ v, af u p x w * vol p x y v w0 = vol p x y w w0 * af u p x v := fun v => by
      have := key v; rw [le_antisymm (hcon v) (hnn v), zero_mul] at this; linarith
    have e1 : vol p x y w w0 = 0 := by
      have := hz w0; rw [vol_3, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hw.ne'
    have e2 : ∀ v, vol p x y w0 v = 0 := fun v => by
      have := hz v; rw [e1, zero_mul] at this
      have := (mul_eq_zero.1 this).resolve_left hwm.ne'
      rw [vol_swap', this, neg_zero]
    have e3 : ∀ k, nrm p x y w0 k = 0 := af_const H (x := x) fun v => by rw [af_nrm]; exact e2 v
    have z0 := e3 0; have z1 := e3 1; have z2 := e3 2
    unfold nrm at z0 z1 z2; simp only [Fin.isValue, if_true, one_ne_zero, if_false, Fin.reduceEq] at z0 z1 z2
    obtain ⟨k, hk⟩ := ne_coord H hxy
    refine hk ((mul_eq_zero.1 (?_ : (p y k - p x k) * af u p x w0 = 0)).resolve_right hw.ne')
    unfold af at h0 ⊢
    fin_cases k
    · show (p y 0 - p x 0) * _ = 0
      linear_combination (p w0 0 - p x 0) * h0 + u 1 * z2 - u 2 * z1
    · show (p y 1 - p x 1) * _ = 0
      linear_combination (p w0 1 - p x 1) * h0 - u 0 * z2 + u 2 * z0
    · show (p y 2 - p x 2) * _ = 0
      linear_combination (p w0 2 - p x 2) * h0 + u 0 * z1 - u 1 * z0

/-- two triangles at every edge -/
theorem fac_back (H : IsTriangulatedPolyhedron p) {x y z : Fin n} (h : Fac p x y z) : ∃ w, w ≠ z ∧ Fac p y x w := by
  obtain ⟨w0, h1, h2, h3⟩ : ∃ w0, w0 ≠ x ∧ w0 ≠ y ∧ w0 ≠ z := by
    by_contra hcon
    push Not at hcon
    obtain ⟨v, w, hvw⟩ := nondeg H h.1
    have key : ∀ v, v = x ∨ v = y ∨ v = z := fun v => by have := hcon v; tauto
    have e : vol p x y v w = 0 := by
      rcases key v with rfl | rfl | rfl <;> rcases key w with rfl | rfl | rfl <;> unfold vol <;> ring
    linarith
  obtain ⟨w, hw, hf⟩ := turn H (w0 := w0) h.1 (u := nrm p x y z) (by rw [af_nrm, vol_2]) (fun v => by rw [af_nrm]; exact h.nonneg v)
    (by rw [af_nrm]; exact h.2.2.2 w0 h1 h2 h3) (fun v hv => by
      rw [af_nrm] at hv
      by_cases v1 : v = x
      · rw [v1]; exact le_of_eq (by unfold vol; ring)
      by_cases v2 : v = y
      · rw [v2]; exact le_of_eq (by unfold vol; ring)
      by_cases v3 : v = z
      · rw [v3]; exact (h.2.2.2 w0 h1 h2 h3).le
      exact absurd (h.2.2.2 v v1 v2 v3) (by rw [hv]; exact lt_irrefl _))
  refine ⟨w, ?_, hf⟩
  rintro rfl; rw [af_nrm, vol_3] at hw; exact lt_irrefl _ hw

theorem Fac.cyc {x y z : Fin n} (h : Fac p x y z) : Fac p y z x :=
  ⟨h.2.1, h.2.2.1, h.1, fun w h1 h2 h3 => by rw [vol_cyc]; exact h.2.2.2 w h3 h1 h2⟩

/-- every corner is in a triangle -/
theorem exists_fac (H : IsTriangulatedPolyhedron p) (x : Fin n) : ∃ y z, Fac p x y z := by
  obtain ⟨g, hg⟩ := corner_af H x
  obtain ⟨y1, hy1⟩ : ∃ y, y ≠ x := by
    by_contra hcon
    push Not at hcon
    have := af_const H (x := x) (u := fun _ => 1) (fun i => by rw [hcon i]; exact af_self _ _ _) 0
    exact one_ne_zero this
  obtain ⟨v1, w1, hvw⟩ := nondeg H hy1.symm
  let m := nrm p x y1 w1
  have m1 : af m p x y1 = 0 := by simp only [m]; rw [af_nrm, vol_2]
  have m2 : af m p x v1 ≠ 0 := by
    simp only [m]; rw [af_nrm, vol_swap']; intro h; linarith
  obtain ⟨y, hy, hmin⟩ := exists_min_image ({v | v ≠ x} : Finset (Fin n)) (fun v => af m p x v / af g p x v) ⟨y1, by simpa using hy1⟩
  simp only [mem_filter, mem_univ, true_and] at hy hmin
  set μ := af m p x y / af g p x y with hμ
  let l : Fin 3 → ℝ := fun k => 1 * m k + (-μ) * g k
  have e : ∀ v, af l p x v = af m p x v - μ * af g p x v := fun v => by simp only [l]; rw [af_lin]; ring
  have hl : ∀ v, 0 ≤ af l p x v := fun v => by
    by_cases hv : v = x
    · rw [hv, af_self]
    · rw [e]; have := (le_div_iff₀ (hg v hv)).1 (hmin v hv); linarith
  have hly : af l p x y = 0 := by rw [e, hμ, div_mul_cancel₀ _ (hg y hy).ne', sub_self]
  obtain ⟨w0, hw0⟩ : ∃ w0, 0 < af l p x w0 := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ v, af m p x v = μ * af g p x v := fun v => by have := le_antisymm (hcon v) (hl v); rw [e] at this; linarith
    have := hz y1; rw [m1] at this
    have h0 : μ = 0 := (mul_eq_zero.1 this.symm).resolve_right (hg y1 hy1).ne'
    exact m2 (by rw [hz, h0, zero_mul])
  -- if the plane has a third corner, it is on the right side for `x y` or for `y x`
  let Q : Finset (Fin n) := {v | af l p x v = 0}
  have hQ : IsFace p Q := by
    refine isFace_of (u := l) (x := x) (fun i hi => by simpa [Q] using hi) (fun i hi => ?_)
    simp only [Q, mem_filter, mem_univ, true_and] at hi; exact lt_of_le_of_ne (hl i) (Ne.symm hi)
  have hQ3 : #Q ≤ 3 := H.triangle Q hQ (by
    intro he
    have : w0 ∈ Q := by rw [he]; exact mem_univ _
    simp only [Q, mem_filter, mem_univ, true_and] at this; linarith)
  have hthird : ∀ z v, z ≠ x → z ≠ y → af l p x z = 0 → af l p x v = 0 → v = x ∨ v = y ∨ v = z := by
    intro z v z1 z2 hz hv
    have hsub : ({x, y, z} : Finset (Fin n)) ⊆ Q := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi
      simp only [Q, mem_filter, mem_univ, true_and]
      rcases hi with rfl | rfl | rfl
      exacts [af_self _ _ _, hly, hz]
    have he := eq_of_subset_of_card_le hsub (by rw [show #({x, y, z} : Finset (Fin n)) = 3 by simp [hy.symm, z1.symm, z2.symm]]; exact hQ3)
    have : v ∈ ({x, y, z} : Finset (Fin n)) := by rw [he]; simpa [Q] using hv
    simpa using this
  have hzero : ∀ v, v = x ∨ v = y → vol p x y v w0 = 0 := by
    rintro v (rfl | rfl) <;> unfold vol <;> ring
  by_cases hM : ∀ v, af l p x v = 0 → 0 ≤ vol p x y v w0
  · obtain ⟨w, -, hf⟩ := turn H hy.symm hly hl hw0 hM
    exact ⟨w, y, hf.cyc⟩
  · push Not at hM
    obtain ⟨z, hz, hneg⟩ := hM
    have z1 : z ≠ x := fun h => by rw [hzero z (Or.inl h)] at hneg; exact lt_irrefl _ hneg
    have z2 : z ≠ y := fun h => by rw [hzero z (Or.inr h)] at hneg; exact lt_irrefl _ hneg
    have e2 : ∀ v, af l p y v = af l p x v := fun v => by
      have : af l p y v = af l p x v - af l p x y := by unfold af; ring
      rw [this, hly, sub_zero]
    obtain ⟨w, -, hf⟩ := turn H (w0 := w0) hy (u := l) (by rw [e2, af_self]) (fun v => by rw [e2]; exact hl v) (by rw [e2]; exact hw0)
      (fun v hv => by
        rw [e2] at hv; rw [vol_swap]
        rcases hthird z v z1 z2 hz hv with h | h | h
        · rw [hzero v (Or.inl h), neg_zero]
        · rw [hzero v (Or.inr h), neg_zero]
        · rw [h]; linarith)
    exact ⟨y, w, hf⟩

/-- the directed triangles of a polyhedron -/
def facPre (H : IsTriangulatedPolyhedron p) : Pre (Fin n) where
  T := Fac p
  cyc := Fac.cyc
  uniq := by
    intro x y z z' h h'
    by_contra hne
    have h1 := h.2.2.2 z' h'.2.2.1 h'.2.1.symm (Ne.symm hne)
    have h2 := h'.2.2.2 z h.2.2.1 h.2.1.symm hne
    rw [vol_swap'] at h2; linarith
  irr := fun h => h.1
  back := fac_back H

/-- the link of a corner is one cycle -/
theorem fac_link (H : IsTriangulatedPolyhedron p) (x : Fin n) (A : Set (Fin n)) (hA : ∃ y z, y ∈ A ∧ Fac p x y z)
    (hcl : ∀ y z, Fac p x y z → y ∈ A → z ∈ A) (b0 c0 : Fin n) (hb0 : Fac p x b0 c0) : b0 ∈ A := by
  by_contra hb0A
  obtain ⟨y0, z0, hy0, h0⟩ := hA
  obtain ⟨g, hg⟩ := corner_af H x
  -- also closed the other way
  have hcl' : ∀ y z, Fac p x y z → z ∈ A → y ∈ A := by
    intro y z hyz hz
    let A' : Finset (Fin n) := {b | b ∈ A ∧ ∃ c, Fac p x b c}
    have hnx : ∀ b, ∃ c, (∃ c, Fac p x b c) → Fac p x b c := fun b => by
      by_cases h : ∃ c, Fac p x b c
      · obtain ⟨c, hc⟩ := h; exact ⟨c, fun _ => hc⟩
      · exact ⟨b, fun h' => absurd h' h⟩
    choose f hf using hnx
    have hs := surjOn_of_injOn_of_card_le (s := A') (t := A') f (by
        intro b hb
        simp only [A', coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hb ⊢
        have := hf b hb.2
        exact ⟨hcl _ _ this hb.1, Pre.succ (P := facPre H) this⟩) (by
        intro b hb b' hb' he
        simp only [A', coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hb hb'
        have e1 := hf b hb.2; have e2 := hf b' hb'.2
        rw [he] at e1; exact Pre.uniq' (P := facPre H) e1 e2) le_rfl
    obtain ⟨b, hb, he⟩ := hs (show z ∈ (A' : Set (Fin n)) by
      simp only [A', coe_filter, mem_univ, true_and, Set.mem_setOf_eq]; exact ⟨hz, Pre.succ (P := facPre H) hyz⟩)
    simp only [A', coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hb
    have := hf b hb.2
    rw [he] at this
    rw [Pre.uniq' (P := facPre H) hyz this]; exact hb.1
  obtain ⟨b, hb, hmin⟩ := exists_min_image ({b | b ∉ A ∧ ∃ c, Fac p x b c} : Finset (Fin n)) (fun b => vol p x y0 z0 b / af g p x b)
    ⟨b0, by simpa using ⟨hb0A, c0, hb0⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hb hmin
  obtain ⟨hbA, b1, hb1⟩ := hb
  obtain ⟨b2, hb2⟩ := Pre.pred (P := facPre H) hb1
  have hz0 : z0 ∈ A := hcl _ _ h0 hy0
  have hbpos : 0 < vol p x y0 z0 b := h0.2.2.2 b hb1.1.symm (fun h => hbA (h ▸ hy0)) (fun h => hbA (h ▸ hz0))
  set μ := vol p x y0 z0 b / af g p x b with hμ
  have hgb := hg b hb1.1.symm
  have hμ0 : 0 < μ := div_pos hbpos hgb
  have e : ∀ w, af (fun k => 1 * nrm p x y0 z0 k + (-μ) * g k) p x w = vol p x y0 z0 w - μ * af g p x w := fun w => by
    rw [af_lin, af_nrm]; ring
  have hnn : ∀ w, w ∉ A → (∃ z, Fac p x w z) → 0 ≤ af (fun k => 1 * nrm p x y0 z0 k + (-μ) * g k) p x w := by
    rintro w hw ⟨z, hz⟩
    rw [e]; have := (le_div_iff₀ (hg w hz.1.symm)).1 (hmin w ⟨hw, z, hz⟩); linarith
  have := (edge hb1 hb2 (Pre.ne (P := facPre H) hb1 hb2) (u := fun k => 1 * nrm p x y0 z0 k + (-μ) * g k)
    (by rw [e, hμ, div_mul_cancel₀ _ hgb.ne', sub_self]) (hnn _ (fun h => hbA (hcl' _ _ hb1 h)) (Pre.succ (P := facPre H) hb1))
    (hnn _ (fun h => hbA (hcl _ _ hb2 h)) ⟨b, hb2⟩)).1 y0
  rw [e, vol_2] at this
  have := mul_pos hμ0 (hg y0 h0.1.symm)
  linarith

/-- the graph is connected -/
theorem fac_conn (H : IsTriangulatedPolyhedron p) (A : Set (Fin n)) (hA : A.Nonempty)
    (hcl : ∀ x y z, Fac p x y z → x ∈ A → y ∈ A) (v : Fin n) : v ∈ A := by
  by_contra hv
  obtain ⟨g, hg⟩ := corner_af H v
  obtain ⟨a0, ha0⟩ := hA
  obtain ⟨a, ha, hmin⟩ := exists_min_image ({b | b ∈ A} : Finset (Fin n)) (fun b => af g p v b) ⟨a0, by simpa using ha0⟩
  simp only [mem_filter, mem_univ, true_and] at ha hmin
  have hav : a ≠ v := fun h => hv (h ▸ ha)
  have hm := hg a hav
  obtain ⟨g0, hg0⟩ := corner_af H a
  have h0 := hg0 v hav.symm
  have e : ∀ w, af g p a w = af g p v w - af g p v a := fun w => by unfold af; ring
  obtain ⟨y0, z0, hf⟩ := exists_fac H a
  set ε := af g p v a / (2 * af g0 p a v) with hε
  have hε0 : 0 < ε := by positivity
  have := cone (P := facPre H) (p := p) (fun h => h) (x := a) hf (u := fun k => 1 * g k + ε * g0 k) (fun y z hy => by
    rw [af_lin, e]
    have h1 := hmin y (hcl _ _ _ hy ha)
    have h2 := mul_pos hε0 (hg0 y hy.1.symm)
    linarith) v hav.symm
  rw [af_lin, e, af_self] at this
  have e2 : ε * af g0 p a v = af g p v a / 2 := by rw [hε]; field_simp
  rw [e2] at this; linarith

end PolyhedraGrid
