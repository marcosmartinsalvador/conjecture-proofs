import conjectures.planar_layout_area.World3

/-! The coarse world, main theorem. -/

noncomputable section

namespace PlanarLayout

open Reg Classical QT

variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E} {mk : Sym2 N → Mark} {c A eps Kf k δ C : ℝ}

theorem mem_node {f : Bool → Bool → QT N} {x : N} : x ∈ (node f).set ↔ ∃ i : Bool × Bool, x ∈ (f i.1 i.2).set := by
  simp only [QT.set, Finset.mem_union, Prod.exists, Bool.exists_bool]

theorem sub_node (f : Bool → Bool → QT N) (r u : Bool) : (f r u).set ⊆ (node f).set := fun _ hx => mem_node.2 ⟨(r, u), hx⟩

/-- frames for a node, from frames for the quarters -/
theorem Wld.stepF (W : Wld c A eps Kf k δ C) {f : Bool → Bool → QT N} {Q : Sq} (h : (node f).Ok G mk c A k δ Q) (hL : 0 < Q.L)
    (hA : ∀ r u, FA G mk A eps Kf (Q.kid r u) (f r u).set ((f r u).nd' Kf (Q.L / 2))) (hF : FB G c Kf k (node f) Q C) : FA G mk A eps Kf Q (node f).set ((node f).nd' Kf Q.L) := by
  have L2 : 0 < Q.L ^ 2 := by positivity
  obtain ⟨F, hF'⟩ : ∃ F : Bool → Bool → ℝ, F = fun r u => (f r u).nd' Kf (Q.L / 2) := ⟨_, rfl⟩
  have p0 := pr_nonneg F
  have hd : √(pr F) / Q.L ^ 2 ≤ eps / 10 ^ 5 := by
    rw [div_le_iff₀ L2]
    refine Real.sqrt_le_iff.2 ⟨by have := W.e0; positivity, ?_⟩
    have b : ∀ r u, (F r u - Q.L ^ 2 / 4) ^ 2 ≤ (δ * Q.L ^ 2 / 2) ^ 2 := by
      intro r u
      have := (W.need (h.2.2 r u) (by change 0 < Q.L / 2; linarith)).1
      have e : (Q.kid r u).L = Q.L / 2 := rfl
      rw [e, show (Q.L / 2) ^ 2 = Q.L ^ 2 / 4 by ring] at this
      rw [hF', ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (this.trans (by linarith)) 2
    have h1 : pr F ≤ 4 * (4 * (δ * Q.L ^ 2 / 2) ^ 2) := by
      rw [pr_shift F (Q.L ^ 2 / 4)]
      have := su_le b
      rw [su_const] at this
      linarith [sq_nonneg (su F - 4 * (Q.L ^ 2 / 4))]
    have d1 := W.δ1
    have d0 := W.δ0
    calc pr F ≤ (2 * δ * Q.L ^ 2) ^ 2 := h1.trans (by linarith [show 4 * (4 * (δ * Q.L ^ 2 / 2) ^ 2) = (2 * δ * Q.L ^ 2) ^ 2 by ring])
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) L2.le) 2
  refine W.toPar.stepA (S := fun i => (f i.1 i.2).set) (fun x => mem_node) ?_ hL h.1 (fun i => (h.2.2 i.1 i.2).bor) (a := F) (d := √(pr F) / Q.L ^ 2) (b := (node f).nd' Kf Q.L + C * k * Q.L ^ 2) (by positivity) hd ?_ (fun i => by rw [hF']; exact hA i.1 i.2) hF ?_ ?_
  · intro i j x hi hj
    by_contra hne
    exact Finset.disjoint_left.1 (h.2.1 i j hne) hi hj
  · intro r u r' u'
    rw [div_mul_cancel₀ _ L2.ne']
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact pr_ge F r u r' u')
  · have e : (√(pr F) / Q.L ^ 2) ^ 2 = pr F / Q.L ^ 2 / Q.L ^ 2 := by rw [div_pow, Real.sq_sqrt p0]; field_simp
    rw [e]
    apply le_of_eq
    have e2 : (node f).nd' Kf Q.L = su F + 2 * 10 ^ 8 * Kf * (pr F / Q.L ^ 2) := by rw [hF']; rfl
    rw [e2, show Fr.sum4 F = su F by unfold Fr.sum4 su; ring]
    field_simp
  · have := mul_le_mul_of_nonneg_right W.K2 (show 0 ≤ Q.L ^ 2 / 16 by positivity)
    linarith

theorem Wld.C_pos (W : Wld c A eps Kf k δ C) : 10 ^ 8 ≤ C ∧ 2400 / c = 24 / 10 ^ 4 * C := by
  have c0 := W.c0
  constructor
  · rw [W.hC, le_div_iff₀ c0]; linarith [W.c2]
  · rw [W.hC]; ring

/-- **One exact rectangle inside**: no tiles in the first levels -/
theorem Wld.ten (W : Wld c A eps Kf k δ C) {f g h : Bool → Bool → QT N} {Q : Sq} (H : (node f).Ok G mk c A k δ Q) (hL : 0 < Q.L) (hg : f false false = node g) (hh : g false false = node h)
    (hF : ∀ r u, FB G c Kf k (f r u) (Q.kid r u) C) (hF1 : ∀ r u, FB G c Kf k (g r u) ((Q.kid false false).kid r u) C) (hF2 : ∀ r u, FB G c Kf k (h r u) (((Q.kid false false).kid false false).kid r u) C)
    (hA : FA G mk A eps Kf (((Q.kid false false).kid false false).kid false false) (h false false).set ((h false false).nd' Kf (((Q.kid false false).kid false false).kid false false).L)) : FB G c Kf k (node f) Q C := by
  obtain ⟨C0, C1⟩ := W.C_pos
  have k0 := W.k0
  have L2 : 0 < Q.L ^ 2 := by positivity
  have hk := H.2.2
  have Hg : (node g).Ok G mk c A k δ (Q.kid false false) := by rw [← hg]; exact hk _ _
  have hk1 := Hg.2.2
  have Hh : (node h).Ok G mk c A k δ ((Q.kid false false).kid false false) := by rw [← hh]; exact hk1 _ _
  have hk2 := Hh.2.2
  have eL1 : ∀ r u, (Q.kid r u).L = Q.L / 2 := fun _ _ => rfl
  have eL2 : ∀ r u, ((Q.kid false false).kid r u).L = Q.L / 4 := fun _ _ => by change Q.L / 2 / 2 = _; ring
  have eL3 : ∀ r u, (((Q.kid false false).kid false false).kid r u).L = Q.L / 8 := fun _ _ => by change Q.L / 2 / 2 / 2 = _; ring
  have A4 := W.A3
  have A1 := W.A1
  -- the exact rectangle
  have sz0 := W.size (hk2 false false) (by rw [eL3]; linarith) le_rfl (by linarith)
  have R := W.toPar.rect (hk2 false false).bor (by rw [eL3]; linarith) hA (by linarith [sq_nonneg (((Q.kid false false).kid false false).kid false false).L]) (by linarith [sq_nonneg (((Q.kid false false).kid false false).kid false false).L]) (r := 7) (by norm_num) (by linarith [W.A2])
  have sz1 := W.size (hk2 false false) (by rw [eL3]; linarith) (x := 48 * A) (by linarith) (by linarith)
  have s1 := fun r u => W.size (hk r u) (by rw [eL1]; linarith) (x := C) (by linarith) le_rfl
  have s2 := fun r u => W.size (hk1 r u) (by rw [eL2]; linarith) (x := C) (by linarith) le_rfl
  have s3 := fun r u => W.size (hk2 r u) (by rw [eL3]; linarith) (x := C) (by linarith) le_rfl
  have c1 := fun r u => (hk r u).bor.crd'
  have c2 := fun r u => (hk1 r u).bor.crd'
  have c3 := fun r u => (hk2 r u).bor.crd'
  unfold FB at hF hF1 hF2
  simp only [eL1, eL2, eL3] at hF hF1 hF2 R sz1 s1 s2 s3 c1 c2 c3
  obtain ⟨u, hu⟩ : ∃ u, u = Q.L ^ 2 / 64 := ⟨_, rfl⟩
  have e1 : (Q.L / 2) ^ 2 = 16 * u := by rw [hu]; ring
  have e2 : (Q.L / 4) ^ 2 = 4 * u := by rw [hu]; ring
  have e3 : (Q.L / 8) ^ 2 = u := by rw [hu]; ring
  rw [e1] at s1; rw [e2] at s2; rw [e3] at s3 sz1
  rw [e1] at hF; rw [e2] at hF1; rw [e3] at hF2 R
  -- disjointness
  have d1 := fun (i j : Bool × Bool) (h : i ≠ j) => H.2.1 i j h
  have d2 := fun (i j : Bool × Bool) (h : i ≠ j) => Hg.2.1 i j h
  have d3 := fun (i j : Bool × Bool) (h : i ≠ j) => Hh.2.1 i j h
  have m1 : ∀ i : Bool × Bool, i ≠ (false, false) → Disjoint (node g).set (f i.1 i.2).set := fun i hi => by have := d1 (false, false) i (Ne.symm hi); rwa [hg] at this
  have m2 : ∀ i : Bool × Bool, i ≠ (false, false) → Disjoint (node h).set (g i.1 i.2).set := fun i hi => by have := d2 (false, false) i (Ne.symm hi); rwa [hh] at this
  have q1 : ((h false false).set ∪ (h true true).set) ∪ ((h false true).set ∪ (h true false).set) = (node h).set := by
    ext x; simp only [QT.set, Finset.mem_union]; tauto
  have q2 : (g false true).set ∪ (((g true true).set ∪ (node h).set) ∪ (g true false).set) = (node g).set := by
    ext x; simp only [QT.set, Finset.mem_union, hh]; tauto
  have q3 : ((node g).set ∪ (f false true).set) ∪ ((f true false).set ∪ (f true true).set) = (node f).set := by
    simp only [QT.set, hg]
  have B := H.1
  have fin := extract (W.siz B hL) (u := u) (by rw [hu]; ring) (J1 := (h false false).set) (J2 := (h false true).set) (J3 := (h true false).set) (J4 := (h true true).set)
    (P2 := (g false true).set) (P3 := (g true false).set) (P4 := (g true true).set) (Q2 := (f false true).set) (Q3 := (f true false).set) (Q4 := (f true true).set)
    (d3 (false, true) (true, false) (by simp)) (d3 (false, false) (true, true) (by simp))
    (by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨d3 (false, false) (false, true) (by simp), d3 (false, false) (true, false) (by simp)⟩, ⟨d3 (true, true) (false, true) (by simp), d3 (true, true) (true, false) (by simp)⟩⟩)
    (by rw [q1]; exact (m2 (true, true) (by simp)).symm)
    (by rw [q1, Finset.disjoint_union_left]; exact ⟨d2 (true, true) (true, false) (by simp), m2 (true, false) (by simp)⟩)
    (by
      rw [q1, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨d2 (false, true) (true, true) (by simp), (m2 (false, true) (by simp)).symm⟩, d2 (false, true) (true, false) (by simp)⟩)
    (by rw [q1, q2]; exact m1 (false, true) (by simp))
    (d1 (true, false) (true, true) (by simp))
    (by
      rw [q1, q2, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨m1 (true, false) (by simp), m1 (true, true) (by simp)⟩, ⟨d1 (false, true) (true, false) (by simp), d1 (false, true) (true, true) (by simp)⟩⟩)
    R (hF2 _ _) (hF2 _ _) (hF2 _ _) (hF1 _ _) (hF1 _ _) (hF1 _ _) (hF _ _) (hF _ _) (hF _ _) sz1 (s3 _ _) (s3 _ _) (s3 _ _) (s2 _ _) (s2 _ _) (s2 _ _) (s1 _ _) (s1 _ _) (s1 _ _)
    ((c3 _ _).trans (by linarith)) ((c3 _ _).trans (by linarith)) ((c3 _ _).trans (by linarith)) ((c3 _ _).trans (by linarith)) ((c2 _ _).trans (by linarith)) ((c2 _ _).trans (by linarith)) ((c2 _ _).trans (by linarith))
    ((c1 _ _).trans (by linarith)) ((c1 _ _).trans (by linarith)) ((c1 _ _).trans (by linarith))
  rw [q1, q2, q3] at fin
  refine Fits.up fin ?_
  have n1 := W.nd_node f Q.L
  have n2 := W.nd_node g (Q.L / 2)
  have n3 := W.nd_node h (Q.L / 4)
  rw [show Q.L / 2 / 2 = Q.L / 4 by ring, hh] at n2
  rw [show Q.L / 4 / 2 = Q.L / 8 by ring] at n3
  rw [hg] at n1
  have hu2 : Q.L ^ 2 = 64 * u := by rw [hu]; ring
  have ku : 0 ≤ k * u := by rw [hu]; positivity
  have e800 : 800 / c = 8 / 10 ^ 4 * C := by rw [W.hC]; ring
  rw [hu2, e800]
  have h1 : 48 * A * (k * u) ≤ 192 * (k * u) := mul_le_mul_of_nonneg_right (by linarith) ku
  have h2 : 10 ^ 8 * (k * u) ≤ C * (k * u) := mul_le_mul_of_nonneg_right C0 ku
  linarith

/-- what is proved for every square -/
def St (G : Net N E) (mk : Sym2 N → Mark) (c A eps Kf k C : ℝ) (T : QT N) (Q : Sq) : Prop := FA G mk A eps Kf Q T.set (T.nd' Kf Q.L) ∧ FB G c Kf k T Q C

/-- a property for all squares of the tree -/
def QT.All (P : QT N → Sq → Prop) : QT N → Sq → Prop
  | tile S y, Q => P (tile S y) Q
  | node f, Q => P (node f) Q ∧ ∀ r u, (f r u).All P (Q.kid r u)

theorem QT.All.top {P : QT N → Sq → Prop} {T : QT N} {Q : Sq} (h : T.All P Q) : P T Q := by
  cases T
  · exact h
  · exact h.1

theorem Wld.tile0 (_ : Wld c A eps Kf k δ C) {S : Finset N} {y : ℝ} {Q : Sq} (h : (tile S y).Ok G mk c A k δ Q) : FB G c Kf k (tile S y) Q 0 := by
  have := h.2.1
  exact this.up (by simp [nd', nd])

theorem FB.up {T : QT N} {Q : Sq} {x y : ℝ} (h : FB G c Kf k T Q x) (hxy : x ≤ y) (hk : 0 ≤ k) : FB G c Kf k T Q y :=
  Fits.up h (by have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hk) (sq_nonneg Q.L); linarith)

/-- a node with a tile among its quarters loses less -/
theorem Wld.kid_tile (W : Wld c A eps Kf k δ C) {f : Bool → Bool → QT N} {Q : Sq} (h : (node f).Ok G mk c A k δ Q) (hL : 0 < Q.L) (hF : ∀ r u, FB G c Kf k (f r u) (Q.kid r u) C)
    {r0 u0 : Bool} {x : ℝ} (x0 : 0 ≤ x) (hx : x ≤ C) (h0 : FB G c Kf k (f r0 u0) (Q.kid r0 u0) x) : FB G c Kf k (node f) Q ((3 * C + x) / 4 + 2400 / c) := by
  have C0 := W.C_pos.1
  have := W.four h hL (x := fun r u => if r = r0 ∧ u = u0 then x else C) (fun r u => by split_ifs <;> linarith) (fun r u => by split_ifs <;> linarith) (fun r u => by
    by_cases hh : r = r0 ∧ u = u0
    · obtain ⟨rfl, rfl⟩ := hh
      rw [if_pos ⟨rfl, rfl⟩]; exact h0
    · rw [if_neg hh]; exact hF r u)
  refine this.up ?_ W.k0
  unfold su
  cases r0 <;> cases u0 <;> simp <;> linarith

/-- **The coarse world.** -/
theorem Wld.world (W : Wld c A eps Kf k δ C) (T : QT N) : ∀ Q : Sq, 0 < Q.L → T.Ok G mk c A k δ Q → T.All (St G mk c A eps Kf k C) Q := by
  obtain ⟨C0, C1⟩ := W.C_pos
  induction T with
  | tile S y =>
    intro Q hL h
    exact ⟨W.toPar.leafA h.1 hL h.2.1, (W.tile0 h).up (by linarith) W.k0⟩
  | node f ih =>
    intro Q hL h
    have L' : 0 < Q.L / 2 := by linarith
    have ih' := fun r u => ih r u (Q.kid r u) L' (h.2.2 r u)
    have hF := fun r u => (ih' r u).top.2
    have key : FB G c Kf k (node f) Q C := by
      by_cases t1 : ∃ r u S y, f r u = tile S y
      · obtain ⟨r, u, S, y, e⟩ := t1
        have hk := h.2.2 r u
        have := W.kid_tile h hL hF (r0 := r) (u0 := u) (x := 0) le_rfl (by linarith) (by rw [e] at hk ⊢; exact W.tile0 hk)
        exact this.up (by linarith) W.k0
      · push Not at t1
        have nodes : ∀ r u, ∃ g, f r u = node g := by
          intro r u
          cases e : f r u with
          | tile S y => exact absurd e (t1 r u S y)
          | node g => exact ⟨g, rfl⟩
        obtain ⟨g, hg⟩ := nodes false false
        have hk := h.2.2 false false
        have i1 := ih' false false
        rw [hg] at hk i1
        have hF1 := fun r u => (i1.2 r u).top.2
        by_cases t2 : ∃ r u S y, g r u = tile S y
        · obtain ⟨r, u, S, y, e⟩ := t2
          have hk' := hk.2.2 r u
          have a1 := W.kid_tile hk L' hF1 (r0 := r) (u0 := u) (x := 0) le_rfl (by linarith) (by rw [e] at hk' ⊢; exact W.tile0 hk')
          have a2 := W.kid_tile h hL hF (r0 := false) (u0 := false) (x := (3 * C + 0) / 4 + 2400 / c) (by linarith) (by linarith) (by rw [hg]; exact a1)
          exact a2.up (by linarith) W.k0
        · push Not at t2
          obtain ⟨g', hg'⟩ : ∃ g', g false false = node g' := by
            cases e : g false false with
            | tile S y => exact absurd e (t2 _ _ S y)
            | node g' => exact ⟨g', rfl⟩
          have i2 := i1.2 false false
          rw [hg'] at i2
          exact W.ten h hL hg hg' hF hF1 (fun r u => (i2.2 r u).top.2) (i2.2 false false).top.1
    exact ⟨⟨W.stepF h hL (fun r u => (ih' r u).top.1) key, key⟩, ih'⟩

end PlanarLayout
