import conjectures.dirac_motzkin_explicit.Cuts

/-! The walls of a cut span it; corners; turning around a line with three points. -/

namespace DME

open Classical

variable {P : Finset V}

/-- every linear functional is a `lin` -/
lemma exists_lin (f : V →ₗ[ℝ] ℝ) : ∃ l : V, ∀ v, f v = lin l v := by
  refine ⟨fun i => f (Pi.single i 1), fun v => ?_⟩
  have : v = v 0 • (Pi.single 0 1 : V) + v 1 • (Pi.single 1 1 : V) + v 2 • (Pi.single 2 1 : V) := by
    funext i; fin_cases i <;> simp
  conv_lhs => rw [this]
  simp only [map_add, map_smul, smul_eq_mul, lin]; ring

lemma lin_smul_left (c : ℝ) (l v : V) : lin (c • l) v = c * lin l v := by simp [lin]; ring

lemma isLinearMap_lin (l : V) : IsLinearMap ℝ (lin l) :=
  ⟨fun x y => lin_add l x y, fun c x => by rw [lin_smul]; rfl⟩

/-- a point of `P` in the plane `l = 1` -/
noncomputable def nrm (l p : V) : V := (lin l p)⁻¹ • p

/-- **The walls span the cut.** -/
lemma cone_hull (h : Cfg P) {A : Finset V} (hA : IsCut P A) {p : V} (hp : p ∈ P) :
    ∃ w : V → ℝ, (∀ x ∈ hull P A, 0 ≤ w x) ∧
      sg A p • p = ∑ x ∈ hull P A, w x • (sg A x • x) := by
  obtain ⟨hAP, l, hl⟩ := id hA
  have l0 : ∀ q ∈ P, lin l q ≠ 0 := fun q hq h0 => by have := hl q hq; rw [h0] at this; simp at this
  have ninj : Set.InjOn (nrm l) P := by
    intro x hx y hy hxy
    by_contra hne
    apply h.cr_ne hx hy hne
    have e : y = ((lin l y) * (lin l x)⁻¹) • x := by
      have h1 : (lin l y) • nrm l y = y := by
        unfold nrm; rw [smul_smul, mul_inv_cancel₀ (l0 y hy), one_smul]
      nth_rewrite 1 [← h1]
      rw [← hxy]; unfold nrm; rw [smul_smul]
    rw [e, cr_smul_right, cr_self]; simp
  set S : Set V := nrm l '' (P : Set V) with hS
  have Sfin : S.Finite := P.finite_toSet.image _
  set K := convexHull ℝ S with hK
  have Kc : IsCompact K := Sfin.isCompact_convexHull ℝ
  -- extreme points come from walls
  have ext : ∀ q ∈ P, nrm l q ∈ K.extremePoints ℝ → q ∈ hull P A := by
    intro q hq he
    rw [(convex_convexHull ℝ S).mem_extremePoints_iff_convex_sdiff] at he
    have h1 : convexHull ℝ (nrm l '' ((P.erase q : Finset V) : Set V)) ⊆ K \ {nrm l q} := by
      apply convexHull_min _ he.2
      rintro _ ⟨r, hr, rfl⟩
      have hr' := Finset.mem_erase.mp (Finset.mem_coe.mp hr)
      refine ⟨subset_convexHull ℝ S ⟨r, hr'.2, rfl⟩, ?_⟩
      intro h2
      exact hr'.1 (ninj hr'.2 hq h2)
    have h2 : nrm l q ∉ convexHull ℝ (nrm l '' ((P.erase q : Finset V) : Set V)) :=
      fun h3 => (h1 h3).2 rfl
    have cl : IsClosed (convexHull ℝ (nrm l '' ((P.erase q : Finset V) : Set V))) :=
      (((P.erase q).finite_toSet.image _).isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) cl h2
    obtain ⟨m, hm⟩ := exists_lin f.toLinearMap
    have hm' : ∀ v, f v = lin m v := hm
    rw [mem_hull]
    refine ⟨hq, flip_sub hAP hq, m + (-u) • l, fun r hr => ?_⟩
    rw [lin_add_left]
    have e : lin m r = lin l r * f (nrm l r) := by
      rw [hm']; unfold nrm; rw [lin_smul]; field_simp [l0 r hr]
    rw [e]
    have hr1 := hl r hr
    by_cases hrq : r = q
    · subst hrq
      rw [sg_flip_self]
      have : -sg A r * (lin l r * f (nrm l r) + -u * lin l r) =
        (sg A r * lin l r) * (u - f (nrm l r)) := by ring
      rw [this]; exact mul_pos hr1 (by linarith)
    · rw [sg_flip_ne hrq]
      have h3 := hf2 (nrm l r) (subset_convexHull ℝ _ ⟨r, by simp [hrq, hr], rfl⟩)
      have : sg A r * (lin l r * f (nrm l r) + -u * lin l r) =
        (sg A r * lin l r) * (f (nrm l r) - u) := by ring
      rw [this]; exact mul_pos hr1 (by linarith)
  have sub : K.extremePoints ℝ ⊆ nrm l '' ((hull P A : Finset V) : Set V) := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := extremePoints_convexHull_subset hv
    exact ⟨q, ext q hq hv, rfl⟩
  have KM : K ⊆ convexHull ℝ (nrm l '' ((hull P A : Finset V) : Set V)) := by
    have h1 := closure_convexHull_extremePoints Kc (convex_convexHull ℝ S)
    have cl : IsClosed (convexHull ℝ (nrm l '' ((hull P A : Finset V) : Set V))) :=
      (((hull P A).finite_toSet.image _).isCompact_convexHull ℝ).isClosed
    rw [← h1]
    exact closure_minimal (convexHull_mono sub) cl
  have hpK := KM (subset_convexHull ℝ S ⟨p, hp, rfl⟩)
  rw [← Finset.coe_image, Finset.mem_convexHull'] at hpK
  obtain ⟨w, w0, -, hw⟩ := hpK
  have hsub : hull P A ⊆ P := Finset.filter_subset _ _
  rw [Finset.sum_image (fun x hx y hy hxy => ninj (hsub hx) (hsub hy) hxy)] at hw
  refine ⟨fun x => (sg A p * lin l p) * (w (nrm l x) * (sg A x * lin l x)⁻¹), fun x hx => ?_, ?_⟩
  · exact mul_nonneg (hl p hp).le (mul_nonneg (w0 _ (Finset.mem_image_of_mem _ hx))
      (inv_nonneg.mpr (hl x (hsub hx)).le))
  · have e1 : sg A p • p = (sg A p * lin l p) • nrm l p := by
      unfold nrm; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (l0 p hp), mul_one]
    rw [e1, ← hw, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    unfold nrm
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    have s1 := sg_sq A x
    have s2 := sg_ne A x
    have := l0 x (hsub hx)
    field_simp
    

lemma lin_sum (l : V) (s : Finset V) (f : V → V) : lin l (∑ x ∈ s, f x) = ∑ x ∈ s, lin l (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [lin]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lin_add, ih]

/-- a form that is not negative on the walls is not negative on the cut -/
lemma nonneg_of_hull (h : Cfg P) {A : Finset V} (hA : IsCut P A) (l : V)
    (hl : ∀ x ∈ hull P A, 0 ≤ sg A x * lin l x) {p : V} (hp : p ∈ P) : 0 ≤ sg A p * lin l p := by
  obtain ⟨w, w0, hw⟩ := cone_hull h hA hp
  have := congrArg (lin l) hw
  rw [lin_smul, lin_sum] at this
  rw [this]
  refine Finset.sum_nonneg (fun x hx => ?_)
  rw [lin_smul, lin_smul]; exact mul_nonneg (w0 x hx) (hl x hx)

/-- a form that is zero on the walls is zero -/
lemma zero_of_hull (h : Cfg P) {A : Finset V} (hA : IsCut P A) {l : V}
    (hl : ∀ x ∈ hull P A, lin l x = 0) : l = 0 := by
  by_contra h0
  obtain ⟨p, hp, hp0⟩ := h.nc l h0
  have h1 := nonneg_of_hull h hA l (fun x hx => by rw [hl x hx, mul_zero]) hp
  have h2 := nonneg_of_hull h hA (-l) (fun x hx => by rw [lin_neg, hl x hx]; simp) hp
  rw [lin_neg] at h2
  have : sg A p * lin l p = 0 := by linarith
  exact hp0 ((mul_eq_zero.mp this).resolve_left (sg_ne A p))

/-- a cut has at least three walls -/
lemma three_walls (h : Cfg P) {A : Finset V} (hA : IsCut P A) : 3 ≤ (hull P A).card := by
  by_contra hc
  push Not at hc
  -- a form that vanishes at two given vectors
  have key : ∀ x y : V, hull P A ⊆ {x, y} → False := by
    intro x y hs
    obtain ⟨f, hf, f0, hf0⟩ := exists_form (d := 1) ![x, y] (by
      have : Module.finrank ℝ (M 1) = 3 := by
        apply le_antisymm
        · exact (finrank_M_le 1).trans (by decide)
        · let E : V →ₗ[ℝ] M 1 :=
            { toFun := fun l => ⟨lin l, lin_mem l⟩
              map_add' := fun l m => by apply Subtype.ext; funext v; simp [lin]; ring
              map_smul' := fun c l => by apply Subtype.ext; funext v; simp [lin]; ring }
          have inj : Function.Injective E := by
            intro l m hlm
            have h1 := congrArg Subtype.val hlm
            funext i
            have := congrFun h1 (Pi.single i 1)
            fin_cases i <;> simpa [E, lin] using this
          have := LinearMap.finrank_le_finrank_of_injective inj
          simpa using this
      rw [this]; norm_num)
    obtain ⟨l, rfl⟩ := lin_of_mem hf
    apply f0
    have : l = 0 := zero_of_hull h hA (fun z hz => by
      rcases Finset.mem_insert.mp (hs hz) with rfl | hz
      · exact hf0 0
      · rw [Finset.mem_singleton.mp hz]; exact hf0 1)
    rw [this]; funext v; simp [lin]
  have : (hull P A).card = 0 ∨ (hull P A).card = 1 ∨ (hull P A).card = 2 := by omega
  rcases this with h1 | h1 | h1
  · exact key 0 0 (by rw [Finset.card_eq_zero.mp h1]; simp)
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    exact key x x (by rw [hx]; simp)
  · obtain ⟨x, y, -, hx⟩ := Finset.card_eq_two.mp h1
    exact key x y (by rw [hx])

/-- the points of `P` on the line `x y` -/
noncomputable def ln (P : Finset V) (x y : V) : Finset V := P.filter (fun p => D x y p = 0)

lemma mem_ln {x y p : V} : p ∈ ln P x y ↔ p ∈ P ∧ D x y p = 0 := by unfold ln; rw [Finset.mem_filter]

/-- the cut is on one side of the line `x y` -/
def FaceAt (P A : Finset V) (x y : V) : Prop := ∃ k : ℝ, k ≠ 0 ∧ ∀ p ∈ P, 0 ≤ k * (sg A p * D x y p)

/-- the walls `x` and `y` of the cut meet in a corner -/
structure Cor (P A : Finset V) (x y : V) : Prop where
  cut : IsCut P A
  hx : x ∈ hull P A
  hy : y ∈ hull P A
  ne : x ≠ y
  side : FaceAt P A x y

lemma hull_sub {A : Finset V} : hull P A ⊆ P := Finset.filter_subset _ _

lemma Cor.symm {A : Finset V} {x y : V} (c : Cor P A x y) : Cor P A y x where
  cut := c.cut
  hx := c.hy
  hy := c.hx
  ne := c.ne.symm
  side := by
    obtain ⟨k, k0, hk⟩ := c.side
    refine ⟨-k, neg_ne_zero.mpr k0, fun p hp => ?_⟩
    rw [D_swap]; have := hk p hp; linarith

/-- the three corners of a triangle -/
lemma tri_cor (h : Cfg P) {A : Finset V} (hA : IsCut P A) {x y z : V} (hh : hull P A = {x, y, z})
    (hxy : x ≠ y) : Cor P A x y := by
  have hx : x ∈ hull P A := by rw [hh]; simp
  have hy : y ∈ hull P A := by rw [hh]; simp
  have hz : z ∈ hull P A := by rw [hh]; simp
  refine ⟨hA, hx, hy, hxy, ?_⟩
  -- the side of z
  by_cases h0 : D x y z = 0
  · exfalso
    apply h.cr_ne (hull_sub hx) (hull_sub hy) hxy
    apply zero_of_hull h hA
    intro p hp
    rw [hh] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [lin_cr]
    rcases hp with rfl | rfl | rfl
    · exact D_left _ _
    · exact D_right _ _
    · exact h0
  · refine ⟨sg A z * D x y z, mul_ne_zero (sg_ne _ _) h0, fun p hp => ?_⟩
    have := nonneg_of_hull h hA ((sg A z * D x y z) • cr x y) (fun q hq => by
      rw [hh] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have e : lin ((sg A z * D x y z) • cr x y) q = (sg A z * D x y z) * D x y q := by
        rw [lin_smul_left, lin_cr]
      rw [e]
      rcases hq with rfl | rfl | rfl
      · rw [D_left]; simp
      · rw [D_right]; simp
      · nlinarith [mul_self_nonneg (sg A q * D x y q)]) hp
    have e : lin ((sg A z * D x y z) • cr x y) p = (sg A z * D x y z) * D x y p := by
      rw [lin_smul_left, lin_cr]
    rw [e] at this
    linarith

/-- a wall is not inside -/
lemma wall_not_in {A : Finset V} {t : V} (ht : t ∈ hull P A) {x y : V} (hx : x ∈ P) (hy : y ∈ P)
    (hxt : x ≠ t) (hyt : y ≠ t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : sg A t • t = a • (sg A x • x) + b • (sg A y • y)) : False := by
  obtain ⟨htP, -, l, hl⟩ := mem_hull.mp ht
  have h1 := hl x hx
  have h2 := hl y hy
  have h3 := hl t htP
  rw [sg_flip_ne hxt] at h1
  rw [sg_flip_ne hyt] at h2
  rw [sg_flip_self] at h3
  have := congrArg (lin l) e
  rw [lin_smul, lin_add, lin_smul, lin_smul, lin_smul, lin_smul] at this
  have h4 := mul_nonneg ha h1.le
  have h5 := mul_nonneg hb h2.le
  linarith

/-- the third point of the line is between the two walls -/
lemma third_between {A : Finset V} (h : Cfg P) {x y t : V} (hA : IsCut P A) (hx : x ∈ hull P A)
    (hy : y ∈ hull P A) (hxy : x ≠ y) (ht : t ∈ P) (htx : t ≠ x) (hty : t ≠ y) (hc : D x y t = 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ sg A t • t = a • (sg A x • x) + b • (sg A y • y) := by
  have hxP := hull_sub hx
  have hyP := hull_sub hy
  obtain ⟨a', b', e⟩ := col_span (h.cr_ne hxP hyP hxy) hc
  -- in terms of the signed vectors
  obtain ⟨a, b, e⟩ : ∃ a b : ℝ, sg A t • t = a • (sg A x • x) + b • (sg A y • y) := by
    refine ⟨sg A t * a' * sg A x, sg A t * b' * sg A y, ?_⟩
    nth_rewrite 2 [e]
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2
    · rw [mul_assoc, sg_sq, mul_one]
    · rw [mul_assoc, sg_sq, mul_one]
  have ap : 0 < a := by
    by_contra hc
    push Not at hc
    obtain ⟨-, l, hl⟩ := hA
    obtain ⟨-, -, m, hm⟩ := mem_hull.mp hy
    have h1 := hm x hxP
    have h2 := hm y hyP
    have h3 := hm t ht
    rw [sg_flip_ne hxy] at h1
    rw [sg_flip_self] at h2
    rw [sg_flip_ne hty] at h3
    have k := congrArg (lin m) e
    rw [lin_smul, lin_add, lin_smul, lin_smul, lin_smul, lin_smul] at k
    have k' := congrArg (lin l) e
    rw [lin_smul, lin_add, lin_smul, lin_smul, lin_smul, lin_smul] at k'
    have h4 := hl x hxP
    have h5 := hl y hyP
    have h6 := hl t ht
    have h7 : a * (sg A x * lin m x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc h1.le
    have h8 : b < 0 := by
      by_contra hb; push Not at hb
      have : b * (sg A y * lin m y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (by linarith)
      linarith
    have h9 : a * (sg A x * lin l x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc h4.le
    have h10 : b * (sg A y * lin l y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h8.le h5.le
    linarith
  have bp : 0 < b := by
    by_contra hc
    push Not at hc
    obtain ⟨-, l, hl⟩ := hA
    obtain ⟨-, -, m, hm⟩ := mem_hull.mp hx
    have h1 := hm x hxP
    have h2 := hm y hyP
    have h3 := hm t ht
    rw [sg_flip_self] at h1
    rw [sg_flip_ne hxy.symm] at h2
    rw [sg_flip_ne htx] at h3
    have k := congrArg (lin m) e
    rw [lin_smul, lin_add, lin_smul, lin_smul, lin_smul, lin_smul] at k
    have h7 : b * (sg A y * lin m y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc h2.le
    have : a * (sg A x * lin m x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ap.le (by linarith)
    linarith
  exact ⟨a, b, ap, bp, e⟩

/-- **Turning around a line with three points.** -/
lemma turn (h : Cfg P) {A : Finset V} {x y t : V} (c : Cor P A x y) (hl : ln P x y = {x, y, t})
    (htx : t ≠ x) (hty : t ≠ y) : Cor P (flip A x) x t ∧ y ∉ hull P (flip A x) := by
  have hxP := hull_sub c.hx
  have hyP := hull_sub c.hy
  have ht : t ∈ P ∧ D x y t = 0 := by rw [← mem_ln, hl]; simp
  obtain ⟨a, b, ha, hb, e⟩ := third_between h c.cut c.hx c.hy c.ne ht.1 htx hty ht.2
  have hcut : IsCut P (flip A x) := (mem_hull.mp c.hx).2
  -- y between -x and t
  have e' : sg (flip A x) y • y = (a / b) • (sg (flip A x) x • x) + (1 / b) • (sg (flip A x) t • t) := by
    rw [sg_flip_ne c.ne.symm, sg_flip_self, sg_flip_ne htx, e]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp; ring
  have hy : y ∉ hull P (flip A x) := fun hy =>
    wall_not_in hy hxP ht.1 c.ne hty (by positivity) (by positivity) e'
  refine ⟨⟨hcut, mem_hull_flip c.cut c.hx, ?_, htx.symm, ?_⟩, hy⟩
  · -- t is a wall
    rw [mem_hull]
    refine ⟨ht.1, ?_⟩
    obtain ⟨k, k0, hk⟩ := c.side
    -- a form with given values at x and y
    obtain ⟨w, hw⟩ := exists_off (h.cr_ne hxP hyP c.ne)
    set g : V := (-(2 * b / a) * sg A x / D x y w) • cr y w + (sg A y / D x y w) • cr w x with hg
    have gx : lin g x = -(2 * b / a) * sg A x := by
      have : lin g x = (-(2 * b / a) * sg A x / D x y w) * D y w x + (sg A y / D x y w) * D w x x := by
        simp [hg, lin, D]; ring
      rw [this, D_right, D_rot x y w]; field_simp; ring
    have gy : lin g y = sg A y := by
      have : lin g y = (-(2 * b / a) * sg A x / D x y w) * D y w y + (sg A y / D x y w) * D w x y := by
        simp [hg, lin, D]; ring
      rw [this, D_left, ← D_rot w x y]; field_simp; ring
    refine cut_push (flip_sub (flip_sub c.cut.1 hxP) ht.1) (k • cr x y) g ?_ ?_
    · intro p hp hp0
      have e1 : lin (k • cr x y) p = k * D x y p := by rw [lin_smul_left, lin_cr]
      rw [e1] at hp0 ⊢
      have hd : D x y p ≠ 0 := right_ne_zero_of_mul hp0
      have h1 : p ≠ x := by rintro rfl; exact hd (D_left _ _)
      have h2 : p ≠ t := by rintro rfl; exact hd ht.2
      rw [sg_flip_ne h2, sg_flip_ne h1]
      have := hk p hp
      have h3 : k * (sg A p * D x y p) ≠ 0 := mul_ne_zero k0 (mul_ne_zero (sg_ne _ _) hd)
      have := lt_of_le_of_ne this (Ne.symm h3)
      linarith
    · intro p hp hp0
      have e1 : lin (k • cr x y) p = k * D x y p := by rw [lin_smul_left, lin_cr]
      rw [e1] at hp0
      have hd := (mul_eq_zero.mp hp0).resolve_left k0
      have : p ∈ ln P x y := mem_ln.mpr ⟨hp, hd⟩
      rw [hl] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      have sx := sg_sq A x
      have sy := sg_sq A y
      rcases this with rfl | rfl | rfl
      · rw [sg_flip_ne htx.symm, sg_flip_self, gx]
        have : -sg A p * (-(2 * b / a) * sg A p) = (2 * b / a) * (sg A p * sg A p) := by ring
        rw [this, sx]; positivity
      · rw [sg_flip_ne hty.symm, sg_flip_ne c.ne.symm, gy, sy]; norm_num
      · rw [sg_flip_self, sg_flip_ne htx]
        have k := congrArg (lin g) e
        rw [lin_smul, lin_add, lin_smul, lin_smul, lin_smul, lin_smul, gx, gy] at k
        have k2 : sg A p * lin g p = - b := by
          rw [k]; field_simp; linear_combination (-2) * sx + sy
        have : -sg A p * lin g p = b := by linarith
        rw [this]; exact hb
  · obtain ⟨k, k0, hk⟩ := c.side
    -- the lines x y and x t are the same
    obtain ⟨a', b', e2⟩ := col_span (h.cr_ne hxP hyP c.ne) ht.2
    have hb' : b' ≠ 0 := by
      rintro rfl
      apply h.cr_ne hxP ht.1 htx.symm
      rw [e2]; simp [cr_smul_right, cr_self]
    refine ⟨k / b', div_ne_zero k0 hb', fun p hp => ?_⟩
    have e3 : D x t p = b' * D x y p := by
      rw [e2]; simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e3]
    by_cases hpx : p = x
    · rw [hpx, D_left]; simp
    · rw [sg_flip_ne hpx]
      have : k / b' * (sg A p * (b' * D x y p)) = k * (sg A p * D x y p) := by field_simp
      rw [this]; exact hk p hp

end DME
