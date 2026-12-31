import conjectures.dirac_motzkin_explicit.Pascal

/-! The points of a conic in their order; a point of the conic knows its line. -/

namespace DME

open Classical

variable {P : Finset V}

/-- a full twice line has a patch -/
lemma Full2.pat_of (h : Cfg P) (hP : 16 ≤ P.card) {u : Finset V} (hu : u ∈ Ls P) (F : Full2 P u) :
    ∃ a b c, Pat P a b c ∧ ln P (a 0) (b 0) = u := by
  obtain ⟨x, hx, y, hy, hne, rfl⟩ := mem_Ls.mp hu
  have hA : ln P x y ∈ At P x := mem_At.mpr ⟨hu, ln_self_left hx⟩
  obtain ⟨v, n⟩ := Nd.ex h true hx hA
  obtain ⟨A, y', z, c, -, e, -⟩ := next_face h hx n
  rw [← e] at F
  obtain ⟨a, b, c, p, a0, b0, -⟩ := F.pat h hP c
  exact ⟨a, b, c, p, by rw [a0, b0, e]⟩

lemma Pat.pts (p : Pat P a b c) : ln P (a 0) (b 0) = {a 0, b 0, c 0} := (p.l 0 0 0 R0 R0 R0 (by omega)).ln

lemma Pat.memP {a b c : ℤ → V} (p : Pat P a b c) (i : ℤ) (hi : R i) : a i ∈ P ∧ b i ∈ P ∧ c i ∈ P :=
  ⟨(p.l i (-i) 0 hi (R_neg hi) R0 (by omega)).mem.1, (p.l (-i) i 0 (R_neg hi) hi R0 (by omega)).mem.2.1,
    (p.l (-i) 0 i (R_neg hi) R0 hi (by omega)).mem.2.2.1⟩

lemma sub_Zs (h : Cfg P) (hP : 16 ≤ P.card) {u : Finset V} (hu : u ∈ Ls P) (F : Full2 P u) : u ⊆ Zs h u := by
  obtain ⟨a, b, c, p, rfl⟩ := F.pat_of h hP hu
  have v := cub_van h p 0 R0
  have m := p.memP 0 R0
  intro q hq
  rw [p.pts] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  unfold Zs; rw [Finset.mem_filter]
  rcases hq with rfl | rfl | rfl
  · exact ⟨m.1, v.1⟩
  · exact ⟨m.2.1, v.2.1⟩
  · exact ⟨m.2.2, v.2.2⟩

/-- the same points, the same cubic -/
lemma cub_of_Zs (h : Cfg P) (hP : 16 ≤ P.card) {u v : Finset V} (hv : v ∈ Ls P) (F : Full2 P v)
    (e : Zs h u = Zs h v) : ∃ r : ℝ, r ≠ 0 ∧ cub h v = r • cub h u := by
  obtain ⟨a, b, c, p, rfl⟩ := F.pat_of h hP hv
  have va := cub_van h p
  have vb : Van (cub h u) a b c := by
    intro i hi
    have m := p.memP i hi
    have key : ∀ q ∈ P, cub h (ln P (a 0) (b 0)) q = 0 → cub h u q = 0 := by
      intro q hq h0
      have : q ∈ Zs h (ln P (a 0) (b 0)) := Finset.mem_filter.mpr ⟨hq, h0⟩
      rw [← e] at this
      exact (Finset.mem_filter.mp this).2
    exact ⟨key _ m.1 (va i hi).1, key _ m.2.1 (va i hi).2.1, key _ m.2.2 (va i hi).2.2⟩
  obtain ⟨r, hr⟩ := (p.hex h).uniq (cub_mem h _) (cub_ne h _) (cub_mem h _) vb va
  exact ⟨r, by rintro rfl; exact cub_ne h _ (by rw [hr, zero_smul]), hr⟩

lemma FaceAt.mv (h : Cfg P) {A : Finset V} {x y z : V} (f : FaceAt P A x y) (hx : x ∈ P) (hy : y ∈ P) (hyx : y ≠ x)
    (hz : z ∈ P) (hzx : z ≠ x) (e : ln P x z = ln P x y) : FaceAt P A x z := by
  obtain ⟨k, k0, hk⟩ := f
  have dy := h.dx hx hy hyx
  have dp := h.dx hx hz hzx
  have hs := (ln_eq_iff h hx hy hz hyx hzx).mp e
  refine ⟨k * ((y 0 - x 0) * (z 0 - x 0)), mul_ne_zero k0 (mul_ne_zero dy dp), fun q hq => ?_⟩
  by_cases hqx : q = x
  · subst hqx; rw [D_left]; simp
  have e2 := h.D_sl hx hy hq hyx hqx
  have e3 := h.D_sl hx hz hq hzx hqx
  have e4 : k * ((y 0 - x 0) * (z 0 - x 0)) * (sg A q * D x z q) = (k * (sg A q * D x y q)) * (z 0 - x 0) ^ 2 := by
    rw [e2, e3, hs]; ring
  rw [e4]; exact mul_nonneg (hk q hq) (sq_nonneg _)

/-- `b` and `b'` are seen from `c` on neighbouring lines -/
def Wedge (P : Finset V) (c b b' : V) : Prop := ∃ k : ℝ, ∀ q ∈ P, D c b q ≠ 0 → D c b' q ≠ 0 → 0 < k * (D c b q * D c b' q)

lemma Pat.wedge (h : Cfg P) {a b c : ℤ → V} (p : Pat P a b c) (j k : ℤ) (h1 : -1 ≤ j) (h2 : j ≤ 2) (h3 : -1 ≤ k) (h4 : k ≤ 2)
    (h5 : j + k ≤ 2) (h6 : -1 ≤ j + k) : Wedge P (c k) (b (j - 1)) (b j) := by
  have hi : R (1 - j - k) := by unfold R; omega
  have hj : R j := by unfold R; omega
  have hj' : R (j - 1) := by unfold R; omega
  have hk : R k := by unfold R; omega
  obtain ⟨A, T⟩ := p.f (1 - j - k) j k hi hj hk (Or.inl ⟨by omega, by omega, h1, h3⟩)
  have T' := T.rot.rot
  have l := (p.l (1 - j - k) (j - 1) k hi hj' hk (by omega)).rot h |>.rot h
  obtain ⟨k1, k10, f1⟩ := ((T'.cor h).side).mv h T'.mem.1 T'.mem.2.1 T'.xy.symm l.mem.2.2.1 l.xz.symm
    (ln_mv h l (by simp) (by simp) l.xz)
  obtain ⟨k2, k20, f2⟩ := (T'.flp.cor h).side
  refine ⟨k1 * k2, fun q hq n1 n2 => ?_⟩
  have g1 := f1 q hq
  have g2 := f2 q hq
  have e := mul_nonneg g1 g2
  have s := sg_sq A q
  have e2 : k1 * (sg A q * D (c k) (b (j - 1)) q) * (k2 * (sg A q * D (c k) (b j) q)) =
      k1 * k2 * (D (c k) (b (j - 1)) q * D (c k) (b j) q) * (sg A q * sg A q) := by ring
  rw [e2, s, mul_one] at e
  refine lt_of_le_of_ne e (Ne.symm ?_)
  exact mul_ne_zero (mul_ne_zero k10 k20) (mul_ne_zero n1 n2)

/-- coordinates on the conic for the points of `S` -/
structure Prm (S : Finset V) (g1 g2 g3 : V) (f : V → ℝ) : Prop where
  ind : D g1 g2 g3 ≠ 0
  pt : ∀ t ∈ S, ∃ c : ℝ, c ≠ 0 ∧ t = c • gam g1 g2 g3 (f t)
  inj : Set.InjOn f S

/-- no point of `S` between `b` and `b'` -/
def Nr (S : Finset V) (f : V → ℝ) (b b' : V) : Prop :=
  ∃ σ : ℝ, ∀ v ∈ S, v ≠ b → v ≠ b' → 0 < σ * ((f b - f v) * (f b' - f v))

lemma Nr.symm {S : Finset V} {f : V → ℝ} {b b' : V} (n : Nr S f b b') : Nr S f b' b := by
  obtain ⟨σ, h⟩ := n
  exact ⟨σ, fun v hv h1 h2 => by have := h v hv h2 h1; rwa [mul_comm (f b' - f v)]⟩

lemma D_smul3 (x y z : V) (a b c : ℝ) : D (a • x) (b • y) (c • z) = a * b * c * D x y z := by
  simp only [D_eq, Pi.smul_apply, smul_eq_mul]; ring

section
variable {S : Finset V} {g1 g2 g3 : V} {f : V → ℝ} (pr : Prm S g1 g2 g3 f)
include pr

lemma Prm.ne {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : f x - f y ≠ 0 :=
  fun h0 => hne (pr.inj hx hy (by linarith))

lemma wedge_nr (hS : S ⊆ P) {c b b' : V} (hc : c ∈ S) (hb : b ∈ S) (hb' : b' ∈ S) (h1 : c ≠ b) (h2 : c ≠ b')
    (w : Wedge P c b b') :
    ∃ σ : ℝ, ∀ v ∈ S, v ≠ b → v ≠ b' → v ≠ c → 0 < σ * ((f b - f v) * (f b' - f v)) := by
  obtain ⟨k, hk⟩ := w
  obtain ⟨α, α0, ec⟩ := pr.pt c hc
  obtain ⟨β, β0, eb⟩ := pr.pt b hb
  obtain ⟨β', β0', eb'⟩ := pr.pt b' hb'
  refine ⟨k * (β * β' * ((f c - f b) * (f c - f b'))), fun v hv n1 n2 n3 => ?_⟩
  obtain ⟨γ, γ0, ev⟩ := pr.pt v hv
  have e1 : D c b v = α * β * γ * ((f c - f b) * (f b - f v) * (f c - f v) * D g1 g2 g3) := by
    rw [← D_gam, ← D_smul3, ← ec, ← eb, ← ev]
  have e2 : D c b' v = α * β' * γ * ((f c - f b') * (f b' - f v) * (f c - f v) * D g1 g2 g3) := by
    rw [← D_gam, ← D_smul3, ← ec, ← eb', ← ev]
  have q1 := pr.ne hc hb h1
  have q2 := pr.ne hc hb' h2
  have q3 := pr.ne hc hv (Ne.symm n3)
  have q4 := pr.ne hb hv (Ne.symm n1)
  have q5 := pr.ne hb' hv (Ne.symm n2)
  have ind := pr.ind
  have h3 := hk v (hS hv) (by rw [e1]; positivity) (by rw [e2]; positivity)
  rw [e1, e2] at h3
  have pos : 0 < (α * γ * (f c - f v) * D g1 g2 g3) ^ 2 := by positivity
  have e3 : k * (α * β * γ * ((f c - f b) * (f b - f v) * (f c - f v) * D g1 g2 g3) *
      (α * β' * γ * ((f c - f b') * (f b' - f v) * (f c - f v) * D g1 g2 g3))) =
      (k * (β * β' * ((f c - f b) * (f c - f b'))) * ((f b - f v) * (f b' - f v))) *
        (α * γ * (f c - f v) * D g1 g2 g3) ^ 2 := by ring
  rw [e3] at h3
  exact (pos_iff_pos_of_mul_pos h3).mpr pos

/-- two views show that two points are neighbours on the conic -/
lemma nr_of (hS : S ⊆ P) {c c' b b' v0 : V} (hc : c ∈ S) (hc' : c' ∈ S) (hb : b ∈ S) (hb' : b' ∈ S) (hv : v0 ∈ S)
    (h1 : c ≠ b) (h2 : c ≠ b') (h1' : c' ≠ b) (h2' : c' ≠ b') (hcc : c ≠ c') (v1 : v0 ≠ b) (v2 : v0 ≠ b') (v3 : v0 ≠ c)
    (v4 : v0 ≠ c') (w : Wedge P c b b') (w' : Wedge P c' b b') : Nr S f b b' := by
  obtain ⟨σ, hσ⟩ := wedge_nr pr hS hc hb hb' h1 h2 w
  obtain ⟨τ, hτ⟩ := wedge_nr pr hS hc' hb hb' h1' h2' w'
  have a := hσ v0 hv v1 v2 v3
  have b1 := hτ v0 hv v1 v2 v4
  have st : 0 < σ * τ := by
    have h3 := mul_pos a b1
    have e : σ * ((f b - f v0) * (f b' - f v0)) * (τ * ((f b - f v0) * (f b' - f v0))) =
        σ * τ * ((f b - f v0) * (f b' - f v0)) ^ 2 := by ring
    rw [e] at h3
    have h4 : 0 < ((f b - f v0) * (f b' - f v0)) ^ 2 := by
      have := pr.ne hb hv (Ne.symm v1); have := pr.ne hb' hv (Ne.symm v2); positivity
    exact (pos_iff_pos_of_mul_pos h3).mpr h4
  refine ⟨σ, fun v hv n1 n2 => ?_⟩
  by_cases hvc : v = c
  · have h3 := hτ v hv n1 n2 (by rw [hvc]; exact hcc)
    have h4 := mul_pos st h3
    have e : σ * τ * (τ * ((f b - f v) * (f b' - f v))) = σ * ((f b - f v) * (f b' - f v)) * τ ^ 2 := by ring
    rw [e] at h4
    have t0 : τ ≠ 0 := by rintro rfl; simp at st
    exact (pos_iff_pos_of_mul_pos h4).mpr (by positivity)
  · exact hσ v hv n1 n2 hvc

/-- a point has at most two neighbours -/
lemma nr_two {b x y z : V} (hb : b ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (bx : x ≠ b) (bY : y ≠ b) (bz : z ≠ b)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (n1 : Nr S f b x) (n2 : Nr S f b y) (n3 : Nr S f b z) : False := by
  obtain ⟨σ, h1⟩ := n1
  obtain ⟨τ, h2⟩ := n2
  obtain ⟨ρ, h3⟩ := n3
  have a1 := mul_pos (h1 y hy bY xy.symm) (h1 z hz bz xz.symm)
  have a2 := mul_pos (h2 x hx bx xy) (h2 z hz bz yz.symm)
  have a3 := mul_pos (h3 x hx bx xz) (h3 y hy bY yz)
  have a := mul_pos (mul_pos a1 a2) a3
  have e : σ * ((f b - f y) * (f x - f y)) * (σ * ((f b - f z) * (f x - f z))) *
      (τ * ((f b - f x) * (f y - f x)) * (τ * ((f b - f z) * (f y - f z)))) *
      (ρ * ((f b - f x) * (f z - f x)) * (ρ * ((f b - f y) * (f z - f y)))) =
      -(σ * τ * ρ * ((f b - f x) * (f b - f y) * (f b - f z) * (f x - f y) * (f x - f z) * (f y - f z))) ^ 2 := by ring
  rw [e] at a
  have := sq_nonneg (σ * τ * ρ * ((f b - f x) * (f b - f y) * (f b - f z) * (f x - f y) * (f x - f z) * (f y - f z)))
  linarith

end

/-- in a patch the `b` on the conic are neighbours -/
lemma Pat.nrs (h : Cfg P) {a b c : ℤ → V} (p : Pat P a b c) {Q : V → ℝ} {l : V} (fm : Fam l Q a b c) {g1 g2 g3 : V}
    {f : V → ℝ} (pr : Prm (P.filter (fun q => Q q = 0)) g1 g2 g3 f) (j : ℤ) (h1 : -1 ≤ j) (h2 : j ≤ 2) :
    Nr (P.filter (fun q => Q q = 0)) f (b (j - 1)) (b j) := by
  have hx := p.hex h
  have mb : ∀ i, R i → b i ∈ P.filter (fun q => Q q = 0) := fun i hi =>
    Finset.mem_filter.mpr ⟨(p.memP i hi).2.1, (fm i hi).2.1.2⟩
  have mc : ∀ i, R i → c i ∈ P.filter (fun q => Q q = 0) := fun i hi =>
    Finset.mem_filter.mpr ⟨(p.memP i hi).2.2, (fm i hi).2.2.2⟩
  have ne : ∀ {x y : V}, cr x y ≠ 0 → x ≠ y := by rintro x y h0 rfl; exact h0 (cr_self x)
  have hj : R j := by unfold R; omega
  have hj' : R (j - 1) := by unfold R; omega
  have r2 : R (-2) := by unfold R; omega
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ : ∃ k : ℤ, k ≠ 0 ∧ -1 ≤ k ∧ k ≤ 1 ∧ j + k ≤ 2 ∧ -1 ≤ j + k := by
    by_cases h3 : j = 2
    · exact ⟨-1, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
  have hk : R k := by unfold R; omega
  exact nr_of pr (Finset.filter_subset _ _) (mc 0 R0) (mc k hk) (mb _ hj') (mb _ hj) (mc (-2) r2)
    (ne (hx.bc _ _ hj' R0)).symm (ne (hx.bc _ _ hj R0)).symm (ne (hx.bc _ _ hj' hk)).symm (ne (hx.bc _ _ hj hk)).symm
    (ne (hx.cc _ _ R0 hk hk1.symm)) (ne (hx.bc _ _ hj' r2)).symm (ne (hx.bc _ _ hj r2)).symm
    (ne (hx.cc _ _ r2 R0 (by omega))) (ne (hx.cc _ _ r2 hk (by omega)))
    (p.wedge h j 0 h1 h2 (by omega) (by omega) (by omega) (by omega))
    (p.wedge h j k h1 h2 hk2 (by omega) hk4 hk5)

/-- the patch of a line on a conic and a line, with a given point of the conic in the middle -/
lemma pat_fam (h : Cfg P) (hP : 16 ≤ P.card) {u : Finset V} (hu : u ∈ Ls P) (F : Full2 P u) {Q : V → ℝ} {l : V}
    (k : Kind2 (cub h u) l Q) {q : V} (hq : q ∈ u) (hQ : Q q = 0) : ∃ a b c, Pat P a b c ∧ b 0 = q ∧ Fam l Q a b c := by
  obtain ⟨a, b, c, p, rfl⟩ := F.pat_of h hP hu
  have v := cub_van h p
  have F0 := cub_ne h (ln P (a 0) (b 0))
  -- the family on the line
  have fin : ∀ {a b c : ℤ → V}, Pat P a b c → Van (cub h (ln P (a 0) (b 0))) a b c →
      Fam l Q a b c → (q = a 0 ∨ q = b 0 ∨ q = c 0) → ∃ a b c, Pat P a b c ∧ b 0 = q ∧ Fam l Q a b c := by
    intro a b c p _ f hq
    rcases hq with rfl | rfl | rfl
    · exact absurd hQ (f 0 R0).1.2
    · exact ⟨a, b, c, p, rfl, f⟩
    · exact ⟨a, c, b, (p.swap h).rot h, rfl, fun i hi => ⟨(f i hi).1, (f i hi).2.2, (f i hi).2.1⟩⟩
  have hq' : q = a 0 ∨ q = b 0 ∨ q = c 0 := by
    rw [p.pts] at hq; simpa using hq
  have mv : ∀ {a' b' c' : ℤ → V}, Pat P a' b' c' → Van (cub h (ln P (a 0) (b 0))) a' b' c' → lin l (a' 0) = 0 →
      (q = a' 0 ∨ q = b' 0 ∨ q = c' 0) → ∃ a b c, Pat P a b c ∧ b 0 = q ∧ Fam l Q a b c := by
    intro a' b' c' p' v' h0 hq
    have f := (p'.hex h).fam2 F0 v' k h0
    rcases hq with rfl | rfl | rfl
    · exact absurd hQ (f 0 R0).1.2
    · exact ⟨a', b', c', p', rfl, f⟩
    · exact ⟨a', c', b', (p'.swap h).rot h, rfl, fun i hi => ⟨(f i hi).1, (f i hi).2.2, (f i hi).2.1⟩⟩
  by_cases h1 : lin l (a 0) = 0
  · exact mv p v h1 hq'
  by_cases h2 : lin l (b 0) = 0
  · exact mv (p.rot h) v.rot h2 (by tauto)
  by_cases h3 : lin l (c 0) = 0
  · exact mv ((p.rot h).rot h) v.rot.rot h3 (by tauto)
  exact ((p.hex h).some_on k.l0 k.Q2 F0 k.e v R0 R0 R0 (by omega) h1 h2 h3).elim

/-- **A point of the conic knows its line.** -/
theorem one_line (h : Cfg P) (hP : 16 ≤ P.card) {u u' : Finset V} (hu : u ∈ Ls P) (hu' : u' ∈ Ls P) (F : Full2 P u)
    (F' : Full2 P u') {Q : V → ℝ} {l l' : V} (k : Kind2 (cub h u) l Q) (k' : Kind2 (cub h u') l' Q) {q : V} (hq : q ∈ u)
    (hq' : q ∈ u') (hQ : Q q = 0) : ∃ r : ℝ, l' = r • l := by
  obtain ⟨a, b, c, p, b0, fm⟩ := pat_fam h hP hu F k hq hQ
  obtain ⟨a', b', c', p', b0', fm'⟩ := pat_fam h hP hu' F' k' hq' hQ
  have hx := p.hex h
  set S := P.filter (fun q => Q q = 0) with hS
  have mb : ∀ {a b c : ℤ → V}, Pat P a b c → Fam l Q a b c ∨ Fam l' Q a b c → ∀ i, R i → b i ∈ S := by
    intro a b c p f i hi
    refine Finset.mem_filter.mpr ⟨(p.memP i hi).2.1, ?_⟩
    rcases f with f | f <;> exact (f i hi).2.1.2
  have ne : ∀ {x y : V}, cr x y ≠ 0 → x ≠ y := by rintro x y h0 rfl; exact h0 (cr_self x)
  have r1 : R 1 := by unfold R; omega
  have r2 : R 2 := by unfold R; omega
  have m1 : R (-1) := by unfold R; omega
  have m2 : R (-2) := by unfold R; omega
  have hI : Indep S := fun x hx y hy hne => h.cr_ne (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hne
  have h2 : 1 < S.card := Finset.one_lt_card.mpr ⟨_, mb p (Or.inl fm) 0 R0, _, mb p (Or.inl fm) 1 r1,
    ne (hx.bb _ _ R0 r1 (by omega))⟩
  obtain ⟨g1, g2, g3, pa, f, hf, inj⟩ := params k.Q2 k.nl hI h2 (fun t ht => (Finset.mem_filter.mp ht).2)
  have pr : Prm S g1 g2 g3 f := ⟨pa.ind, hf, inj⟩
  -- the case in which the first neighbours agree
  have key : ∀ {a' b' c' : ℤ → V}, Pat P a' b' c' → Fam l' Q a' b' c' → b' 0 = b 0 → b' 1 = b 1 → b' (-1) = b (-1) →
      ∃ r : ℝ, l' = r • l := by
    intro a' b' c' p' fm' e0 e1 em
    have hx' := p'.hex h
    have B : ∀ i j, R i → R j → i ≠ j → b i ≠ b j := fun i j hi hj hne => ne (hx.bb i j hi hj hne)
    have B' : ∀ i j, R i → R j → i ≠ j → b' i ≠ b' j := fun i j hi hj hne => ne (hx'.bb i j hi hj hne)
    have e2 : b' 2 = b 2 := by
      by_contra hne
      have n1 := (p.nrs h fm pr 1 (by omega) (by omega)).symm
      have n2 := p.nrs h fm pr 2 (by omega) (by omega)
      have n3 := p'.nrs h fm' pr 2 (by omega) (by omega)
      norm_num at n1 n2 n3
      rw [e1] at n3
      exact nr_two pr (mb p (Or.inl fm) 1 r1) (mb p (Or.inl fm) 0 R0) (mb p (Or.inl fm) 2 r2) (mb p' (Or.inr fm') 2 r2)
        (B _ _ R0 r1 (by omega)) (B _ _ r2 r1 (by omega)) (by rw [← e1]; exact B' _ _ r2 r1 (by omega))
        (B _ _ R0 r2 (by omega)) (by rw [← e0]; exact B' _ _ R0 r2 (by omega)) (Ne.symm hne) n1 n2 n3
    have e3 : b' (-2) = b (-2) := by
      by_contra hne
      have n1 := p.nrs h fm pr 0 (by omega) (by omega)
      have n2 := (p.nrs h fm pr (-1) (by omega) (by omega)).symm
      have n3 := (p'.nrs h fm' pr (-1) (by omega) (by omega)).symm
      norm_num at n1 n2 n3
      rw [em] at n3
      exact nr_two pr (mb p (Or.inl fm) (-1) m1) (mb p (Or.inl fm) 0 R0) (mb p (Or.inl fm) (-2) m2)
        (mb p' (Or.inr fm') (-2) m2)
        (B _ _ R0 m1 (by omega)) (B _ _ m2 m1 (by omega)) (by rw [← em]; exact B' _ _ m2 m1 (by omega))
        (B _ _ R0 m2 (by omega)) (by rw [← e0]; exact B' _ _ R0 m2 (by omega)) (Ne.symm hne) n1 n2 n3
    apply same_line k.Q2 k.nl k.l0 hx fm hx' fm'
    intro i hi
    unfold R at hi
    have : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hx' := p'.hex h
  have e0 : b' 0 = b 0 := by rw [b0, b0']
  have n1 := p.nrs h fm pr 1 (by omega) (by omega)
  have n2 := (p.nrs h fm pr 0 (by omega) (by omega)).symm
  have n3 := p'.nrs h fm' pr 1 (by omega) (by omega)
  have n4 := (p'.nrs h fm' pr 0 (by omega) (by omega)).symm
  norm_num at n1 n2 n3 n4
  rw [e0] at n3 n4
  have b01 := ne (hx.bb _ _ r1 R0 (by omega))
  have b0m := ne (hx.bb _ _ m1 R0 (by omega))
  have b1m := ne (hx.bb _ _ r1 m1 (by omega))
  have b01' := ne (hx'.bb _ _ r1 R0 (by omega))
  have b0m' := ne (hx'.bb _ _ m1 R0 (by omega))
  have b1m' := ne (hx'.bb _ _ r1 m1 (by omega))
  rw [e0] at b01' b0m'
  have w1 : b' 1 = b 1 ∨ b' 1 = b (-1) := by
    by_contra hc
    push Not at hc
    exact nr_two pr (mb p (Or.inl fm) 0 R0) (mb p (Or.inl fm) 1 r1) (mb p (Or.inl fm) (-1) m1) (mb p' (Or.inr fm') 1 r1)
      b01 b0m b01' b1m hc.1.symm hc.2.symm n1 n2 n3
  have w2 : b' (-1) = b 1 ∨ b' (-1) = b (-1) := by
    by_contra hc
    push Not at hc
    exact nr_two pr (mb p (Or.inl fm) 0 R0) (mb p (Or.inl fm) 1 r1) (mb p (Or.inl fm) (-1) m1) (mb p' (Or.inr fm') (-1) m1)
      b01 b0m b0m' b1m hc.1.symm hc.2.symm n1 n2 n4
  rcases w1 with w1 | w1 <;> rcases w2 with w2 | w2
  · exact absurd (w1.trans w2.symm) b1m'
  · exact key p' fm' e0 w1 w2
  · exact key p'.neg (fun i hi => fm' (-i) (R_neg hi)) (by simpa using e0) w2 (by simpa using w1)
  · exact absurd (w1.trans w2.symm) b1m'

end DME
