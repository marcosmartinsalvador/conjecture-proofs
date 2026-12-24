import conjectures.planar_layout_area.Cut

/-! `Fits`: a set of nodes fits in every near-rectangle of a given area. Rule 2 (cut in two). -/

namespace PlanarLayout

open Reg Classical

variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E}

/-- `S` fits in every near-rectangle of area at least `A`, widths `w ≤ r h`, `h ≤ s w`, with the sides in `σ` straight. -/
def Fits (G : Net N E) (c r s : ℝ) (σ : Set Side) (S : Finset N) (A : ℝ) : Prop :=
  ∀ V, NR c r s V → (∀ s ∈ σ, Str V s) → A ≤ V.area → ∀ π, GoodPins V (cut G S) π → Emb G S V π

theorem Fits.mono {c r s r' s' : ℝ} {σ σ' : Set Side} {S : Finset N} {A A' : ℝ} (h : Fits G c r s σ S A) (h1 : r' ≤ r) (h1' : s' ≤ s) (h2 : σ ⊆ σ') (h3 : A ≤ A') : Fits G c r' s' σ' S A' := by
  intro V hV hs hA π hπ
  refine h V ?_ (fun s hs' => hs s (h2 hs')) (h3.trans hA) π hπ
  obtain ⟨x0, x1, y0, y1, η, hB, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hV
  exact ⟨x0, x1, y0, y1, η, hB, a1, a2, a3, a4, a5, a6, a7.trans (mul_le_mul_of_nonneg_right h1 a2.le), a8.trans (mul_le_mul_of_nonneg_right h1' a1.le)⟩

theorem NR.box {c r s : ℝ} {V : Reg} (h : NR c r s V) : ∃ x0 x1 y0 y1 η, V.Box (lamOf c) x0 x1 y0 y1 η := by
  obtain ⟨x0, x1, y0, y1, η, hB, -⟩ := h; exact ⟨x0, x1, y0, y1, η, hB⟩

theorem lamOf_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ lamOf c := by unfold lamOf; positivity

theorem NR.area_swap {c r s : ℝ} (hc : 0 < c) {V : Reg} (h : NR c r s V) : V.swap.area = V.area := by
  obtain ⟨x0, x1, y0, y1, η, hB⟩ := h.box
  exact hB.area_swap (lamOf_nonneg hc)

/-- sizes: from the area to the widths -/
theorem size_num {c a X w h : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (hw : 0 < w) (hh : 0 < h) (ha : 0 < a) (hX : a ≤ X) (hX1 : X ≤ w * h) (hX2 : 99 / 100 * (w * h) ≤ X)
    (r1 : c * w ≤ 2 * (1 + c / 4) * h) (r2 : c * h ≤ 2 * (1 + c / 4) * w) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ c ^ 2 / 2000 * √a) :
    700 * b ≤ c * w ∧ 700 * b ≤ c * h ∧ w + h ≤ 4 / c * √X := by
  have e1 : c * w ≤ 17 / 8 * h := by nlinarith
  have e2 : c * h ≤ 17 / 8 * w := by nlinarith
  have sa : √a ^ 2 = a := Real.sq_sqrt ha.le
  have key : ∀ {u v : ℝ}, 0 < u → 0 < v → c * v ≤ 17 / 8 * u → a ≤ u * v → 700 * b ≤ c * u := by
    intro u v hu hv h1 h2
    have h3 : c * a ≤ 17 / 8 * u ^ 2 := by nlinarith
    have h4 : (700 * b) ^ 2 ≤ (c * u) ^ 2 := by
      calc (700 * b) ^ 2 ≤ (700 * (c ^ 2 / 2000 * √a)) ^ 2 := by gcongr
        _ = 49 / 400 * c ^ 4 * √a ^ 2 := by ring
        _ = 49 / 400 * c ^ 3 * (c * a) := by rw [sa]; ring
        _ ≤ 49 / 400 * c ^ 3 * (17 / 8 * u ^ 2) := by gcongr
        _ = (49 / 400 * (17 / 8) * c) * (c * u) ^ 2 := by ring
        _ ≤ 1 * (c * u) ^ 2 := by gcongr; linarith
        _ = _ := one_mul _
    exact le_of_sq_le_sq h4 (by positivity) 
  refine ⟨key hw hh e2 (hX.trans hX1), key hh hw e1 (by rw [mul_comm]; exact hX.trans hX1), ?_⟩
  have hX0 : 0 < X := ha.trans_le hX
  have sX : √X ^ 2 = X := Real.sq_sqrt hX0.le
  have h1 : (w + h) ^ 2 ≤ (4 / c * √X) ^ 2 := by
    rw [mul_pow, sX, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have k1 : c * w * w ≤ 17 / 8 * h * w := mul_le_mul_of_nonneg_right e1 hw.le
    have k2 : c * h * h ≤ 17 / 8 * w * h := mul_le_mul_of_nonneg_right e2 hh.le
    have k3 : (w + h) ^ 2 ≤ 2 * (w * w + h * h) := by nlinarith [sq_nonneg (w - h)]
    have k4 : (w + h) ^ 2 * c ^ 2 ≤ 2 * (w * w + h * h) * c ^ 2 := by gcongr
    have k5 : 2 * (w * w + h * h) * c ^ 2 = 2 * c * (c * w * w + c * h * h) := by ring
    have k6 : 2 * c * (c * w * w + c * h * h) ≤ 2 * c * (17 / 4 * (w * h)) := by gcongr; linarith
    have k7 : 2 * c * (17 / 4 * (w * h)) ≤ 2 * (1 / 4) * (17 / 4 * (w * h)) := by gcongr
    have k8 : 0 < w * h := by positivity
    linarith
  exact le_of_sq_le_sq h1 (by positivity)

/-- the area that is left after a ring of width at most `6 b` -/
theorem ring_num {c a X w h : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (ha : 0 < a) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ c ^ 2 / 2000 * √a)
    (hX : a + 100 / c * b * √a ≤ X) (hwh : w + h ≤ 4 / c * √X) : a ≤ X - 2 * (6 * b) * (w + h) := by
  have sa : √a ^ 2 = a := Real.sq_sqrt ha.le
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hX0 : 0 < X := by have : 0 ≤ 100 / c * b * √a := by positivity
                         linarith
  have sX : √X ^ 2 = X := Real.sq_sqrt hX0.le
  have h1 : √a + 48 * b / c ≤ √X := by
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ hX
    have e1 : (√a + 48 * b / c) ^ 2 = √a ^ 2 + 96 * (b * √a) / c + 2304 * b * b / c ^ 2 := by field_simp; ring
    have e2 : 2304 * b * b / c ^ 2 ≤ 2304 * b * (c ^ 2 / 2000 * √a) / c ^ 2 := by gcongr
    have e3 : 2304 * b * (c ^ 2 / 2000 * √a) / c ^ 2 = 2304 / 2000 * (b * √a) := by field_simp
    have e4 : 100 / c * b * √a = 100 * (b * √a) / c := by ring
    have e5 : 2304 / 2000 * (b * √a) ≤ 4 * (b * √a) / c := by
      rw [le_div_iff₀ hc]
      have : 0 ≤ b * √a := by positivity
      nlinarith
    have e6 : 100 * (b * √a) / c = 96 * (b * √a) / c + 4 * (b * √a) / c := by ring
    rw [e1, sa]; linarith
  have h2 : 2 * (6 * b) * (w + h) ≤ 48 * b / c * √X := by
    calc 2 * (6 * b) * (w + h) ≤ 2 * (6 * b) * (4 / c * √X) := by gcongr
      _ = _ := by ring
  have h3 : a ≤ √X * (√X - 48 * b / c) := by
    calc a = √a * √a := by rw [← sq, sa]
      _ ≤ √X * (√X - 48 * b / c) := by
        have : 0 ≤ 48 * b / c := by positivity
        exact mul_le_mul (by linarith) (by linarith) hsa.le (Real.sqrt_nonneg _)
  nlinarith

/-- One cut, vertical (`d = false`) or horizontal (`d = true`): the conditions are on the widths. -/
theorem split {c r s : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) {V W : Reg} {x0 x1 y0 y1 η : ℝ} (T : Tight c r s V W x0 x1 y0 y1 η) {rho p q r1 s1 r2 s2 : ℝ} (hr : 1 ≤ rho) (hp : c ≤ p) (hq : c ≤ q) (hpq : p + q = 1)
    (k1 : 100 * rho + 100 ≤ c * (x1 - x0)) (k2 : 100 * rho + 100 ≤ c * (y1 - y0)) (h1 : 0 ≤ r1) (h1' : 0 ≤ s1) (h2 : 0 ≤ r2) (h2' : 0 ≤ s2)
    (a1 : c * (y1 - y0) ≤ 3 / 2 * p * (x1 - x0)) (a2 : c * (y1 - y0) ≤ 3 / 2 * q * (x1 - x0))
    (b1 : (1 - 9 / 10 * q) * (x1 - x0) ≤ r1 * (1 - c / 50) * (y1 - y0)) (b2 : y1 - y0 ≤ s1 * (9 / 10 * p * (x1 - x0)))
    (c1 : (1 - 9 / 10 * p) * (x1 - x0) ≤ r2 * (1 - c / 50) * (y1 - y0)) (c2 : y1 - y0 ≤ s2 * (9 / 10 * q * (x1 - x0))) :
    ∃ (V1 V2 : Reg) (m : ℤ), SplitData V W V1 V2 rho .L .R .R .L m (lamOf c) x0 x1 y0 y1 η ∧ V1.area = p * (W.shrink rho).area ∧ V2.area = q * (W.shrink rho).area ∧
      NR c r1 s1 V1 ∧ NR c r2 s2 V2 ∧ (∀ s, Str W s → Str V1 s ∧ Str V2 s) ∧ Str V1 .R ∧ Str V2 .L := by
  obtain ⟨V1, V2, m, D, e1, e2, n1, n2, str⟩ := vcut hc hc' T hr hp hq hpq k1 k2
  exact ⟨V1, V2, m, D, e1, e2, n1.toNR hc hc' T.hx T.hy (by linarith) hq T.rx a1 b1 b2 h1 h1', n2.toNR hc hc' T.hx T.hy (by linarith) hp T.rx a2 c1 c2 h2 h2', str⟩

/-- the pins of a good family stay good in the better description -/
theorem Emb.of_tight {c : ℝ} {V W V1 V2 : Reg} {x0 x1 y0 y1 η rho : ℝ} {o1 i1 o2 i2 : Side} {m : ℤ} {lam : ℝ} (D : SplitData V W V1 V2 rho o1 i1 o2 i2 m lam x0 x1 y0 y1 η)
    {S1 S2 : Finset N} (hS : Disjoint S1 S2) (hrho : 3 * ((cut G S1 ∪ cut G S2).card : ℝ) + 6 ≤ rho) {r1 s1 r2 s2 : ℝ} {σ1 σ2 : Set Side} {A1 A2 : ℝ}
    (H1 : Fits G c r1 s1 σ1 S1 A1) (H2 : Fits G c r2 s2 σ2 S2 A2) (n1 : NR c r1 s1 V1) (n2 : NR c r2 s2 V2) (k1 : ∀ s ∈ σ1, Str V1 s) (k2 : ∀ s ∈ σ2, Str V2 s)
    (a1 : A1 ≤ V1.area) (a2 : A2 ≤ V2.area) {π : Sym2 N → Pin} (hπ : GoodPins V (cut G (S1 ∪ S2)) π) : Emb G (S1 ∪ S2) V π :=
  glue D hS hrho (H1 V1 n1 k1 a1) (H2 V2 n2 k2 a2) hπ

/-- what a cut costs -/
noncomputable def cutCost (c b a : ℝ) : ℝ := 100 / c * b * √a

/-- The conditions on the ratios, for a region with widths `w` and `h` that is cut across `w`. -/
def CutOK (c A1 A2 r1 s1 r2 s2 w h : ℝ) : Prop :=
  c * h * (A1 + A2) ≤ 3 / 2 * A1 * w ∧ c * h * (A1 + A2) ≤ 3 / 2 * A2 * w ∧
  ((A1 + A2) - 9 / 10 * A2) * w ≤ r1 * (1 - c / 50) * h * (A1 + A2) ∧ h * (A1 + A2) ≤ s1 * (9 / 10 * A1 * w) ∧
  ((A1 + A2) - 9 / 10 * A1) * w ≤ r2 * (1 - c / 50) * h * (A1 + A2) ∧ h * (A1 + A2) ≤ s2 * (9 / 10 * A2 * w)

/-- Rule 2 for one region, vertical cut. -/
theorem cutEmb {c r s : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) {S1 S2 : Finset N} (hS : Disjoint S1 S2) {A1 A2 b r1 s1 r2 s2 : ℝ} {σ σ1 σ2 : Set Side}
    (H1 : Fits G c r1 s1 σ1 S1 A1) (H2 : Fits G c r2 s2 σ2 S2 A2) (hσ1 : σ1 ⊆ σ ∪ {.R}) (hσ2 : σ2 ⊆ σ ∪ {.L})
    (hA : 0 < A1 + A2) (p1 : c * (A1 + A2) ≤ A1) (p2 : c * (A1 + A2) ≤ A2) (hb : ((cut G S1 ∪ cut G S2).card : ℝ) + 1 ≤ b) (hb' : b ≤ c ^ 2 / 2000 * √(A1 + A2)) (h1 : 0 ≤ r1) (h1' : 0 ≤ s1) (h2 : 0 ≤ r2) (h2' : 0 ≤ s2)
    {V W : Reg} {x0 x1 y0 y1 η : ℝ} (T : Tight c r s V W x0 x1 y0 y1 η) (hs : ∀ s ∈ σ, Str V s) (hX : A1 + A2 + cutCost c b (A1 + A2) ≤ V.area)
    (num : CutOK c A1 A2 r1 s1 r2 s2 (x1 - x0) (y1 - y0)) {π : Sym2 N → Pin} (hπ : GoodPins V (cut G (S1 ∪ S2)) π) : Emb G (S1 ∪ S2) V π := by
  obtain ⟨a, ha⟩ : ∃ a, a = A1 + A2 := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := num
  rw [← ha] at hA p1 p2 hb' hX n1 n2 n3 n4 n5 n6
  have hb0 : 1 ≤ b := by have : (0 : ℝ) ≤ (cut G S1 ∪ cut G S2).card := Nat.cast_nonneg _
                         linarith
  have areaW : W.area = V.area := by unfold area; rw [T.pts]
  have hη : 0 ≤ η := by have := T.hB.hl 0; linarith
  have ex : 1600 * η ≤ x1 - x0 := by
    have : c ^ 2 * (x1 - x0) ≤ 1 / 16 * (x1 - x0) := mul_le_mul_of_nonneg_right (by nlinarith) T.hx.le
    linarith [T.ex]
  have ey : 1600 * η ≤ y1 - y0 := by
    have : c ^ 2 * (y1 - y0) ≤ 1 / 16 * (y1 - y0) := mul_le_mul_of_nonneg_right (by nlinarith) T.hy.le
    linarith [T.ey]
  have up := T.hB.area_le (by linarith [T.hx]) (by linarith [T.hy])
  have low := T.hB.le_area (by linarith [T.hx]) (by linarith [T.hy])
  rw [areaW] at up low
  have low' : 99 / 100 * ((x1 - x0) * (y1 - y0)) ≤ V.area := by
    refine le_trans ?_ low
    have k1 : (1 - 1 / 800) * (x1 - x0) ≤ x1 - x0 - 2 * η := by linarith
    have k2 : (1 - 1 / 800) * (y1 - y0) ≤ y1 - y0 - 2 * η := by linarith
    have k3 := mul_le_mul k1 k2 (by linarith [T.hy]) (by linarith [T.hx])
    have k4 : 0 < (x1 - x0) * (y1 - y0) := mul_pos T.hx T.hy
    nlinarith
  have haX : a ≤ V.area := le_trans (by unfold cutCost; have : 0 ≤ 100 / c * b * √a := by positivity
                                        linarith) hX
  obtain ⟨z1, z2, z3⟩ := size_num hc hc' T.hx T.hy hA haX up low' T.rx T.ry (by linarith) hb'
  have z4 := ring_num hc hc' hA (by linarith) hb' hX z3
  have z5 : a ≤ (W.shrink (6 * b)).area := by
    have := T.hB.area_shrink (lamOf_nonneg hc) (by linarith [T.hx]) (by linarith [T.hy]) (d := 6 * b) (by linarith)
    rw [areaW] at this; linarith
  have pq : A1 / a + A2 / a = 1 := by rw [← add_div, ← ha, div_self hA.ne']
  have dv : ∀ {u v z : ℝ}, u * a ≤ v * z → u ≤ v / a * z := by
    intro u v z h; rw [div_mul_eq_mul_div, le_div_iff₀ hA]; exact h
  have e1 : 1 - 9 / 10 * (A2 / a) = (a - 9 / 10 * A2) / a := by field_simp
  have e2 : 1 - 9 / 10 * (A1 / a) = (a - 9 / 10 * A1) / a := by field_simp
  obtain ⟨V1, V2, m, D, e3, e4, k1, k2, k3, k4, k5⟩ := split (r1 := r1) (s1 := s1) (r2 := r2) (s2 := s2) hc hc' T (rho := 6 * b) (p := A1 / a) (q := A2 / a) (by linarith)
    (by rw [le_div_iff₀ hA]; exact p1) (by rw [le_div_iff₀ hA]; exact p2) pq (by linarith) (by linarith) h1 h1' h2 h2'
    (by rw [← mul_div_assoc]; exact dv n1) (by rw [← mul_div_assoc]; exact dv n2)
    (by rw [e1, div_mul_eq_mul_div, div_le_iff₀ hA]; exact n3)
    (by rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hA]; exact n4)
    (by rw [e2, div_mul_eq_mul_div, div_le_iff₀ hA]; exact n5)
    (by rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hA]; exact n6)
  have pos1 : 0 ≤ A1 := le_trans (by positivity) p1
  have pos2 : 0 ≤ A2 := le_trans (by positivity) p2
  refine Emb.of_tight (c := c) D hS (by linarith) H1 H2 k1 k2 ?_ ?_ ?_ ?_ hπ
  · intro s hs'
    rcases hσ1 hs' with h | h
    · exact (k3 s (T.str s (hs s h))).1
    · rw [h]; exact k4
  · intro s hs'
    rcases hσ2 hs' with h | h
    · exact (k3 s (T.str s (hs s h))).2
    · rw [h]; exact k5
  · rw [e3, div_mul_eq_mul_div, le_div_iff₀ hA]; exact mul_le_mul_of_nonneg_left z5 pos1
  · rw [e4, div_mul_eq_mul_div, le_div_iff₀ hA]; exact mul_le_mul_of_nonneg_left z5 pos2

/-- exchange the axes of a pin -/
def Pin.swap (q : Pin) : Pin := (q.1.swap, q.2)

theorem Emb.swap {S : Finset N} {V : Reg} {π : Sym2 N → Pin} (h : Emb G S V.swap (fun e => (π e).swap)) : Emb G S V π := by
  obtain ⟨pos, U, a, b, d, e⟩ := h
  refine ⟨fun u => (pos u).swap, fun e => {p | p.swap ∈ U e}, fun e p hp => ?_, fun p => b p.swap, fun u hu v hv huv => (d u hu v hv huv).swap, fun u hu v hv huv => ?_⟩
  · have := a e hp
    rwa [mem_lat_swap, Prod.swap_swap] at this
  · have := (e u hu v hv huv).swap
    have e2 : V.swap.pt ((π s(u, v)).swap) = (V.pt (π s(u, v))).swap := pt_swap (s := (π s(u, v)).1)
    rw [e2, Prod.swap_swap] at this
    exact this

theorem GoodPins.swap {V : Reg} {B : Finset (Sym2 N)} {π : Sym2 N → Pin} (h : GoodPins V B π) : GoodPins V.swap B (fun e => (π e).swap) := by
  obtain ⟨h1, r, h2, h3⟩ := h
  refine ⟨fun e he e' he' hh => h1 e he e' he' ?_, r, h2, fun e he => ⟨(h3 e he).1, far_swap.2 (h3 e he).2⟩⟩
  have e1 := congrArg Prod.fst hh
  have e2 := congrArg Prod.snd hh
  simp only [Pin.swap] at e1 e2
  exact Prod.ext (by rw [← Side.swap_swap (π e).1, e1, Side.swap_swap]) e2

theorem Str.swap {V : Reg} {s : Side} (h : Str V s) : Str V.swap s.swap := by
  cases s <;> exact h

theorem Fits.swap {c r s : ℝ} (hc : 0 < c) {σ : Set Side} {S : Finset N} {A : ℝ} (h : Fits G c r s σ S A) : Fits G c s r {s | s.swap ∈ σ} S A := by
  intro V hV hs hA π hπ
  refine Emb.swap (h V.swap hV.swap (fun s hs' => ?_) (by rwa [hV.area_swap hc]) _ hπ.swap)
  have := (hs s.swap (by change s.swap.swap ∈ σ; rwa [s.swap_swap])).swap
  rwa [s.swap_swap] at this

/-- Rule 2, vertical cut. -/
theorem rule2v {c r s : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (hr : 0 < r) (hs : 0 < s) {S1 S2 : Finset N} (hS : Disjoint S1 S2) {A1 A2 b r1 s1 r2 s2 : ℝ} {σ σ1 σ2 : Set Side}
    (H1 : Fits G c r1 s1 σ1 S1 A1) (H2 : Fits G c r2 s2 σ2 S2 A2) (hσ1 : σ1 ⊆ σ ∪ {.R}) (hσ2 : σ2 ⊆ σ ∪ {.L})
    (hA : 0 < A1 + A2) (p1 : c * (A1 + A2) ≤ A1) (p2 : c * (A1 + A2) ≤ A2) (hb : ((cut G S1 ∪ cut G S2).card : ℝ) + 1 ≤ b) (hb' : b ≤ c ^ 2 / 2000 * √(A1 + A2)) (h1 : 0 ≤ r1) (h1' : 0 ≤ s1) (h2 : 0 ≤ r2) (h2' : 0 ≤ s2)
    (num : ∀ w h : ℝ, 0 < w → 0 < h → w ≤ r * (1 + c / 4) * h → h ≤ s * (1 + c / 4) * w → CutOK c A1 A2 r1 s1 r2 s2 w h) :
    Fits G c r s σ (S1 ∪ S2) (A1 + A2 + cutCost c b (A1 + A2)) := by
  intro V hV hσ hX π hπ
  obtain ⟨W, x0, x1, y0, y1, η, T⟩ := hV.tight hc hc' hr hs
  exact cutEmb hc hc' hS H1 H2 hσ1 hσ2 hA p1 p2 hb hb' h1 h1' h2 h2' T hσ hX (num _ _ T.hx T.hy T.tx T.ty) hπ

/-- Rule 2, horizontal cut. -/
theorem rule2h {c r s : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (hr : 0 < r) (hs : 0 < s) {S1 S2 : Finset N} (hS : Disjoint S1 S2) {A1 A2 b r1 s1 r2 s2 : ℝ} {σ σ1 σ2 : Set Side}
    (H1 : Fits G c s1 r1 σ1 S1 A1) (H2 : Fits G c s2 r2 σ2 S2 A2) (hσ1 : σ1 ⊆ σ ∪ {.T}) (hσ2 : σ2 ⊆ σ ∪ {.B})
    (hA : 0 < A1 + A2) (p1 : c * (A1 + A2) ≤ A1) (p2 : c * (A1 + A2) ≤ A2) (hb : ((cut G S1 ∪ cut G S2).card : ℝ) + 1 ≤ b) (hb' : b ≤ c ^ 2 / 2000 * √(A1 + A2)) (h1 : 0 ≤ r1) (h1' : 0 ≤ s1) (h2 : 0 ≤ r2) (h2' : 0 ≤ s2)
    (num : ∀ w h : ℝ, 0 < w → 0 < h → w ≤ s * (1 + c / 4) * h → h ≤ r * (1 + c / 4) * w → CutOK c A1 A2 r1 s1 r2 s2 w h) :
    Fits G c r s σ (S1 ∪ S2) (A1 + A2 + cutCost c b (A1 + A2)) := by
  have := (rule2v (σ := {s | s.swap ∈ σ}) hc hc' hs hr hS (H1.swap hc) (H2.swap hc) ?_ ?_ hA p1 p2 hb hb' h1 h1' h2 h2' num).swap hc
  · refine this.mono le_rfl le_rfl (fun s hs => ?_) le_rfl
    change s.swap.swap ∈ σ at hs; rwa [s.swap_swap] at hs
  · intro s hs
    rcases hσ1 hs with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      cases s <;> simp [Side.swap] at h ⊢
  · intro s hs
    rcases hσ2 hs with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      cases s <;> simp [Side.swap] at h ⊢

/-- Rule 2, cut across the longer side. `σ` is the empty set or the set of all sides. -/
theorem rule2 {c t : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (ht : 0 < t) {S1 S2 : Finset N} (hS : Disjoint S1 S2) {A1 A2 b t' : ℝ} {σ : Set Side} (hσ : ∀ s ∈ σ, s.swap ∈ σ)
    (H1 : Fits G c t' t' σ S1 A1) (H2 : Fits G c t' t' σ S2 A2)
    (hA : 0 < A1 + A2) (p1 : c * (A1 + A2) ≤ A1) (p2 : c * (A1 + A2) ≤ A2) (hb : ((cut G S1 ∪ cut G S2).card : ℝ) + 1 ≤ b) (hb' : b ≤ c ^ 2 / 2000 * √(A1 + A2)) (h1 : 0 ≤ t')
    (num : ∀ w h : ℝ, 0 < w → 0 < h → w ≤ t * (1 + c / 4) * h → h ≤ w → CutOK c A1 A2 t' t' t' t' w h) :
    Fits G c t t σ (S1 ∪ S2) (A1 + A2 + cutCost c b (A1 + A2)) := by
  intro V hV hs hX π hπ
  obtain ⟨W, x0, x1, y0, y1, η, T⟩ := hV.tight hc hc' ht ht
  rcases le_total (y1 - y0) (x1 - x0) with h | h
  · exact cutEmb (σ := σ) hc hc' hS H1 H2 Set.subset_union_left Set.subset_union_left hA p1 p2 hb hb' h1 h1 h1 h1 T hs hX (num _ _ T.hx T.hy T.tx h) hπ
  · refine Emb.swap ?_
    refine cutEmb (σ := σ) hc hc' hS H1 H2 Set.subset_union_left Set.subset_union_left hA p1 p2 hb hb' h1 h1 h1 h1 T.swap (fun s hs' => ?_) (by rwa [hV.area_swap hc]) (num _ _ T.hy T.hx T.ty h) hπ.swap
    have := (hs s.swap (hσ s hs')).swap
    rwa [s.swap_swap] at this

end PlanarLayout
