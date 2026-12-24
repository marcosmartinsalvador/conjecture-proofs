import conjectures.planar_layout_area.Seq
import conjectures.planar_layout_area.Pot

/-! The wires near a dense spot, against the potential. -/

noncomputable section

namespace PlanarLayout

open Classical

/-- one cut lowers the energy -/
theorem hardy {A A1 A2 s1 s2 n1 n2 : ℝ} (h1 : 0 < A1) (h2 : 0 < A2) (e : A1 + A2 = A) (k1 : A1 ≤ 2 / 3 * A) (hs : s2 ^ 2 ≤ A2 * n2) :
    24 * n1 - 3 * (s1 ^ 2 / A1) + (s1 + s2) ^ 2 / A ≤ 24 * (n1 + n2) - 3 * ((s1 + s2) ^ 2 / A) := by
  have hA : 0 < A := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = s1 / A1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = s2 / A2 := ⟨_, rfl⟩
  have e1 : s1 = A1 * x := by rw [hx]; field_simp
  have e2 : s2 = A2 * y := by rw [hy]; field_simp
  have e3 : s1 ^ 2 / A1 = A1 * x ^ 2 := by rw [e1]; field_simp
  have e4 : A2 * y ^ 2 ≤ n2 := by
    rw [e2] at hs
    have : A2 * (A2 * y ^ 2) ≤ A2 * n2 := by linarith [show (A2 * y) ^ 2 = A2 * (A2 * y ^ 2) by ring]
    exact le_of_mul_le_mul_left this h2
  have key : 4 * ((s1 + s2) ^ 2 / A) ≤ 24 * (A2 * y ^ 2) + 3 * (A1 * x ^ 2) := by
    rw [mul_div_assoc', div_le_iff₀ hA, e1, e2]
    -- Cauchy with weights 1/3 and 1/24
    have h5 : 0 ≤ A1 * A2 * (3 * x - 24 * y) ^ 2 := by positivity
    have h6 : 0 ≤ (3 * A1 * x ^ 2 + 24 * A2 * y ^ 2) * (2 / 3 * A - A1) := mul_nonneg (by positivity) (by linarith)
    have h7 : 0 ≤ (3 * A1 * x ^ 2 + 24 * A2 * y ^ 2) * A := by positivity
    have h8 : A2 = A - A1 := by linarith
    have h9 : (A1 * x + A2 * y) ^ 2 + A1 * A2 * (3 * x - 24 * y) ^ 2 / 72 = (A1 / 3 + A2 / 24) * (3 * A1 * x ^ 2 + 24 * A2 * y ^ 2) := by ring
    have h10 : (A1 / 3 + A2 / 24) * (3 * A1 * x ^ 2 + 24 * A2 * y ^ 2) = (A / 24) * (3 * A1 * x ^ 2 + 24 * A2 * y ^ 2) + 7 / 24 * A1 * (3 * A1 * x ^ 2 + 24 * A2 * y ^ 2) := by rw [h8]; ring
    nlinarith
  rw [e3]
  linarith

theorem Rct.lg_sq {T : Rct} (hT : T.x0 < T.x1 ∧ T.y0 < T.y1) : √T.ar ≤ T.lg := by
  obtain ⟨h1, h2⟩ := Rct.side_pos hT
  have h3 : T.wd ≤ T.lg := le_max_left _ _
  have h4 : T.ht ≤ T.lg := le_max_right _ _
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  unfold Rct.ar; nlinarith

/-- windows of 21 numbers -/
theorem window {f : ℕ → ℝ} (h0 : ∀ t, 0 ≤ f t) (k : ℕ) : ∑ t ∈ Finset.range k, ∑ s ∈ Finset.Ico (t - 20) (t + 1), f s ≤ 21 * ∑ s ∈ Finset.range (k + 1), f s := by
  rw [Finset.sum_comm' (s' := fun s => (Finset.Ico s (s + 21)).filter (· < k)) (t' := Finset.range (k + 1)) (by
    intro t s; simp only [Finset.mem_range, Finset.mem_Ico, Finset.mem_filter]; omega), Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h0 s)
  have := Finset.card_filter_le (Finset.Ico s (s + 21)) (· < k)
  rw [Nat.card_Ico] at this
  exact_mod_cast (by omega : ((Finset.Ico s (s + 21)).filter (· < k)).card ≤ 21)

/-- a geometric sum -/
theorem geo (k : ℕ) : ∑ t ∈ Finset.range k, ((5 : ℝ) / 6) ^ t ≤ 6 := by
  have := geom_sum_eq (show (5 : ℝ) / 6 ≠ 1 by norm_num) k
  rw [this]
  have : 0 < ((5 : ℝ) / 6) ^ k := by positivity
  rw [div_le_iff_of_neg (by norm_num)]; linarith

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R Z : Rct} {p : Cell} {k : ℕ} {T S : ℕ → Rct} {L : ℝ}

/-- the density of a rectangle, and the excess of a part -/
def dn (P : Pic G C0) (R : Rct) : ℝ := P.s R.cells / R.ar
def ex (P : Pic G C0) (R Q : Rct) : ℝ := P.s Q.cells - dn P R * Q.ar

/-- the energy of the chain -/
def en (P : Pic G C0) (R : Rct) (T S : ℕ → Rct) (i k : ℕ) : ℝ := ∑ t ∈ Finset.Ico i k, ex P R (S t) ^ 2 / (S t).ar + ex P R (T k) ^ 2 / (T k).ar

/-- what pays for a cut of `T t` -/
def rr (P : Pic G C0) (R : Rct) (T : ℕ → Rct) (L nm : ℝ) (t : ℕ) : ℝ := √(T t).ar * dn P R * √nm + √L * (ex P R (T t) ^ 2 / (T t).ar)

namespace Chn

variable (H : Chn P R Z p k T S) {nm : ℝ}
include H

theorem ex_add {t : ℕ} (ht : t < k) : ex P R (T t) = ex P R (T (t + 1)) + ex P R (S t) := by
  have c := H.cen t ht
  have : P.s (T t).cells = P.s (T (t + 1)).cells + P.s (S t).cells := by
    unfold Pic.s; rw [← c.cl]; exact Finset.sum_union c.dj
  unfold ex; rw [this, ← c.ar]; ring

theorem energy (m : ℕ) (hm : m ≤ k) : ∑ t ∈ Finset.Ico (k - m) k, ex P R (T t) ^ 2 / (T t).ar + ex P R (T k) ^ 2 / (T k).ar ≤ 24 * en P R T S (k - m) k - 3 * (ex P R (T (k - m)) ^ 2 / (T (k - m)).ar) := by
  induction m with
  | zero =>
    have h1 := (H.ok k le_rfl).1.ar_pos
    have : 0 ≤ ex P R (T k) ^ 2 / (T k).ar := by positivity
    simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, zero_add, en]
    linarith
  | succ m ih =>
    have h1 := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i, i = k - (m + 1) := ⟨_, rfl⟩
    have hi1 : k - m = i + 1 := by omega
    have hik : i < k := by omega
    rw [hi1] at h1
    rw [← hi]
    have c := H.cen i hik
    have a1 := c.ok1.ar_pos
    have a2 := c.ok2.ar_pos
    have h2 := hardy (A := (T i).ar) (A1 := (T (i + 1)).ar) (A2 := (S i).ar) (s1 := ex P R (T (i + 1))) (s2 := ex P R (S i)) (n1 := en P R T S (i + 1) k) (n2 := ex P R (S i) ^ 2 / (S i).ar) (by linarith) (by linarith) c.ar c.ar1 (le_of_eq (by field_simp))
    rw [← H.ex_add hik] at h2
    have e1 : en P R T S i k = en P R T S (i + 1) k + ex P R (S i) ^ 2 / (S i).ar := by
      unfold en; rw [Finset.sum_eq_sum_Ico_succ_bot hik]; ring
    rw [Finset.sum_eq_sum_Ico_succ_bot hik, e1]
    linarith

theorem en_nonneg : 0 ≤ en P R T S 0 k := by
  unfold en
  refine add_nonneg (Finset.sum_nonneg fun t ht => ?_) ?_
  · have := (H.cen t (Finset.mem_Ico.1 ht).2).ok2.ar_pos; positivity
  · have := (H.ok k le_rfl).1.ar_pos; positivity

theorem dn_nonneg : 0 ≤ dn P R := by
  have := (H.ok 0 (Nat.zero_le _)).1.ar_pos
  rw [H.t0] at this
  have := P.s_nonneg R.cells
  unfold dn; positivity

theorem rr_nonneg {t : ℕ} (ht : t ≤ k) : 0 ≤ rr P R T L nm t := by
  have := (H.ok t ht).1.ar_pos
  have := H.dn_nonneg
  unfold rr; positivity

/-- **All the numbers `rr` together.** -/
theorem rr_sum (n0 : 0 ≤ nm) : ∑ t ∈ Finset.range (k + 1), rr P R T L nm t ≤ 6 * (P.s R.cells * √(nm / R.ar)) + 24 * (√L * en P R T S 0 k) := by
  have oR := (H.ok 0 (Nat.zero_le _)).1
  have A1 := oR.ar_pos
  rw [H.t0] at oR A1
  have d0 := H.dn_nonneg
  have q0 : 0 < √R.ar := Real.sqrt_pos.2 (by linarith)
  have q2 : √R.ar * √R.ar = R.ar := Real.mul_self_sqrt (by linarith)
  unfold rr
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_mul, ← Finset.sum_mul]
    have h1 : ∑ t ∈ Finset.range (k + 1), √(T t).ar ≤ 6 * √R.ar := by
      calc _ ≤ ∑ t ∈ Finset.range (k + 1), (5 / 6 : ℝ) ^ t * √R.ar := by
            refine Finset.sum_le_sum fun t ht => ?_
            have h2 := H.ar_le (Nat.zero_le t) (by have := Finset.mem_range.1 ht; omega)
            rw [H.t0, Nat.sub_zero] at h2
            refine Real.sqrt_le_iff.2 ⟨by positivity, h2.trans ?_⟩
            rw [mul_pow, pow_two (√R.ar), q2, ← pow_mul, mul_comm t 2, pow_mul]
            gcongr; norm_num
        _ = (∑ t ∈ Finset.range (k + 1), (5 / 6 : ℝ) ^ t) * √R.ar := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (geo _) q0.le
    calc _ ≤ 6 * √R.ar * dn P R * √nm := by gcongr
      _ = _ := by
        unfold dn; rw [Real.sqrt_div n0]
        have : P.s R.cells / R.ar = P.s R.cells / (√R.ar * √R.ar) := by rw [q2]
        rw [this]; field_simp
  · have h1 := H.energy k le_rfl
    rw [Nat.sub_self] at h1
    have h2 := (H.ok 0 (Nat.zero_le _)).1.ar_pos
    have h3 : 0 ≤ ex P R (T 0) ^ 2 / (T 0).ar := by positivity
    rw [Finset.sum_range_succ, Finset.range_eq_Ico]
    calc _ ≤ √L * (24 * en P R T S 0 k) := by gcongr; linarith
      _ = _ := by ring

omit H in
/-- wires over one line -/
theorem line_rr {t : ℕ} (oT : (T t).Ok) (hL : 1 ≤ L) {x : ℝ} (x0 : 0 ≤ x) (hx : x ≤ nm) (hd : 0 ≤ dn P R) : P.s (T t).cells / (T t).lg * √x ≤ rr P R T L nm t + x / √L := by
  have A1 := oT.ar_pos
  have s0 := P.s_nonneg (T t).cells
  have q0 : 0 < √(T t).ar := Real.sqrt_pos.2 (by linarith)
  have q2 : √(T t).ar * √(T t).ar = (T t).ar := Real.mul_self_sqrt (by linarith)
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have h1 : P.s (T t).cells / (T t).lg ≤ P.s (T t).cells / √(T t).ar := div_le_div_of_nonneg_left s0 q0 (Rct.lg_sq ⟨oT.hx, oT.hy⟩)
  obtain ⟨y, hy⟩ : ∃ y, y = ex P R (T t) / √(T t).ar := ⟨_, rfl⟩
  have h2 : P.s (T t).cells / √(T t).ar = √(T t).ar * dn P R + y := by
    rw [hy]; unfold ex
    field_simp
    rw [pow_two, q2]; ring
  have h3 : y ^ 2 = ex P R (T t) ^ 2 / (T t).ar := by rw [hy, div_pow, pow_two (√(T t).ar), q2]
  have h4 : y * √x ≤ √L * y ^ 2 + x / √L := by
    have h5 : 0 ≤ (√L * y - √x / 2) ^ 2 / √L := by positivity
    have h6 : (√L * y - √x / 2) ^ 2 / √L = √L * y ^ 2 - y * √x + √x * √x / (4 * √L) := by field_simp; ring
    rw [h6, Real.mul_self_sqrt x0] at h5
    have h7 : x / (4 * √L) ≤ x / √L := div_le_div_of_nonneg_left x0 r0 (by linarith)
    linarith
  calc _ ≤ P.s (T t).cells / √(T t).ar * √x := by gcongr
    _ = √(T t).ar * dn P R * √x + y * √x := by rw [h2]; ring
    _ ≤ √(T t).ar * dn P R * √nm + (√L * y ^ 2 + x / √L) := by gcongr
    _ = _ := by rw [h3]; unfold rr; ring

/-- **The wires near `T t`, against the numbers `rr`.** -/
theorem win_rr (hC : 1 ≤ C0) (hL : 1 ≤ L) {a b : ℕ} (hb : b ≤ k) (hab : b ≤ a + 21) {x : ℝ} (hx1 : L ≤ x) (hx : x ≤ nm) :
    (∑ s ∈ Finset.Ico a b, (P.bt (S s).cells (T (s + 1)).cells : ℝ)) * √x ≤ 24 * C0 * ∑ s ∈ Finset.Ico a b, rr P R T L nm s + 525 * C0 * (x / √L) := by
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have x0 : 0 ≤ x / √L := by have : 0 ≤ x := by linarith
                             positivity
  have qx : √x ≤ x / √L := by
    rw [le_div_iff₀ r0]
    have h1 : √L ≤ √x := Real.sqrt_le_sqrt hx1
    have h2 : √x * √x = x := Real.mul_self_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg x]
  rw [Finset.sum_mul, Finset.mul_sum]
  have h1 : ∀ s ∈ Finset.Ico a b, (P.bt (S s).cells (T (s + 1)).cells : ℝ) * √x ≤ 24 * C0 * rr P R T L nm s + 25 * C0 * (x / √L) := by
    intro s hs
    have c := H.cen s (by have := (Finset.mem_Ico.1 hs).2; omega)
    have h2 := line_rr (T := T) (t := s) (P := P) (R := R) (H.ok s (by have := (Finset.mem_Ico.1 hs).2; omega)).1 hL (by linarith) hx H.dn_nonneg
    calc _ ≤ C0 * (24 * P.s (T s).cells / (T s).lg + 1) * √x := by have := c.bt; gcongr
      _ = C0 * (24 * (P.s (T s).cells / (T s).lg * √x) + √x) := by ring
      _ ≤ C0 * (24 * (rr P R T L nm s + x / √L) + x / √L) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have h3 : ((b - a : ℕ) : ℝ) ≤ 21 := by exact_mod_cast (by omega : b - a ≤ 21)
  have h4 : ((b - a : ℕ) : ℝ) * (25 * C0 * (x / √L)) ≤ 21 * (25 * C0 * (x / √L)) := by gcongr
  linarith

end Chn

end PlanarLayout
