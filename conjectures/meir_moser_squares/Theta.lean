import conjectures.meir_moser_squares.Potential

/-!
Cutting a part `w × s` into two rows of heights `θ s` and `(1 - θ) s`. On average over a fine grid of values of `θ`, the
two rows ask for no more than the potential of the part.
-/

namespace MeirMoser

open Finset

/-- The grid of values of `θ`: `N` points in `[0.12, 0.88]`. -/
noncomputable def th (N : ℕ) (o : ℕ) : ℝ := 3 / 25 + 19 / 25 * ((2 * o + 1) / (2 * N))

theorem th_mem {N o : ℕ} (h : o < N) : 3 / 25 < th N o ∧ th N o < 22 / 25 := by
  have h1 : (o : ℝ) + 1 ≤ N := by exact_mod_cast h
  have hN : (0 : ℝ) < N := by have : (0 : ℝ) ≤ o := by positivity
                              linarith
  have h2 : 0 < (2 * (o : ℝ) + 1) / (2 * N) := by positivity
  have h3 : (2 * (o : ℝ) + 1) / (2 * N) < 1 := by rw [div_lt_one (by positivity)]; linarith
  unfold th; constructor <;> linarith

theorem th_rev {N o : ℕ} (h : o < N) : th N (N - 1 - o) = 1 - th N o := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold th
  rw [show N - 1 - o = N - (o + 1) by omega, Nat.cast_sub (by omega)]
  push_cast; field_simp; ring

theorem th_lt {N o o' : ℕ} (hN : 0 < N) (h : o < o') : th N o + 19 / 25 / N ≤ th N o' := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (o : ℝ) + 1 ≤ o' := by exact_mod_cast h
  have : th N o' - th N o = 19 / 25 / N * (o' - o) := by unfold th; field_simp; ring
  have h2 : (0 : ℝ) < 19 / 25 / N := by positivity
  nlinarith

theorem sum_rev (N : ℕ) (φ : ℝ → ℝ) : ∑ o ∈ range N, φ (1 - th N o) = ∑ o ∈ range N, φ (th N o) := by
  rw [← sum_range_reflect (fun o => φ (th N o))]
  exact sum_congr rfl fun o ho => by rw [th_rev (mem_range.1 ho)]

theorem exists_threshold (P : ℕ → Prop) (hP : ∀ i j, i ≤ j → P j → P i) (N : ℕ) : ∃ m ≤ N, ∀ a < N, P a ↔ a < m := by
  classical
  induction N with
  | zero => exact ⟨0, le_rfl, fun a h => absurd h (Nat.not_lt_zero a)⟩
  | succ N ih =>
    obtain ⟨m, hm, h⟩ := ih
    by_cases hN : P N
    · exact ⟨N + 1, le_rfl, fun a ha => ⟨fun _ => ha, fun _ => hP a N (by omega) hN⟩⟩
    · refine ⟨m, by omega, fun a ha => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h1 | rfl
      · exact h a h1
      · exact ⟨fun h2 => absurd h2 hN, fun h2 => by omega⟩

theorem sum_th (N : ℕ) (hN : 0 < N) (m : ℕ) : ∑ o ∈ range m, th N o = m * (3 / 25 + 19 / 25 * (m / (2 * N))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hN
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, th]; push_cast; field_simp; ring

/-- The part of the average above `t`. -/
theorem sum_above {N : ℕ} (hN : 4 ≤ N) {t : ℝ} (h1 : t ≤ 1) :
    2 * ∑ o ∈ range N, (if t < th N o then th N o - t / 2 else 0) ≤ N * (1 - t) := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨m, hm, h⟩ := exists_threshold (fun o => th N o ≤ t)
    (fun i j hij hj => by
      rcases Nat.lt_or_ge i j with h | h
      · have := th_lt (N := N) (by omega) h; have : 0 < 19 / 25 / (N : ℝ) := by positivity
        linarith
      · rwa [show i = j by omega]) N
  have e1 : ∑ o ∈ range N, (if t < th N o then th N o - t / 2 else 0) =
      ∑ o ∈ range N, (th N o - t / 2) - ∑ o ∈ range m, (th N o - t / 2) := by
    have : range m = (range N).filter (fun o => th N o ≤ t) := by
      ext a; simp only [mem_range, mem_filter]
      exact ⟨fun ha => ⟨by omega, (h a (by omega)).2 ha⟩, fun ha => (h a ha.1).1 ha.2⟩
    rw [this, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun o _ => ?_
    by_cases hc : t < th N o
    · rw [ite_eq_left hc, ite_eq_right (not_le.2 hc)]; ring
    · rw [ite_eq_right hc, ite_eq_left (not_lt.1 hc)]; ring
  have e2 : ∀ m : ℕ, ∑ o ∈ range m, (th N o - t / 2) = m * (3 / 25 + 19 / 25 * (m / (2 * N)) - t / 2) := fun m => by
    rw [sum_sub_distrib, sum_th N (by omega)]; simp; ring
  have h2 : 0 ≤ ∑ o ∈ range m, (th N o - t / 2) := by
    rw [e2]
    refine mul_nonneg (by positivity) ?_
    rcases Nat.lt_or_ge m N with h3 | h3
    · have h4 : t < th N m := by by_contra hc; exact absurd ((h m h3).1 (not_lt.1 hc)) (lt_irrefl _)
      have h5 : th N m = 3 / 25 + 19 / 25 * (m / N) + 19 / 25 / (2 * N) := by unfold th; field_simp; ring
      have h6 : 19 / 25 / (2 * (N : ℝ)) ≤ 19 / 25 / (2 * 4) := by gcongr
      have h7 : (m : ℝ) / (2 * N) = m / N / 2 := by field_simp
      rw [h7]; linarith
    · have : m = N := by omega
      subst this
      have h7 : (m : ℝ) / (2 * m) = 1 / 2 := by field_simp
      rw [h7]; linarith
  have h7 : (N : ℝ) / (2 * N) = 1 / 2 := by field_simp
  rw [e1, e2 N, h7]; linarith

/-- The number of grid points with `θ s` in `(x, z]`. -/
theorem card_window {N : ℕ} (hN : 0 < N) {s x z : ℝ} (hs : 0 < s) (hxz : x ≤ z) :
    (#{o ∈ range N | x < th N o * s ∧ th N o * s ≤ z} : ℝ) ≤ N * ((z - x) * 25 / (19 * s)) + 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := card_separated {o ∈ range N | x < th N o * s ∧ th N o * s ≤ z} (fun o => th N o * s) (δ := 19 / 25 / N * s)
    (by positivity) hxz (fun a ha => (mem_filter.1 ha).2) (fun a _ c _ hac => by
      have key : ∀ a c : ℕ, a < c → 19 / 25 / N * s ≤ |th N a * s - th N c * s| := fun a c hac => by
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        have := mul_le_mul_of_nonneg_right (th_lt hN hac) hs.le
        linarith
      rcases Nat.lt_or_gt_of_ne hac with h | h
      · exact key a c h
      · rw [abs_sub_comm]; exact key c a h)
  convert h using 2
  field_simp

/-- A new row made from an end: as many places as fit. -/
noncomputable def whole (w h : ℝ) : Row := (w, h, ⌊w / h⌋₊)

theorem whole_ok {w h : ℝ} (hw : 0 ≤ w) (hh : 0 < h) : (⌊w / h⌋₊ : ℝ) * h ≤ w := by
  have := Nat.floor_le (show 0 ≤ w / h by positivity)
  rwa [le_div_iff₀ hh] at this

theorem om_whole {q k : ℕ} {w h : ℝ} (hk4 : 4 ≤ k) (hw : 0 ≤ w) (hh : 0 < h) (hj : 1000 ≤ bin h) (hq : q ≤ bin h + 4) :
    om q k (whole w h) ≤ (if b (k - 3) < h ∧ h ≤ b (k - 19) then w * ((k : ℝ) - 4) / 48 else 0) + pot k h h := by
  have h1 := load_le (q := q) (k := k) hk4 hh hj hq hw (whole_ok hw hh)
  have h2 : max h (w - ⌊w / h⌋₊ * h) = h := by
    have := Nat.lt_floor_add_one (w / h)
    rw [div_lt_iff₀ hh] at this
    exact max_eq_left (by linarith)
  simp only [om, whole, h2]
  linarith

theorem window_ratio {k : ℕ} (hk : 30000 ≤ k) : ((k : ℝ) - 4) * (b (k - 19) - b (k - 3)) * 25 / (24 * 19) ≤ 2.65 * b (k - 3) := by
  have hk' : (30000 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : ((k - 19 : ℕ) : ℝ) = (k : ℝ) - 19 := by rw [Nat.cast_sub (by omega)]; norm_num
  have e2 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (k : ℝ) - 19 := ⟨_, rfl⟩
  have hy' : 29000 ≤ y := by linarith
  rw [b, b, e1, e2, show (k : ℝ) - 3 = y + 16 by linarith, ← hy, show (k : ℝ) - 4 = y + 15 by linarith]
  have h1 : 4096 / y ^ 3 - 4096 / (y + 16) ^ 3 = 4096 / (y + 16) ^ 3 * (((y + 16) ^ 3 - y ^ 3) / y ^ 3) := by field_simp
  have h2 : (y + 15) * (((y + 16) ^ 3 - y ^ 3) / y ^ 3) ≤ 48.33 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg y, mul_nonneg (by linarith : (0 : ℝ) ≤ y) (by linarith : (0 : ℝ) ≤ y - 29000), mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ y - 29000)]
  have h3 : (0 : ℝ) < 4096 / (y + 16) ^ 3 := by positivity
  rw [h1]
  nlinarith

/-- **The average over the grid.** -/
theorem theta_avg {q k N : ℕ} {w s : ℝ} (hq : 30000 ≤ q) (hk : q ≤ k) (hN : 4 ≤ N) (hs : 0 < s) (hsw : s ≤ w)
    (hsb : 22 / 25 * s ≤ b (q - 4)) (K : ℕ) (hK : b (K - 18) < 3 / 25 * s) (hK' : 30 ≤ K) :
    ∑ o ∈ range N, (om q k (whole w (th N o * s)) + om q k (whole w ((1 - th N o) * s))) ≤ N * pot k w s + w * K / 24 := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hk' : (30000 : ℝ) ≤ k := by exact_mod_cast hq.trans hk
  have hw : 0 < w := hs.trans_le hsw
  set x := b (k - 3) with hx
  set z := b (k - 19) with hz
  have hx0 : 0 < x := b_pos (by omega)
  have hxz : x ≤ z := b_anti (by omega) (by omega)
  have e1 : ∑ o ∈ range N, (om q k (whole w (th N o * s)) + om q k (whole w ((1 - th N o) * s))) =
      2 * ∑ o ∈ range N, om q k (whole w (th N o * s)) := by
    rw [sum_add_distrib, sum_rev N (fun y => om q k (whole w (y * s)))]; ring
  have e2 : ∀ o ∈ range N, om q k (whole w (th N o * s)) ≤
      (if x < th N o * s ∧ th N o * s ≤ z then w * ((k : ℝ) - 4) / 48 else 0) + pot k (th N o * s) (th N o * s) := fun o ho => by
    have h := th_mem (mem_range.1 ho)
    have h0 : 0 < th N o * s := by have : 0 < th N o := by linarith [h.1]
                                   positivity
    have h1 : th N o * s ≤ b (q - 4) := (mul_le_mul_of_nonneg_right h.2.le hs.le).trans hsb
    have h2 := (le_bin h0 (by omega)).2 h1
    exact om_whole (by omega) hw.le h0 (by omega) (by omega)
  have hK0 : 0 ≤ w * K / 24 := by positivity
  rw [e1]
  by_cases hc : x < s
  · have e3 : 2 * ∑ o ∈ range N, pot k (th N o * s) (th N o * s) ≤ N * (5.3 * (s - x)) := by
      have h1 := sum_above hN (t := x / s) ((div_le_one hs).2 hc.le)
      have h2 : ∑ o ∈ range N, pot k (th N o * s) (th N o * s) =
          5.3 * s * ∑ o ∈ range N, (if x / s < th N o then th N o - x / s / 2 else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun o ho => ?_
        have h := th_mem (mem_range.1 ho)
        have h0 : 0 < th N o := by linarith [h.1]
        rw [pot, ← hx]
        by_cases h3 : x < th N o * s
        · rw [ite_eq_left h3, ite_eq_left ((div_lt_iff₀ hs).2 h3)]; field_simp
        · rw [ite_eq_right h3, ite_eq_right (fun h4 => h3 ((div_lt_iff₀ hs).1 h4))]; ring
      rw [h2]
      have h3 : 5.3 * s * (N * (1 - x / s)) = N * (5.3 * (s - x)) := by field_simp
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 5.3 * s by positivity)
      linarith
    have e4 : 2 * ∑ o ∈ range N, (if x < th N o * s ∧ th N o * s ≤ z then w * ((k : ℝ) - 4) / 48 else 0) ≤
        N * (2.65 * w * (x / s)) + w * K / 24 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hk4 : 0 ≤ w * ((k : ℝ) - 4) := mul_nonneg hw.le (by linarith)
      rcases Nat.lt_or_ge K k with hKk | hKk
      · have h1 : (range N).filter (fun o => x < th N o * s ∧ th N o * s ≤ z) = ∅ := by
          refine filter_eq_empty_iff.2 fun o ho h2 => ?_
          have h := th_mem (mem_range.1 ho)
          have h3 : z ≤ b (K - 18) := b_anti (by omega) (by omega)
          have h4 := mul_le_mul_of_nonneg_right h.1.le hs.le
          linarith [h2.2]
        rw [h1]
        have : 0 ≤ N * (2.65 * w * (x / s)) := by positivity
        simp only [card_empty, Nat.cast_zero, zero_mul, mul_zero]
        linarith
      · have h1 := card_window (N := N) (by omega) hs hxz
        have h2 := window_ratio (hq.trans hk)
        have h3 : (k : ℝ) ≤ K := by exact_mod_cast hKk
        have h4 : N * ((z - x) * 25 / (19 * s)) * (w * ((k : ℝ) - 4) / 24) ≤ N * (2.65 * w * (x / s)) := by
          have h5 : N * ((z - x) * 25 / (19 * s)) * (w * ((k : ℝ) - 4) / 24) = N * w / s * (((k : ℝ) - 4) * (z - x) * 25 / (24 * 19)) := by
            field_simp
          have h6 : N * (2.65 * w * (x / s)) = N * w / s * (2.65 * x) := by field_simp
          rw [h5, h6]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        have h7 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ w * ((k : ℝ) - 4) / 24 by positivity)
        have h8 : w * ((k : ℝ) - 4) / 24 ≤ w * K / 24 := by gcongr; linarith
        nlinarith
    have e5 : N * pot k w s = N * (5.3 * w - 2.65 * w * (x / s)) := by
      rw [pot, ite_eq_left hc]; field_simp; ring
    have e6 : N * (5.3 * (s - x)) + N * (2.65 * w * (x / s)) ≤ N * pot k w s := by
      rw [e5, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : w * (x / s) ≤ (w - s) + x := by
        rw [mul_div_assoc', div_le_iff₀ hs]; nlinarith
      nlinarith
    have := sum_le_sum e2
    rw [sum_add_distrib] at this
    linarith
  · push Not at hc
    have h1 : ∑ o ∈ range N, om q k (whole w (th N o * s)) ≤ 0 := by
      refine sum_nonpos fun o ho => (e2 o ho).trans ?_
      have h := th_mem (mem_range.1 ho)
      have h2 : ¬ x < th N o * s := by nlinarith
      rw [ite_eq_right (fun h3 => h2 h3.1), pot, ite_eq_right h2]; simp
    have h2 : N * pot k w s = 0 := by rw [pot, ite_eq_right (not_lt.2 hc), mul_zero]
    linarith

end MeirMoser
