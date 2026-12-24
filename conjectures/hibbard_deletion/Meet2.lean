import conjectures.hibbard_deletion.Meet

/-! Two walkers: the bound for the chance that they are still apart. -/

namespace HD

open Finset Function

variable {n M : ℕ}

lemma sum_ind (x y z : ℕ) (f : ℕ) (hxz : x < z) (hf : f = y - x) :
    ∑ t ∈ range f, (if x + t < z then (1 : ℝ) else 0) = ((min (z - x) f : ℕ) : ℝ) := by
  rw [sum_boole]
  congr 1
  have : (range f).filter (fun t => x + t < z) = range (min (z - x) f) := by
    ext t; simp only [mem_filter, mem_range, lt_min_iff]; omega
  rw [this, card_range]

theorem meet_pot {B : ℕ} (hB : 4 * B ≤ 3 * M) {h l W : ℝ} (hh : 0 < h) (hl : 0 ≤ l) (hW : 0 < W)
    {z0 : ℕ} (hz0 : 8 * n * z0 ≤ M) (hlW : 1 / W ≤ l * z0 ^ 2 / (2 * n)) (w : ℕ) (hw : (w : ℝ) ≤ W)
    {A : Fin n → Finset ℕ} {j k : Fin n} {x y : ℕ} (hP : Pair M A j k x y) :
    cav A (fun c => val M (hop2 M) (apart B) w c (x, y)) ≤
      pot h l W w ((y : ℝ) - x + M / (n - 1)) := by
  induction w generalizing A j k x y with
  | zero =>
    have hM' : (0 : ℝ) < M := by exact_mod_cast hP.pos
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast hP.two_le
    have hxy : (x : ℝ) < y := by exact_mod_cast hP.lt
    have hd : (0 : ℝ) ≤ M / (n - 1) := div_nonneg hM'.le (by linarith)
    have hf : 0 ≤ (y : ℝ) - x + M / (n - 1) := by linarith
    refine le_trans (cav_mono (H := fun _ => 1) fun c _ => ?_) ((cav_const hP.ne 1).le.trans ?_)
    · unfold val; split_ifs
      · exact apart_le _ _
      · exact zero_le_one
    · have := cap_nonneg hh.le hf
      unfold pot
      simp only [Nat.cast_zero, zero_div, sub_zero]
      have : 0 ≤ ((y : ℝ) - x + M / (n - 1)) / h + l * cap h ((y : ℝ) - x + M / (n - 1)) := by
        positivity
      linarith
  | succ w ih =>
    have hw' : (w : ℝ) ≤ W := le_trans (by push_cast; linarith) hw
    have hwW : (w : ℝ) / W ≤ 1 := (div_le_one hW).2 hw'
    have hwW1 : ((w + 1 : ℕ) : ℝ) / W ≤ 1 := (div_le_one hW).2 hw
    have hM := hP.pos
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hn2 := hP.two_le
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    have hlt := hP.lt
    have hyM := hP.hy
    have hxy : (x : ℝ) < y := by exact_mod_cast hlt
    set d0 : ℝ := M / (n - 1) with hd0
    have hd : (0 : ℝ) ≤ d0 := div_nonneg hM'.le (by linarith)
    have hzd : (z0 : ℝ) ≤ d0 := by
      rw [hd0, le_div_iff₀ (by linarith)]
      have h1 : (8 : ℝ) * n * z0 ≤ M := by exact_mod_cast hz0
      have h2 : (0 : ℝ) ≤ z0 := by positivity
      nlinarith
    set f : ℝ := (y : ℝ) - x + d0 with hf
    have hf0 : 0 ≤ f := by linarith
    by_cases hyB : B < y
    · refine le_trans (cav_mono (H := fun _ => 0) fun c hc => ?_)
        ((cav_const hP.ne 0).le.trans (pot_nonneg hh hl hwW1 hf0))
      rw [Fintype.mem_piFinset] at hc
      exact (val_apart (w + 1) (fun a => hP.sub a (hc a)) (Or.inr hyB)).le
    push Not at hyB
    by_cases hfh : h ≤ f
    · refine le_trans (cav_mono (H := fun _ => 1) fun c hc => ?_) ((cav_const hP.ne 1).le.trans ?_)
      · rw [Fintype.mem_piFinset] at hc
        exact val_le_of_closed zero_le_one (fun _ => True) (fun s _ => apart_le _ _)
          (fun _ _ _ _ _ => trivial) _ c (fun a => hP.sub a (hc a)) _ trivial
      · have h1 : 1 ≤ f / h := (one_le_div hh).2 hfh
        have h2 := mul_nonneg hl (cap_nonneg hh.le hf0)
        unfold pot; linarith
    push Not at hfh
    have hf2 : f ≤ 2 * h := by linarith
    set P : ℝ := pot h l W w f with hPdef
    set s : ℝ := 1 / h + l * (4 * h - 2 * f) with hs
    have hs0 : 0 ≤ s := by
      have h1 : 0 ≤ 4 * h - 2 * f := by linarith
      positivity
    set FX : ℕ → ℝ := fun z => if z < y then pot h l W w ((y : ℝ) - z + d0) else 0 with hFX
    set FY : ℕ → ℝ := fun z => pot h l W w (f + ((min z M - y : ℕ) : ℝ)) with hFY
    have hFX0 : ∀ z, 0 ≤ FX z := by
      intro z
      simp only [hFX]
      split_ifs with hz
      · have : (z : ℝ) < y := by exact_mod_cast hz
        exact pot_nonneg hh hl hwW (by linarith)
      · exact le_rfl
    have h1 := step2 hP (B := B) (by omega) (FX := FX) (FY := FY) (w := w)
      (fun D a z _ hzy hD => by
        simp only [hFX, hzy, ite_true]
        exact ih hw' hD)
      hFX0
      (fun D a z hyz hD => by
        have h2 := hD.hy
        have h3 := ih hw' hD
        simp only [hFY]
        rw [min_eq_left h2, Nat.cast_sub hyz.le]
        have e : f + ((z : ℝ) - y) = (z : ℝ) - x + d0 := by rw [hf]; ring
        rw [e]; exact h3)
      (fun z => pot_nonneg hh hl hwW (by positivity))
    refine h1.trans ?_
    -- the slots that move no walker
    have hR : ∑ i ∈ (univ.erase j).erase k, cav (update A i (Icc 1 M))
        (fun c => val M (hop2 M) (apart B) w c (x, y)) ≤ (n - 2) * P := by
      calc _ ≤ ∑ _i ∈ (univ.erase j).erase k, P := sum_le_sum fun i hi =>
            ih hw' (hP.refill (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi))
        _ = _ := by
          rw [sum_const, hP.card_rest, nsmul_eq_mul, Nat.cast_sub hn2]; norm_num
    -- the upper walker
    have hY : cav A (fun c => FY (nxt M c y)) ≤ P + s * ∑ z ∈ range (M - y), gapP A y z := by
      have h2 : ∀ c ∈ Fintype.piFinset A, FY (nxt M c y) ≤ P + s * ∑ t ∈ range (M - y),
          (if y + t < nxt M c y then (1 : ℝ) else 0) := by
        intro c _
        have h3 := self_lt_nxt (M := M) (c := c) hyM
        rw [sum_ind y M _ _ h3 rfl]
        simp only [hFY]
        have e : min (nxt M c y) M - y = min (nxt M c y - y) (M - y) := by omega
        rw [e]
        exact pot_up hl hf2 (by positivity)
      refine (cav_mono h2).trans (le_of_eq ?_)
      rw [cav_add, cav_const hP.ne, cav_const_mul, cav_sum]
      congr 2
      refine sum_congr rfl fun z hz => ?_
      rw [mem_range] at hz
      exact cav_gap A (by omega)
    -- the lower walker
    set m0 : ℕ := min z0 (y - x - 1) with hm0
    have hX : cav A (fun c => FX (nxt M c x)) ≤ P +
        ((-s) * (∑ z ∈ range (y - x), gapP A x z + d0 * gapP A x (y - x - 1)) +
          (-(l * z0 ^ 2)) * gapP A x m0) := by
      have h2 : ∀ c ∈ Fintype.piFinset A, FX (nxt M c x) ≤ P +
          ((-s) * (∑ t ∈ range (y - x), (if x + t < nxt M c x then (1 : ℝ) else 0) +
            d0 * (if x + (y - x - 1) < nxt M c x then (1 : ℝ) else 0)) +
          (-(l * z0 ^ 2)) * (if x + m0 < nxt M c x then (1 : ℝ) else 0)) := by
        intro c _
        have h3 := self_lt_nxt (M := M) (c := c) (x := x) (by omega)
        rw [sum_ind x y _ _ h3 rfl]
        generalize nxt M c x = z at h3 ⊢
        have hz00 : (0 : ℝ) ≤ z0 := by positivity
        simp only [hFX]
        by_cases hzy : z < y
        · have h4 : ¬ x + (y - x - 1) < z := by omega
          have h5 : min (z - x) (y - x) = z - x := by omega
          simp only [hzy, h4, h5, ite_true, ite_false, mul_zero, add_zero]
          have h6 : (0 : ℝ) ≤ ((z - x : ℕ) : ℝ) := by positivity
          have h7 := pot_down (l := l) (W := W) (w := w) hf2 h6
          have e : f - ((z - x : ℕ) : ℝ) = (y : ℝ) - z + d0 := by
            rw [Nat.cast_sub h3.le, hf]; ring
          rw [e] at h7
          rw [h7]
          have h8 : l * z0 ^ 2 * (if x + m0 < z then (1 : ℝ) else 0) ≤
              l * ((z - x : ℕ) : ℝ) ^ 2 := by
            split_ifs with h9
            · have : (z0 : ℝ) ≤ ((z - x : ℕ) : ℝ) := by exact_mod_cast (by omega : z0 ≤ z - x)
              rw [mul_one]; gcongr
            · rw [mul_zero]; positivity
          linarith
        · have h4 : x + (y - x - 1) < z := by omega
          have h5 : min (z - x) (y - x) = y - x := by omega
          have h6 : x + m0 < z := by omega
          simp only [hzy, h4, h5, h6, ite_true, ite_false, mul_one]
          have h7 := pot_down (l := l) (W := W) (w := w) hf2 hf0
          have h8 : 0 ≤ pot h l W w (f - f) := pot_nonneg hh hl hwW (by simp)
          have h9 : l * (z0 : ℝ) ^ 2 ≤ l * f ^ 2 := by
            have : (z0 : ℝ) ≤ f := by linarith
            gcongr
          have e : ((y - x : ℕ) : ℝ) + d0 = f := by rw [Nat.cast_sub hlt.le]
          rw [e]
          rw [h7] at h8
          linarith
      refine (cav_mono h2).trans (le_of_eq ?_)
      rw [cav_add, cav_const hP.ne, cav_add, cav_const_mul, cav_add, cav_const_mul, cav_const_mul,
        cav_sum, cav_gap A (by omega), cav_gap A (by omega)]
      congr 4
      refine sum_congr rfl fun z hz => ?_
      rw [mem_range] at hz
      exact cav_gap A (by omega)
    have h2 := hP.drift
    have h3 : 1 / 2 ≤ gapP A x m0 := by
      refine hP.half (le_trans ?_ hz0) (by omega) (by omega)
      gcongr
      exact min_le_left _ _
    have h4 := mul_le_mul_of_nonneg_left h2 hs0
    have h5 : 0 ≤ l * (z0 : ℝ) ^ 2 := by positivity
    have h6 := mul_le_mul_of_nonneg_left h3 h5
    have h7 : pot h l W (w + 1) f = P - 1 / W := by
      rw [hPdef]; unfold pot; push_cast; ring
    rw [h7, div_le_iff₀ hn0]
    have h8 : l * z0 ^ 2 / (2 * n) * n = l * z0 ^ 2 / 2 := by field_simp
    have h9 : 1 / W * n ≤ l * z0 ^ 2 / 2 := by rw [← h8]; gcongr
    rw [← hd0] at h4
    linarith

end HD
