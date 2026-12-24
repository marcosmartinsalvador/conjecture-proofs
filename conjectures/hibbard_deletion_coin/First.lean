import conjectures.hibbard_deletion_coin.Kill

/-! What is known at the first contact. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Killing gives less than the true rule. -/
lemma kill_le_true (hn : 3 ≤ n) (out : Way) (u v : ι) (e : Bool)
    {P : (Fin n → Finset (Fin M)) → (ι → Walker) → Prop} (hP : Cl true out u v e P)
    {B : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ} (hB : ∀ A s, P A s → 0 ≤ B A s) (k : ℕ)
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : P A s) :
    (itr (fun o => TT 1 0 true o u v e) out k B) A s ≤ (itr (fun o => TT 1 1 true o u v e) out k B) A s := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  induction k generalizing out A s with
  | zero => rw [itr_zero, itr_zero]
  | succ k ih =>
    rw [itr_succ, itr_succ]
    refine (TT_class hn2 zero_le_one le_rfl hP (fun A s hs => ih out.sw hP hs) h).trans ?_
    exact TT_weight hn2 zero_le_one hP (fun A s hs =>
      TT_iter_nonneg hn2 zero_le_one zero_le_one (out := out.sw) hP hB k A s hs) h

/-- The chance of a contact is what the not met walkers lose. -/
lemma contact_le (hn : 3 ≤ n) (out : Way) {e : Bool} {A : Fin n → Finset (Fin M)}
    {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    TT 0 1 true out 0 1 e (fun _ _ => 1) A s + TT 1 0 true out 0 1 e (fun _ s => nm n s) A s ≤
      nm n s := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hcl := cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e
  by_cases hs : slot n (s 0).loc = slot n (s 1).loc
  · have h0 : nm n s = 0 := by unfold nm; rw [if_pos hs]
    have hcon : ∀ (a : Fin 2) (b : Bool) A3 zp zm zv, L3 (s a).loc (s 1).loc e A A3 zp zm zv →
        ¬ isC 0 1 e (slot n (s a).loc) b zp zm s := by
      intro a b A3 zp zm zv hl hc
      have h2 : ∀ a', slot n (s a').loc = slot n (s a).loc := by
        intro a'; fin_cases a <;> fin_cases a' <;> simp [hs]
      obtain ⟨-, -, -, p2, m2, -, h3, -, -⟩ := h.len hl
      have h4 := h3 (h2 0) (h2 1)
      have hse := sg_mul_self e
      unfold isC at hc
      rcases hc with ⟨-, hc⟩ | ⟨-, -, hc⟩
      · rw [← hc] at h4
        have h5 : sg e * ((s 0).loc + sg e * zp - (s 0).loc) = zp := by
          linear_combination (zp : ℤ) * hse
        rw [h5] at h4
        have : zp = n * M := by exact_mod_cast h4
        omega
      · rw [← hc] at h4
        have h5 : sg e * ((s 1).loc - ((s 1).loc - sg e * zm)) = zm := by
          linear_combination (zm : ℤ) * hse
        rw [h5] at h4
        have : zm = n * M := by exact_mod_cast h4
        omega
    have h1 : TT 0 1 true out 0 1 e (fun _ _ => 1) A s ≤ 0 := by
      refine (TT_le (w := fun _ => 0) (x := 0) (fun j _ => by simp) fun a => ?_).trans (by simp)
      refine (rv_mono hn2 h.ok.ne (h.ok.occ a) (h.ok.occ 1) (G := fun _ _ _ _ => 0)
        fun A3 zp zm zv hl => ?_).trans (rv_const _ _ _ _ _).le
      have h2 : ∀ b, ¬ isC 0 1 e (slot n (s a).loc) b zp zm s := fun b => hcon a b A3 zp zm zv hl
      simp only [h2, if_false, zero_mul, mul_zero, sum_const_zero, le_refl]
    have h2 : TT 1 0 true out 0 1 e (fun _ s => nm n s) A s ≤ 0 := by
      refine (TT_le (w := fun _ => 0) (x := 0) (fun j _ => by rw [h0]; simp) fun a => ?_).trans
        (by simp)
      refine (rv_mono hn2 h.ok.ne (h.ok.occ a) (h.ok.occ 1) (G := fun _ _ _ _ => 0)
        fun A3 zp zm zv hl => ?_).trans (rv_const _ _ _ _ _).le
      have h3 : ∀ b, nm n (stt true out 0 1 e (slot n (s a).loc) b zp zm zv s) = 0 := by
        intro b
        rw [stt_mv out zv (fun hc => hcon a b A3 zp zm zv hl hc.2)]
        unfold nm
        rw [if_pos, ]
        have h2 : ∀ a', slot n (s a').loc = slot n (s a).loc := by
          intro a'; fin_cases a <;> fin_cases a' <;> simp [hs]
        rw [mvf_loc, mvf_loc, if_pos (h2 0), if_pos (h2 1), (slot_lift h.ok (h2 0) _).1,
          (slot_lift h.ok (h2 1) _).1]
      simp only [h3, mul_zero, sum_const_zero, le_refl]
    rw [h0]; linarith
  · have h0 : nm n s = 1 := by unfold nm; rw [if_neg hs]
    have h1 : TT 1 0 true out 0 1 e (fun _ s => nm n s) A s ≤
        TT 1 0 true out 0 1 e (fun _ _ => 1) A s :=
      TT_class hn2 zero_le_one le_rfl hcl (fun A s _ => nm_le s) h
    have h2 := TT_split 1 1 true out (0 : Fin 2) 1 e (fun _ _ => (1 : ℝ)) A s
    rw [TT_const] at h2
    rw [h0]; linarith

/-! ### Sums over the time of the first contact -/

/-- Summation by parts. -/
lemma abel {a b y : ℕ → ℝ} (h1 : ∀ k, b k ≤ a k - a (k + 1)) (hy : ∀ k, 0 ≤ y k) (w : ℕ) :
    ∑ k ∈ range w, y k * b k ≤
      y 0 * a 0 - y w * a w + ∑ k ∈ range w, (y (k + 1) - y k) * a (k + 1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, sum_range_succ]
    have := mul_le_mul_of_nonneg_left (h1 w) (hy w)
    nlinarith

/-- The eighth root of the time. -/
noncomputable def yy (n k : ℕ) : ℝ := √√(tt n k)

lemma one_le_yy (n k : ℕ) : 1 ≤ yy n k := by
  unfold yy
  rw [Real.one_le_sqrt, Real.one_le_sqrt]
  exact one_le_tt n k

lemma yy_sq (n k : ℕ) : yy n k ^ 2 = √(tt n k) := by unfold yy; exact Real.sq_sqrt (by positivity)

lemma yy_four (n k : ℕ) : yy n k ^ 4 = tt n k := by
  rw [show 4 = 2 * 2 by norm_num, pow_mul, yy_sq, Real.sq_sqrt (tt_pos n k).le]

lemma tt_mono (n : ℕ) {k m : ℕ} (h : k ≤ m) : tt n k ≤ tt n m := by
  unfold tt; gcongr

lemma yy_mono (n : ℕ) {k m : ℕ} (h : k ≤ m) : yy n k ≤ yy n m := by
  unfold yy
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (tt_mono n h))

lemma yy_le_tt (n k : ℕ) : yy n k ≤ tt n k := by
  rw [← yy_four]
  exact le_self_pow₀ (one_le_yy n k) (by norm_num)

lemma yy_zero (n : ℕ) : yy n 0 = 1 := by unfold yy tt; simp

omit [NeZero n] in
lemma sum_y {a b : ℕ → ℝ} {G : ℝ} (hG : 0 ≤ G) (h1 : ∀ k, b k ≤ a k - a (k + 1))
    (h0 : ∀ k, 0 ≤ a k) (h2 : ∀ k, a k ≤ 1) (h3 : ∀ k, a k ≤ G / tt n k) (w : ℕ) :
    ∑ k ∈ range w, yy n k * b k ≤ 1 + √G := by
  have hy : ∀ k, 0 < yy n k := fun k => lt_of_lt_of_le zero_lt_one (one_le_yy n k)
  refine (abel h1 (fun k => (hy k).le) w).trans ?_
  have h4 : ∀ k, a k * yy n k ^ 2 ≤ √G := by
    intro k
    refine Real.le_sqrt_of_sq_le ?_
    have h5 := h3 k
    rw [le_div_iff₀ (tt_pos n k)] at h5
    have h6 : (a k * yy n k ^ 2) ^ 2 = a k * (a k * tt n k) := by rw [← yy_four]; ring
    rw [h6]
    have h7 : 0 ≤ a k * tt n k := mul_nonneg (h0 k) (tt_pos n k).le
    nlinarith [h2 k]
  have h5 : ∀ k, (yy n (k + 1) - yy n k) * a (k + 1) ≤ √G * (1 / yy n k - 1 / yy n (k + 1)) := by
    intro k
    have h6 := yy_mono n (Nat.le_succ k)
    have h7 := hy k
    have h8 := hy (k + 1)
    have h9 : a (k + 1) ≤ √G / yy n (k + 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact h4 _
    have h10 : 1 / yy n k - 1 / yy n (k + 1) =
        (yy n (k + 1) - yy n k) / (yy n k * yy n (k + 1)) := by field_simp
    calc _ ≤ (yy n (k + 1) - yy n k) * (√G / yy n (k + 1) ^ 2) := by
          gcongr
      _ ≤ (yy n (k + 1) - yy n k) * (√G / (yy n k * yy n (k + 1))) := by
          have : 0 ≤ yy n (k + 1) - yy n k := sub_nonneg.2 h6
          gcongr
          rw [sq]; gcongr
      _ = _ := by rw [h10]; ring
  have h6 : ∑ k ∈ range w, (yy n (k + 1) - yy n k) * a (k + 1) ≤ √G := by
    refine (sum_le_sum fun k _ => h5 k).trans ?_
    rw [← mul_sum, sum_range_sub' (fun k => 1 / yy n k), yy_zero]
    have : 0 ≤ 1 / yy n w := by have := hy w; positivity
    have h7 : 0 ≤ √G := Real.sqrt_nonneg _
    nlinarith
  have h7 : 0 ≤ yy n w * a w := mul_nonneg (hy w).le (h0 w)
  rw [yy_zero]
  linarith [h2 0]

omit [NeZero n] in
lemma sum_y' {a b : ℕ → ℝ} (h1 : ∀ k, b k ≤ a k - a (k + 1)) (hb : ∀ k, 0 ≤ b k)
    (h0 : ∀ k, 0 ≤ a k) (h2 : ∀ k, a k ≤ 1) (w : ℕ) :
    ∑ k ∈ range w, yy n k * b k ≤ tt n w := by
  have h3 : ∑ k ∈ range w, yy n k * b k ≤ ∑ k ∈ range w, yy n w * (a k - a (k + 1)) := by
    refine sum_le_sum fun k hk => ?_
    have h4 := yy_mono n (mem_range.1 hk).le
    have h5 := one_le_yy n w
    exact (mul_le_mul_of_nonneg_right h4 (hb k)).trans
      (mul_le_mul_of_nonneg_left (h1 k) (by linarith))
  refine h3.trans ?_
  rw [← mul_sum, sum_range_sub']
  have h5 := one_le_yy n w
  have h6 := yy_le_tt n w
  nlinarith [h0 w, h2 0]

lemma sum_x (n w : ℕ) [NeZero n] :
    ∑ k ∈ range w, 1 / (n : ℝ) / ((k : ℝ) / n + 1) ^ 2 ≤ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  have h1 : ∀ k : ℕ, 1 / (n : ℝ) / ((k : ℝ) / n + 1) ^ 2 ≤
      2 * (1 / ((k : ℝ) / n + 1) - 1 / (((k + 1 : ℕ) : ℝ) / n + 1)) := by
    intro k
    set x : ℝ := (k : ℝ) / n + 1 with hx
    have hx1 : 1 ≤ x := by
      have : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
      linarith
    have h2 : ((k + 1 : ℕ) : ℝ) / n + 1 = x + 1 / n := by rw [hx]; push_cast; ring
    rw [h2]
    have h3 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hn1
    have h4 : 0 < 1 / (n : ℝ) := by positivity
    generalize 1 / (n : ℝ) = d at *
    have h5 : 1 / x - 1 / (x + d) = d / (x * (x + d)) := by field_simp; ring
    rw [h5, div_le_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith [mul_pos h4 (by linarith : 0 < x)]
  refine (sum_le_sum fun k _ => h1 k).trans ?_
  rw [← mul_sum, sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) / n + 1))]
  have : (0 : ℝ) ≤ 1 / ((w : ℝ) / n + 1) := by positivity
  simp only [Nat.cast_zero, zero_div, zero_add, div_one]
  linarith

end Coin
