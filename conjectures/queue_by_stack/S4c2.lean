import conjectures.queue_by_stack.S4c1

/-!
# Section 4, R6c part 2: norm retention on the lists (general labellings)

For an input `g` bounded by `1` and constant on the pieces
of `V`, `J_W` keeps the norm of `g` up to: the jumps (`DHret`; at most `#V + #W` jumps in
all, each costing at most `2`), and the mass outside the lists, which `outside_list` bounds
after removing `E_Q g` (that part costs `2 ‖E_Q g‖²` by `DH2`).
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

variable {m : ℕ}

namespace S4c2

open Step3 Step9 Step10 Step11 S4c1

variable {ι κ ν : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

private theorem norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

/-- Mass outside one list, for the input `g = (g - E_Q g) + E_Q g`. -/
theorem outside_list_full (h2 : DH2) (C4 : ℝ) (hDH4 : DH4 C4) (Y : Pt m → ℕ)
    (hY : Function.Injective Y) (W : Pt m → ι) (Q : Pt m → κ) (hQ : Nested Y W Q)
    (b w : ℕ) (hw : 4 ≤ w) (hbw : 2 * b ≤ w) (hb : ∀ x, fibreCard Q x ≤ b)
    (g : Pt m → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (w0 : ι) (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0 ∨ (listLen W w0 : ℤ) ≤ i) :
    ∑ i ∈ I, ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) i‖ ^ 2 ≤
      2 * (Real.sqrt (32 * C4 * w * listLen W w0) + 2048 * b ^ 2 / w) +
        2 * ∑ y ∈ univ.filter (fun y => W y = w0), ‖condExp Q g y‖ ^ 2 := by
  set N := listLen W w0
  set g' : Pt m → ℂ := fun x => g x - condExp Q g x with hg'def
  set e : Pt m → ℂ := condExp Q g with he
  have hsplit : ∀ i, dH (Ico 0 (N : ℤ)) (seqOf Y W g w0) i =
      dH (Ico 0 (N : ℤ)) (seqOf Y W g' w0) i + dH (Ico 0 (N : ℤ)) (seqOf Y W e w0) i := by
    intro i
    rw [← dH_add]
    apply dH_congr
    intro j _
    rw [← seqOf_add]
    congr 1
    funext x
    simp [g', e]
  have hg' : ∀ x, ‖g' x‖ ≤ 2 := by
    intro x
    calc ‖g' x‖ ≤ ‖g x‖ + ‖condExp Q g x‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hg x) (norm_condExp_le Q g 1 hg x)
      _ = 2 := by norm_num
  have h1 := outside_list C4 hDH4 Y hY W Q hQ b w hw hbw hb g' hg'
    (fun x => sum_sub_condExp Q g x) w0 I hI
  have h3 : ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) (seqOf Y W e w0) i‖ ^ 2 ≤
      ∑ y ∈ univ.filter (fun y => W y = w0), ‖condExp Q g y‖ ^ 2 := by
    refine (h2 _ _ _).trans (le_of_eq ?_)
    rw [sum_pow_seqOf Y hY W e w0 2]
  calc ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) (seqOf Y W g w0) i‖ ^ 2
      ≤ ∑ i ∈ I, (2 * ‖dH (Ico 0 (N : ℤ)) (seqOf Y W g' w0) i‖ ^ 2 +
          2 * ‖dH (Ico 0 (N : ℤ)) (seqOf Y W e w0) i‖ ^ 2) := by
        apply sum_le_sum
        intro i _
        rw [hsplit]
        exact norm_add_sq_le _ _
    _ = 2 * ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) (seqOf Y W g' w0) i‖ ^ 2 +
          2 * ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) (seqOf Y W e w0) i‖ ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by linarith

/-- `∑_lists √(c N_ℓ) ≤ √(c · #lists · n)`. -/
theorem sum_sqrt_listLen (W : Pt m → ι) (c : ℝ) (hc : 0 ≤ c) :
    ∑ w0 ∈ univ.image W, Real.sqrt (c * listLen W w0) ≤
      Real.sqrt (c * (univ.image W).card * 2 ^ m) := by
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  calc (∑ w0 ∈ univ.image W, Real.sqrt (c * listLen W w0)) ^ 2
      ≤ (univ.image W).card * ∑ w0 ∈ univ.image W, Real.sqrt (c * listLen W w0) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = (univ.image W).card * ∑ w0 ∈ univ.image W, c * (listLen W w0 : ℝ) := by
        congr 1
        apply sum_congr rfl
        intro w0 _
        rw [Real.sq_sqrt (by positivity)]
    _ = c * (univ.image W).card * 2 ^ m := by
        rw [← mul_sum, sum_listLen]; ring

/-- Norm retention. -/
theorem norm_retain (h2 : DH2) (C4 : ℝ) (hDH4 : DH4 C4) (hret : DHret) (Y : Pt m → ℕ)
    (hY : Function.Injective Y) (W : Pt m → ι) (V : Pt m → ν) (Q : Pt m → κ)
    (hV : Nested Y W V) (hQ : Nested Y W Q)
    (b w : ℕ) (hw : 4 ≤ w) (hbw : 2 * b ≤ w) (hb : ∀ x, fibreCard Q x ≤ b)
    (g : Pt m → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (hgV : ∀ x y, V x = V y → g x = g y) :
    normSq g - normSq (J Y W g) ≤
      2 * (((univ.image V).card : ℝ) + (univ.image W).card) / 2 ^ m +
        2 * Real.sqrt (32 * C4 * w * (univ.image W).card / 2 ^ m) +
        4096 * (b : ℝ) ^ 2 * (univ.image W).card / (w * 2 ^ m) +
        2 * normSq (condExp Q g) := by
  have hC4 := hDH4.1
  set nV : ℝ := ((univ.image V).card : ℝ)
  set nW : ℝ := ((univ.image W).card : ℝ)
  set c : ℝ := 32 * C4 * w with hc
  have hc0 : 0 ≤ c := by positivity
  -- one list
  have hlist : ∀ w0 ∈ univ.image W,
      ∑ j ∈ Ico (0 : ℤ) (listLen W w0), ‖seqOf Y W g w0 j‖ ^ 2 -
        ∑ i ∈ Ico (0 : ℤ) (listLen W w0),
          ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) i‖ ^ 2 ≤
      2 * (jumpCount (listLen W w0) (seqOf Y W g w0) : ℝ) +
        (2 * (Real.sqrt (c * listLen W w0) + 2048 * b ^ 2 / w) +
          2 * ∑ y ∈ univ.filter (fun y => W y = w0), ‖condExp Q g y‖ ^ 2) := by
    intro w0 _
    have hO := hret (listLen W w0) (seqOf Y W g w0) _
      (fun I hI => outside_list_full h2 C4 hDH4 Y hY W Q hQ b w hw hbw hb g hg w0 I hI)
    have hv : ∀ j : ℤ, 0 ≤ j → j < (listLen W w0 : ℤ) → ‖seqOf Y W g w0 j‖ ≤ 1 := by
      intro j hj0 hjN
      obtain ⟨y, hy, hyj⟩ := exists_lrank Y hY W w0 j.toNat (by omega)
      have : j = (lrank Y W y : ℤ) := by rw [hyj]; omega
      rw [this, ← hy, seqOf_lrank Y hY W g y]
      exact hg y
    have hJ := jumpSq_le (listLen W w0) (seqOf Y W g w0) hv
    rw [hc]
    linarith
  -- sum over the lists
  have hA : ∑ x, ‖g x‖ ^ 2 = ∑ w0 ∈ univ.image W,
      ∑ j ∈ Ico (0 : ℤ) (listLen W w0), ‖seqOf Y W g w0 j‖ ^ 2 := by
    rw [sum_by_lists W]
    apply sum_congr rfl
    intro w0 _
    rw [sum_pow_seqOf Y hY W g w0 2]
  have hE : ∑ x, ‖condExp Q g x‖ ^ 2 = ∑ w0 ∈ univ.image W,
      ∑ y ∈ univ.filter (fun y => W y = w0), ‖condExp Q g y‖ ^ 2 := sum_by_lists W _
  have hjc : (∑ w0 ∈ univ.image W, (jumpCount (listLen W w0) (seqOf Y W g w0) : ℝ)) ≤
      nV + nW := by
    have h := jumpCount_le Y hY W V hV g hgV
    have h' : ((∑ w0 ∈ univ.image W, jumpCount (listLen W w0) (seqOf Y W g w0) : ℕ) : ℝ) ≤
        (((univ.image V).card + (univ.image W).card : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'
  have hsq := sum_sqrt_listLen W c hc0
  have htot : ∑ x, ‖g x‖ ^ 2 - ∑ x, ‖J Y W g x‖ ^ 2 ≤
      2 * (nV + nW) + 2 * Real.sqrt (c * nW * 2 ^ m) + 4096 * (b : ℝ) ^ 2 * nW / w +
        2 * ∑ x, ‖condExp Q g x‖ ^ 2 := by
    rw [hA, sum_sq_J Y hY W g, hE, ← sum_sub_distrib]
    refine (sum_le_sum hlist).trans ?_
    have e1 : ∑ w0 ∈ univ.image W, (2 * (jumpCount (listLen W w0) (seqOf Y W g w0) : ℝ) +
        (2 * (Real.sqrt (c * listLen W w0) + 2048 * b ^ 2 / w) +
          2 * ∑ y ∈ univ.filter (fun y => W y = w0), ‖condExp Q g y‖ ^ 2)) =
        2 * ∑ w0 ∈ univ.image W, (jumpCount (listLen W w0) (seqOf Y W g w0) : ℝ) +
          2 * ∑ w0 ∈ univ.image W, Real.sqrt (c * listLen W w0) +
          4096 * (b : ℝ) ^ 2 * nW / w +
          2 * ∑ w0 ∈ univ.image W, ∑ y ∈ univ.filter (fun y => W y = w0),
            ‖condExp Q g y‖ ^ 2 := by
      simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    rw [e1]
    linarith
  have hn : (0 : ℝ) < 2 ^ m := by positivity
  have hsqrt : Real.sqrt (c * nW * 2 ^ m) / 2 ^ m = Real.sqrt (32 * C4 * w * nW / 2 ^ m) := by
    rw [hc, Real.sqrt_div' _ hn.le]
    have : Real.sqrt (32 * C4 * w * nW * 2 ^ m) =
        Real.sqrt (32 * C4 * w * nW / 2 ^ m) * Real.sqrt (2 ^ m * 2 ^ m) := by
      rw [← Real.sqrt_mul' _ (by positivity)]
      congr 1
      field_simp
    rw [this, Real.sqrt_mul_self hn.le, Real.sqrt_div' _ hn.le]
    field_simp
  unfold normSq
  rw [div_sub_div_same]
  calc (∑ x, ‖g x‖ ^ 2 - ∑ x, ‖J Y W g x‖ ^ 2) / 2 ^ m
      ≤ (2 * (nV + nW) + 2 * Real.sqrt (c * nW * 2 ^ m) + 4096 * (b : ℝ) ^ 2 * nW / w +
        2 * ∑ x, ‖condExp Q g x‖ ^ 2) / 2 ^ m := div_le_div_of_nonneg_right htot hn.le
    _ = _ := by
      rw [← hsqrt]
      field_simp

end S4c2

end

end QueueByStack.Analysis
