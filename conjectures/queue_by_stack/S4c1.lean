import conjectures.queue_by_stack.Step2
import conjectures.queue_by_stack.Step10
import conjectures.queue_by_stack.Step11

/-!
# Section 4, R6c part 1: the transform of one list has little mass outside the list

The mass outside the lists tends to zero, in discrete form: the cells outside `[0, N)` of one list, for an input `g'` bounded by
`2` with zero sum on every class of `Q`. Within `w` of the ends: Cauchy–Schwarz against `DH4`.
At distance `d ≥ w`: the cancellation estimate gives `16 b / d`.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

variable {m : ℕ}

namespace S4c1

open Step3 Step9 Step10 Step11

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- A cell at distance `≥ d` from every point of the list. -/
theorem far_bound (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι) (Q : Pt m → κ)
    (hQ : Nested Y W Q) (b : ℕ) (hb : ∀ x, fibreCard Q x ≤ b)
    (g' : Pt m → ℂ) (hg' : ∀ x, ‖g' x‖ ≤ 2)
    (hzero : ∀ x, ∑ y, (if Q y = Q x then g' y else 0) = 0)
    (w0 : ι) (i : ℤ) (hi : i < 0 ∨ (listLen W w0 : ℤ) ≤ i) (d : ℕ) (hd : 4 ≤ d)
    (hbd : 2 * b ≤ d) (hfar : ∀ y, W y = w0 → (d : ℤ) ≤ |(lrank Y W y : ℤ) - i|) :
    ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g' w0) i‖ ≤ 16 * b / d := by
  rw [dH_seqOf Y hY W g' w0 i]
  have hpos : ∀ y, W y = w0 → (lrank Y W y : ℤ) < listLen W w0 := by
    intro y hy
    have := lrank_lt_listLen Y W y
    rw [hy] at this
    exact_mod_cast this
  apply Step2.cancel (univ.filter fun y => W y = w0) (fun y => (lrank Y W y : ℤ)) Q g' i b d
    hd hbd
  · intro y hy y' hy' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
    exact lrank_inj Y hY W (hy.trans hy'.symm) (by simpa using h)
  · intro y _; exact hg' y
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    rw [filter_filter]
    have h1 : (univ.filter fun y' => W y' = w0 ∧ Q y' = Q y) = univ.filter fun y' => Q y' = Q y := by
      ext y'
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨(hQ.refines y' y h).trans hy, h⟩
    rw [h1, sum_filter]
    exact hzero y
  · intro y _ y' _ h
    have := lrank_sub_lt Y hY W Q hQ h
    have h2 := hb y
    omega
  · intro y hy y' hy' _
    simp only [mem_filter, mem_univ, true_and] at hy hy'
    have h1 := hpos y hy
    have h2 := hpos y' hy'
    rcases hi with hi | hi <;> constructor <;> intro <;> omega
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    exact hfar y hy

/-- Square form of `far_bound`, measured from a centre `c`. -/
private theorem far_sq (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι)
    (Q : Pt m → κ) (hQ : Nested Y W Q) (b w : ℕ) (hw : 4 ≤ w) (hbw : 2 * b ≤ w)
    (hb : ∀ x, fibreCard Q x ≤ b)
    (g' : Pt m → ℂ) (hg' : ∀ x, ‖g' x‖ ≤ 2)
    (hzero : ∀ x, ∑ y, (if Q y = Q x then g' y else 0) = 0)
    (w0 : ι) (i c : ℤ) (hi : i < 0 ∨ (listLen W w0 : ℤ) ≤ i) (hic : (w : ℤ) ≤ |i - c|)
    (hfar : ∀ y, W y = w0 → |i - c| ≤ |(lrank Y W y : ℤ) - i|) :
    ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g' w0) i‖ ^ 2 ≤
      256 * (b : ℝ) ^ 2 * (1 / ((i - c : ℤ) : ℝ) ^ 2) := by
  have hd : ((|i - c|).toNat : ℤ) = |i - c| := Int.toNat_of_nonneg (abs_nonneg _)
  have h := far_bound Y hY W Q hQ b hb g' hg' hzero w0 i hi (|i - c|).toNat (by omega)
    (by omega) (fun y hy => by rw [hd]; exact hfar y hy)
  have hdR : (((|i - c|).toNat : ℕ) : ℝ) = |((i - c : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← hd]; rfl
  rw [hdR] at h
  have hpos : (0 : ℝ) < |((i - c : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast (show (0 : ℤ) < |i - c| by omega)
  calc ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g' w0) i‖ ^ 2
      ≤ (16 * b / |((i - c : ℤ) : ℝ)|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = 256 * (b : ℝ) ^ 2 * (1 / ((i - c : ℤ) : ℝ) ^ 2) := by
      rw [div_pow, ← sq_abs ((i - c : ℤ) : ℝ)]
      field_simp
      ring

/-- Mass of the transform of one list on any finite set of cells outside the list. -/
theorem outside_list (C4 : ℝ) (hDH4 : DH4 C4) (Y : Pt m → ℕ) (hY : Function.Injective Y)
    (W : Pt m → ι) (Q : Pt m → κ) (hQ : Nested Y W Q)
    (b w : ℕ) (hw : 4 ≤ w) (hbw : 2 * b ≤ w) (hb : ∀ x, fibreCard Q x ≤ b)
    (g' : Pt m → ℂ) (hg' : ∀ x, ‖g' x‖ ≤ 2)
    (hzero : ∀ x, ∑ y, (if Q y = Q x then g' y else 0) = 0)
    (w0 : ι) (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0 ∨ (listLen W w0 : ℤ) ≤ i) :
    ∑ i ∈ I, ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g' w0) i‖ ^ 2 ≤
      Real.sqrt (32 * C4 * w * listLen W w0) + 2048 * b ^ 2 / w := by
  set N := listLen W w0 with hN
  set F : ℤ → ℝ := fun i => ‖dH (Ico 0 (N : ℤ)) (seqOf Y W g' w0) i‖ ^ 2 with hF
  have hpos : ∀ y, W y = w0 → (lrank Y W y : ℤ) < N := by
    intro y hy
    have := lrank_lt_listLen Y W y
    rw [hy] at this
    exact_mod_cast this
  have hwR : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  rw [← sum_filter_add_sum_filter_not I (fun i => i ≤ -(w : ℤ)),
    ← sum_filter_add_sum_filter_not (I.filter fun i => ¬ i ≤ -(w : ℤ))
      (fun i => (N : ℤ) + w - 1 ≤ i)]
  -- far left
  have hA : ∑ i ∈ I.filter (fun i => i ≤ -(w : ℤ)), F i ≤ 256 * (b : ℝ) ^ 2 * (4 / w) := by
    calc ∑ i ∈ I.filter (fun i => i ≤ -(w : ℤ)), F i
        ≤ ∑ i ∈ I.filter (fun i => i ≤ -(w : ℤ)),
            256 * (b : ℝ) ^ 2 * (1 / ((i - 0 : ℤ) : ℝ) ^ 2) := by
          apply sum_le_sum
          intro i hi
          rw [mem_filter] at hi
          apply far_sq Y hY W Q hQ b w hw hbw hb g' hg' hzero w0 i 0 (hI i hi.1)
          · rw [sub_zero, abs_of_neg (by omega)]; omega
          · intro y hy
            have := hpos y hy
            rw [sub_zero, abs_of_neg (by omega), abs_of_nonneg (by omega)]; omega
      _ = 256 * (b : ℝ) ^ 2 * ∑ i ∈ I.filter (fun i => i ≤ -(w : ℤ)),
            (1 : ℝ) / ((i - 0 : ℤ) : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ 256 * (b : ℝ) ^ 2 * (4 / w) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Step1.sum_inv_sq_le _ 0 w (by omega)
          intro j hj
          rw [mem_filter] at hj
          rw [sub_zero, abs_of_neg (by omega)]; omega
  -- far right
  have hB : ∑ i ∈ (I.filter fun i => ¬ i ≤ -(w : ℤ)).filter (fun i => (N : ℤ) + w - 1 ≤ i),
      F i ≤ 256 * (b : ℝ) ^ 2 * (4 / w) := by
    calc ∑ i ∈ (I.filter fun i => ¬ i ≤ -(w : ℤ)).filter (fun i => (N : ℤ) + w - 1 ≤ i), F i
        ≤ ∑ i ∈ (I.filter fun i => ¬ i ≤ -(w : ℤ)).filter (fun i => (N : ℤ) + w - 1 ≤ i),
            256 * (b : ℝ) ^ 2 * (1 / ((i - ((N : ℤ) - 1) : ℤ) : ℝ) ^ 2) := by
          apply sum_le_sum
          intro i hi
          simp only [mem_filter] at hi
          apply far_sq Y hY W Q hQ b w hw hbw hb g' hg' hzero w0 i ((N : ℤ) - 1)
            (hI i hi.1.1)
          · rw [abs_of_nonneg (by omega)]; omega
          · intro y hy
            have := hpos y hy
            rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega)]; omega
      _ = 256 * (b : ℝ) ^ 2 * ∑ i ∈ (I.filter fun i => ¬ i ≤ -(w : ℤ)).filter
            (fun i => (N : ℤ) + w - 1 ≤ i), (1 : ℝ) / ((i - ((N : ℤ) - 1) : ℤ) : ℝ) ^ 2 := by
          rw [mul_sum]
      _ ≤ 256 * (b : ℝ) ^ 2 * (4 / w) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Step1.sum_inv_sq_le _ _ w (by omega)
          intro j hj
          simp only [mem_filter] at hj
          rw [abs_of_nonneg (by omega)]; omega
  -- near the ends
  set Nr := (I.filter fun i => ¬ i ≤ -(w : ℤ)).filter (fun i => ¬ (N : ℤ) + w - 1 ≤ i)
    with hNr
  have hcard : (Nr.card : ℝ) ≤ 2 * w := by
    have hsub : Nr ⊆ Ico (-(w : ℤ)) 0 ∪ Ico (N : ℤ) (N + w) := by
      intro i hi
      simp only [hNr, mem_filter] at hi
      have := hI i hi.1.1
      rw [mem_union, mem_Ico, mem_Ico]
      omega
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    simp only [Int.card_Ico] at h1
    have h2 : (0 - -(w : ℤ)).toNat = w := by omega
    have h3 : ((N : ℤ) + w - N).toNat = w := by omega
    rw [h2, h3] at h1
    have : Nr.card ≤ 2 * w := by omega
    exact_mod_cast this
  have hfour : ∑ i ∈ Nr, F i ^ 2 ≤ C4 * (16 * N) := by
    calc ∑ i ∈ Nr, F i ^ 2
        = ∑ i ∈ Nr, ‖dH (Ico 0 (N : ℤ)) (seqOf Y W g' w0) i‖ ^ 4 := by
          apply sum_congr rfl; intro i _; rw [hF]; ring
      _ ≤ C4 * ∑ j ∈ Ico 0 (N : ℤ), ‖seqOf Y W g' w0 j‖ ^ 4 := hDH4.2 _ _ _
      _ = C4 * ∑ y ∈ univ.filter (fun y => W y = w0), ‖g' y‖ ^ 4 := by
          rw [sum_pow_seqOf Y hY W g' w0 4]
      _ ≤ C4 * ∑ y ∈ univ.filter (fun y => W y = w0), (16 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hDH4.1
          apply sum_le_sum
          intro y _
          calc ‖g' y‖ ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hg' y) 4
            _ = 16 := by norm_num
      _ = C4 * (16 * N) := by
          rw [sum_const, nsmul_eq_mul, hN, listLen]; ring
  have hC : ∑ i ∈ Nr, F i ≤ Real.sqrt (32 * C4 * w * N) := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    calc (∑ i ∈ Nr, F i) ^ 2 ≤ Nr.card * ∑ i ∈ Nr, F i ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (2 * w) * (C4 * (16 * N)) := by
          apply mul_le_mul hcard hfour (sum_nonneg fun i _ => sq_nonneg _) (by positivity)
      _ = 32 * C4 * w * N := by ring
  have h2048 : 256 * (b : ℝ) ^ 2 * (4 / w) + 256 * (b : ℝ) ^ 2 * (4 / w) = 2048 * b ^ 2 / w := by
    field_simp; ring
  linarith

end S4c1

end

end QueueByStack.Analysis
