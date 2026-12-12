import conjectures.queue_by_stack.Step10
import conjectures.queue_by_stack.Step11

/-!
# Section 4, R6d part 1: resolving the output at `F` (general labellings)

the Hilbert-transform part of the written proof, last paragraph, in discrete form.
The squared averaging error on an `F` piece `I` is `(1/(2|I|)) ∑_{x,y ∈ I} |J x - J y|²`; two
points of one piece are at shift `0 < |k| < |I| ≤ η` in their list, so `1/|I| ≤ 1/|k|`; and the
shift-`k` differences of the transform total at most `4 |k| · #jumps` (`sum_dH_shift_le`,
from `DH2`). Summing over `0 < |k| < η` gives `4 η · #jumps`.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

variable {m : ℕ}

namespace S4d1

open Step3 Step9 Step10 Step11

variable {ι κ ν : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

/-- The nonzero shifts `0 < |k| < η`. -/
def shifts (η : ℕ) : Finset ℤ := (Ioo (-(η : ℤ)) η).filter (· ≠ 0)

private theorem card_shifts_le (η : ℕ) : ((shifts η).card : ℝ) ≤ 2 * η := by
  have h1 : (shifts η).card ≤ (Ioo (-(η : ℤ)) η).card := card_filter_le _ _
  rw [Int.card_Ioo] at h1
  have h2 : ((η : ℤ) - -(η : ℤ) - 1).toNat ≤ 2 * η := by omega
  exact_mod_cast h1.trans h2

/-- One list: the weighted shift differences. -/
theorem list_shifts_le (h2 : DH2) (N : ℕ) (v : ℤ → ℂ)
    (hv : ∀ j : ℤ, 0 ≤ j → j < N → ‖v j‖ ≤ 1) (η : ℕ) :
    ∑ k ∈ shifts η, (1 / (2 * |(k : ℝ)|)) *
        ∑ i ∈ Ico (0 : ℤ) N, ‖dH (Ico 0 (N : ℤ)) v (i + k) - dH (Ico 0 (N : ℤ)) v i‖ ^ 2 ≤
      4 * η * jumpCount N v := by
  have hterm : ∀ k ∈ shifts η, (1 / (2 * |(k : ℝ)|)) *
        ∑ i ∈ Ico (0 : ℤ) N, ‖dH (Ico 0 (N : ℤ)) v (i + k) - dH (Ico 0 (N : ℤ)) v i‖ ^ 2 ≤
      2 * (jumpCount N v : ℝ) := by
    intro k hk
    have hk0 : k ≠ 0 := (mem_filter.1 hk).2
    have hpos : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk0)
    have hb := sum_dH_shift_le h2 N v hv k (Ico 0 (N : ℤ))
    calc (1 / (2 * |(k : ℝ)|)) * ∑ i ∈ Ico (0 : ℤ) N,
          ‖dH (Ico 0 (N : ℤ)) v (i + k) - dH (Ico 0 (N : ℤ)) v i‖ ^ 2
        ≤ (1 / (2 * |(k : ℝ)|)) * (4 * |(k : ℝ)| * jumpCount N v) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 * (jumpCount N v : ℝ) := by field_simp; ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc := card_shifts_le η
  have hj : (0 : ℝ) ≤ jumpCount N v := Nat.cast_nonneg _
  nlinarith

private theorem rhs_eq (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι) (η : ℕ)
    (g : Pt m → ℂ) :
    ∑ w0 ∈ univ.image W, ∑ k ∈ shifts η, (1 / (2 * |(k : ℝ)|)) *
        ∑ i ∈ Ico (0 : ℤ) (listLen W w0),
          ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) (i + k) -
            dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) i‖ ^ 2 =
      ∑ x, ∑ k ∈ shifts η, (1 / (2 * |(k : ℝ)|)) *
          ‖dH (Ico 0 (listLen W (W x) : ℤ)) (seqOf Y W g (W x)) ((lrank Y W x : ℤ) + k) -
            dH (Ico 0 (listLen W (W x) : ℤ)) (seqOf Y W g (W x)) (lrank Y W x)‖ ^ 2 := by
  rw [sum_by_lists W]
  refine sum_congr rfl fun w0 _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [← sum_list Y hY W w0 (fun i => ∑ k ∈ shifts η, (1 / (2 * |(k : ℝ)|)) *
          ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) (i + k) -
            dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) i‖ ^ 2)]
  refine sum_congr rfl fun y hy => ?_
  rw [(mem_filter.1 hy).2]

/-- The variance on the `F` pieces, bounded by the weighted shift differences list by list. -/
theorem var_le_shifts (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι)
    (F : Pt m → κ) (hF : Nested Y W F) (η : ℕ) (hη : ∀ x, fibreCard F x ≤ η)
    (g : Pt m → ℂ) :
    ∑ x, ‖J Y W g x - condExp F (J Y W g) x‖ ^ 2 ≤
      ∑ w0 ∈ univ.image W, ∑ k ∈ shifts η, (1 / (2 * |(k : ℝ)|)) *
        ∑ i ∈ Ico (0 : ℤ) (listLen W w0),
          ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) (i + k) -
            dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) i‖ ^ 2 := by
  rw [rhs_eq Y hY W η g, sum_sq_sub_condExp F (J Y W g)]
  refine sum_le_sum fun x _ => ?_
  set T : ℤ → ℝ := fun k => (1 / (2 * |(k : ℝ)|)) *
    ‖dH (Ico 0 (listLen W (W x) : ℤ)) (seqOf Y W g (W x)) ((lrank Y W x : ℤ) + k) -
      dH (Ico 0 (listLen W (W x) : ℤ)) (seqOf Y W g (W x)) (lrank Y W x)‖ ^ 2 with hT
  have hT0 : ∀ k, 0 ≤ T k := fun k => by simp only [hT]; positivity
  set kf : Pt m → ℤ := fun y => (lrank Y W y : ℤ) - lrank Y W x with hkf
  -- termwise bound
  have hstep : ∀ y, (if F y = F x then ‖J Y W g x - J Y W g y‖ ^ 2 /
      (2 * (fibreCard F x : ℝ)) else 0) ≤ if F y = F x ∧ y ≠ x then T (kf y) else 0 := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      split_ifs <;> simp [hT0]
    by_cases hFy : F y = F x
    · rw [ite_eq_left hFy, ite_eq_left ⟨hFy, hyx⟩]
      have hWy : W y = W x := hF.refines y x hFy
      have hlt := lrank_sub_lt Y hY W F hF hFy
      have hfc : fibreCard F y = fibreCard F x := by
        unfold fibreCard; rw [hFy]
      rw [hfc] at hlt
      have hne : kf y ≠ 0 := by
        intro h0
        apply hyx
        refine lrank_inj Y hY W hWy ?_
        simp only [hkf] at h0
        omega
      have hJx := J_eq_dH Y hY W g x
      have hJy := J_eq_dH Y hY W g y
      rw [hWy] at hJy
      have hly : (lrank Y W y : ℤ) = lrank Y W x + kf y := by simp only [hkf]; ring
      rw [hly] at hJy
      simp only [hT]
      rw [hJx, hJy, norm_sub_rev]
      have hkpos : 0 < |((kf y : ℤ) : ℝ)| := abs_pos.2 (by exact_mod_cast hne)
      have hkle : |((kf y : ℤ) : ℝ)| ≤ (fibreCard F x : ℝ) := by
        rw [← Int.cast_abs]
        have : |kf y| ≤ (fibreCard F x : ℤ) := hlt.le
        exact_mod_cast this
      rw [div_eq_mul_one_div, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · rw [ite_eq_right hFy, ite_eq_right (fun h => hFy h.1)]
  refine (sum_le_sum fun y _ => hstep y).trans ?_
  rw [← sum_filter]
  have hinj : Set.InjOn kf (univ.filter fun y => F y = F x ∧ y ≠ x) := by
    intro y hy y' hy' h
    have hy1 := (mem_filter.1 hy).2.1
    have hy2 := (mem_filter.1 hy').2.1
    have hWW : W y = W y' := hF.refines y y' (hy1.trans hy2.symm)
    refine lrank_inj Y hY W hWW ?_
    simp only [hkf] at h
    omega
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hT0 k)
  intro k hk
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hk
  obtain ⟨hFy, hyx⟩ := (mem_filter.1 hy).2
  have hWy : W y = W x := hF.refines y x hFy
  have hlt := lrank_sub_lt Y hY W F hF hFy
  have hfc : fibreCard F y = fibreCard F x := by
    unfold fibreCard; rw [hFy]
  rw [hfc] at hlt
  have hle : (fibreCard F x : ℤ) ≤ η := by exact_mod_cast hη x
  have hne : kf y ≠ 0 := by
    intro h0
    apply hyx
    refine lrank_inj Y hY W hWy ?_
    simp only [hkf] at h0
    omega
  simp only [shifts, mem_filter, mem_Ioo]
  refine ⟨⟨?_, ?_⟩, hne⟩ <;>
  · have := abs_lt.1 (lt_of_lt_of_le hlt hle)
    simp only [hkf]
    omega

/-- The resolution estimate. -/
theorem fvar_bound (h2 : DH2) (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι)
    (F : Pt m → κ) (V : Pt m → ν) (hF : Nested Y W F) (hV : Nested Y W V) (η : ℕ)
    (hη : ∀ x, fibreCard F x ≤ η) (g : Pt m → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hgV : ∀ x y, V x = V y → g x = g y) :
    normSq (fun x => J Y W g x - condExp F (J Y W g) x) ≤
      4 * η * (((univ.image V).card : ℝ) + (univ.image W).card) / 2 ^ m := by
  unfold normSq
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (var_le_shifts Y hY W F hF η hη g).trans ?_
  have hlist : ∀ w0 ∈ univ.image W, ∑ k ∈ shifts η, (1 / (2 * |(k : ℝ)|)) *
        ∑ i ∈ Ico (0 : ℤ) (listLen W w0),
          ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) (i + k) -
            dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) i‖ ^ 2 ≤
        4 * η * (jumpCount (listLen W w0) (seqOf Y W g w0) : ℝ) := by
    intro w0 _
    refine list_shifts_le h2 _ _ ?_ η
    intro j hj0 hjN
    obtain ⟨y, hyw, hyr⟩ := exists_lrank Y hY W w0 j.toNat (by omega)
    have hj : j = ((lrank Y W y : ℕ) : ℤ) := by rw [hyr]; omega
    rw [hj, ← hyw, seqOf_lrank Y hY W g y]
    exact hg y
  refine (sum_le_sum hlist).trans ?_
  rw [← mul_sum]
  have hj := jumpCount_le Y hY W V hV g hgV
  have hj' : (∑ w0 ∈ univ.image W, (jumpCount (listLen W w0) (seqOf Y W g w0) : ℝ)) ≤
      ((univ.image V).card : ℝ) + (univ.image W).card := by exact_mod_cast hj
  exact mul_le_mul_of_nonneg_left hj' (by positivity)

end S4d1

end

end QueueByStack.Analysis
