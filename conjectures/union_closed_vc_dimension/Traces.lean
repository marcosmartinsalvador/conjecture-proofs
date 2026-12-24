import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Sauer and Shelah for the traces of a family on a set. -/

namespace UCV
open Finset Real

variable {α : Type*} [DecidableEq α]

/-- number of traces on `S`, counted by the subsets of `S` of size at most the VC dimension -/
lemma traces_le (F : Finset (Finset α)) (S : Finset α) :
    (F.image (fun A => A ∩ S)).card ≤ ∑ k ∈ range (F.vcDim + 1), S.card.choose k := by
  refine le_trans (card_le_card_shatterer _) ?_
  have h : (F.image (fun A => A ∩ S)).shatterer ⊆
      (range (F.vcDim + 1)).biUnion (fun k => S.powersetCard k) := by
    intro T hT
    have hT := mem_shatterer.1 hT
    have hTS : T ⊆ S := by
      obtain ⟨u, hu, h⟩ := hT (Subset.refl T)
      obtain ⟨A, _, rfl⟩ := mem_image.1 hu
      intro x hx
      have := inter_eq_left.1 h hx
      exact (mem_inter.1 this).2
    have hF : F.Shatters T := by
      intro t ht
      obtain ⟨u, hu, h⟩ := hT ht
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hu
      refine ⟨A, hA, ?_⟩
      rw [← h]; ext x; simp only [mem_inter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hTS h1⟩
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    refine mem_biUnion.2 ⟨T.card, mem_range.2 (Nat.lt_succ_of_le hF.card_le_vcDim), ?_⟩
    exact mem_powersetCard.2 ⟨hTS, rfl⟩
  refine le_trans (card_le_card h) (le_trans card_biUnion_le ?_)
  simp

/-- the usual bound on the sum of binomial coefficients, with room -/
lemma sum_choose_le {m d : ℕ} {M : ℝ} (hd : 1 ≤ d) (hdM : (d : ℝ) ≤ M) (hm : (m : ℝ) ≤ M) :
    (∑ k ∈ range (d + 1), (m.choose k : ℝ)) ≤ (exp 1 * M / d) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hM : 0 < M := lt_of_lt_of_le hd0 hdM
  set t : ℝ := d / M with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hM).2 hdM
  have h1 : t ^ d * ∑ k ∈ range (d + 1), (m.choose k : ℝ) ≤ exp d := by
    calc t ^ d * ∑ k ∈ range (d + 1), (m.choose k : ℝ)
        = ∑ k ∈ range (d + 1), t ^ d * (m.choose k : ℝ) := by rw [mul_sum]
      _ ≤ ∑ k ∈ range (d + 1), t ^ k * (m.choose k : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have : k ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hk)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht0.le ht1 this)
            (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ range (max (d + 1) (m + 1)), t ^ k * (m.choose k : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _))
            (fun k _ _ => by positivity)
      _ = ∑ k ∈ range (m + 1), t ^ k * (m.choose k : ℝ) := by
          refine (sum_subset (range_mono (le_max_right _ _)) fun k _ hk => ?_).symm
          have : m < k := by simpa using hk
          rw [Nat.choose_eq_zero_of_lt this]; simp
      _ = (t + 1) ^ m := by rw [add_pow]; simp
      _ ≤ (exp t) ^ m := by gcongr; exact add_one_le_exp t
      _ = exp (m * t) := by rw [← exp_nat_mul]
      _ ≤ exp d := by
          gcongr
          calc (m : ℝ) * t ≤ M * t := by gcongr
            _ = d := by rw [ht]; field_simp
  have e : (exp 1 * M / d) ^ d = exp d / t ^ d := by
    rw [ht, div_pow, div_pow, mul_pow, ← exp_nat_mul]; field_simp
  rw [e, le_div_iff₀ (by positivity), mul_comm]; exact h1

/-- logarithm of the number of traces -/
theorem log_traces_le (F : Finset (Finset α)) (hF : F.Nonempty) (S : Finset α) {M : ℝ}
    (hd : 1 ≤ F.vcDim) (hdM : (F.vcDim : ℝ) ≤ M) (hm : (S.card : ℝ) ≤ M) :
    log (F.image (fun A => A ∩ S)).card ≤ F.vcDim * (1 + log (M / F.vcDim)) := by
  have hd0 : (0 : ℝ) < F.vcDim := by exact_mod_cast hd
  have hM : 0 < M := lt_of_lt_of_le hd0 hdM
  have h0 : (0 : ℝ) < (F.image (fun A => A ∩ S)).card := by exact_mod_cast (hF.image _).card_pos
  have h1 : ((F.image (fun A => A ∩ S)).card : ℝ) ≤ (exp 1 * M / F.vcDim) ^ F.vcDim := by
    refine le_trans ?_ (sum_choose_le hd hdM hm)
    exact_mod_cast traces_le F S
  refine le_trans (log_le_log h0 h1) (le_of_eq ?_)
  rw [log_pow, mul_div_assoc, log_mul (exp_pos 1).ne' (by positivity), log_exp]

end UCV
