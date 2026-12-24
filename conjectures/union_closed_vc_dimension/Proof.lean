import conjectures.union_closed_vc_dimension.Statement
import conjectures.union_closed_vc_dimension.Family
import conjectures.union_closed_vc_dimension.Sum

/-! The theorem. -/

namespace UCV
open Finset Real

variable {α : Type*} [DecidableEq α]

lemma one_le_vcDim {F : Finset (Finset α)} (hF : 2 ≤ F.card) : 1 ≤ F.vcDim := by
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 (show 1 < F.card by omega)
  have : ∃ x, ∃ C ∈ F, ∃ D ∈ F, x ∈ C ∧ x ∉ D := by
    by_contra hcon
    push Not at hcon
    exact hAB (Finset.ext fun x => ⟨fun h => hcon x A hA B hB h, fun h => hcon x B hB A hA h⟩)
  obtain ⟨x, C, hC, D, hD, hxC, hxD⟩ := this
  have hs : F.Shatters {x} := by
    intro t ht
    rcases subset_singleton_iff.1 ht with rfl | rfl
    · exact ⟨D, hD, singleton_inter_of_notMem hxD⟩
    · exact ⟨C, hC, singleton_inter_of_mem hxC⟩
  simpa using hs.card_le_vcDim

lemma two_pow_vcDim_le {F : Finset (Finset α)} (hF : F.Nonempty) : 2 ^ F.vcDim ≤ F.card := by
  obtain ⟨T, hT, hT'⟩ := exists_mem_eq_sup F.shatterer
    ⟨∅, mem_shatterer.2 (shatters_empty.2 hF)⟩ card
  have h1 := shatters_iff.1 (mem_shatterer.1 hT)
  have h2 : F.vcDim = T.card := hT'
  rw [h2, ← card_powerset, ← h1]
  exact card_image_le

lemma exists_enum (F : Finset (Finset α)) (x0 : α) :
    ∃ (l : ℕ → α) (n : ℕ), ∀ A ∈ F, A ⊆ pre l n := by
  classical
  set X := F.sup id with hX
  refine ⟨fun i => if hi : i < X.card then (X.equivFin.symm ⟨i, hi⟩ : α) else x0, X.card, ?_⟩
  intro A hA x hx
  have hxX : x ∈ X := (le_sup (f := id) hA : A ≤ X) hx
  refine mem_image.2 ⟨(X.equivFin ⟨x, hxX⟩ : ℕ), mem_range.2 (X.equivFin ⟨x, hxX⟩).2, ?_⟩
  simp

/-- the loss of one coordinate -/
noncomputable def loss (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) : ℝ :=
  ∑ A ∈ F, ∑ B ∈ F, r (u F l i A) (u F l i B)

lemma pairs_eq (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) :
    ∑ A ∈ F, ∑ B ∈ F, binEntropy ((1 - u F l i A) * (1 - u F l i B)) =
      2 * (F.card - (F.filter (fun A => l i ∈ A)).card) * h F l i - loss F l i := by
  have e0 : ∑ A ∈ F, u F l i A = (F.filter (fun A => l i ∈ A)).card := by
    unfold u; rw [sum_pr]; simp [bit]
  have e1 : ∑ A ∈ F, (1 - u F l i A) = F.card - (F.filter (fun A => l i ∈ A)).card := by
    rw [sum_sub_distrib, e0]; simp
  simp only [binEntropy_mul, sum_sub_distrib, sum_add_distrib]
  unfold loss
  congr 1
  rw [← e1]
  have a1 : ∑ A ∈ F, ∑ B ∈ F, (1 - u F l i A) * binEntropy (u F l i B) =
      (∑ A ∈ F, (1 - u F l i A)) * h F l i := by
    unfold h; rw [sum_mul_sum]
  have a2 : ∑ A ∈ F, ∑ B ∈ F, (1 - u F l i B) * binEntropy (u F l i A) =
      (∑ A ∈ F, (1 - u F l i A)) * h F l i := by
    rw [sum_comm]; exact a1
  rw [a1, a2]; ring

lemma loss_le_h (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) :
    loss F l i ≤ F.card * h F l i := by
  unfold loss h
  rw [mul_sum]
  refine sum_le_sum fun A _ => ?_
  refine (sum_le_sum fun B _ => r_le_hu (u_nonneg i A) (u_le_one i A) (u_nonneg i B)
    (u_le_one i B)).trans ?_
  simp

lemma loss_le_K (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) {K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) :
    loss F l i ≤ h F l i ^ 2 / K + 2 * F.card * h F l i * (K + log 2 / log K⁻¹) := by
  unfold loss
  refine (sum_le_sum fun A _ => sum_le_sum fun B _ => r_le (u_nonneg i A) (u_le_one i A)
    (u_nonneg i B) (u_le_one i B) hK0 hK1).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← mul_sum, ← sum_div]
  have e : ∑ A ∈ F, binEntropy (u F l i A) = h F l i := rfl
  have e' : ∑ A ∈ F, (F.card : ℝ) * binEntropy (u F l i A) = F.card * h F l i := by
    rw [← mul_sum, e]
  simp only [e, ← sum_mul, sum_const, nsmul_eq_mul, e']
  ring

theorem main (F : Finset (Finset α)) (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hF : 2 ≤ F.card) :
    ∃ x : α, (1 / 2 - 5 * (F.vcDim / log F.card) * (1 + log (log F.card / F.vcDim))) * F.card
      ≤ (F.filter (fun A => x ∈ A)).card := by
  have hd1 := one_le_vcDim hF
  have hne : F.Nonempty := card_pos.1 (by omega)
  obtain ⟨T, hT, hT'⟩ := exists_mem_eq_sup F.shatterer
    ⟨∅, mem_shatterer.2 (shatters_empty.2 hne)⟩ card
  have hTc : F.vcDim = T.card := hT'
  obtain ⟨x0, _⟩ : T.Nonempty := card_pos.1 (by omega)
  have hN2 : (2 : ℝ) ≤ F.card := by exact_mod_cast hF
  have hN0 : (0 : ℝ) < F.card := by linarith
  have hL0 : 0 < log F.card := log_pos (by linarith)
  have hd : (1 : ℝ) ≤ F.vcDim := by exact_mod_cast hd1
  have hd0 : (0 : ℝ) < F.vcDim := by linarith
  set N : ℝ := (F.card : ℝ) with hN
  set L := log N with hL
  set d : ℝ := (F.vcDim : ℝ) with hdd
  have hdL : d * log 2 ≤ L := by
    have h1 : (2 : ℝ) ^ F.vcDim ≤ N := by rw [hN]; exact_mod_cast two_pow_vcDim_le hne
    have h2 := log_le_log (by positivity) h1
    rwa [log_pow] at h2
  by_cases hbig : 3 * d ≤ L
  swap
  · -- the bound is negative
    refine ⟨x0, le_trans ?_ (Nat.cast_nonneg _)⟩
    refine mul_nonpos_of_nonpos_of_nonneg ?_ hN0.le
    set q := d / L with hq
    have hq1 : 1 / 3 ≤ q := by rw [hq, le_div_iff₀ hL0]; linarith [not_le.1 hbig]
    have hq2 : q ≤ 3 / 2 := by
      rw [hq, div_le_iff₀ hL0]
      have := log_two_gt_d9
      nlinarith
    have hq0 : 0 < q := by linarith
    have e : log (L / d) = -log q := by rw [hq, ← log_inv, inv_div]
    have h3 := log_le_sub_one_of_pos hq0
    rw [e]
    nlinarith
  by_contra hcon
  push Not at hcon
  obtain ⟨l, n, hcov⟩ := exists_enum F x0
  set θ := 1 / 2 - 5 * (d / L) * (1 + log (L / d)) with hθ
  have hsum := sum_h hcov
  have hpairs := sum_pairs_le hne hcov hU
  rw [← hN, ← hL] at hsum hpairs
  -- normalised entropies and losses
  have hlt := sum_loss_lt n (fun i => h F l i / N) (fun i => loss F l i / N ^ 2) L d hd
    (fun i _ => div_nonneg (h_nonneg i) hN0.le)
    (by rw [← sum_div, hsum]; field_simp)
    (fun i _ => by
      have := loss_le_h F l i
      rw [div_le_div_iff₀ (by positivity) hN0]
      nlinarith)
    (fun i _ K hK0 hK1 => by
      have := loss_le_K F l i hK0 hK1
      rw [← hN] at this
      rw [div_le_iff₀ (by positivity)]
      refine this.trans (le_of_eq ?_)
      field_simp)
    (fun S hS M hM hSM => by
      have h1 := sum_h_le hne hcov S hS
      have h2 := log_traces_le F hne (S.image l) (M := M) hd1 hM
        (le_trans (by exact_mod_cast card_image_le) hSM)
      rw [← sum_div, div_le_iff₀ hN0]
      refine h1.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h2 hN0.le)
    hbig
  have hlow : 2 * ((1 - θ) * N) * (N * L) - ∑ i ∈ range n, loss F l i ≤ N * N * L := by
    refine le_trans ?_ hpairs
    rw [sum_congr rfl fun i _ => pairs_eq F l i, sum_sub_distrib]
    refine sub_le_sub_right ?_ _
    rw [← hsum, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (h_nonneg i)
    have := hcon (l i)
    linarith
  rw [← sum_div, div_lt_iff₀ (by positivity)] at hlt
  have e : (1 - 2 * θ) * L = 10 * (d * (1 + log (L / d))) := by
    rw [hθ]; field_simp; ring
  rw [← e] at hlt
  nlinarith

end UCV

theorem result : Claim := by
  intro α _ F hU hF
  exact UCV.main F hU hF
