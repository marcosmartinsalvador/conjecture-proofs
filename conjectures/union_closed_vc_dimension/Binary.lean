import conjectures.union_closed_vc_dimension.Process

/-! One yes/no answer: its entropy is the average of the binary entropy. -/

namespace UCV
open Finset Real

variable {Ω γ : Type*} [DecidableEq γ]

/-- conditional probability of the answer `true`, given the history -/
noncomputable def pr (s : Finset Ω) (H : Ω → γ) (o : Ω → Bool) (w : Ω) : ℝ :=
  ((s.filter (fun v => H v = H w ∧ o v = true)).card : ℝ) / (cls s H w).card

lemma pr_nonneg (s : Finset Ω) (H : Ω → γ) (o : Ω → Bool) (w : Ω) : 0 ≤ pr s H o w := by
  unfold pr; positivity

lemma pr_le_one (s : Finset Ω) (H : Ω → γ) (o : Ω → Bool) (w : Ω) : pr s H o w ≤ 1 := by
  unfold pr
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have : s.filter (fun v => H v = H w ∧ o v = true) ⊆ cls s H w := fun v hv => by
    simp only [cls, mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1⟩
  exact_mod_cast card_le_card this

lemma pr_congr {s : Finset Ω} {H : Ω → γ} {o : Ω → Bool} {v w : Ω} (h : H v = H w) :
    pr s H o v = pr s H o w := by
  simp [pr, cls, h]

lemma sum_pr (s : Finset Ω) (H : Ω → γ) (o : Ω → Bool) :
    ∑ w ∈ s, pr s H o w = (s.filter (fun w => o w = true)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := H) (t := s.image H)
      (fun w hw => by
        have hw := mem_coe.1 hw
        exact mem_coe.2 (mem_image_of_mem H (mem_filter.1 hw).1)),
    ← sum_fiberwise_of_maps_to (s := s) (t := s.image H) (g := H)
      (fun w hw => mem_image_of_mem H hw)]
  push_cast
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨w0, hw0, rfl⟩ := mem_image.1 hc
  have : ∀ w ∈ s.filter (fun w => H w = H w0), pr s H o w = pr s H o w0 := fun w hw =>
    pr_congr (mem_filter.1 hw).2
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have h0 := cls_pos (H := H) hw0
  have e : (s.filter (fun w => o w = true)).filter (fun w => H w = H w0) =
      s.filter (fun v => H v = H w0 ∧ o v = true) := by
    ext w; simp only [mem_filter]; tauto
  rw [e]
  unfold pr
  change ((cls s H w0).card : ℝ) * _ = _
  exact mul_div_cancel₀ _ h0.ne'

lemma binary_aux (c t f : ℝ) (hc : 0 < c) (h : c = t + f) :
    t * log (c / t) + f * log (c / f) = c * binEntropy (t / c) := by
  have e : 1 - t / c = f / c := by rw [h]; rw [h] at hc; field_simp; ring
  unfold binEntropy
  rw [e, inv_div, inv_div]
  field_simp

theorem sum_log_eq (s : Finset Ω) (H : Ω → γ) (o : Ω → Bool) :
    ∑ w ∈ s, log ((cls s H w).card / (ans s H o w).card) = ∑ w ∈ s, binEntropy (pr s H o w) := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image H) (g := H)
      (fun w hw => mem_image_of_mem H hw),
    ← sum_fiberwise_of_maps_to (s := s) (t := s.image H) (g := H)
      (fun w hw => mem_image_of_mem H hw)]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨w0, hw0, rfl⟩ := mem_image.1 hc
  have h1 : ∀ w ∈ s.filter (fun w => H w = H w0),
      binEntropy (pr s H o w) = binEntropy (pr s H o w0) := fun w hw => by
    rw [pr_congr (mem_filter.1 hw).2]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  have h0 := cls_pos (H := H) hw0
  rw [← sum_filter_add_sum_filter_not (s.filter (fun w => H w = H w0)) (fun w => o w = true)]
  set T := s.filter (fun v => H v = H w0 ∧ o v = true) with hT
  set U := s.filter (fun v => H v = H w0 ∧ ¬ o v = true) with hU
  have eT : (s.filter (fun w => H w = H w0)).filter (fun w => o w = true) = T := by
    rw [filter_filter]
  have eU : (s.filter (fun w => H w = H w0)).filter (fun w => ¬ o w = true) = U := by
    rw [filter_filter]
  rw [eT, eU]
  have sT : ∑ w ∈ T, log (((cls s H w).card : ℝ) / (ans s H o w).card) =
      T.card * log ((cls s H w0).card / T.card) := by
    have : ∀ w ∈ T, log (((cls s H w).card : ℝ) / (ans s H o w).card) =
        log ((cls s H w0).card / T.card) := by
      intro w hw
      obtain ⟨_, h3, h4⟩ := mem_filter.1 hw
      have e : ans s H o w = T := by simp only [ans, h3, h4, hT]
      rw [e, cls_congr h3]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have sU : ∑ w ∈ U, log (((cls s H w).card : ℝ) / (ans s H o w).card) =
      U.card * log ((cls s H w0).card / U.card) := by
    have : ∀ w ∈ U, log (((cls s H w).card : ℝ) / (ans s H o w).card) =
        log ((cls s H w0).card / U.card) := by
      intro w hw
      obtain ⟨_, h3, h4⟩ := mem_filter.1 hw
      have h5 : o w = false := by simpa using h4
      have e : ans s H o w = U := by simp only [ans, h3, h5, hU, Bool.not_eq_true]
      rw [e, cls_congr h3]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  rw [sT, sU]
  have hcard : ((cls s H w0).card : ℝ) = T.card + U.card := by
    have := card_filter_add_card_filter_not (s := s.filter (fun w => H w = H w0))
      (fun w => o w = true)
    rw [eT, eU] at this
    exact_mod_cast this.symm
  exact binary_aux _ _ _ h0 hcard

end UCV
