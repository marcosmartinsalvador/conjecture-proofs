import conjectures.union_closed_vc_dimension.Binary
import conjectures.union_closed_vc_dimension.Ineq
import conjectures.union_closed_vc_dimension.Traces

/-! The elements of a union-closed family, revealed one after the other. -/

namespace UCV
open Finset Real

variable {α : Type*} [DecidableEq α]

/-- the first `i` elements -/
def pre (l : ℕ → α) (i : ℕ) : Finset α := (range i).image l

/-- what is known of `A` after `i` elements -/
def hist (l : ℕ → α) (i : ℕ) (A : Finset α) : Finset α := A ∩ pre l i

/-- is element `i` in `A`? -/
def bit (l : ℕ → α) (i : ℕ) (A : Finset α) : Bool := decide (l i ∈ A)

lemma pre_succ (l : ℕ → α) (i : ℕ) : pre l (i + 1) = insert (l i) (pre l i) := by
  simp [pre, range_add_one]

lemma hist_succ (l : ℕ → α) (i : ℕ) (A B : Finset α) :
    hist l (i + 1) A = hist l (i + 1) B ↔ hist l i A = hist l i B ∧ bit l i A = bit l i B := by
  have key : ∀ x, x ∈ pre l (i + 1) ↔ x = l i ∨ x ∈ pre l i := by
    intro x; rw [pre_succ, mem_insert]
  simp only [hist, bit, Finset.ext_iff, mem_inter, key, decide_eq_decide]
  constructor
  · intro h
    refine ⟨fun x => ?_, ?_⟩
    · have := h x; tauto
    · have := h (l i); tauto
  · rintro ⟨h1, h2⟩ x
    have := h1 x
    by_cases hx : x = l i
    · subst hx; tauto
    · tauto

/-- conditional probability that element `i` is in the set -/
noncomputable def u (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) (A : Finset α) : ℝ :=
  pr F (hist l i) (bit l i) A

/-- entropy of coordinate `i`, times the number of members -/
noncomputable def h (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) : ℝ :=
  ∑ A ∈ F, binEntropy (u F l i A)

variable {F : Finset (Finset α)} {l : ℕ → α} {n : ℕ}

lemma u_nonneg (i : ℕ) (A : Finset α) : 0 ≤ u F l i A := pr_nonneg _ _ _ _
lemma u_le_one (i : ℕ) (A : Finset α) : u F l i A ≤ 1 := pr_le_one _ _ _ _

lemma h_nonneg (i : ℕ) : 0 ≤ h F l i :=
  sum_nonneg fun _ _ => binEntropy_nonneg (u_nonneg _ _) (u_le_one _ _)

lemma hist_end (hcov : ∀ A ∈ F, A ⊆ pre l n) {A : Finset α} (hA : A ∈ F) : hist l n A = A :=
  inter_eq_left.2 (hcov A hA)

/-- the entropies add up to `ln N` -/
theorem sum_h (hcov : ∀ A ∈ F, A ⊆ pre l n) :
    ∑ i ∈ range n, h F l i = F.card * log F.card := by
  have e1 : ∀ i ∈ range n, h F l i =
      ∑ A ∈ F, (log (cls F (hist l i) A).card - log (cls F (hist l (i + 1)) A).card) := by
    intro i _
    unfold h u
    rw [← sum_log_eq]
    refine sum_congr rfl fun A hA => ?_
    have : ans F (hist l i) (bit l i) A = cls F (hist l (i + 1)) A := by
      ext B; simp only [ans, cls, mem_filter, hist_succ]
    rw [this, log_div (cls_pos hA).ne' (cls_pos hA).ne']
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ A ∈ F, ∑ i ∈ range n,
      (log ((cls F (hist l i) A).card : ℝ) - log (cls F (hist l (i + 1)) A).card) =
        log F.card := by
    intro A hA
    rw [sum_range_sub' (fun i => log ((cls F (hist l i) A).card : ℝ))]
    have h1 : cls F (hist l 0) A = F := by simp [cls, hist, pre]
    have h2 : cls F (hist l n) A = {A} := by
      ext B; simp only [cls, mem_filter, mem_singleton]
      constructor
      · rintro ⟨hB, h⟩; rwa [hist_end hcov hB, hist_end hcov hA] at h
      · rintro rfl; exact ⟨hA, rfl⟩
    rw [h1, h2]; simp
  rw [sum_congr rfl e2, sum_const, nsmul_eq_mul]

/-- the entropies of some of the coordinates are bounded by the number of traces -/
theorem sum_h_le (hF : F.Nonempty) (hcov : ∀ A ∈ F, A ⊆ pre l n) (S : Finset ℕ)
    (hS : S ⊆ range n) :
    ∑ i ∈ S, h F l i ≤ F.card * log (F.image (fun A => A ∩ S.image l)).card := by
  set o : ℕ → Finset α → Bool := fun i A => if i ∈ S then bit l i A else true with ho
  have P : Proc F (hist l) o n := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A _ B _; simp [hist, pre]
    · intro i _ A _ B _ hAB; exact ((hist_succ l i A B).1 hAB).1
    · intro i _ A _ B _ hAB
      simp only [ho]; rw [((hist_succ l i A B).1 hAB).2]
    · intro A hA B hB hAB; rwa [hist_end hcov hA, hist_end hcov hB] at hAB
  refine le_trans ?_ (P.entropy_le hF (fun A => A ∩ S.image l) ?_)
  · have e : ∀ i ∈ S, h F l i = ∑ A ∈ F,
        log ((cls F (hist l i) A).card / (ans F (hist l i) (o i) A).card) := by
      intro i hi
      have : o i = bit l i := by funext A; simp [ho, hi]
      rw [this]; exact (sum_log_eq F (hist l i) (bit l i)).symm
    rw [sum_congr rfl e]
    refine sum_le_sum_of_subset_of_nonneg hS fun i _ _ => sum_nonneg fun A hA => ?_
    refine log_nonneg ((one_le_div (ans_pos hA)).2 ?_)
    have : ans F (hist l i) (o i) A ⊆ cls F (hist l i) A := fun v hv => by
      simp only [ans, cls, mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1⟩
    exact_mod_cast card_le_card this
  · intro A _ B _ hAB i _
    simp only [ho]
    split_ifs with hi
    · have h1 : l i ∈ S.image l := mem_image_of_mem l hi
      have h2 := Finset.ext_iff.1 hAB (l i)
      simp only [mem_inter, h1, and_true] at h2
      simp [bit, h2]
    · rfl

/-- the pairs -/
theorem sum_pairs_le (hF : F.Nonempty) (hcov : ∀ A ∈ F, A ⊆ pre l n)
    (hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∑ i ∈ range n, ∑ A ∈ F, ∑ B ∈ F, binEntropy ((1 - u F l i A) * (1 - u F l i B)) ≤
      (F.card : ℝ) * F.card * log F.card := by
  set H : ℕ → Finset α × Finset α → Finset α × Finset α :=
    fun i w => (hist l i w.1, hist l i w.2) with hH
  set o : ℕ → Finset α × Finset α → Bool := fun i w => !(bit l i w.1) && !(bit l i w.2) with ho
  have P : Proc (F ×ˢ F) H o n := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v _ w _; simp [hH, hist, pre]
    · intro i _ v _ w _ hvw
      simp only [hH, Prod.mk.injEq, hist_succ] at hvw ⊢
      exact ⟨hvw.1.1, hvw.2.1⟩
    · intro i _ v _ w _ hvw
      simp only [hH, Prod.mk.injEq, hist_succ] at hvw
      simp only [ho]; rw [hvw.1.2, hvw.2.2]
    · intro v hv w hw hvw
      obtain ⟨h1, h2⟩ := mem_product.1 hv
      obtain ⟨h3, h4⟩ := mem_product.1 hw
      simp only [hH, Prod.mk.injEq] at hvw
      rw [hist_end hcov h1, hist_end hcov h2, hist_end hcov h3, hist_end hcov h4] at hvw
      exact Prod.ext hvw.1 hvw.2
  have hs : (F ×ˢ F).Nonempty := hF.product hF
  have key := P.entropy_le hs (fun w => w.1 ∪ w.2) (by
    intro v _ w _ hvw i _
    have h2 := Finset.ext_iff.1 hvw (l i)
    simp only [mem_union] at h2
    simp only [ho, bit, ← Bool.not_or, ← Bool.decide_or, h2])
  have e : ∀ i ∈ range n, ∑ w ∈ F ×ˢ F,
      log ((cls (F ×ˢ F) (H i) w).card / (ans (F ×ˢ F) (H i) (o i) w).card) =
      ∑ A ∈ F, ∑ B ∈ F, binEntropy ((1 - u F l i A) * (1 - u F l i B)) := by
    intro i _
    rw [sum_log_eq, sum_product]
    refine sum_congr rfl fun A hA => sum_congr rfl fun B hB => ?_
    congr 1
    have hz : ∀ C ∈ F, 1 - u F l i C =
        ((F.filter (fun D => hist l i D = hist l i C ∧ bit l i D = false)).card : ℝ) /
          (cls F (hist l i) C).card := by
      intro C hC
      have h0 := cls_pos (H := hist l i) hC
      have := card_filter_add_card_filter_not (s := cls F (hist l i) C) (fun D => bit l i D = true)
      simp only [cls, filter_filter, Bool.not_eq_true] at this
      have h2 : ((F.filter (fun D => hist l i D = hist l i C ∧ bit l i D = true)).card : ℝ) +
          (F.filter (fun D => hist l i D = hist l i C ∧ bit l i D = false)).card =
            (cls F (hist l i) C).card := by
        unfold cls; exact_mod_cast this
      unfold u pr
      rw [eq_div_iff h0.ne', sub_mul, one_mul, div_mul_cancel₀ _ h0.ne']
      linarith
    rw [hz A hA, hz B hB, div_mul_div_comm]
    unfold pr
    have c1 : cls (F ×ˢ F) (H i) (A, B) = cls F (hist l i) A ×ˢ cls F (hist l i) B := by
      ext ⟨C, D⟩; simp only [cls, hH, mem_filter, mem_product, Prod.mk.injEq]; tauto
    have c2 : (F ×ˢ F).filter (fun v => H i v = H i (A, B) ∧ o i v = true) =
        (F.filter (fun D => hist l i D = hist l i A ∧ bit l i D = false)) ×ˢ
          (F.filter (fun D => hist l i D = hist l i B ∧ bit l i D = false)) := by
      ext ⟨C, D⟩
      simp only [hH, ho, mem_filter, mem_product, Prod.mk.injEq, Bool.and_eq_true,
        Bool.not_eq_true']
      tauto
    rw [c1, c2, card_product, card_product]; push_cast; rfl
  rw [sum_congr rfl e] at key
  refine le_trans key ?_
  rw [card_product]; push_cast
  have h1 : (F ×ˢ F).image (fun w => w.1 ∪ w.2) ⊆ F := by
    intro C hC
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hC
    obtain ⟨h1, h2⟩ := mem_product.1 hw
    exact hU _ h1 _ h2
  have h2 : (0 : ℝ) < ((F ×ˢ F).image (fun w => w.1 ∪ w.2)).card := by
    exact_mod_cast (hs.image _).card_pos
  gcongr

end UCV
