import conjectures.union_closed_bounded_vc.Binary
import conjectures.union_closed_bounded_vc.Ineq
import conjectures.union_closed_bounded_vc.Defs

/-! The elements of a union-closed family, revealed one after the other. -/

namespace UCL
open Finset Real

variable {α : Type} [DecidableEq α]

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
noncomputable def uu (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) (A : Finset α) : ℝ :=
  pr F (hist l i) (bit l i) A

/-- entropy of coordinate `i`, times the number of members -/
noncomputable def h (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) : ℝ :=
  ∑ A ∈ F, binEntropy (uu F l i A)

variable {F : Finset (Finset α)} {l : ℕ → α} {n : ℕ}

lemma u_nonneg (i : ℕ) (A : Finset α) : 0 ≤ uu F l i A := pr_nonneg _ _ _ _
lemma u_le_one (i : ℕ) (A : Finset α) : uu F l i A ≤ 1 := pr_le_one _ _ _ _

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
    unfold h uu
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

/-- the answers -/
def X (l : ℕ → α) (A : Finset α) (i : ℕ) : Bool := decide (l i ∈ A)

lemma hist_eq_iff (l : ℕ → α) (A B : Finset α) (i : ℕ) :
    hist l i A = hist l i B ↔ ∀ j < i, X l A j = X l B j := by
  induction i with
  | zero => simp [hist, pre]
  | succ i ih =>
    rw [hist_succ, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_or_ge j i with h | h
      · exact h1 j h
      · obtain rfl : j = i := by omega
        exact h2
    · intro h1
      exact ⟨fun j hj => h1 j (by omega), h1 i (by omega)⟩

lemma cls_eq_cell (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) (A : Finset α) :
    cls F (hist l i) A = cell F (X l) i A := by
  ext B; simp only [cls, cell, mem_filter, hist_eq_iff]

lemma uu_eq (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) (A : Finset α) :
    uu F l i A = u F (X l) i A := by
  unfold uu pr u
  rw [cls_eq_cell]
  congr 3
  ext B; simp only [cell, mem_filter, hist_eq_iff, and_assoc]; rfl

lemma sum_sqrt (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) (hF : F.Nonempty) :
    ∑ A ∈ F, √(min (uu F l i A) (1 - uu F l i A)) = F.card * c F (X l) i := by
  have h0 : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  unfold c
  simp only [uu_eq]
  field_simp

lemma sum_uu (F : Finset (Finset α)) (l : ℕ → α) (i : ℕ) :
    ∑ A ∈ F, (1 - uu F l i A) = F.card - (F.filter (fun A => l i ∈ A)).card := by
  have e0 : ∑ A ∈ F, uu F l i A = (F.filter (fun A => l i ∈ A)).card := by
    unfold uu; rw [sum_pr]; simp [bit]
  rw [sum_sub_distrib, e0]; simp

/-- the entropy of the union of a member of `A` and a member of `B` -/
theorem sum_pairs_le {A B : Finset (Finset α)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hcA : ∀ x ∈ A, x ⊆ pre l n) (hcB : ∀ x ∈ B, x ⊆ pre l n)
    (t : Finset α → ℝ) (ht : ∀ x ∈ A, ∀ y ∈ B, 0 < t (x ∪ y))
    (ht1 : ∑ z ∈ (A ×ˢ B).image (fun w => w.1 ∪ w.2), (t z)⁻¹ ≤ 1) :
    ∑ i ∈ range n, ∑ x ∈ A, ∑ y ∈ B, binEntropy ((1 - uu A l i x) * (1 - uu B l i y)) ≤
      ∑ x ∈ A, ∑ y ∈ B, log (t (x ∪ y)) := by
  set H : ℕ → Finset α × Finset α → Finset α × Finset α :=
    fun i w => (hist l i w.1, hist l i w.2) with hH
  set o : ℕ → Finset α × Finset α → Bool := fun i w => !(bit l i w.1) && !(bit l i w.2) with ho
  have P : Proc (A ×ˢ B) H o n := by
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
      rw [hist_end hcA h1, hist_end hcB h2, hist_end hcA h3, hist_end hcB h4] at hvw
      exact Prod.ext hvw.1 hvw.2
  have hs : (A ×ˢ B).Nonempty := hA.product hB
  have key := P.entropy_le hs (fun w => w.1 ∪ w.2) (by
    intro v _ w _ hvw i _
    have h2 := Finset.ext_iff.1 hvw (l i)
    simp only [mem_union] at h2
    simp only [ho, bit, ← Bool.not_or, ← Bool.decide_or, h2]) t (by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    obtain ⟨h1, h2⟩ := mem_product.1 hw
    exact ht _ h1 _ h2) ht1
  have hz : ∀ F : Finset (Finset α), ∀ i, ∀ C ∈ F, 1 - uu F l i C =
      ((F.filter (fun D => hist l i D = hist l i C ∧ bit l i D = false)).card : ℝ) /
        (cls F (hist l i) C).card := by
    intro F i C hC
    have h0 := cls_pos (H := hist l i) hC
    have := card_filter_add_card_filter_not (s := cls F (hist l i) C) (fun D => bit l i D = true)
    simp only [cls, filter_filter, Bool.not_eq_true] at this
    have h2 : ((F.filter (fun D => hist l i D = hist l i C ∧ bit l i D = true)).card : ℝ) +
        (F.filter (fun D => hist l i D = hist l i C ∧ bit l i D = false)).card =
          (cls F (hist l i) C).card := by
      unfold cls; exact_mod_cast this
    unfold uu pr
    rw [eq_div_iff h0.ne', sub_mul, one_mul, div_mul_cancel₀ _ h0.ne']
    linarith
  have e : ∀ i ∈ range n, ∑ w ∈ A ×ˢ B,
      log ((cls (A ×ˢ B) (H i) w).card / (ans (A ×ˢ B) (H i) (o i) w).card) =
      ∑ x ∈ A, ∑ y ∈ B, binEntropy ((1 - uu A l i x) * (1 - uu B l i y)) := by
    intro i _
    rw [sum_log_eq, sum_product]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    congr 1
    rw [hz A i x hx, hz B i y hy, div_mul_div_comm]
    unfold pr
    have c1 : cls (A ×ˢ B) (H i) (x, y) = cls A (hist l i) x ×ˢ cls B (hist l i) y := by
      ext ⟨C, D⟩; simp only [cls, hH, mem_filter, mem_product, Prod.mk.injEq]; tauto
    have c2 : (A ×ˢ B).filter (fun v => H i v = H i (x, y) ∧ o i v = true) =
        (A.filter (fun D => hist l i D = hist l i x ∧ bit l i D = false)) ×ˢ
          (B.filter (fun D => hist l i D = hist l i y ∧ bit l i D = false)) := by
      ext ⟨C, D⟩
      simp only [hH, ho, mem_filter, mem_product, Prod.mk.injEq, Bool.and_eq_true,
        Bool.not_eq_true']
      tauto
    rw [c1, c2, card_product, card_product]; push_cast; rfl
  rw [sum_congr rfl e, sum_product] at key
  exact key

/-- the same, with the loss bounded by the numbers `c` -/
theorem pairs_ineq {A B : Finset (Finset α)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hcA : ∀ x ∈ A, x ⊆ pre l n) (hcB : ∀ x ∈ B, x ⊆ pre l n)
    (t : Finset α → ℝ) (ht : ∀ x ∈ A, ∀ y ∈ B, 0 < t (x ∪ y))
    (ht1 : ∑ z ∈ (A ×ˢ B).image (fun w => w.1 ∪ w.2), (t z)⁻¹ ≤ 1) :
    ∑ i ∈ range n, ((A.card - (A.filter (fun x => l i ∈ x)).card) * h B l i +
        (B.card - (B.filter (fun x => l i ∈ x)).card) * h A l i -
        4 * (A.card * B.card) * (c A (X l) i * c B (X l) i)) ≤
      ∑ x ∈ A, ∑ y ∈ B, log (t (x ∪ y)) := by
  refine le_trans (sum_le_sum fun i _ => ?_) (sum_pairs_le hA hB hcA hcB t ht ht1)
  simp only [binEntropy_mul, sum_sub_distrib, sum_add_distrib]
  have a1 : ∑ x ∈ A, ∑ y ∈ B, (1 - uu A l i x) * binEntropy (uu B l i y) =
      (A.card - (A.filter (fun x => l i ∈ x)).card) * h B l i := by
    rw [← sum_uu]; unfold h; rw [sum_mul_sum]
  have a2 : ∑ x ∈ A, ∑ y ∈ B, (1 - uu B l i y) * binEntropy (uu A l i x) =
      (B.card - (B.filter (fun x => l i ∈ x)).card) * h A l i := by
    rw [← sum_uu, sum_comm]; unfold h; rw [sum_mul_sum]
  have a3 : ∑ x ∈ A, ∑ y ∈ B, r (uu A l i x) (uu B l i y) ≤
      4 * (A.card * B.card) * (c A (X l) i * c B (X l) i) := by
    calc _ ≤ ∑ x ∈ A, ∑ y ∈ B, 4 * (√(min (uu A l i x) (1 - uu A l i x)) *
            √(min (uu B l i y) (1 - uu B l i y))) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ =>
            r_le (u_nonneg _ _) (u_le_one _ _) (u_nonneg _ _) (u_le_one _ _)
      _ = 4 * ((∑ x ∈ A, √(min (uu A l i x) (1 - uu A l i x))) *
            ∑ y ∈ B, √(min (uu B l i y) (1 - uu B l i y))) := by
          rw [sum_mul_sum, mul_sum]; simp only [mul_sum]
      _ = _ := by rw [sum_sqrt A l i hA, sum_sqrt B l i hB]; ring
  rw [a1, a2]; linarith

end UCL
