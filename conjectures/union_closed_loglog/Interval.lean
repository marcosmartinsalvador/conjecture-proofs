import conjectures.union_closed_loglog.Defs
import conjectures.union_closed_loglog.Binary
import conjectures.union_closed_loglog.Pattern
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The entropy of the hit pattern, interval by interval. -/

namespace UCL
open Finset Real

lemma mul_log_inv_le {l : ℝ} (h : 0 < l) : l * log (1 / l) ≤ 1 / 2 := by
  have h1 := log_le_sub_one_of_pos (show 0 < exp (-1) / l by positivity)
  rw [log_div (exp_pos _).ne' h.ne', log_exp] at h1
  have h2 : l * (exp (-1) / l) = exp (-1) := by field_simp
  have h3 : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by have := exp_one_gt_d9; linarith)
  rw [one_div, log_inv]
  nlinarith

/-- `d log (1/d) ≥ (l/2) log (1/l)` for `l ≤ d ≤ 1/2` -/
lemma mid_le {l d : ℝ} (hl : 0 < l) (h1 : l ≤ d) (h2 : d ≤ 1 / 2) :
    l / 2 * log (1 / l) ≤ negMulLog d := by
  have h3 := concaveOn_negMulLog.min_le_of_mem_Icc (x := l) (y := 1 / 2) (z := d)
    (show (l : ℝ) ∈ Set.Ici 0 from hl.le) (show (1 / 2 : ℝ) ∈ Set.Ici 0 by norm_num) ⟨h1, h2⟩
  have h4 := mul_log_inv_le hl
  have h5 : 0 ≤ log (1 / l) := log_nonneg (by rw [le_div_iff₀ hl]; linarith)
  refine le_trans (le_min ?_ ?_) h3
  · have : negMulLog l = l * log (1 / l) := by unfold negMulLog; rw [one_div, log_inv]; ring
    rw [this]; nlinarith [mul_nonneg hl.le h5]
  · have : negMulLog (1 / 2 : ℝ) = 1 / 2 * log 2 := by
      unfold negMulLog; rw [one_div, log_inv]; ring
    rw [this]; have := log_two_gt_d9; linarith

variable {ι β : Type} [DecidableEq ι] [DecidableEq β]

omit [DecidableEq ι] in
/-- a lower bound on an entropy: `z` is the likeliest outcome, `D` the number of members with another one -/
lemma ent_ge {C : Finset ι} (hC : C.Nonempty) (Z : ι → β) (z : β)
    (hz : ∀ x ∈ C, (C.filter fun y => Z y = Z x).card ≤ (C.filter fun y => Z y = z).card)
    {l Y : ℝ} (hl : 0 < l) (hl2 : l ≤ 1 / 2)
    (h1 : Y ≤ 2 * (C.filter fun x => ¬ Z x = z).card) (h2 : Y ≤ l * C.card) :
    1 / 2 * log (1 / l) * Y ≤ ∑ x ∈ C, log (C.card / (C.filter fun y => Z y = Z x).card) := by
  have hN : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hc0 : ∀ x ∈ C, (0 : ℝ) < (C.filter fun y => Z y = Z x).card := fun x hx => by
    have : 0 < (C.filter fun y => Z y = Z x).card := card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
    exact_mod_cast this
  have hlog : 0 ≤ log (1 / l) := log_nonneg (by rw [le_div_iff₀ hl]; linarith)
  have hsplit : ((C.filter fun x => Z x = z).card : ℝ) + (C.filter fun x => ¬ Z x = z).card = C.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := C) (fun x => Z x = z)
  set D : ℝ := ((C.filter fun x => ¬ Z x = z).card : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  rcases le_total (2 * D) C.card with h | h
  · -- the members with another outcome have small classes
    have h3 : D * log (C.card / D) ≤ ∑ x ∈ C, log (C.card / (C.filter fun y => Z y = Z x).card) := by
      calc D * log (C.card / D) = ∑ x ∈ C.filter (fun x => ¬ Z x = z), log (C.card / D) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ C.filter (fun x => ¬ Z x = z), log (C.card / (C.filter fun y => Z y = Z x).card) := by
            refine sum_le_sum fun x hx => ?_
            obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
            have h4 : ((C.filter fun y => Z y = Z x).card : ℝ) ≤ D := by
              rw [hD]
              exact_mod_cast card_le_card fun y hy => by
                obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
                exact mem_filter.2 ⟨hy1, by rw [hy2]; exact hx2⟩
            have h5 := hc0 x hx1
            exact log_le_log (div_pos hN (lt_of_lt_of_le h5 h4)) (div_le_div_of_nonneg_left hN.le h5 h4)
        _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => log_nonneg ?_
            rw [le_div_iff₀ (hc0 x hx), one_mul]
            exact_mod_cast card_le_card (filter_subset _ _)
    refine le_trans ?_ h3
    have h6 : D * log (C.card / D) = C.card * negMulLog (D / C.card) := by
      unfold negMulLog
      rw [← inv_div, log_inv]; field_simp
    rcases le_total (D / C.card) l with h7 | h7
    · rcases hD0.eq_or_lt with h8 | h8
      · rw [← h8]; rw [← h8] at h1
        have : Y ≤ 0 := by linarith
        simp only [zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
      · have h9 : log (1 / l) ≤ log (C.card / D) := by
          refine log_le_log (by positivity) ?_
          rw [div_le_div_iff₀ hl h8]; rw [div_le_iff₀ hN] at h7; linarith
        nlinarith [mul_le_mul_of_nonneg_left h9 hD0, mul_le_mul_of_nonneg_left h1 hlog]
    · have h8 := mid_le hl h7 (by rw [div_le_iff₀ hN]; linarith)
      rw [h6]
      calc _ ≤ 1 / 2 * log (1 / l) * (l * C.card) := by gcongr
        _ = C.card * (l / 2 * log (1 / l)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 hN.le
  · have h3 : C.card * log 2 ≤ ∑ x ∈ C, log (C.card / (C.filter fun y => Z y = Z x).card) := by
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      refine log_le_log (by norm_num) ?_
      rw [le_div_iff₀ (hc0 x hx)]
      have : ((C.filter fun y => Z y = Z x).card : ℝ) ≤ (C.filter fun y => Z y = z).card := by
        exact_mod_cast hz x hx
      linarith
    refine le_trans ?_ h3
    have h4 := mul_log_inv_le hl
    have h5 := log_two_gt_d9
    calc _ ≤ 1 / 2 * log (1 / l) * (l * C.card) := by gcongr
      _ = C.card * (1 / 2 * (l * log (1 / l))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hN.le

/-- the first `i` answers, as a set -/
def hx (X : ι → ℕ → Bool) (i : ℕ) (x : ι) : Finset ℕ := (range i).filter fun j => X x j = true

omit [DecidableEq ι] in
lemma hx_eq {X : ι → ℕ → Bool} {i : ℕ} {x y : ι} : hx X i y = hx X i x ↔ ∀ j < i, X y j = X x j := by
  constructor
  · intro h j hj
    have := Finset.ext_iff.1 h j
    simp only [hx, mem_filter, mem_range, hj, true_and] at this
    exact Bool.eq_iff_iff.2 this
  · intro h
    ext j; simp only [hx, mem_filter, mem_range]
    exact ⟨fun h1 => ⟨h1.1, by rw [← h j h1.1]; exact h1.2⟩, fun h1 => ⟨h1.1, by rw [h j h1.1]; exact h1.2⟩⟩

omit [DecidableEq ι] in
/-- for a set closed under equality of the first `i` answers, `u` is the conditional share inside the set -/
lemma pr_eq_u {A B : Finset ι} {X : ι → ℕ → Bool} {i : ℕ} (hBA : B ⊆ A)
    (hB : ∀ x ∈ B, cell A X i x ⊆ B) {x : ι} (hx' : x ∈ B) :
    pr B (hx X i) (fun y => X y i) x = u A X i x := by
  have e1 : cls B (hx X i) x = cell A X i x := by
    ext y; simp only [cls, cell, mem_filter, hx_eq]
    exact ⟨fun h => ⟨hBA h.1, h.2⟩, fun h => ⟨hB x hx' (mem_filter.2 h), h.2⟩⟩
  have e2 : B.filter (fun v => hx X i v = hx X i x ∧ X v i = true) =
      (cell A X i x).filter (fun y => X y i = true) := by
    rw [← e1]; ext y; simp only [cls, mem_filter]; tauto
  unfold pr u
  rw [e1, e2]

omit [DecidableEq ι] in
lemma le_hits {A B : Finset ι} {X : ι → ℕ → Bool} {i : ℕ} (hBA : B ⊆ A)
    (hB : ∀ x ∈ B, cell A X i x ⊆ B) {t : ℝ} (ht : ∀ x ∈ B, t ≤ u A X i x) :
    t * B.card ≤ (B.filter fun x => X x i = true).card := by
  rw [← sum_pr B (hx X i) (fun y => X y i), mul_comm, ← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun x h => by rw [pr_eq_u hBA hB h]; exact ht x h

/-- one interval, given the answers before it -/
theorem interval {A C : Finset ι} {X : ι → ℕ → Bool} (hCA : C ⊆ A) (hC : C.Nonempty) (I : Finset ℕ)
    (hcl : ∀ i ∈ I, ∀ x ∈ C, cell A X i x ⊆ C) (b : ℕ → β) (t : ℕ → ℝ) (ht : ∀ i ∈ I, 0 ≤ t i)
    {l : ℝ} (hl : 0 < l) (hl2 : l ≤ 1 / 2) (hsum : ∑ i ∈ I, t i ≤ l) :
    1 / 2 * log (1 / l) * ∑ i ∈ I, t i *
        (C.filter fun x => t i ≤ u A X i x ∧ ∀ k ∈ I, b k = b i → X x k = false).card ≤
      ∑ x ∈ C, log (C.card / (C.filter fun y => pat X I b y = pat X I b x).card) := by
  obtain ⟨x0, _, hmax⟩ := exists_max_image C (fun x => (C.filter fun y => pat X I b y = pat X I b x).card) hC
  obtain ⟨z, hz⟩ : ∃ z, z = pat X I b x0 := ⟨_, rfl⟩
  simp only [← hz] at hmax
  refine ent_ge hC (pat X I b) z hmax hl hl2 ?_ ?_
  · obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (C.filter fun x => ¬ pat X I b x = z).card := ⟨_, rfl⟩
    rw [← hD]
    set E := I.filter fun i => b i ∉ z with hE
    set B : ℕ → Finset ι := fun i => C.filter fun x => t i ≤ u A X i x ∧ ∀ k ∈ E, k < i → X x k = false with hB
    -- each element
    have h1 : ∀ i ∈ I, t i * (C.filter fun x => t i ≤ u A X i x ∧ ∀ k ∈ I, b k = b i → X x k = false).card ≤
        t i * D + if b i ∉ z then (((B i).filter fun x => X x i = true).card : ℝ) else 0 := by
      intro i hi
      have hti := ht i hi
      by_cases hbi : b i ∈ z
      · rw [ite_eq_right (not_not.2 hbi), add_zero]
        refine mul_le_mul_of_nonneg_left ?_ hti
        rw [hD]
        exact_mod_cast card_le_card fun x hx => by
          obtain ⟨hx1, _, hx2⟩ := mem_filter.1 hx
          refine mem_filter.2 ⟨hx1, fun h => ?_⟩
          rw [← h] at hbi
          obtain ⟨k, hk, hk1, hk2⟩ := mem_pat.1 hbi
          rw [hx2 k hk hk2] at hk1; exact absurd hk1 (by simp)
      · rw [ite_eq_left hbi]
        have h2 : ((C.filter fun x => t i ≤ u A X i x ∧ ∀ k ∈ I, b k = b i → X x k = false).card : ℝ) ≤
            D + (B i).card := by
          rw [hD]
          have : (C.filter fun x => t i ≤ u A X i x ∧ ∀ k ∈ I, b k = b i → X x k = false) ⊆
              (C.filter fun x => ¬ pat X I b x = z) ∪ B i := by
            intro x hx
            obtain ⟨hx1, hx2, _⟩ := mem_filter.1 hx
            rw [mem_union]
            by_cases h : ∀ k ∈ E, k < i → X x k = false
            · exact Or.inr (mem_filter.2 ⟨hx1, hx2, h⟩)
            · push Not at h
              obtain ⟨k, hk, _, hk2⟩ := h
              obtain ⟨hk3, hk4⟩ := mem_filter.1 hk
              refine Or.inl (mem_filter.2 ⟨hx1, fun h => hk4 ?_⟩)
              rw [← h]; exact mem_pat.2 ⟨k, hk3, by simpa using hk2, rfl⟩
          exact_mod_cast (card_le_card this).trans (card_union_le _ _)
        have h3 : t i * (B i).card ≤ ((B i).filter fun x => X x i = true).card := by
          refine le_hits ((filter_subset _ _).trans hCA) (fun x hx y hy => ?_) fun x hx => (mem_filter.1 hx).2.1
          obtain ⟨hx1, hx2, hx3⟩ := mem_filter.1 hx
          have hy1 := (mem_filter.1 hy).2
          have e : cell A X i y = cell A X i x := by
            ext v; simp only [cell, mem_filter]
            refine and_congr_right fun _ => ⟨fun h j hj => (h j hj).trans (hy1 j hj), fun h j hj => (h j hj).trans (hy1 j hj).symm⟩
          refine mem_filter.2 ⟨hcl i hi x hx1 hy, ?_, fun k hk hki => ?_⟩
          · unfold u at hx2 ⊢; rw [e]; exact hx2
          · rw [hy1 k hki]; exact hx3 k hk hki
        nlinarith [mul_le_mul_of_nonneg_left h2 hti]
    -- the first hit is unique
    have h4 : ∑ i ∈ I, (if b i ∉ z then (((B i).filter fun x => X x i = true).card : ℝ) else 0) ≤ D := by
      rw [← sum_filter]
      have h5 : ∑ i ∈ E, ((B i).filter fun x => X x i = true).card ≤ D := by
        have e1 : ∀ i ∈ E, ((B i).filter fun x => X x i = true).card =
            ∑ x ∈ C, if (t i ≤ u A X i x ∧ ∀ k ∈ E, k < i → X x k = false) ∧ X x i = true then 1 else 0 := by
          intro i _
          rw [hB, filter_filter, card_filter]
        rw [sum_congr rfl e1, sum_comm, hD, card_filter]
        refine sum_le_sum fun x hx => ?_
        rw [← card_filter]
        split_ifs with h
        · refine Nat.le_zero.2 (card_eq_zero.2 (filter_eq_empty_iff.2 ?_))
          rintro i hi ⟨_, h6⟩
          obtain ⟨h7, h8⟩ := mem_filter.1 hi
          rw [← h] at h8
          exact h8 (mem_pat.2 ⟨i, h7, h6, rfl⟩)
        · refine card_le_one.2 fun i hi j hj => ?_
          obtain ⟨hi1, ⟨_, hi2⟩, hi3⟩ := mem_filter.1 hi
          obtain ⟨hj1, ⟨_, hj2⟩, hj3⟩ := mem_filter.1 hj
          rcases lt_trichotomy i j with h6 | h6 | h6
          · rw [hj2 i hi1 h6] at hi3; exact absurd hi3 (by simp)
          · exact h6
          · rw [hi2 j hj1 h6] at hj3; exact absurd hj3 (by simp)
      exact_mod_cast h5
    calc _ ≤ ∑ i ∈ I, (t i * D + if b i ∉ z then (((B i).filter fun x => X x i = true).card : ℝ) else 0) :=
          sum_le_sum h1
      _ = (∑ i ∈ I, t i) * D + ∑ i ∈ I, (if b i ∉ z then (((B i).filter fun x => X x i = true).card : ℝ) else 0) := by
          rw [sum_add_distrib, sum_mul]
      _ ≤ 2 * D := by
          have : (∑ i ∈ I, t i) * (D : ℝ) ≤ 1 * D :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          linarith
  · calc _ ≤ ∑ i ∈ I, t i * C.card := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (filter_subset _ _)) (ht i hi)
      _ = (∑ i ∈ I, t i) * C.card := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)

/-- all intervals: `g i` is the number of the interval of element `i` -/
theorem intervals {A : Finset ι} {X : ι → ℕ → Bool} (hA : A.Nonempty) {n R : ℕ} (S : Finset ℕ)
    (hS : ∀ i ∈ S, i < n) (g : ℕ → ℕ) (hg : Monotone g) (hR : ∀ i ∈ S, g i < R) (b : ℕ → β) (t : ℕ → ℝ)
    (ht : ∀ i ∈ S, 0 ≤ t i) {l : ℝ} (hl : 0 < l) (hl2 : l ≤ 1 / 2)
    (hsum : ∀ k < R, ∑ i ∈ S.filter (fun i => g i = k), t i ≤ l) :
    1 / 2 * log (1 / l) * ∑ i ∈ S, t i *
        (A.filter fun x => t i ≤ u A X i x ∧ ∀ k ∈ S, g k = g i → b k = b i → X x k = false).card ≤
      A.card * log (A.image (pat X S fun i => (g i, b i))).card := by
  set H : ℕ → ι → Finset ℕ := fun k x => (range n).filter fun j => g j < k ∧ X x j = true with hH
  set o : ℕ → ι → Finset β := fun k x => pat X (S.filter fun i => g i = k) b x with ho
  have hHe : ∀ {k : ℕ} {v w : ι}, H k v = H k w ↔ ∀ j < n, g j < k → X v j = X w j := by
    intro k v w
    constructor
    · intro h j hj hjk
      have := Finset.ext_iff.1 h j
      simp only [hH, mem_filter, mem_range, hj, hjk, true_and] at this
      exact Bool.eq_iff_iff.2 this
    · intro h
      ext j; simp only [hH, mem_filter, mem_range]
      exact ⟨fun h1 => ⟨h1.1, h1.2.1, by rw [← h j h1.1 h1.2.1]; exact h1.2.2⟩,
        fun h1 => ⟨h1.1, h1.2.1, by rw [h j h1.1 h1.2.1]; exact h1.2.2⟩⟩
  have P : Proc A H o R := by
    refine ⟨?_, ?_, ?_⟩
    · intro v _ w _; rw [hHe]; intro j _ h; omega
    · intro k _ v _ w _ h
      rw [hHe] at h ⊢; exact fun j hj hjk => h j hj (by omega)
    · intro k _ v _ w _ h
      rw [hHe] at h
      ext c; simp only [ho, mem_pat, mem_filter]
      constructor <;> rintro ⟨i, ⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨i, ⟨h1, h2⟩, ?_, h4⟩
      · rw [← h i (hS i h1) (by omega)]; exact h3
      · rw [h i (hS i h1) (by omega)]; exact h3
  have h0 : (0 : ℝ) < (A.image (pat X S fun i => (g i, b i))).card := by
    exact_mod_cast (hA.image _).card_pos
  have key := P.entropy_le hA (pat X S fun i => (g i, b i)) (by
    intro v _ w _ hvw k _
    have : ∀ y : ι, ∀ c, c ∈ o k y ↔ (k, c) ∈ pat X S (fun i => (g i, b i)) y := by
      intro y c
      simp only [ho, mem_pat, mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩, h3, h4⟩; exact ⟨i, h1, h3, h2, h4⟩
      · rintro ⟨i, h1, h3, h2, h4⟩; exact ⟨i, ⟨h1, h2⟩, h3, h4⟩
    ext c; rw [this, this, hvw]) (fun _ => ((A.image (pat X S fun i => (g i, b i))).card : ℝ))
    (fun _ _ => h0) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ h0.ne'])
  rw [sum_const, nsmul_eq_mul] at key
  refine le_trans ?_ key
  rw [← sum_fiberwise_of_maps_to (s := S) (t := range R) (g := g) (fun i hi => mem_range.2 (hR i hi)), mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← sum_fiberwise_of_maps_to (s := A) (t := A.image (H k)) (g := H k) (fun x hx => mem_image_of_mem _ hx)]
  have e1 : ∀ i ∈ S.filter (fun i => g i = k),
      t i * ((A.filter fun x => t i ≤ u A X i x ∧ ∀ k ∈ S, g k = g i → b k = b i → X x k = false).card : ℝ) =
      ∑ c ∈ A.image (H k), t i * (((A.filter fun x => H k x = c).filter
        fun x => t i ≤ u A X i x ∧ ∀ j ∈ S.filter (fun i => g i = k), b j = b i → X x j = false).card : ℝ) := by
    intro i hi
    have hi2 := (mem_filter.1 hi).2
    rw [← mul_sum]
    congr 1
    rw [card_eq_sum_card_fiberwise (f := H k) (t := A.image (H k)) (fun x hx => by
      exact mem_coe.2 (mem_image_of_mem _ (mem_filter.1 (mem_coe.1 hx)).1))]
    push_cast
    refine sum_congr rfl fun c _ => ?_
    congr 2
    ext x; simp only [mem_filter, hi2]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h2, fun j hj => h3 j hj.1 hj.2⟩
    · rintro ⟨⟨h1, h4⟩, h2, h3⟩; exact ⟨⟨h1, h2, fun j hj hj2 => h3 j ⟨hj, hj2⟩⟩, h4⟩
  rw [sum_congr rfl e1, sum_comm, mul_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hc
  have h5 := interval (A := A) (C := A.filter fun x => H k x = H k x0) (X := X) (filter_subset _ _)
    ⟨x0, mem_filter.2 ⟨hx0, rfl⟩⟩ (S.filter fun i => g i = k) (by
      intro i hi x hx y hy
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨hy1, ?_⟩
      rw [← hx2, hHe]
      intro j _ hjk
      refine hy2 j ?_
      by_contra h
      have := hg (not_lt.1 h)
      have := (mem_filter.1 hi).2
      omega) b t (fun i hi => ht i (mem_filter.1 hi).1) hl hl2 (hsum k (mem_range.1 hk))
  refine h5.trans (le_of_eq (sum_congr rfl fun x hx => ?_))
  have hx2 := (mem_filter.1 hx).2
  have e2 : cls A (H k) x = A.filter fun x => H k x = H k x0 := by unfold cls; rw [hx2]
  have e3 : ans A (H k) (o k) x = (A.filter fun x => H k x = H k x0).filter
      fun y => pat X (S.filter fun i => g i = k) b y = pat X (S.filter fun i => g i = k) b x := by
    unfold ans; rw [filter_filter, hx2]
  rw [e2, e3]

end UCL
