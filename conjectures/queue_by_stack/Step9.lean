import conjectures.queue_by_stack.Step3

/-!
# Section 4, shared layer 9: lists of a labelling as finite sequences

The list with label `w0` of a labelling `W` has
`listLen W w0` points; the point of rank `j` (in the order of `Y`) sits at position `j`.
`seqOf Y W g w0` is the sequence of values of `g` along that list, and
`J Y W g x = dH [0, N) (seqOf …) (lrank x)`. Several facts here are also in the finished
`Toolkit2.lean` (`lrank_lt_fibreCard`, `lrank_inj`, `J_eq_listVals`); importing it is allowed.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

variable {m : ℕ}

namespace Step9

open Step3

variable {ι : Type} [DecidableEq ι]

/-- Number of points with label `w0`. -/
def listLen (W : Pt m → ι) (w0 : ι) : ℕ := (univ.filter fun y => W y = w0).card

/-- The values of `g` along the list `w0`, indexed by position (zero off `[0, listLen)`). -/
def seqOf (Y : Pt m → ℕ) (W : Pt m → ι) (g : Pt m → ℂ) (w0 : ι) (j : ℤ) : ℂ :=
  ∑ y, if W y = w0 ∧ (lrank Y W y : ℤ) = j then g y else 0


private theorem lrank_lt_of_lt' (Y : Pt m → ℕ) (W : Pt m → ι) {x y : Pt m} (h : W x = W y)
    (hxy : Y x < Y y) : lrank Y W x < lrank Y W y := by
  unfold lrank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp [h, hxy], by simp⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hz.1.trans h, hz.2.trans hxy⟩

theorem fibreCard_eq_listLen (W : Pt m → ι) (x : Pt m) : fibreCard W x = listLen W (W x) := by
  rfl

theorem lrank_lt_listLen (Y : Pt m → ℕ) (W : Pt m → ι) (x : Pt m) :
    lrank Y W x < listLen W (W x) := by
  rw [← fibreCard_eq_listLen]
  unfold lrank fibreCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp, by simp⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.1

theorem lrank_lt_iff (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι) {x y : Pt m}
    (h : W x = W y) : lrank Y W x < lrank Y W y ↔ Y x < Y y := by
  constructor
  · intro hl
    rcases lt_trichotomy (Y x) (Y y) with h1 | h1 | h1
    · exact h1
    · rw [hY h1] at hl; exact absurd hl (lt_irrefl _)
    · exact absurd hl (lrank_lt_of_lt' Y W h.symm h1).not_gt
  · exact lrank_lt_of_lt' Y W h

theorem lrank_inj (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι) {x y : Pt m}
    (h : W x = W y) (hr : lrank Y W x = lrank Y W y) : x = y := by
  rcases lt_trichotomy (Y x) (Y y) with hl | he | hg
  · exact absurd hr (lrank_lt_of_lt' Y W h hl).ne
  · exact hY he
  · exact absurd hr (lrank_lt_of_lt' Y W h.symm hg).ne'

theorem exists_lrank (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι) (w0 : ι)
    (j : ℕ) (hj : j < listLen W w0) : ∃ y, W y = w0 ∧ lrank Y W y = j := by
  set S := univ.filter fun y => W y = w0
  have hsub : S.image (lrank Y W) ⊆ range (listLen W w0) := by
    intro k hk
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨y, hy, rfl⟩ := hk
    rw [Finset.mem_range, ← hy]
    exact lrank_lt_listLen Y W y
  have hinj : Set.InjOn (lrank Y W) S := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S] at ha hb
    exact lrank_inj Y hY W (ha.trans hb.symm) hab
  have hcard : (range (listLen W w0)).card ≤ (S.image (lrank Y W)).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    rfl
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hj' : j ∈ S.image (lrank Y W) := by rw [heq]; exact Finset.mem_range.2 hj
  simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
  exact hj'

theorem seqOf_lrank (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι)
    (g : Pt m → ℂ) (x : Pt m) : seqOf Y W g (W x) (lrank Y W x) = g x := by
  unfold seqOf
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    rw [ite_eq_right_iff]
    intro h
    exact absurd (lrank_inj Y hY W h.1 (by exact_mod_cast h.2)) hy
  · simp

theorem seqOf_eq_zero (Y : Pt m → ℕ) (W : Pt m → ι) (g : Pt m → ℂ) (w0 : ι) (j : ℤ)
    (hj : j < 0 ∨ (listLen W w0 : ℤ) ≤ j) : seqOf Y W g w0 j = 0 := by
  unfold seqOf
  apply Finset.sum_eq_zero
  intro y _
  rw [ite_eq_right_iff]
  rintro ⟨h1, h2⟩
  have hl := lrank_lt_listLen Y W y
  rw [h1] at hl
  rcases hj with hj | hj <;> omega

theorem seqOf_add (Y : Pt m → ℕ) (W : Pt m → ι) (g h : Pt m → ℂ) (w0 : ι) (j : ℤ) :
    seqOf Y W (fun x => g x + h x) w0 j = seqOf Y W g w0 j + seqOf Y W h w0 j := by
  unfold seqOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem seqOf_sub (Y : Pt m → ℕ) (W : Pt m → ι) (g h : Pt m → ℂ) (w0 : ι) (j : ℤ) :
    seqOf Y W (fun x => g x - h x) w0 j = seqOf Y W g w0 j - seqOf Y W h w0 j := by
  unfold seqOf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- Summing over a list is summing over its positions. -/
theorem sum_list {M : Type} [AddCommMonoid M] (Y : Pt m → ℕ) (hY : Function.Injective Y)
    (W : Pt m → ι) (w0 : ι) (φ : ℤ → M) :
    ∑ y ∈ univ.filter (fun y => W y = w0), φ (lrank Y W y : ℤ) =
      ∑ i ∈ Ico (0 : ℤ) (listLen W w0), φ i := by
  apply Finset.sum_nbij (fun y => (lrank Y W y : ℤ))
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hl := lrank_lt_listLen Y W y
    rw [hy] at hl
    simp only [Finset.mem_Ico]
    omega
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    exact lrank_inj Y hY W (ha.trans hb.symm) (by simpa using hab)
  · intro i hi
    simp only [Finset.coe_Ico, Set.mem_Ico] at hi
    obtain ⟨y, hy1, hy2⟩ := exists_lrank Y hY W w0 i.toNat (by omega)
    refine ⟨y, by simp [hy1], ?_⟩
    simp only [hy2]
    omega
  · intro y _
    rfl

/-- `dH` of a list sequence, as a sum over the points of the list (any `i ∈ ℤ`). -/
theorem dH_seqOf (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι) (g : Pt m → ℂ)
    (w0 : ι) (i : ℤ) :
    dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) i =
      ∑ y ∈ univ.filter (fun y => W y = w0), ((kappa (i - lrank Y W y) : ℝ) : ℂ) * g y := by
  unfold dH seqOf
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : W y = w0
  · simp only [hy, true_and, ite_true]
    have hl := lrank_lt_listLen Y W y
    rw [hy] at hl
    rw [Finset.sum_ite_eq]
    split_ifs with hh
    · rfl
    · exfalso; simp only [Finset.mem_Ico] at hh; omega
  · simp [hy]

theorem J_eq_dH (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι) (g : Pt m → ℂ)
    (x : Pt m) :
    J Y W g x = dH (Ico 0 (listLen W (W x) : ℤ)) (seqOf Y W g (W x)) (lrank Y W x) := by
  rw [dH_seqOf Y hY W g (W x), Finset.sum_filter]
  rfl

theorem sum_by_lists {M : Type} [AddCommMonoid M] (W : Pt m → ι) (F : Pt m → M) :
    ∑ x, F x = ∑ w0 ∈ univ.image W, ∑ x ∈ univ.filter (fun x => W x = w0), F x := by
  exact (Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem W (mem_univ x)) F).symm

theorem sum_listLen (W : Pt m → ι) : ∑ w0 ∈ univ.image W, (listLen W w0 : ℝ) = 2 ^ m := by
  have h := sum_by_lists W (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card] at h
  unfold listLen
  rw [← h]
  push_cast
  ring

/-- `∑_x ‖g x‖^p` list by list. -/
theorem sum_pow_seqOf (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι)
    (g : Pt m → ℂ) (w0 : ι) (p : ℕ) :
    ∑ i ∈ Ico (0 : ℤ) (listLen W w0), ‖seqOf Y W g w0 i‖ ^ p =
      ∑ y ∈ univ.filter (fun y => W y = w0), ‖g y‖ ^ p := by
  rw [← sum_list Y hY W w0 (fun i => ‖seqOf Y W g w0 i‖ ^ p)]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  rw [← hy, seqOf_lrank Y hY W g y]

/-- `‖J g‖²` list by list. -/
theorem sum_sq_J (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι) (g : Pt m → ℂ) :
    ∑ x, ‖J Y W g x‖ ^ 2 = ∑ w0 ∈ univ.image W,
      ∑ i ∈ Ico (0 : ℤ) (listLen W w0), ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) i‖ ^ 2 := by
  rw [sum_by_lists W]
  refine Finset.sum_congr rfl fun w0 _ => ?_
  rw [← sum_list Y hY W w0 (fun i => ‖dH (Ico 0 (listLen W w0 : ℤ)) (seqOf Y W g w0) i‖ ^ 2)]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  rw [J_eq_dH Y hY W g y, hy]

end Step9

end

end QueueByStack.Analysis
