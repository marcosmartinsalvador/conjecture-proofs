import conjectures.queue_by_stack.R9b

/-!
# Estimate (9), part c: the cells of a list, and summing over lists

For a finite set `S` of points (a list of `P`) on which the fibres of `F` are intervals in
the order of `Y`, the cell of `x` is indexed by the number of points of `S` before `x` in
other cells (the rank of the first point of its cell). Cells are indexed by
`Fin (|S| + 1)`; most are empty, which `Lemma7` allows.
-/

namespace QueueByStack.Analysis

open Finset

namespace R9c

variable {m : ℕ}

/-- The list of `x` for the labelling `W`. -/
def fib {ι : Type} [DecidableEq ι] (W : Pt m → ι) (x : Pt m) : Finset (Pt m) :=
  univ.filter fun y => W y = W x

theorem mem_fib {ι : Type} [DecidableEq ι] (W : Pt m → ι) (x y : Pt m) :
    y ∈ fib W x ↔ W y = W x := by simp [fib]

theorem fib_eq {ι : Type} [DecidableEq ι] (W : Pt m → ι) {x y : Pt m} (h : W y = W x) :
    fib W y = fib W x := by
  ext z; simp [fib, h]

theorem lrank_eq {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι) (x : Pt m) :
    lrank Y W x = R9b.rk Y (fib W x) x := by
  unfold lrank R9b.rk fib
  rw [filter_filter]

/-- Fibres of `F` are intervals of `S` in the order of `Y`. -/
def IntervalOn {γ : Type} (Y : Pt m → ℕ) (F : Pt m → γ) (S : Finset (Pt m)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, F x = F z → Y x ≤ Y y → Y y ≤ Y z → F y = F x

variable {γ : Type} [DecidableEq γ]

/-- The cell of `x` in `S`. -/
def cl (Y : Pt m → ℕ) (F : Pt m → γ) (S : Finset (Pt m)) (x : Pt m) : Fin (S.card + 1) :=
  ⟨(S.filter fun z => Y z < Y x ∧ F z ≠ F x).card,
    Nat.lt_succ_of_le (card_le_card (filter_subset _ _))⟩

theorem cl_sub (Y : Pt m → ℕ) (F : Pt m → γ) {S : Finset (Pt m)} (hS : IntervalOn Y F S)
    {x y : Pt m} (hx : x ∈ S) (hy : y ∈ S) (hxy : Y x ≤ Y y) :
    (S.filter fun z => Y z < Y x ∧ F z ≠ F x) ⊆ (S.filter fun z => Y z < Y y ∧ F z ≠ F y) := by
  intro z hz
  simp only [mem_filter] at hz ⊢
  refine ⟨hz.1, lt_of_lt_of_le hz.2.1 hxy, fun h => hz.2.2 ?_⟩
  exact (hS z hz.1 x hx y hy h hz.2.1.le hxy).symm

theorem cl_mono (Y : Pt m → ℕ) (F : Pt m → γ) {S : Finset (Pt m)} (hS : IntervalOn Y F S) :
    R9b.CellMono Y S (cl Y F S) := by
  intro x hx y hy hxy
  exact Fin.le_def.2 (card_le_card (cl_sub Y F hS hx hy hxy))

theorem cl_eq_of_F (Y : Pt m → ℕ) (F : Pt m → γ) {S : Finset (Pt m)} (hS : IntervalOn Y F S)
    {x y : Pt m} (hx : x ∈ S) (hy : y ∈ S) (hF : F x = F y) : cl Y F S x = cl Y F S y := by
  have key : ∀ x y, x ∈ S → y ∈ S → F x = F y → Y x ≤ Y y →
      cl Y F S x = cl Y F S y := by
    intro x y hx hy hF hxy
    refine Fin.ext (le_antisymm (card_le_card (cl_sub Y F hS hx hy hxy)) ?_)
    refine card_le_card fun z hz => ?_
    simp only [mem_filter] at hz ⊢
    refine ⟨hz.1, ?_, by rw [hF]; exact hz.2.2⟩
    by_contra h
    push_neg at h
    exact hz.2.2 ((hS x hx z hz.1 y hy hF h hz.2.1.le).trans hF)
  rcases le_total (Y x) (Y y) with h | h
  · exact key x y hx hy hF h
  · exact (key y x hy hx hF.symm h).symm

theorem F_eq_of_cl (Y : Pt m → ℕ) (hY : Function.Injective Y) (F : Pt m → γ)
    {S : Finset (Pt m)} (hS : IntervalOn Y F S) {x y : Pt m} (hx : x ∈ S) (hy : y ∈ S)
    (h : cl Y F S x = cl Y F S y) : F x = F y := by
  have key : ∀ x y, x ∈ S → y ∈ S → F x ≠ F y → Y x < Y y → cl Y F S x ≠ cl Y F S y := by
    intro x y hx hy hF hxy he
    have h1 := Fin.val_eq_of_eq he
    have : (S.filter fun z => Y z < Y x ∧ F z ≠ F x).card <
        (S.filter fun z => Y z < Y y ∧ F z ≠ F y).card := by
      refine card_lt_card ⟨cl_sub Y F hS hx hy hxy.le, fun hs => ?_⟩
      have := hs (mem_filter.2 ⟨hx, hxy, hF⟩)
      simp at this
    simp only [cl] at h1
    omega
  by_contra hF
  have hne : Y x ≠ Y y := fun he => hF (by rw [hY he])
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact key x y hx hy hF hl h
  · exact key y x hy hx (Ne.symm hF) hl h.symm

/-- The value of `g` on a cell (`0` on an empty cell). -/
noncomputable def cellVal (Y : Pt m → ℕ) (F : Pt m → γ) (S : Finset (Pt m)) (g : Pt m → ℂ)
    (j : Fin (S.card + 1)) : ℂ :=
  by classical exact if h : ∃ x ∈ S, cl Y F S x = j then g h.choose else 0

theorem cellVal_spec (Y : Pt m → ℕ) (hY : Function.Injective Y) (F : Pt m → γ)
    {S : Finset (Pt m)} (hS : IntervalOn Y F S) (g : Pt m → ℂ)
    (hg : ∀ x y, F x = F y → g x = g y) : ∀ x ∈ S, g x = cellVal Y F S g (cl Y F S x) := by
  intro x hx
  classical
  unfold cellVal
  have h : ∃ y ∈ S, cl Y F S y = cl Y F S x := ⟨x, hx, rfl⟩
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  exact hg _ _ (F_eq_of_cl Y hY F hS hx h1 h2.symm)

theorem cellVal_norm (Y : Pt m → ℕ) (F : Pt m → γ) (S : Finset (Pt m)) (g : Pt m → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) (j : Fin (S.card + 1)) : ‖cellVal Y F S g j‖ ≤ 1 := by
  classical
  unfold cellVal
  split_ifs
  · exact hg _
  · simp

/-- Relative sizes of the cells of `S` inside `T`. -/
noncomputable def wts (Y : Pt m → ℕ) (F : Pt m → γ) (S T : Finset (Pt m))
    (j : Fin (S.card + 1)) : ℝ :=
  ((T.filter fun y => cl Y F S y = j).card : ℝ) / T.card

theorem wts_nonneg (Y : Pt m → ℕ) (F : Pt m → γ) (S T : Finset (Pt m)) (j) :
    0 ≤ wts Y F S T j := by unfold wts; positivity

theorem wts_sum (Y : Pt m → ℕ) (F : Pt m → γ) (S T : Finset (Pt m)) (hT : T.Nonempty) :
    ∑ j, wts Y F S T j = 1 := by
  unfold wts
  rw [← sum_div]
  have : (T.card : ℝ) = ∑ j, ((T.filter fun y => cl Y F S y = j).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := cl Y F S) (t := univ) (fun _ _ => mem_coe.2
      (mem_univ _))]
    push_cast; rfl
  rw [← this, div_self (by exact_mod_cast hT.card_pos.ne')]

/-- Merging the classes of `F` into coarser cells does not increase the `ℓ¹` sum. -/
theorem coarsen {N : ℕ} (S : Finset (Pt m)) (g : Pt m → Fin N) (F : Pt m → γ)
    (w : Pt m → ℝ) (hg : ∀ x ∈ S, ∀ y ∈ S, F x = F y → g x = g y) :
    ∑ j, |∑ x ∈ S.filter (fun x => g x = j), w x| ≤
      ∑ φ ∈ univ.image F, |∑ x ∈ S.filter (fun x => F x = φ), w x| := by
  have h1 : ∀ j, ∑ x ∈ S.filter (fun x => g x = j), w x =
      ∑ φ ∈ univ.image F, ∑ x ∈ (S.filter fun x => F x = φ).filter (fun x => g x = j), w x := by
    intro j
    rw [← sum_fiberwise_of_maps_to (s := S.filter (fun x => g x = j)) (t := univ.image F)
      (g := F) (fun x _ => mem_image_of_mem F (mem_univ x))]
    refine sum_congr rfl fun φ _ => ?_
    rw [filter_filter, filter_filter]
    exact sum_congr (by ext x; simp [and_comm]) fun _ _ => rfl
  calc _ ≤ ∑ j, ∑ φ ∈ univ.image F,
        |∑ x ∈ (S.filter fun x => F x = φ).filter (fun x => g x = j), w x| := by
        refine sum_le_sum fun j _ => ?_
        rw [h1 j]; exact abs_sum_le_sum_abs _ _
    _ = ∑ φ ∈ univ.image F, ∑ j,
        |∑ x ∈ (S.filter fun x => F x = φ).filter (fun x => g x = j), w x| := sum_comm
    _ = _ := by
        refine sum_congr rfl fun φ _ => ?_
        rcases (S.filter fun x => F x = φ).eq_empty_or_nonempty with he | ⟨x1, hx1⟩
        · simp [he]
        · rw [sum_eq_single (g x1)]
          · congr 2
            refine filter_true_of_mem fun x hx => ?_
            have hx' := mem_filter.1 hx; have hx1' := mem_filter.1 hx1
            exact hg x hx'.1 x1 hx1'.1 (hx'.2.trans hx1'.2.symm)
          · intro j _ hj
            rw [filter_false_of_mem, sum_empty, abs_zero]
            intro x hx he
            have hx' := mem_filter.1 hx; have hx1' := mem_filter.1 hx1
            exact hj (he ▸ hg x hx'.1 x1 hx1'.1 (hx'.2.trans hx1'.2.symm))
          · intro h; exact absurd (mem_univ _) h

/-- Summing a quantity over the points equals summing its list averages. -/
theorem sum_by_fibres {ι : Type} [DecidableEq ι] (W : Pt m → ι) (h G : Pt m → ℂ)
    (hG : ∀ x0, ∑ x ∈ fib W x0, h x = ((fib W x0).card : ℂ) * G x0) :
    ∑ x, h x = ∑ x0, G x0 := by
  have hc : ∀ x, ((fib W x).card : ℂ) ≠ 0 := fun x => by
    exact_mod_cast (card_pos.2 ⟨x, (mem_fib W x x).2 rfl⟩).ne'
  have e1 : ∀ x0, G x0 = ∑ x, if W x = W x0 then h x / ((fib W x).card : ℂ) else 0 := by
    intro x0
    rw [← sum_filter]
    have : ∀ x ∈ univ.filter (fun x => W x = W x0), h x / ((fib W x).card : ℂ) =
        h x / ((fib W x0).card : ℂ) := by
      intro x hx; rw [fib_eq W (mem_filter.1 hx).2]
    rw [sum_congr rfl this, ← sum_div]
    change G x0 = (∑ x ∈ fib W x0, h x) / _
    rw [hG x0, mul_div_cancel_left₀ _ (hc x0)]
  simp only [e1]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have : ∀ x0, (if W x = W x0 then h x / ((fib W x).card : ℂ) else 0) =
      if W x0 = W x then h x / ((fib W x).card : ℂ) else 0 := by
    intro x0; by_cases e : W x = W x0
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg (Ne.symm e)]
  rw [sum_congr rfl fun x0 _ => this x0, ← sum_filter, sum_const, nsmul_eq_mul]
  change h x = ((fib W x).card : ℂ) * _
  rw [mul_div_cancel₀ _ (hc x)]

/-- The pairing of `v` with `J_W u`, pointwise, as a sum over the list of `x`. -/
theorem vJ_eq {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι) (u v : Pt m → ℂ)
    (x : Pt m) : (starRingEnd ℂ) (v x) * J Y W u x =
      ∑ y ∈ fib W x, (starRingEnd ℂ) (v x) *
        ((kappa ((R9b.rk Y (fib W x) x : ℤ) - (R9b.rk Y (fib W x) y : ℤ)) : ℝ) : ℂ) * u y := by
  unfold J
  rw [mul_sum, fib, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rw [lrank_eq, lrank_eq, fib_eq W h]; simp only [fib]; ring
  · simp

end R9c

end QueueByStack.Analysis
