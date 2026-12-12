import conjectures.queue_by_stack.Bridge1
import conjectures.queue_by_stack.Prim3

/-!
# Calderón's estimate on step functions, part 1: the double sum as a sum over cells

For real `a`, `b`, `B` on the edges `e 0 ≤ … ≤ e N`:

`∑ₖ ∑ₗ a k · b l · (B k - B l) · log |e k - e l| = ∑ⱼ (B (j+1) - B j) · tcell e a b j`,

because `B k - B l = ∑ⱼ (B (j+1) - B j) ([l ≤ j < k] - [k ≤ j < l])`.

On a cell of positive width, `tcell e a b j = -tfun e a b x` for every `x` inside the cell
(by monotonicity `l ≤ j < k` iff `e l < x < e k`). Hence
`∑ⱼ cellWidth e j · (tcell e a b j)² ≤ ∫ (tfun e a b)²` (the open cells are disjoint).
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

/-- The value on the `j`-th cell of the piecewise constant function of Calderón's estimate. -/
def tcell {N : ℕ} (e a b : Fin (N + 1) → ℝ) (j : Fin N) : ℝ :=
  ∑ k : Fin (N + 1), ∑ l : Fin (N + 1), a k * b l * Real.log |e k - e l| *
    ((if l.val ≤ j.val ∧ j.val < k.val then (1 : ℝ) else 0) -
      (if k.val ≤ j.val ∧ j.val < l.val then 1 else 0))

namespace Bridge3

private theorem tele {N : ℕ} (B : Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    B m - B 0 = ∑ j : Fin N, (B j.succ - B j.castSucc) * (if j.val < m.val then 1 else 0) := by
  set B' : ℕ → ℝ := fun i => B ⟨min i N, by omega⟩ with hB'
  have h1 : ∀ j : Fin N, (B j.succ - B j.castSucc) * (if j.val < m.val then (1:ℝ) else 0) =
      (fun i : ℕ => (B' (i + 1) - B' i) * (if i ∈ Finset.range m.val then (1:ℝ) else 0)) j.val := by
    intro j
    have hs : j.succ = (⟨min (j.val + 1) N, by omega⟩ : Fin (N + 1)) := by
      ext; simp
    have hc : j.castSucc = (⟨min j.val N, by omega⟩ : Fin (N + 1)) := by
      ext; simp
    simp only [hB', Finset.mem_range]
    rw [hs, hc]
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (B' (i + 1) - B' i) * (if i ∈ Finset.range m.val then (1:ℝ) else 0)) N]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.range_subset_range.mpr (by omega)),
    Finset.sum_range_sub (fun i => B' i)]
  have hm : m = (⟨min m.val N, by omega⟩ : Fin (N + 1)) := by ext; simp; omega
  have h0 : (0 : Fin (N + 1)) = (⟨min 0 N, by omega⟩ : Fin (N + 1)) := by ext; simp
  simp only [hB']
  rw [← hm, ← h0]

private theorem key {N : ℕ} (B : Fin (N + 1) → ℝ) (k l : Fin (N + 1)) :
    B k - B l = ∑ j : Fin N, (B j.succ - B j.castSucc) *
      ((if l.val ≤ j.val ∧ j.val < k.val then 1 else 0) -
        (if k.val ≤ j.val ∧ j.val < l.val then 1 else 0)) := by
  have : B k - B l = (B k - B 0) - (B l - B 0) := by ring
  rw [this, tele B k, tele B l, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub]
  congr 1
  split_ifs <;> first | omega | norm_num

theorem sum_eq_sum_tcell {N : ℕ} (e a b B : Fin (N + 1) → ℝ) :
    ∑ k, ∑ l, a k * b l * ((B k - B l) * Real.log |e k - e l|) =
      ∑ j : Fin N, (B j.succ - B j.castSucc) * tcell e a b j := by
  calc ∑ k, ∑ l, a k * b l * ((B k - B l) * Real.log |e k - e l|)
      = ∑ k, ∑ l, ∑ j : Fin N, (B j.succ - B j.castSucc) * (a k * b l * Real.log |e k - e l| *
          ((if l.val ≤ j.val ∧ j.val < k.val then (1 : ℝ) else 0) -
            (if k.val ≤ j.val ∧ j.val < l.val then 1 else 0))) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [key B k l, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : Fin N, ∑ k, ∑ l, (B j.succ - B j.castSucc) * (a k * b l * Real.log |e k - e l| *
          ((if l.val ≤ j.val ∧ j.val < k.val then (1 : ℝ) else 0) -
            (if k.val ≤ j.val ∧ j.val < l.val then 1 else 0))) := by
        exact (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
        simp only [tcell, Finset.mul_sum]

private theorem le_iff_lt {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e) (j : Fin N) {x : ℝ}
    (hx : e j.castSucc < x ∧ x < e j.succ) (l : Fin (N + 1)) :
    (l.val ≤ j.val ↔ e l < x) ∧ (j.val < l.val ↔ x < e l) := by
  have h1 : l.val ≤ j.val → e l < x := fun h =>
    lt_of_le_of_lt (he (show l ≤ j.castSucc from Fin.le_def.mpr (by simpa using h))) hx.1
  have h2 : j.val < l.val → x < e l := fun h =>
    lt_of_lt_of_le hx.2 (he (show j.succ ≤ l from Fin.le_def.mpr (by simp; omega)))
  constructor
  · refine ⟨h1, fun h => ?_⟩
    by_contra h'
    exact absurd (h2 (by omega)) (not_lt.mpr h.le)
  · refine ⟨h2, fun h => ?_⟩
    by_contra h'
    exact absurd (h1 (by omega)) (not_lt.mpr h.le)

theorem tcell_eq_neg_tfun {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e)
    (a b : Fin (N + 1) → ℝ) (j : Fin N) {x : ℝ} (hx : e j.castSucc < x ∧ x < e j.succ) :
    tcell e a b j = -tfun e a b x := by
  have hl : ∀ l : Fin (N + 1), (l.val ≤ j.val ↔ e l < x) := fun l => (le_iff_lt e he j hx l).1
  have hr : ∀ l : Fin (N + 1), (j.val < l.val ↔ x < e l) := fun l => (le_iff_lt e he j hx l).2
  rw [eq_neg_iff_add_eq_zero]
  unfold tcell tfun
  simp only [hl, hr]
  rw [← Finset.sum_add_distrib]
  set G : Fin (N + 1) → Fin (N + 1) → ℝ := fun k l =>
    if e l < x ∧ x < e k then a k * b l * Real.log |e k - e l| else 0 with hG
  have hterm : ∀ k l : Fin (N + 1),
      a k * b l * Real.log |e k - e l| *
        ((if e l < x ∧ x < e k then (1 : ℝ) else 0) - (if e k < x ∧ x < e l then 1 else 0)) +
      (if e k < x ∧ x < e l then (a k * b l - a l * b k) * Real.log |e l - e k| else 0) =
      G k l - G l k := by
    intro k l
    simp only [hG]
    rw [abs_sub_comm (e l) (e k)]
    split_ifs <;> ring
  calc ∑ k, (∑ l, a k * b l * Real.log |e k - e l| *
        ((if e l < x ∧ x < e k then (1 : ℝ) else 0) - (if e k < x ∧ x < e l then 1 else 0)) +
      ∑ l, (if e k < x ∧ x < e l then (a k * b l - a l * b k) * Real.log |e l - e k| else 0))
      = ∑ k, ∑ l, (G k l - G l k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => hterm k l
    _ = 0 := by
        simp only [Finset.sum_sub_distrib]
        rw [Finset.sum_comm (f := fun l k => G k l)]
        ring

private theorem cell_integral {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e)
    (a b : Fin (N + 1) → ℝ) (j : Fin N) :
    ∫ x in Set.Ioo (e j.castSucc) (e j.succ), tfun e a b x ^ 2 =
      cellWidth e j * tcell e a b j ^ 2 := by
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    (g := fun _ => tcell e a b j ^ 2) (fun x hx => by
      simp only
      rw [tcell_eq_neg_tfun e he a b j ⟨hx.1, hx.2⟩, neg_sq]),
    MeasureTheory.setIntegral_const, Real.volume_real_Ioo,
    smul_eq_mul]
  exact congrArg (· * tcell e a b j ^ 2) (max_eq_left (Bridge1.cellWidth_nonneg he j))

theorem sum_width_tcell_sq_le {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e)
    (a b : Fin (N + 1) → ℝ) :
    ∑ j : Fin N, cellWidth e j * tcell e a b j ^ 2 ≤ ∫ x : ℝ, tfun e a b x ^ 2 := by
  have hint := Prim3.integrable_tfun_sq e a b
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun j : Fin N => Set.Ioo (e j.castSucc) (e j.succ))) := by
    have aux : ∀ i j : Fin N, i.val < j.val →
        Disjoint (Set.Ioo (e i.castSucc) (e i.succ)) (Set.Ioo (e j.castSucc) (e j.succ)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hx hx'
      have : e i.succ ≤ e j.castSucc := he (Fin.le_def.mpr (by simp; omega))
      linarith [hx.2, hx'.1]
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact aux i j h
    · exact (aux j i h).symm
  rw [← Finset.sum_congr rfl (fun j _ => cell_integral e he a b j),
    ← MeasureTheory.integral_iUnion_fintype (fun j => measurableSet_Ioo) hdisj
      (fun j => hint.integrableOn)]
  exact MeasureTheory.setIntegral_le_integral hint
    (Filter.Eventually.of_forall fun x => sq_nonneg _)

end Bridge3

end

end QueueByStack.Analysis
