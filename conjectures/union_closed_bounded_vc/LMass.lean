import Mathlib.Algebra.BigOperators.Field
import conjectures.union_closed_bounded_vc.LReal

/-! Weights on a finite set of answer sequences: cells, their masses, and the root shares `s`.
The sequences are `X x 0, X x 1, ...`; the cell of `x` at time `i` holds the `y` with the same first `i` answers. -/

namespace UCL.Loss
open Finset Real

variable {ι : Type} [Fintype ι] (X : ι → ℕ → Bool)

/-- the cell of `x` at time `i` -/
def cl (i : ℕ) (x : ι) : Finset ι := univ.filter fun y => ∀ j < i, X y j = X x j

/-- its mass under the weights `w` -/
noncomputable def ms (w : ι → ℝ) (i : ℕ) (x : ι) : ℝ := ∑ y ∈ cl X i x, w y

/-- root of the share of the rarer answer to question `i` in the cell of `x` -/
noncomputable def s (w : ι → ℝ) (i : ℕ) (x : ι) : ℝ :=
  sg (ms X w (i + 1) x) (ms X w i x - ms X w (i + 1) x)

/-- the cost of the answer that `x` gives to question `i` -/
noncomputable def D (w : ι → ℝ) (i : ℕ) (x : ι) : ℝ :=
  dd (ms X w (i + 1) x) (ms X w i x - ms X w (i + 1) x)

/-- the average root share -/
noncomputable def cc (w : ι → ℝ) (i : ℕ) : ℝ := ∑ x, w x * s X w i x

variable {X} {w : ι → ℝ} {i j k t : ℕ} {x y z : ι}

lemma mem_cl : y ∈ cl X i x ↔ ∀ j < i, X y j = X x j := by simp [cl]

lemma self_cl : x ∈ cl X i x := mem_cl.2 fun _ _ => rfl

lemma cl_congr (h : y ∈ cl X i x) : cl X i y = cl X i x := by
  ext z
  rw [mem_cl, mem_cl]
  exact ⟨fun h' j hj => (h' j hj).trans (mem_cl.1 h j hj),
    fun h' j hj => (h' j hj).trans (mem_cl.1 h j hj).symm⟩

lemma cl_anti (h : i ≤ j) : cl X j x ⊆ cl X i x := fun _ hy =>
  mem_cl.2 fun l hl => mem_cl.1 hy l (hl.trans_le h)

lemma mem_cl_symm (h : y ∈ cl X i x) : x ∈ cl X i y := mem_cl.2 fun j hj => (mem_cl.1 h j hj).symm

lemma mem_cl_succ : y ∈ cl X (i + 1) x ↔ y ∈ cl X i x ∧ X y i = X x i := by
  rw [mem_cl, mem_cl]
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
  · rintro ⟨h, h'⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
    exacts [h j h1, h']

lemma ms_congr (h : y ∈ cl X i x) : ms X w i y = ms X w i x := by unfold ms; rw [cl_congr h]

lemma s_congr (h : y ∈ cl X (i + 1) x) : s X w i y = s X w i x := by
  unfold s; rw [ms_congr h, ms_congr (cl_anti (Nat.le_succ i) h)]

lemma D_congr (h : y ∈ cl X (i + 1) x) : D X w i y = D X w i x := by
  unfold D; rw [ms_congr h, ms_congr (cl_anti (Nat.le_succ i) h)]

lemma ms_nonneg (hw : ∀ x, 0 ≤ w x) : 0 ≤ ms X w i x := sum_nonneg fun _ _ => hw _

lemma ms_pos (hw : ∀ x, 0 ≤ w x) (hx : 0 < w x) : 0 < ms X w i x :=
  hx.trans_le (single_le_sum (f := w) (fun _ _ => hw _) self_cl)

lemma ms_anti (hw : ∀ x, 0 ≤ w x) (h : i ≤ j) : ms X w j x ≤ ms X w i x :=
  sum_le_sum_of_subset_of_nonneg (cl_anti h) fun _ _ _ => hw _

lemma s_nonneg : 0 ≤ s X w i x := sg_nonneg _ _

lemma s_le_one (hw : ∀ x, 0 ≤ w x) : s X w i x ≤ 1 :=
  sg_le_one (ms_nonneg hw) (sub_nonneg.2 (ms_anti hw (Nat.le_succ i)))

lemma D_nonneg (hw : ∀ x, 0 ≤ w x) : 0 ≤ D X w i x :=
  dd_nonneg (sub_nonneg.2 (ms_anti hw (Nat.le_succ i)))

lemma cc_nonneg (hw : ∀ x, 0 ≤ w x) : 0 ≤ cc X w i :=
  sum_nonneg fun x _ => mul_nonneg (hw x) s_nonneg

lemma cc_le (hw : ∀ x, 0 ≤ w x) : cc X w i ≤ ∑ x, w x :=
  sum_le_sum fun x _ => mul_le_of_le_one_right (hw x) (s_le_one hw)

/-- the other half of a cell -/
lemma ms_other (h : y ∈ cl X i x) (h' : X y i ≠ X x i) :
    ms X w (i + 1) y = ms X w i x - ms X w (i + 1) x := by
  classical
  unfold ms
  rw [eq_sub_iff_add_eq, ← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext z
    rw [mem_union, mem_cl_succ, mem_cl_succ, cl_congr h]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      by_cases h1 : X z i = X x i
      · exact Or.inr ⟨hz, h1⟩
      · refine Or.inl ⟨hz, ?_⟩
        cases h2 : X z i <;> cases h3 : X y i <;> cases h4 : X x i <;> simp_all
  · rw [disjoint_left]
    intro z h1 h2
    exact h' ((mem_cl_succ.1 h1).2.symm.trans (mem_cl_succ.1 h2).2)

/-- a function of the answer to question `i` averages over the two halves -/
lemma sum_halves (F : ℝ → ℝ → ℝ) (x : ι) :
    ∑ y ∈ cl X i x, w y * F (ms X w (i + 1) y) (ms X w i y - ms X w (i + 1) y) =
      ms X w (i + 1) x * F (ms X w (i + 1) x) (ms X w i x - ms X w (i + 1) x) +
      (ms X w i x - ms X w (i + 1) x) * F (ms X w i x - ms X w (i + 1) x) (ms X w (i + 1) x) := by
  classical
  have e : (cl X i x).filter (fun y => X y i = X x i) = cl X (i + 1) x := by
    ext y; rw [mem_filter, mem_cl_succ]
  have hs : ∑ y ∈ (cl X i x).filter (fun y => ¬ X y i = X x i), w y =
      ms X w i x - ms X w (i + 1) x := by
    have := sum_filter_add_sum_filter_not (cl X i x) (fun y => X y i = X x i) w
    rw [e] at this
    unfold ms; linarith
  rw [← sum_filter_add_sum_filter_not (cl X i x) (fun y => X y i = X x i), e]
  congr 1
  · rw [ms, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    rw [ms_congr hy, ms_congr (cl_anti (Nat.le_succ i) hy), ms]
  · rw [← hs, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    rw [ms_other h1 h2, ms_congr h1, hs, sub_sub_cancel]

lemma sum_s (hw : ∀ x, 0 ≤ w x) (x : ι) :
    ∑ y ∈ cl X i x, w y * s X w i y = gg (ms X w (i + 1) x) (ms X w i x - ms X w (i + 1) x) := by
  unfold s
  rw [sum_halves sg, gg_eq (ms_nonneg hw) (sub_nonneg.2 (ms_anti hw (Nat.le_succ i))),
    sg_comm (ms X w i x - ms X w (i + 1) x)]
  ring

lemma sum_D (hw : ∀ x, 0 ≤ w x) (x : ι) :
    ∑ y ∈ cl X i x, w y * D X w i y ≤ ∑ y ∈ cl X i x, w y * (6 * s X w i y) := by
  have h : ∑ y ∈ cl X i x, w y * (6 * s X w i y) = 6 * ∑ y ∈ cl X i x, w y * s X w i y := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [h, sum_s hw]
  unfold D
  rw [sum_halves dd]
  exact dd_avg (ms_nonneg hw) (sub_nonneg.2 (ms_anti hw (Nat.le_succ i)))

lemma sum_D_sq (hw : ∀ x, 0 ≤ w x) (x : ι) :
    ∑ y ∈ cl X i x, w y * D X w i y ^ 2 ≤ ∑ y ∈ cl X i x, w y * 9 := by
  rw [← sum_mul]
  unfold D
  rw [sum_halves (fun a b => dd a b ^ 2)]
  refine (dd_sq_avg (ms_nonneg hw) (sub_nonneg.2 (ms_anti hw (Nat.le_succ i)))).trans (le_of_eq ?_)
  unfold ms; ring

/-- comparing sums cell by cell -/
lemma tower {f g h : ι → ℝ} (hf : ∀ x, 0 ≤ f x) (hc : ∀ x, ∀ y ∈ cl X k x, f y = f x)
    (hgh : ∀ x, ∑ y ∈ cl X k x, g y ≤ ∑ y ∈ cl X k x, h y) (htk : t ≤ k) (x : ι) :
    ∑ y ∈ cl X t x, f y * g y ≤ ∑ y ∈ cl X t x, f y * h y := by
  classical
  let p : ι → Finset ℕ := fun y => (range k).filter fun j => X y j = true
  have hp : ∀ y z, p y = p z ↔ y ∈ cl X k z := by
    intro y z
    rw [mem_cl]
    constructor
    · intro e j hj
      have : j ∈ p y ↔ j ∈ p z := by rw [e]
      simp only [p, mem_filter, mem_range, hj, true_and] at this
      exact Bool.eq_iff_iff.2 this
    · intro e
      ext j
      simp only [p, mem_filter, mem_range, and_congr_right_iff]
      intro hj; rw [e j hj]
  rw [← sum_fiberwise_of_maps_to (s := cl X t x) (t := (cl X t x).image p) (g := p)
      (fun y hy => mem_image_of_mem p hy) (fun y => f y * g y),
    ← sum_fiberwise_of_maps_to (s := cl X t x) (t := (cl X t x).image p) (g := p)
      (fun y hy => mem_image_of_mem p hy) (fun y => f y * h y)]
  refine sum_le_sum fun c hcc => ?_
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hcc
  have e : (cl X t x).filter (fun y => p y = p z) = cl X k z := by
    ext y
    rw [mem_filter, hp]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [← cl_congr hz]; exact cl_anti htk h
  have e2 : ∀ g : ι → ℝ, ∑ y ∈ cl X k z, f y * g y = f z * ∑ y ∈ cl X k z, g y := fun g => by
    rw [mul_sum]; exact sum_congr rfl fun y hy => by rw [hc z y hy]
  rw [e, e2, e2]
  exact mul_le_mul_of_nonneg_left (hgh z) (hf z)

end UCL.Loss
