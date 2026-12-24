import Mathlib.Algebra.Order.Chebyshev
import conjectures.union_closed_bounded_vc.LMass

/-! Weights `w` for which `∑ cc² ` is as large as possible, and what happens when one cell is taken out. -/

namespace UCL.Loss
open Finset Real

variable {ι : Type} [Fintype ι] {X : ι → ℕ → Bool} {w : ι → ℝ} {i j k t n : ℕ} {x y z : ι}

/-- the weights inside the cell of `x` at time `t` -/
noncomputable def ins (X : ι → ℕ → Bool) (w : ι → ℝ) (t : ℕ) (x : ι) : ι → ℝ :=
  open Classical in fun y => if y ∈ cl X t x then w y else 0

/-- the weights outside -/
noncomputable def out (X : ι → ℕ → Bool) (w : ι → ℝ) (t : ℕ) (x : ι) : ι → ℝ :=
  open Classical in fun y => if y ∈ cl X t x then 0 else w y

lemma ins_nonneg (hw : ∀ x, 0 ≤ w x) (y : ι) : 0 ≤ ins X w t x y := by
  unfold ins; split_ifs; exacts [hw _, le_rfl]

lemma out_nonneg (hw : ∀ x, 0 ≤ w x) (y : ι) : 0 ≤ out X w t x y := by
  unfold out; split_ifs; exacts [le_rfl, hw _]

lemma ins_add_out (y : ι) : ins X w t x y + out X w t x y = w y := by
  unfold ins out; split_ifs <;> simp

lemma sum_ins : ∑ y, ins X w t x y = ms X w t x := by
  classical
  unfold ins ms
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext y; simp

lemma sum_out : ∑ y, out X w t x y = ∑ y, w y - ms X w t x := by
  rw [← sum_ins (t := t) (x := x), eq_sub_iff_add_eq, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by rw [add_comm, ins_add_out]

/-- a cell later than `t` is inside or outside -/
lemma cl_sub_or (h : t ≤ i) (x y : ι) :
    (cl X i y ⊆ cl X t x) ∨ (∀ z ∈ cl X i y, z ∉ cl X t x) := by
  by_cases hy : y ∈ cl X t x
  · left; rw [← cl_congr hy]; exact cl_anti h
  · right
    intro z hz hz'
    apply hy
    rw [← cl_congr hz']
    exact mem_cl_symm (cl_anti h hz)

lemma ms_ins_in (h : t ≤ i) (hy : y ∈ cl X t x) : ms X (ins X w t x) i y = ms X w i y := by
  refine sum_congr rfl fun z hz => ?_
  have : z ∈ cl X t x := by rw [← cl_congr hy]; exact cl_anti h hz
  simp [ins, this]

lemma ms_out_out (h : t ≤ i) (hy : y ∉ cl X t x) : ms X (out X w t x) i y = ms X w i y := by
  refine sum_congr rfl fun z hz => ?_
  have : z ∉ cl X t x := by
    rcases cl_sub_or (X := X) h x y with h1 | h1
    · exact absurd (h1 self_cl) hy
    · exact h1 z hz
  simp [out, this]

lemma s_ins (h : t ≤ i) (hy : y ∈ cl X t x) : s X (ins X w t x) i y = s X w i y := by
  unfold s; rw [ms_ins_in h hy, ms_ins_in (h.trans (Nat.le_succ i)) hy]

lemma s_out (h : t ≤ i) (hy : y ∉ cl X t x) : s X (out X w t x) i y = s X w i y := by
  unfold s; rw [ms_out_out h hy, ms_out_out (h.trans (Nat.le_succ i)) hy]

/-- after `t` the averages inside and outside add up -/
lemma cc_split (h : t ≤ i) : cc X w i = cc X (ins X w t x) i + cc X (out X w t x) i := by
  unfold cc
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ cl X t x
  · rw [s_ins h hy]; simp [ins, out, hy]
  · rw [s_out h hy]; simp [ins, out, hy]

lemma cc_ins (h : t ≤ i) : cc X (ins X w t x) i = ∑ y ∈ cl X t x, w y * s X w i y := by
  classical
  unfold cc
  rw [← sum_subset (subset_univ (cl X t x))]
  · refine sum_congr rfl fun y hy => ?_
    rw [s_ins h hy]; simp [ins, hy]
  · intro y _ hy; simp [ins, hy]

lemma ms_out_of_le (h : i ≤ t) (hy : y ∈ cl X i x) :
    ms X (out X w t x) i y = ms X w i y - ms X w t x := by
  classical
  rw [ms_congr hy, ms_congr hy, eq_sub_iff_add_eq]
  unfold ms
  rw [← sum_sdiff (cl_anti (x := x) (X := X) h)]
  rw [← sum_sdiff (f := w) (cl_anti (x := x) (X := X) h)]
  congr 1
  have : ∑ z ∈ cl X t x, out X w t x z = 0 := sum_eq_zero fun z hz => by simp [out, hz]
  rw [this, add_zero]
  exact sum_congr rfl fun z hz => by simp [out, (mem_sdiff.1 hz).2]

lemma ms_out_of_disj (h : i ≤ t) (hy : y ∉ cl X i x) : ms X (out X w t x) i y = ms X w i y := by
  refine sum_congr rfl fun z hz => ?_
  have : z ∉ cl X t x := by
    intro hz'
    apply hy
    rw [← cl_congr (cl_anti h hz')]; exact mem_cl_symm hz
  simp [out, this]

/-- before `t` the average drops by at most the mass times the cost -/
lemma cc_drop (hw : ∀ x, 0 ≤ w x) (h : i < t) :
    cc X w i - cc X (out X w t x) i ≤ ms X w t x * D X w i x := by
  classical
  have hw' := out_nonneg (X := X) (t := t) (x := x) hw
  have e : ∀ v : ι → ℝ, cc X v i = ∑ y ∈ univ \ cl X i x, v y * s X v i y +
      ∑ y ∈ cl X i x, v y * s X v i y := fun v => (sum_sdiff (subset_univ _)).symm
  have e1 : ∑ y ∈ univ \ cl X i x, out X w t x y * s X (out X w t x) i y =
      ∑ y ∈ univ \ cl X i x, w y * s X w i y := by
    refine sum_congr rfl fun y hy => ?_
    have hy := (mem_sdiff.1 hy).2
    have h1 : y ∉ cl X t x := fun h' => hy (cl_anti h.le h')
    have h2 : y ∉ cl X (i + 1) x := fun h' => hy (cl_anti (Nat.le_succ i) h')
    unfold s
    rw [ms_out_of_disj h.le hy, ms_out_of_disj h h2]; simp [out, h1]
  rw [e w, e (out X w t x), e1, sum_s hw, sum_s hw', ms_out_of_le h.le self_cl,
    ms_out_of_le h self_cl, sub_sub_sub_cancel_right]
  have := gg_drop (a := ms X w (i + 1) x) (b := ms X w i x - ms X w (i + 1) x) (p := ms X w t x)
    (sub_nonneg.2 (ms_anti hw (Nat.le_succ i))) (ms_nonneg hw) (ms_anti hw h)
  unfold D
  linarith

/-- the quantity to bound -/
noncomputable def KK (X : ι → ℕ → Bool) (n : ℕ) (w : ι → ℝ) : ℝ := ∑ i ∈ range n, cc X w i ^ 2

lemma cc_smul {r : ℝ} (hr : 0 ≤ r) : cc X (fun x => r * w x) i = r * cc X w i := by
  have hm : ∀ j y, ms X (fun x => r * w x) j y = r * ms X w j y := fun j y => by
    unfold ms; rw [mul_sum]
  unfold cc
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rcases eq_or_lt_of_le hr with rfl | hr
  · simp
  · unfold s; rw [hm, hm, ← mul_sub, sg_smul hr, mul_assoc]

lemma continuousOn_cc : ContinuousOn (fun w : ι → ℝ => cc X w i) {w | ∀ x, 0 ≤ w x} := by
  classical
  let p : ι → Finset ℕ := fun y => (range i).filter fun j => X y j = true
  have hp : ∀ y z, p y = p z ↔ y ∈ cl X i z := by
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
  let q : Finset ℕ → Bool → (ι → ℝ) → ℝ := fun c b w => ∑ y with p y = c ∧ X y i = b, w y
  have h : ∀ w ∈ {w : ι → ℝ | ∀ x, 0 ≤ w x},
      cc X w i = ∑ c ∈ univ.image p, gg (q c true w) (q c false w) := by
    intro w hw
    unfold cc
    rw [← sum_fiberwise_of_maps_to (t := univ.image p) (g := p)
      (fun y hy => mem_image_of_mem p hy)]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨z, -, rfl⟩ := mem_image.1 hc
    have e : univ.filter (fun y => p y = p z) = cl X i z := by
      ext y; rw [mem_filter, hp]; simp
    rw [e, sum_s hw]
    have e1 : q (p z) (X z i) w = ms X w (i + 1) z := by
      refine sum_congr ?_ fun _ _ => rfl
      ext y; rw [mem_filter, hp, mem_cl_succ]; simp
    have e2 : q (p z) (!X z i) w = ms X w i z - ms X w (i + 1) z := by
      rw [← e1, eq_sub_iff_add_eq]
      simp only [q, ms]
      rw [← sum_filter_add_sum_filter_not (cl X i z) (fun y => X y i = X z i), add_comm]
      congr 1
      · refine sum_congr ?_ fun _ _ => rfl
        ext y; rw [mem_filter, mem_filter, hp]
        simp
      · refine sum_congr ?_ fun _ _ => rfl
        ext y; rw [mem_filter, mem_filter, hp]
        cases X y i <;> cases X z i <;> simp
    rw [← e2, ← e1]
    cases X z i
    · exact gg_comm _ _
    · rfl
  refine ContinuousOn.congr (Continuous.continuousOn ?_) h
  refine continuous_finsetSum _ fun c _ => ?_
  exact continuous_gg.comp (Continuous.prodMk (continuous_finsetSum _ fun y _ => continuous_apply y)
    (continuous_finsetSum _ fun y _ => continuous_apply y))

/-- a law with the largest value -/
lemma exists_max [Nonempty ι] (X : ι → ℕ → Bool) (n : ℕ) : ∃ w : ι → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧
    ∀ v : ι → ℝ, (∀ x, 0 ≤ v x) → KK X n v ≤ KK X n w * (∑ x, v x) ^ 2 := by
  classical
  let T : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 1) ∩ {w | ∑ x, w x = 1}
  have hT : IsCompact T := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have hmem : ∀ v : ι → ℝ, (∀ x, 0 ≤ v x) → ∑ x, v x = 1 → v ∈ T := fun v hv h1 =>
    ⟨fun x _ => ⟨hv x, h1 ▸ single_le_sum (fun y _ => hv y) (mem_univ x)⟩, h1⟩
  obtain ⟨w, hw, hmax⟩ := hT.exists_isMaxOn
    ⟨fun x => if x = Classical.arbitrary ι then 1 else 0,
      hmem _ (fun x => by split_ifs <;> norm_num) (by simp)⟩
    (f := KK X n) (by
      unfold KK
      refine continuousOn_finsetSum _ fun i _ => ContinuousOn.pow ?_ 2
      exact continuousOn_cc.mono fun w hw x => (hw.1 x trivial).1)
  refine ⟨w, fun x => (hw.1 x trivial).1, hw.2, fun v hv => ?_⟩
  rcases eq_or_lt_of_le (sum_nonneg fun x (_ : x ∈ univ) => hv x) with h0 | h0
  · have : ∀ i, cc X v i = 0 := fun i => le_antisymm (h0 ▸ cc_le hv) (cc_nonneg hv)
    rw [← h0]; simp [KK, this]
  · set S := ∑ x, v x with hS
    have h1 : (fun x => S⁻¹ * v x) ∈ T :=
      hmem _ (fun x => mul_nonneg (inv_nonneg.2 h0.le) (hv x)) (by rw [← mul_sum, ← hS, inv_mul_cancel₀ h0.ne'])
    have h2 : KK X n (fun x => S⁻¹ * v x) ≤ KK X n w := hmax h1
    have h3 : KK X n (fun x => S⁻¹ * v x) = S⁻¹ ^ 2 * KK X n v := by
      unfold KK; rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [cc_smul (inv_nonneg.2 h0.le), mul_pow]
    rw [h3] at h2
    calc KK X n v = S⁻¹ ^ 2 * KK X n v * S ^ 2 := by field_simp
      _ ≤ _ := by gcongr

end UCL.Loss
