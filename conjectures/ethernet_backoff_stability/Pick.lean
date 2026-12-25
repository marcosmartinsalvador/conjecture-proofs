import conjectures.ethernet_backoff_stability.Statement

/-! Means over independent picks. -/

namespace EthernetBackoff

variable {n : ℕ}

/-- mean of `f` over an independent pick -/
noncomputable def EP (w : Fin n → ℝ) (f : Finset (Fin n) → ℝ) : ℝ := ∑ S, pick w S * f S

theorem EP_add (w : Fin n → ℝ) (f g : Finset (Fin n) → ℝ) :
    EP w (fun S => f S + g S) = EP w f + EP w g := by
  simp only [EP, mul_add, Finset.sum_add_distrib]

theorem EP_sub (w : Fin n → ℝ) (f g : Finset (Fin n) → ℝ) :
    EP w (fun S => f S - g S) = EP w f - EP w g := by
  simp only [EP, mul_sub, Finset.sum_sub_distrib]

theorem EP_mul (w : Fin n → ℝ) (c : ℝ) (f : Finset (Fin n) → ℝ) :
    EP w (fun S => c * f S) = c * EP w f := by
  simp only [EP, Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring

theorem EP_sum {ι : Type*} (w : Fin n → ℝ) (s : Finset ι) (f : ι → Finset (Fin n) → ℝ) :
    EP w (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, EP w (f i) := by
  simp only [EP, Finset.mul_sum]; exact Finset.sum_comm

theorem pick_nonneg {w : Fin n → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (S : Finset (Fin n)) :
    0 ≤ pick w S := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact h0 i
  · linarith [h1 i]

theorem ne_zero_of_pick {w : Fin n → ℝ} {S : Finset (Fin n)} (h : pick w S ≠ 0) {i : Fin n}
    (hi : i ∈ S) : w i ≠ 0 := by
  have := Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
  simpa [hi] using this

theorem EP_mono {w : Fin n → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1)
    {f g : Finset (Fin n) → ℝ} (h : ∀ S, pick w S ≠ 0 → f S ≤ g S) : EP w f ≤ EP w g := by
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : pick w S = 0
  · simp [hS]
  · exact mul_le_mul_of_nonneg_left (h S hS) (pick_nonneg h0 h1 S)

/-- split the picks according to station `i` -/
theorem EP_split (w : Fin n → ℝ) (i : Fin n) (f : Finset (Fin n) → ℝ) :
    EP w f = ∑ T ∈ (Finset.univ.erase i).powerset,
      (∏ j ∈ Finset.univ.erase i, if j ∈ T then w j else 1 - w j) *
        ((1 - w i) * f T + w i * f (insert i T)) := by
  have hu : (Finset.univ : Finset (Finset (Fin n))) = (insert i (Finset.univ.erase i)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ i), Finset.powerset_univ]
  unfold EP
  rw [hu, Finset.sum_powerset_insert (Finset.notMem_erase i _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hiT : i ∉ T := fun h => by
    simpa using Finset.mem_powerset.1 hT h
  have e1 : pick w T = (1 - w i) * ∏ j ∈ Finset.univ.erase i, if j ∈ T then w j else 1 - w j := by
    unfold pick
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp [hiT]
  have e2 : pick w (insert i T) =
      w i * ∏ j ∈ Finset.univ.erase i, if j ∈ T then w j else 1 - w j := by
    unfold pick
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ i := Finset.ne_of_mem_erase hj
      simp [this]
  rw [e1, e2]; ring

/-- whether `i` is picked does not depend on the others -/
theorem EP_mem (w : Fin n → ℝ) (i : Fin n) (g : Finset (Fin n) → ℝ) :
    EP w (fun S => if i ∈ S then g (S.erase i) else 0) = w i * EP w (fun S => g (S.erase i)) := by
  rw [EP_split w i, EP_split w i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hiT : i ∉ T := fun h => by
    simpa using Finset.mem_powerset.1 hT h
  simp only [hiT, ite_false, Finset.mem_insert_self, ite_true, Finset.erase_insert hiT,
    Finset.erase_eq_of_notMem hiT]
  ring

theorem EP_one (w : Fin n → ℝ) : EP w (fun _ => 1) = 1 := by
  have := Finset.prod_add w (fun i => 1 - w i) Finset.univ
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at this
  refine Eq.trans ?_ this.symm
  unfold EP pick
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_one, Finset.prod_ite]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext; simp
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext; simp

theorem EP_const (w : Fin n → ℝ) (c : ℝ) : EP w (fun _ => c) = c := by
  have := EP_mul w c (fun _ => 1)
  simpa [EP_one] using this

theorem EP_ind (w : Fin n → ℝ) (i : Fin n) : EP w (fun S => if i ∈ S then 1 else 0) = w i := by
  have := EP_mem w i (fun _ => 1)
  simpa [EP_one] using this

theorem EP_card (w : Fin n → ℝ) : EP w (fun S => (S.card : ℝ)) = ∑ i, w i := by
  have : (fun S : Finset (Fin n) => (S.card : ℝ)) = fun S => ∑ i, if i ∈ S then (1 : ℝ) else 0 := by
    funext S; simp
  rw [this, EP_sum]
  exact Finset.sum_congr rfl fun i _ => EP_ind w i

end EthernetBackoff
