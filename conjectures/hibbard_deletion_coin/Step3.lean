import conjectures.hibbard_deletion_coin.Taylor
import conjectures.hibbard_deletion_coin.Near2

/-! The main potential, and what one update does to it. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι]
variable {θ θ' C C' : ℝ} {A : Fin n → Finset (Fin M)} {s : ι → Walker} {out : ℤ → Bool}
  {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}

lemma Sm.abs (h : Sm θ C A s out B) : Sm θ C A s out fun A s => |B A s| where
  fresh j hj := by rw [abs_abs]; exact h.fresh j hj
  hop a b A' z hl := by rw [abs_abs]; exact h.hop a b A' z hl

lemma Bd.abs (h : Bd θ C A s out B) : Bd θ C A s out fun A s => |B A s| where
  fresh j hj := by rw [abs_abs]; exact h.fresh j hj
  hop a b A' z hl := by rw [abs_abs]; exact h.hop a b A' z hl

lemma Bd.add_one (hC : 0 ≤ C) (hθ : 0 ≤ θ) (h : Bd θ C A s out B) :
    Bd θ (1 + C) A s out fun A s => 1 + B A s :=
  (Bd.const hθ (by rw [abs_one])).add h

lemma T_const_add (o : Way) (a : ℝ) : T o (fun A s => a + B A s) A s = a + T o B A s := by
  rw [T_add o (fun _ _ => a) B, T_const]

/-- A small quantity to the third power, and more. -/
lemma Sm.cube (hC : 0 ≤ C) (hθ : 0 ≤ θ) (h : Sm θ C A s out B) :
    Sm (θ + θ + θ + θ + θ + θ) (C * (2 * C) * (2 * C) * (1 + 2 * C) * (1 + 2 * C) * (1 + 2 * C)) A s out
      fun A s => B A s ^ 3 * (1 + B A s) ^ 3 := by
  have hb := h.bd hC
  have h1 := hb.add_one (by positivity) hθ
  have h2 := ((((h.mul hC hb).mul (by positivity) hb).mul (by positivity) h1).mul
    (by positivity) h1).mul (by positivity) h1
  refine ⟨fun j hj => ?_, fun a b A' z hl => ?_⟩
  · refine le_trans (le_of_eq ?_) (h2.fresh j hj)
    congr 1; ring
  · refine le_trans (le_of_eq ?_) (h2.hop a b A' z hl)
    congr 1; ring

end

section
variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The mean later distance of the first two walkers. -/
noncomputable def Xn (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : ℝ :=
  Nx o r A (s 1).loc - Nx o r A (s 0).loc
/-- The mean later distance of the last two walkers. -/
noncomputable def Yn (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : ℝ :=
  Nx o r A (s 2).loc - Nx o r A (s 1).loc
/-- What the state changes in the later variance. -/
noncomputable def Wn (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) (i : Fin 3) :
    ℝ := Vx o r A (s i).loc - Pv n M o r

/-- **The main potential.** -/
noncomputable def Psi (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : ℝ :=
  GG (Xn o r A s) (Yn o r A s) + ∑ i, ew i (Xn o r A s) (Yn o r A s) * Wn o r A s i

lemma Tr.Xn_nonneg (hn : 2 ≤ n) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker}
    (h : Tr A s) : 0 ≤ Xn o r A s := by have := Nx_le hn o r h.ok h.l01; unfold Xn; linarith

lemma Tr.Yn_nonneg (hn : 2 ≤ n) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker}
    (h : Tr A s) : 0 ≤ Yn o r A s := by have := Nx_le hn o r h.ok h.l12; unfold Yn; linarith

/-- The size of all steps together. -/
noncomputable def pp (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker)
    (A' : Fin n → Finset (Fin M)) (s' : Fin 3 → Walker) : ℝ :=
  |dd o r A s 1 A' s' - dd o r A s 0 A' s'| + |dd o r A s 2 A' s' - dd o r A s 1 A' s'|

/-- The potential after one update, before the average. -/
lemma psi_le (hn : 2 ≤ n) (o : Way) (r : ℕ) {A A' : Fin n → Finset (Fin M)} {s s' : Fin 3 → Walker}
    (h : Tr A s) (h' : Tr A' s') :
    let X := Xn o (r + 1) A s
    let Y := Yn o (r + 1) A s
    let δ := fun i => dd o r A s i A' s'
    Psi o.sw r A' s' ≤ (GG X Y - (∑ i, ew i X Y) * Pv n M o r) +
      ((∑ i, (![-Gx X Y, Gx X Y - Gy X Y, Gy X Y] i * δ i + ew i X Y *
        (δ i ^ 2 + Vx o.sw r A' (s' i).loc))) +
      (mix X Y δ + (14 * (pp o r A s A' s' ^ 3 * (1 + pp o r A s A' s') ^ 3) +
        60 * (pp o r A s A' s' * ∑ i, |Wn o.sw r A' s' i|)))) := by
  intro X Y δ
  have hX : 0 ≤ X := h.Xn_nonneg hn o (r + 1)
  have hY : 0 ≤ Y := h.Yn_nonneg hn o (r + 1)
  have hX' := h'.Xn_nonneg hn o.sw r
  have hY' := h'.Yn_nonneg hn o.sw r
  have e1 : Xn o.sw r A' s' = X + (δ 1 - δ 0) := by
    simp only [X, δ, Xn, dd]; ring
  have e2 : Yn o.sw r A' s' = Y + (δ 2 - δ 1) := by
    simp only [Y, δ, Yn, dd]; ring
  rw [e1] at hX'
  rw [e2] at hY'
  have h1 := GG_step hX hY δ hX' hY'
  have h2 : ∑ i, ew i (Xn o.sw r A' s') (Yn o.sw r A' s') * Wn o.sw r A' s' i ≤
      ∑ i, ew i X Y * Wn o.sw r A' s' i + 60 * (pp o r A s A' s' * ∑ i, |Wn o.sw r A' s' i|) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h3 := ew_lip i hX hY hX' hY'
    rw [e1, e2]
    rw [add_sub_cancel_left, add_sub_cancel_left] at h3
    have h4 : (ew i (X + (δ 1 - δ 0)) (Y + (δ 2 - δ 1)) - ew i X Y) * Wn o.sw r A' s' i ≤
        60 * pp o r A s A' s' * |Wn o.sw r A' s' i| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    linarith
  have h5 : ∑ i, ew i X Y * Wn o.sw r A' s' i =
      ∑ i, ew i X Y * Vx o.sw r A' (s' i).loc - (∑ i, ew i X Y) * Pv n M o r := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold Wn; rw [Pv_sw]; ring
  have h6 : (∑ i, (![-Gx X Y, Gx X Y - Gy X Y, Gy X Y] i * δ i + ew i X Y *
      (δ i ^ 2 + Vx o.sw r A' (s' i).loc))) = (-Gx X Y * δ 0 + (Gx X Y - Gy X Y) * δ 1 + Gy X Y * δ 2) +
      (∑ i, ew i X Y * δ i ^ 2) + ∑ i, ew i X Y * Vx o.sw r A' (s' i).loc := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp; ring
  unfold Psi
  rw [h6]
  rw [h5] at h2
  rw [e1, e2] at h2 ⊢
  change _ ≤ _ + 14 * (pp o r A s A' s' ^ 3 * (1 + pp o r A s A' s') ^ 3) at h1
  linarith

lemma T_dd (hn : 2 ≤ n) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker}
    (h : Ok A s) (i : Fin 3) : T o (dd o r A s i) A s = 0 := by
  have h1 := T_Nx hn o r h i
  have h2 := T_add o (fun A' s' => Nx o.sw r A' (s' i).loc) (fun _ _ => -Nx o (r + 1) A (s i).loc) A s
  rw [T_const, h1] at h2
  simp only [← sub_eq_add_neg] at h2
  rw [sub_self] at h2
  exact h2

/-- The mean of the potential after one update. -/
lemma psi_T (hn : 2 ≤ n) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker}
    (h : Tr A s) :
    let X := Xn o (r + 1) A s
    let Y := Yn o (r + 1) A s
    T o (Psi o.sw r) A s ≤ Psi o (r + 1) A s - 2 * (Pv n M o (r + 1) - Pv n M o r) * lam X Y +
      (T o (fun A' s' => mix X Y fun i => dd o r A s i A' s') A s +
      T o (fun A' s' => 14 * (pp o r A s A' s' ^ 3 * (1 + pp o r A s A' s') ^ 3) +
        60 * (pp o r A s A' s' * ∑ i, |Wn o.sw r A' s' i|)) A s) := by
  intro X Y
  refine (T_class hn (tr_closed o) (fun A' s' h' => psi_le hn o r h h') h).trans ?_
  rw [T_const_add]
  rw [T_add o (fun A' s' => ∑ i, (![-Gx X Y, Gx X Y - Gy X Y, Gy X Y] i * dd o r A s i A' s' + ew i X Y *
      (dd o r A s i A' s' ^ 2 + Vx o.sw r A' (s' i).loc)))]
  rw [T_add o (fun A' s' => mix X Y fun i => dd o r A s i A' s')]
  have h1 : T o (fun A' s' => ∑ i, (![-Gx X Y, Gx X Y - Gy X Y, Gy X Y] i * dd o r A s i A' s' + ew i X Y *
      (dd o r A s i A' s' ^ 2 + Vx o.sw r A' (s' i).loc))) A s =
      ∑ i, ew i X Y * Vx o (r + 1) A (s i).loc := by
    rw [T_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [T_add o (fun A' s' => ![-Gx X Y, Gx X Y - Gy X Y, Gy X Y] i * dd o r A s i A' s'), T_mul, T_mul]
    rw [T_add o (fun A' s' => dd o r A s i A' s' ^ 2)]
    have h2 := T_step_sq hn o r h.ok i
    change T o (fun A' s' => dd o r A s i A' s' ^ 2) A s = _ at h2
    have h3 : T o (fun A' s' => dd o r A s i A' s') A s = 0 := T_dd hn o r h.ok i
    rw [h2, h3]; ring
  rw [h1]
  have h4 : ∑ i, ew i X Y * Wn o (r + 1) A s i =
      ∑ i, ew i X Y * Vx o (r + 1) A (s i).loc - (∑ i, ew i X Y) * Pv n M o (r + 1) := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold Wn; ring
  have h5 : Psi o (r + 1) A s = GG X Y + ∑ i, ew i X Y * Wn o (r + 1) A s i := rfl
  rw [h5, h4, ew_sum]
  linarith

end

end Coin
