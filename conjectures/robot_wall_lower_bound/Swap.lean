import Mathlib

/-! Finite product weights, resampling one coordinate, and the swap argument that hides a bit. -/

namespace WallLower

open Finset

section Product

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

/-- the weight of a point under a product law -/
def wt (P : I → V → ℝ) (x : I → V) : ℝ := ∏ c, P c (x c)

lemma wt_pos {P : I → V → ℝ} (hP : ∀ c v, 0 < P c v) (x : I → V) : 0 < wt P x :=
  prod_pos fun c _ => hP c _

lemma wt_nonneg {P : I → V → ℝ} (hP : ∀ c v, 0 ≤ P c v) (x : I → V) : 0 ≤ wt P x :=
  prod_nonneg fun c _ => hP c _

lemma sum_wt {P : I → V → ℝ} (h1 : ∀ c, ∑ v, P c v = 1) : ∑ x, wt P x = 1 := by
  classical
  unfold wt
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [h1]

lemma wt_update (P : I → V → ℝ) (x : I → V) (c : I) (v : V) :
    wt P (Function.update x c v) * P c (x c) = wt P x * P c v := by
  classical
  unfold wt
  rw [← mul_prod_erase univ _ (mem_univ c), ← mul_prod_erase univ (fun i => P i (x i)) (mem_univ c)]
  have : ∏ i ∈ univ.erase c, P i (Function.update x c v i) = ∏ i ∈ univ.erase c, P i (x i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [this, Function.update_self]; ring

/-- a function of the point and of one coordinate, that does not otherwise look at that
coordinate, may have the coordinate drawn afresh -/
lemma resample {P : I → V → ℝ} (h1 : ∀ c, ∑ v, P c v = 1) (c : I) (g : (I → V) → V → ℝ)
    (hg : ∀ x v u, g (Function.update x c v) u = g x u) :
    ∑ x, wt P x * g x (x c) = ∑ x, wt P x * ∑ v, P c v * g x v := by
  classical
  have h2 : ∑ x, wt P x * g x (x c) = ∑ q : (I → V) × V, wt P q.1 * P c q.2 * g q.1 (q.1 c) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, h1, mul_one]
  have h3 : ∑ x, wt P x * ∑ v, P c v * g x v = ∑ q : (I → V) × V, wt P q.1 * P c q.2 * g q.1 q.2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  rw [h2, h3]
  let f : (I → V) × V → (I → V) × V := fun q => (Function.update q.1 c q.2, q.1 c)
  have hf : Function.Involutive f := by
    rintro ⟨x, v⟩
    simp [f]
  refine Fintype.sum_equiv hf.toPerm _ _ ?_
  rintro ⟨x, v⟩
  simp only [Function.Involutive.coe_toPerm, f]
  rw [hg, wt_update]

end Product

lemma min_ge_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / 2 - 3 * (b - a + a * (Real.log a - Real.log b)) ≤ min a b := by
  have key : ∀ y : ℝ, 0 < y → 1 - 1 / y ≤ Real.log y := fun y hy => by
    have := Real.one_sub_inv_le_log_of_pos hy
    simpa [one_div] using this
  have hab : Real.log a - Real.log b = Real.log (a / b) := (Real.log_div ha.ne' hb.ne').symm
  rw [hab]
  by_cases h : a / 2 ≤ b
  · have h1 := key (a / b) (by positivity)
    have h2 : a * (1 - 1 / (a / b)) = a - b := by field_simp
    have h3 : a - b ≤ a * Real.log (a / b) := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left h1 ha.le
    refine le_min ?_ ?_ <;> nlinarith
  · push_neg at h
    have h1 := key (a / b / 2) (by positivity)
    have h2 : Real.log (a / b / 2) = Real.log (a / b) - Real.log 2 :=
      Real.log_div (by positivity) (by norm_num)
    have h3 : a * (1 - 1 / (a / b / 2)) = a - 2 * b := by field_simp
    have h4 : a - 2 * b ≤ a * (Real.log (a / b) - Real.log 2) := by
      rw [← h2, ← h3]; exact mul_le_mul_of_nonneg_left h1 ha.le
    have h5 := Real.log_two_gt_d9
    have h6 : a * 0.69 ≤ a * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) ha.le
    refine le_trans ?_ (le_min ha.le hb.le)
    nlinarith

section SwapArg

variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]

/-- **The swap argument.** `δ b x` are shifts; no shift depends on its own coordinate, and
`(b, x) ↦ (!b, x + δ b x)` is an involution that changes the truth of `A`. If no shift can be
seen well (`K`), then `A` is true with chance nearly 1/4 at least. -/
theorem swap_bound {P : I → G → ℝ} (hP : ∀ c v, 0 < P c v) (h1 : ∀ c, ∑ v, P c v = 1)
    (δ : Bool → (I → G) → I → G)
    (hown : ∀ b x c v, δ b (Function.update x c v) c = δ b x c)
    (hinv : ∀ b x, δ (!b) (x + δ b x) = - δ b x)
    (A : Bool → (I → G) → Prop) [∀ b x, Decidable (A b x)]
    (hA : ∀ b x, A (!b) (x + δ b x) ↔ ¬ A b x)
    (K : I → ℝ) (hK0 : ∀ c, 0 ≤ K c) (nz : Bool → (I → G) → I → Prop)
    [∀ b x c, Decidable (nz b x c)] (hnz : ∀ b x c, ¬ nz b x c → δ b x c = 0)
    (hK : ∀ b x c, ∑ v, P c v * (Real.log (P c v) - Real.log (P c (v + δ b x c))) ≤ K c) :
    1 / 4 - 3 / 2 * (∑ b, ∑ x, wt P x / 2 * ∑ c, if nz b x c then K c else 0)
      ≤ ∑ b, ∑ x, wt P x / 2 * (if A b x then 1 else 0) := by
  classical
  let f : Bool × (I → G) → Bool × (I → G) := fun q => (!q.1, q.2 + δ q.1 q.2)
  have hf : Function.Involutive f := by
    rintro ⟨b, x⟩
    simp only [f, hinv, Bool.not_not, add_neg_cancel_right]
  have hw := fun x => wt_pos hP x
  have hS : ∑ x, wt P x = 1 := sum_wt h1
  -- change of variables
  have hch : ∀ g : Bool × (I → G) → ℝ, ∑ q, g (f q) = ∑ q, g q := fun g =>
    Fintype.sum_equiv hf.toPerm _ _ fun q => rfl
  -- the logarithms
  have hlog : ∀ b, ∑ x, wt P x * (Real.log (wt P x) - Real.log (wt P (x + δ b x)))
      ≤ ∑ x, wt P x * ∑ c, if nz b x c then K c else 0 := by
    intro b
    have e1 : ∀ x, Real.log (wt P x) - Real.log (wt P (x + δ b x))
        = ∑ c, (Real.log (P c (x c)) - Real.log (P c (x c + δ b x c))) := by
      intro x
      unfold wt
      rw [Real.log_prod (fun c _ => (hP c _).ne'), Real.log_prod (fun c _ => (hP c _).ne'),
        ← sum_sub_distrib]
      rfl
    simp_rw [e1, mul_sum]
    rw [sum_comm, sum_comm (γ := I → G)]
    refine sum_le_sum fun c _ => ?_
    rw [resample h1 c (fun x v => Real.log (P c v) - Real.log (P c (v + δ b x c)))
      (fun x v u => by rw [hown])]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x).le
    split_ifs with h
    · exact hK b x c
    · rw [hnz b x c h]; simp
  have hpt : ∀ q : Bool × (I → G),
      wt P q.2 / 2 - 3 * (wt P (f q).2 - wt P q.2
        + wt P q.2 * (Real.log (wt P q.2) - Real.log (wt P (f q).2)))
      ≤ wt P q.2 * (if A q.1 q.2 then 1 else 0)
        + wt P (f q).2 * (if A (f q).1 (f q).2 then 1 else 0) := by
    intro q
    refine (min_ge_log (hw _) (hw _)).trans ?_
    have h2 := hA q.1 q.2
    by_cases h : A q.1 q.2
    · have h3 : ¬ A (f q).1 (f q).2 := fun h4 => (h2.1 h4) h
      rw [if_pos h, if_neg h3]; simp
    · have h3 : A (f q).1 (f q).2 := h2.2 h
      rw [if_neg h, if_pos h3]; simp
  have hsum := sum_le_sum fun q (_ : q ∈ (univ : Finset (Bool × (I → G)))) => hpt q
  rw [sum_add_distrib, hch (fun q => wt P q.2 * (if A q.1 q.2 then 1 else 0))] at hsum
  have e2 : ∑ q : Bool × (I → G), (wt P q.2 / 2 - 3 * (wt P (f q).2 - wt P q.2
        + wt P q.2 * (Real.log (wt P q.2) - Real.log (wt P (f q).2))))
      = 1 - 3 * ∑ q : Bool × (I → G),
        wt P q.2 * (Real.log (wt P q.2) - Real.log (wt P (f q).2)) := by
    rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib,
      hch (fun q => wt P q.2), sub_self, zero_add, ← sum_div, Fintype.sum_prod_type]
    simp [hS]
  rw [e2] at hsum
  have e3 : ∑ q : Bool × (I → G), wt P q.2 * (Real.log (wt P q.2) - Real.log (wt P (f q).2))
      ≤ ∑ b, ∑ x, wt P x * ∑ c, if nz b x c then K c else 0 := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun b _ => hlog b
  have e4 : ∑ b, ∑ x, wt P x / 2 * (∑ c, if nz b x c then K c else 0)
      = (∑ b, ∑ x, wt P x * ∑ c, if nz b x c then K c else 0) / 2 := by
    simp_rw [sum_div]
    exact sum_congr rfl fun b _ => sum_congr rfl fun x _ => by ring
  have e5 : ∑ b, ∑ x, wt P x / 2 * (if A b x then 1 else 0)
      = (∑ q : Bool × (I → G), wt P q.2 * (if A q.1 q.2 then 1 else 0)) / 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_div]
    exact sum_congr rfl fun b _ => sum_congr rfl fun x _ => by ring
  rw [e4, e5]
  linarith

end SwapArg

end WallLower
