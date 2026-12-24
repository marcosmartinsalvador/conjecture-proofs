import conjectures.grzesik_transitive_triangle.Pointwise
import conjectures.grzesik_transitive_triangle.Stationary

namespace GrzesikOne

open Finset Classical

variable {V : Type} [Fintype V]

/-- `1` if the statement holds, `0` if not. -/
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

/-- Sum over two independent points. -/
noncomputable def T (p : V → ℝ) (h : V → V → ℝ) : ℝ := ∑ x, ∑ y, p x * p y * h x y

/-- Sum over two independent points and one step from each. -/
noncomputable def S (A : V → V → Prop) (p : V → ℝ) (F : V → V → V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ x', ∑ y', p x * p y * ind (A x x') * ind (A y y') * F x y x' y'

/-- Sum over two independent points that step to the same point. -/
noncomputable def J (A : V → V → Prop) (p : V → ℝ) (h : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ v, p x * p y * ind (A x v) * ind (A y v) * h x y

section sums

variable {A : V → V → Prop} {p : V → ℝ} {d : ℝ}

theorem S_add (F G : V → V → V → V → ℝ) :
    S A p (fun x y x' y' => F x y x' y' + G x y x' y') = S A p F + S A p G := by
  simp only [S, mul_add, sum_add_distrib]

theorem S_const_mul (c : ℝ) (F : V → V → V → V → ℝ) :
    S A p (fun x y x' y' => c * F x y x' y') = c * S A p F := by
  simp only [S, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => ?_
  ring

theorem T_add (F G : V → V → ℝ) : T p (fun x y => F x y + G x y) = T p F + T p G := by
  simp only [T, mul_add, sum_add_distrib]

theorem T_const_mul (c : ℝ) (F : V → V → ℝ) : T p (fun x y => c * F x y) = c * T p F := by
  simp only [T, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem T_swap (h : V → V → ℝ) : T p (fun x y => h y x) = T p h := by
  simp only [T]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem S_mono (hp : ∀ x, 0 ≤ p x) {F G : V → V → V → V → ℝ}
    (h : ∀ x y x' y', A x x' → A y y' → F x y x' y' ≤ G x y x' y') : S A p F ≤ S A p G := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun x' _ =>
    sum_le_sum fun y' _ => ?_
  by_cases h1 : A x x'
  · by_cases h2 : A y y'
    · simp only [ind, h1, h2, ite_true, mul_one]
      exact mul_le_mul_of_nonneg_left (h _ _ _ _ h1 h2) (mul_nonneg (hp x) (hp y))
    · simp [ind, h2]
  · simp [ind, h1]

variable (hd : ∀ x, ∑ y, ind (A x y) = d) (hs : ∀ y, ∑ x, p x * ind (A x y) = d * p y)

include hd in
theorem S_xy (h : V → V → ℝ) : S A p (fun x y _ _ => h x y) = d ^ 2 * T p h := by
  simp only [S, T, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  calc ∑ x', ∑ y', p x * p y * ind (A x x') * ind (A y y') * h x y
      = ∑ x', ind (A x x') * ((∑ y', ind (A y y')) * (p x * p y * h x y)) := by
        refine sum_congr rfl fun x' _ => ?_
        rw [sum_mul, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ = d ^ 2 * (p x * p y * h x y) := by rw [hd y, ← sum_mul, hd x]; ring

include hd hs in
theorem S_x'y (h : V → V → ℝ) : S A p (fun _ y x' _ => h x' y) = d ^ 2 * T p h := by
  have h1 : S A p (fun _ y x' _ => h x' y)
      = ∑ y, ∑ x', ∑ x, (p x * ind (A x x')) * (d * (p y * h x' y)) := by
    simp only [S]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => sum_congr rfl fun x _ => ?_
    rw [← hd y, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h1]
  simp only [← sum_mul, hs, T, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The two walks may be exchanged. -/
theorem S_swap (F : V → V → V → V → ℝ) :
    S A p (fun x y x' y' => F y x y' x') = S A p F := by
  simp only [S]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include hd hs in
theorem S_xy' (h : V → V → ℝ) : S A p (fun x _ _ y' => h x y') = d ^ 2 * T p h := by
  rw [S_swap (fun _ y x' _ => h y x'), S_x'y hd hs (fun x y => h y x), T_swap]

include hs in
/-- Sum out the first point. -/
theorem S_sum_x (F : V → V → V → ℝ) : S A p (fun _ y x' y' => F y x' y')
    = d * ∑ x', ∑ y, ∑ v, p x' * (p y * ind (A y v) * F y x' v) := by
  have h1 : S A p (fun _ y x' y' => F y x' y')
      = ∑ x', ∑ y, ∑ v, (∑ x, p x * ind (A x x')) * (p y * ind (A y v) * F y x' v) := by
    simp only [S, sum_mul]
    calc _ = ∑ x, ∑ x', ∑ y, ∑ y', p x * p y * ind (A x x') * ind (A y y') * F y x' y' :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ x', ∑ x, ∑ y, ∑ y', p x * p y * ind (A x x') * ind (A y y') * F y x' y' := sum_comm
      _ = ∑ x', ∑ y, ∑ x, ∑ y', p x * p y * ind (A x x') * ind (A y y') * F y x' y' :=
          sum_congr rfl fun x' _ => sum_comm
      _ = ∑ x', ∑ y, ∑ y', ∑ x, p x * p y * ind (A x x') * ind (A y y') * F y x' y' :=
            sum_congr rfl fun x' _ => sum_congr rfl fun y _ => sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_congr rfl fun _ _ => by ring
  rw [h1]
  simp only [hs, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include hs in
theorem S_x'y' (h : V → V → ℝ) : S A p (fun _ _ x' y' => h x' y') = d ^ 2 * T p h := by
  rw [S_sum_x hs (fun _ x' y' => h x' y'), T, pow_two, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x' _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  calc ∑ y, p x' * (p y * ind (A y y') * h x' y')
      = (∑ y, p y * ind (A y y')) * (p x' * h x' y') := by
        rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hs]; ring

include hd in
theorem S_R (h : V → V → ℝ) :
    S A p (fun x y x' _ => ind (A y x') * h x y) = d * J A p h := by
  simp only [S, J, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun x' _ => ?_
  rw [← hd y, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem J_swap (h : V → V → ℝ) : J A p (fun x y => h y x) = J A p h := by
  simp only [J]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include hd in
theorem S_L (h : V → V → ℝ) :
    S A p (fun x y _ y' => ind (A x y') * h x y) = d * J A p h := by
  rw [S_swap (fun x y x' _ => ind (A y x') * h y x), S_R hd (fun x y => h y x), J_swap]

include hs in
theorem S_E (h : V → V → ℝ) :
    S A p (fun _ y x' y' => ind (A x' y') * h x' y) = d * J A p h := by
  rw [S_sum_x hs (fun y x' y' => ind (A x' y') * h x' y), J]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

include hs in
theorem S_Q (h : V → V → ℝ) :
    S A p (fun x _ x' y' => ind (A y' x') * h x y') = d * J A p h := by
  rw [S_swap (fun _ y x' y' => ind (A x' y') * h y x'), S_E hs (fun x y => h y x), J_swap]

end sums

/-- What the proof uses about the arcs `A` and the distances `D`. Here `k = g - 3`. -/
structure Good (A : V → V → Prop) (D : V → V → ℕ) (k : ℕ) : Prop where
  pos : ∀ x y, 1 ≤ D x y
  one : ∀ x y, D x y = 1 ↔ A x y
  left : ∀ x x' y, A x x' → D x y ≤ D x' y + 1
  right : ∀ x y y', A y y' → D x y' ≤ D x y + 1
  closed : ∀ x y, A y x → k + 2 ≤ D x y
  tri : ∀ x y z, A x y → A y z → ¬ A x z

variable {A : V → V → Prop} {D : V → V → ℕ} {k : ℕ} {p : V → ℝ} {d : ℝ}

omit [Fintype V] in
/-- The pointwise inequality for two steps `x → x'` and `y → y'`. -/
theorem Good.phi (G : Good A D k) {x y x' y' : V} (hx : A x x') (hy : A y y') :
    ind (A y' x') * (f k (D x y') : ℝ) + (f k (D x' y + 2) : ℝ) + (f k 2 : ℝ) * ind (A x' y')
      + ind (A y x') * (f k (D x y + 1) : ℝ) + ind (D x y = 1 ∧ 2 ≤ D x' y ∧ D x' y ≤ k)
    ≤ ind (2 ≤ D x y') * (f k (D x y') : ℝ) + ind (A x y') * (f k (D x y + 1) : ℝ)
      + ind (A x' y') * (f k (D x' y) : ℝ) := by
  have h := phi_nonneg k (D x y) (D x' y) (D x y') (D x' y') (A y x') (A y' x')
    (G.pos _ _) (G.left _ _ _ hx) (G.right _ _ _ hy) ?_ ?_ ?_ ?_
  · have h' := (Int.cast_le (R := ℝ)).mpr h
    push_cast at h'
    simp only [ind, G.one x' y', G.one x y'] at h' ⊢
    simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero]
    convert h' using 4
  · intro h1
    have h1 := (G.one _ _).mp h1
    have h2 := G.right x y y' hy
    have h3 := G.pos x y'
    have h4 := G.pos x' y
    have h5 : D x y' ≠ 1 := fun h => G.tri _ _ _ h1 hy ((G.one _ _).mp h)
    have h6 : D x' y ≠ 1 := fun h => G.tri _ _ _ hx ((G.one _ _).mp h) h1
    have h7 := (G.one _ _).mpr h1
    omega
  · intro h1
    have h1 := (G.one _ _).mp h1
    have h7 := (G.one _ _).mpr h1
    have h2 := G.left x x' y' hx
    have h3 := G.pos x y'
    have h4 := G.pos x' y
    have h5 : D x y' ≠ 1 := fun h => G.tri _ _ _ hx h1 ((G.one _ _).mp h)
    have h6 : D x' y ≠ 1 := fun h => G.tri _ _ _ ((G.one _ _).mp h) hy h1
    refine ⟨by omega, by omega, fun h => G.tri _ _ _ h h1 hy, fun h => ?_⟩
    have := G.closed _ _ h
    omega
  · intro h1
    have h2 := G.closed _ _ h1
    have h3 := G.pos x y
    have h4 : D x y ≠ 1 := fun h => G.tri _ _ _ ((G.one _ _).mp h) h1 hx
    exact ⟨by omega, h2, fun h => G.tri _ _ _ hy h h1⟩
  · intro h1
    have h2 := G.closed _ _ h1
    have h3 := G.right x' y y' hy
    have h4 := G.pos x y'
    have h5 : D x y' ≠ 1 := fun h => G.tri _ _ _ ((G.one _ _).mp h) h1 hx
    omega

omit [Fintype V] in
/-- Five events of which at most one happens. -/
theorem Good.events (G : Good A D k) (hk : 1 ≤ k) {x y x' : V} (hx : A x x') :
    ind (A y x) + ind (A y x') + ind (D x y = 1) + ind (D x' y = 1)
      + ind (2 ≤ D x' y ∧ D x' y ≤ k) ≤ 1 + ind (D x y = 1 ∧ 2 ≤ D x' y ∧ D x' y ≤ k) := by
  have a1 : A y x → D x y ≠ 1 ∧ k + 1 ≤ D x' y ∧ ¬ A y x' := fun h => by
    have := G.closed _ _ h
    have := G.left _ _ y hx
    exact ⟨by omega, by omega, G.tri _ _ _ h hx⟩
  have a2 : A y x' → D x y ≠ 1 ∧ k + 2 ≤ D x' y := fun h =>
    ⟨fun h' => G.tri _ _ _ ((G.one _ _).mp h') h hx, G.closed _ _ h⟩
  have a3 : D x y = 1 → D x' y ≠ 1 := fun h h' =>
    G.tri _ _ _ hx ((G.one _ _).mp h') ((G.one _ _).mp h)
  unfold ind
  by_cases h1 : A y x
  · obtain ⟨b1, b2, b3⟩ := a1 h1
    rw [ite_eq_left h1, ite_eq_right b3, ite_eq_right b1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
  · by_cases h2 : A y x'
    · obtain ⟨b1, b2⟩ := a2 h2
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right b1, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      norm_num
    · rw [ite_eq_right h1, ite_eq_right h2]
      by_cases h3 : D x y = 1
      · have b := a3 h3
        rw [ite_eq_left h3, ite_eq_right b]
        by_cases h4 : 2 ≤ D x' y ∧ D x' y ≤ k
        · rw [ite_eq_left h4, ite_eq_left ⟨h3, h4⟩]; norm_num
        · rw [ite_eq_right h4, ite_eq_right (fun h => h4 h.2)]; norm_num
      · rw [ite_eq_right h3, ite_eq_right (fun h : D x y = 1 ∧ _ => h3 h.1)]
        split_ifs <;> first | omega | norm_num

end GrzesikOne
