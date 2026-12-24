import conjectures.grzesik_transitive_triangle.Core

namespace GrzesikOne

open Finset Classical

variable {V : Type} [Fintype V] {A : V → V → Prop} {D : V → V → ℕ} {k : ℕ} {p : V → ℝ} {d : ℝ}

/-- The main inequality: `g θ ≤ 1` with `g = k + 3`, before dividing. -/
theorem Good.main (G : Good A D k) (hk : 1 ≤ k) (hd0 : 0 < d) (hp : ∀ x, 0 ≤ p x)
    (hd : ∀ x, ∑ y, ind (A x y) = d) (hs : ∀ y, ∑ x, p x * ind (A x y) = d * p y) :
    ((k : ℝ) + 3) * T p (fun x y => ind (A x y)) ≤ T p (fun _ _ => 1) := by
  set θ := T p (fun x y => ind (A x y)) with hθ
  have one : ∀ x y, ind (D x y = 1) = ind (A x y) := fun x y => by
    unfold ind; simp only [G.one x y]
  -- the mean of `Φ`
  have h1 := S_mono (A := A) hp (F := fun x y x' y' =>
      ind (A y' x') * (f k (D x y') : ℝ) + (f k (D x' y + 2) : ℝ) + (f k 2 : ℝ) * ind (A x' y')
      + ind (A y x') * (f k (D x y + 1) : ℝ) + ind (D x y = 1 ∧ 2 ≤ D x' y ∧ D x' y ≤ k))
    (G := fun x y x' y' =>
      ind (2 ≤ D x y') * (f k (D x y') : ℝ) + ind (A x y') * (f k (D x y + 1) : ℝ)
      + ind (A x' y') * (f k (D x' y) : ℝ)) (fun x y x' y' hx hy => G.phi hx hy)
  simp only [S_add, S_const_mul] at h1
  rw [S_Q hs (fun x y => (f k (D x y) : ℝ)), S_x'y hd hs (fun x y => (f k (D x y + 2) : ℝ)),
    S_x'y' hs (fun x y => ind (A x y)), S_R hd (fun x y => (f k (D x y + 1) : ℝ)),
    S_xy' hd hs (fun x y => ind (2 ≤ D x y) * (f k (D x y) : ℝ)),
    S_L hd (fun x y => (f k (D x y + 1) : ℝ)), S_E hs (fun x y => (f k (D x y) : ℝ))] at h1
  -- one level against the next but one
  have h2 : T p (fun x y => ind (2 ≤ D x y) * (f k (D x y) : ℝ)) + (f k 3 : ℝ) * θ
      = T p (fun x y => (f k (D x y + 2) : ℝ)) + T p (fun x y => ind (2 ≤ D x y ∧ D x y ≤ k)) := by
    rw [hθ, ← T_const_mul, ← T_add, ← T_add]
    congr 1
    funext x y
    have h := (Int.cast_inj (α := ℝ)).mpr (level k (D x y) hk (G.pos x y))
    push_cast at h
    rw [← one]
    simp only [ind, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero]
    convert h using 3
  have h3 : (f k 2 : ℝ) + f k 3 = k - 1 := by
    have := f23 k hk
    have h : f k 2 + f k 3 + 1 = k := by omega
    have : ((f k 2 + f k 3 + 1 : ℕ) : ℝ) = k := by rw [h]
    push_cast at this; linarith
  -- the five events
  have h4 := S_mono (A := A) hp (F := fun x y x' _ =>
      ind (A y x) + ind (A y x') + ind (D x y = 1) + ind (D x' y = 1)
      + ind (2 ≤ D x' y ∧ D x' y ≤ k))
    (G := fun x y x' _ => 1 + ind (D x y = 1 ∧ 2 ≤ D x' y ∧ D x' y ≤ k))
    (fun x y x' y' hx _ => G.events hk hx)
  simp only [S_add, one] at h4
  rw [S_xy hd (fun x y => ind (A y x)), S_x'y hd hs (fun x y => ind (A y x)),
    S_xy hd (fun x y => ind (A x y)), S_x'y hd hs (fun x y => ind (A x y)),
    S_x'y hd hs (fun x y => ind (2 ≤ D x y ∧ D x y ≤ k)), S_xy hd (fun _ _ => 1),
    T_swap (fun x y => ind (A x y)), ← hθ] at h4
  rw [← hθ] at h1
  have hd2 : 0 < d ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hd2
  have h5 : d ^ 2 * (T p (fun x y => ind (2 ≤ D x y) * (f k (D x y) : ℝ)) + (f k 3 : ℝ) * θ)
      = d ^ 2 * (T p (fun x y => (f k (D x y + 2) : ℝ))
        + T p (fun x y => ind (2 ≤ D x y ∧ D x y ≤ k))) := by rw [h2]
  have h6 : d ^ 2 * (((f k 2 : ℝ) + f k 3) * θ) = d ^ 2 * ((k - 1) * θ) := by rw [h3]
  linarith

/-- The same with three events, for digraphs in which only opposite arcs are excluded. -/
theorem three_events (hd0 : 0 < d) (hp : ∀ x, 0 ≤ p x)
    (ho : ∀ x y, A x y → ¬ A y x) (ht : ∀ x y z, A x y → A y z → ¬ A x z)
    (hd : ∀ x, ∑ y, ind (A x y) = d) (hs : ∀ y, ∑ x, p x * ind (A x y) = d * p y) :
    3 * T p (fun x y => ind (A x y)) ≤ T p (fun _ _ => 1) := by
  have h4 := S_mono (A := A) hp (F := fun x y x' _ => ind (A y x) + ind (A y x') + ind (A x y))
    (G := fun _ _ _ _ => 1) (fun x y x' y' hx _ => by
      by_cases h1 : A y x
      · simp [ind, h1, ho _ _ h1, ht _ _ _ h1 hx]
      · by_cases h2 : A y x'
        · have h3 : ¬ A x y := fun h => ht x y x' h h2 hx
          simp [ind, h1, h2, h3]
        · by_cases h3 : A x y <;> simp [ind, h1, h2, h3])
  simp only [S_add] at h4
  rw [S_xy hd (fun x y => ind (A y x)), S_x'y hd hs (fun x y => ind (A y x)),
    S_xy hd (fun x y => ind (A x y)), S_xy hd (fun _ _ => 1),
    T_swap (fun x y => ind (A x y))] at h4
  have hd2 : 0 < d ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hd2
  linarith

/-- From `c θ ≤ 1` to `c d ≤ n`. -/
theorem count (hpp : 0 < ∑ x, p x ^ 2) {c : ℝ}
    (hs : ∀ y, ∑ x, p x * ind (A x y) = d * p y)
    (h : c * T p (fun x y => ind (A x y)) ≤ T p (fun _ _ => 1)) :
    c * d ≤ Fintype.card V := by
  have h1 : T p (fun x y => ind (A x y)) = d * ∑ x, p x ^ 2 := by
    simp only [T]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    calc ∑ x, p x * p y * ind (A x y) = (∑ x, p x * ind (A x y)) * p y := by
          rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hs]; ring
  have h2 : T p (fun _ _ => 1) = (∑ x, p x) ^ 2 := by
    simp only [T, mul_one, pow_two, sum_mul_sum]
  have h3 : (∑ x, p x) ^ 2 ≤ Fintype.card V * ∑ x, p x ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1 : ℝ)) p
    simpa using this
  rw [h1, h2] at h
  refine le_of_mul_le_mul_right ?_ hpp
  linarith

end GrzesikOne
