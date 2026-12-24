import Mathlib

/-! Counting along periodic patterns. -/

namespace CompleteBipartitePages

theorem count_add_count_not (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    Nat.count p n + Nat.count (fun t => ¬ p t) n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases h : p n <;> simp [h] <;> omega

theorem count_periodic (p : ℕ → Prop) [DecidablePred p] {d K : ℕ}
    (hp : ∀ t, p (d + t) ↔ p t) (hK : Nat.count p d = K) (k r : ℕ) :
    Nat.count p (k * d + r) = k * K + Nat.count p r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (k + 1) * d + r = d + (k * d + r) := by ring
    rw [this, Nat.count_add]
    have h2 : (fun t => p (d + t)) = p := funext fun t => propext (hp t)
    have h3 : Nat.count (fun t => p (d + t)) (k * d + r) = Nat.count p (k * d + r) := by
      congr 1
    rw [h3, ih, hK]; ring

/-- A periodic pattern is counted with an error of at most its number per period. -/
theorem count_bound (p : ℕ → Prop) [DecidablePred p] {d K : ℕ} (hd : 0 < d)
    (hp : ∀ t, p (d + t) ↔ p t) (hK : Nat.count p d = K) (y : ℕ) :
    |(Nat.count p y : ℝ) - (K : ℝ) / d * y| ≤ K := by
  have h1 := count_periodic p hp hK (y / d) (y % d)
  have h2 : y / d * d + y % d = y := Nat.div_add_mod' y d
  rw [h2] at h1
  have h3 : Nat.count p (y % d) ≤ K := hK ▸ Nat.count_monotone p (Nat.mod_lt y hd).le
  have h4 : (y % d : ℕ) < d := Nat.mod_lt y hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h5 : (y : ℝ) = (y / d : ℕ) * d + (y % d : ℕ) := by exact_mod_cast h2.symm
  have h6 : (K : ℝ) / d * y = (y / d : ℕ) * K + (K : ℝ) * ((y % d : ℕ) / d) := by
    rw [h5]
    have : (((y / d : ℕ) * d + (y % d : ℕ) : ℝ)) = (y : ℝ) := h5.symm
    field_simp
  have h7 : (0 : ℝ) ≤ (y % d : ℕ) / d := by positivity
  have h8 : ((y % d : ℕ) : ℝ) / d ≤ 1 := by
    rw [div_le_one hd']; exact_mod_cast h4.le
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have h9 : (Nat.count p y : ℝ) = (y / d : ℕ) * K + (Nat.count p (y % d) : ℝ) := by
    exact_mod_cast h1
  have h10 : (Nat.count p (y % d) : ℝ) ≤ K := by exact_mod_cast h3
  have h11 : (0 : ℝ) ≤ (Nat.count p (y % d) : ℝ) := by positivity
  rw [h9, h6, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h8 hK0, mul_nonneg hK0 h7]

theorem count_succ_le {p : ℕ → Prop} [DecidablePred p] {x x' : ℕ} (hx : p x) (h : x < x') :
    (Nat.count p x : ℝ) + 1 ≤ Nat.count p x' := by
  have := Nat.count_strict_mono hx h
  exact_mod_cast this

end CompleteBipartitePages
