import conjectures.hales_jewett_pairing.Local

/-! The weights on the lines with exactly one running coordinate: `beta i p` is the weight of the line
through `p` in direction `i`, one of its two directions, at the cell `p`. -/

namespace HJ

open Finset

variable {n d : ℕ}

/-- The average over the board. -/
def avg (F : Cell n d → ℚ) : ℚ := (∑ q, F q) / (n : ℚ) ^ d

/-- Coordinates before `i` from `p`, the others from `q`. -/
def mix (i : ℕ) (p q : Cell n d) : Cell n d := fun j => if j.val < i then p j else q j

/-- The average of `G` over the cells that agree with `p` before coordinate `i`. -/
def g (i : ℕ) (p : Cell n d) : ℚ := avg fun q => G (mix i p q)

def beta (i : Fin d) (p : Cell n d) : ℚ := 1 / n - (g (i.val + 1) p - g i.val p) / 2

lemma resample (F : Cell n d → ℚ) (i : Fin d) :
    ∑ q, ∑ u, F (Function.update q i u) = n * ∑ q, F q := by
  have hinv : Function.Involutive
      (fun x : Cell n d × Fin n => (Function.update x.1 i x.2, x.1 i)) := by
    rintro ⟨q, u⟩; simp
  have h := Equiv.sum_comp hinv.toPerm (fun x : Cell n d × Fin n => F x.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [Function.Involutive.coe_toPerm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h, mul_sum]

lemma mix_update_right (i : Fin d) (p q : Cell n d) (u : Fin n) :
    mix i.val p (Function.update q i u) = Function.update (mix i.val p q) i u := by
  funext j
  by_cases h : j = i
  · subst h; simp [mix]
  · simp [mix, Function.update_of_ne h]

lemma mix_succ (i : Fin d) (p q : Cell n d) :
    mix (i.val + 1) p q = Function.update (mix i.val p q) i (p i) := by
  funext j
  by_cases h : j = i
  · subst h; simp [mix]
  · have : j.val < i.val + 1 ↔ j.val < i.val := by
      have : j.val ≠ i.val := fun e => h (Fin.ext e)
      omega
    simp [mix, Function.update_of_ne h, this]

lemma mix_update_left (i : Fin d) (p q : Cell n d) (u : Fin n) :
    mix i.val (Function.update p i u) q = mix i.val p q := by
  funext j
  by_cases h : j = i
  · subst h; simp [mix]
  · simp [mix, Function.update_of_ne h]

lemma g_update (i : Fin d) (p : Cell n d) (u : Fin n) :
    g i.val (Function.update p i u) = g i.val p := by
  simp only [g, mix_update_left]

lemma g_last (hn : 0 < n) (p : Cell n d) : g d p = G p := by
  have : ∀ q, mix d p q = p := by intro q; funext j; simp [mix]
  have h : ((n : ℚ) ^ d) ≠ 0 := by positivity
  simp only [g, avg, this, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  simp [mul_comm]

lemma g_zero (p : Cell n d) : g 0 p = avg (n := n) (d := d) G := by
  have : ∀ q, mix 0 p q = q := by intro q; funext j; simp [mix]
  simp only [g, this]

lemma sum_g_succ (i : Fin d) (p : Cell n d) :
    ∑ u, g (i.val + 1) (Function.update p i u) = n * g i.val p := by
  simp only [g, avg, mix_succ, mix_update_left, Function.update_self]
  rw [← sum_div, sum_comm]
  have h := resample (fun q => G (mix i.val p q)) i
  simp only [mix_update_right] at h
  rw [h, mul_div_assoc]

/-- The weights along a line add up to one. -/
lemma sum_beta_line (hn : 0 < n) (i : Fin d) (p : Cell n d) :
    ∑ u, beta i (Function.update p i u) = 1 := by
  have h : (n : ℚ) ≠ 0 := by positivity
  simp only [beta, sum_sub_distrib, ← sum_div, sum_g_succ, g_update]
  simp [h]

lemma beta_nonneg (hn : 2 * d ≤ n) (i : Fin d) (p : Cell n d) : 0 ≤ beta i p := by
  have hd : 0 < d := i.pos
  have hn0 : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN : (0 : ℚ) < (n : ℚ) ^ d := by positivity
  have h1 : (n : ℚ) * (g (i.val + 1) p - g i.val p) ≤ 2 := by
    have e : (n : ℚ) * (g (i.val + 1) p - g i.val p)
        = (∑ q, (n * G (Function.update (mix i.val p q) i (p i))
            - ∑ u, G (Function.update (mix i.val p q) i u))) / (n : ℚ) ^ d := by
      have h := resample (fun q => G (mix i.val p q)) i
      simp only [mix_update_right] at h
      rw [sum_sub_distrib, h, ← mul_sum]
      simp only [g, avg, mix_succ]
      ring
    rw [e, div_le_iff₀ hN]
    calc _ ≤ ∑ _q : Cell n d, (2 : ℚ) := sum_le_sum fun q _ => local_bound hn (p i)
      _ = 2 * (n : ℚ) ^ d := by simp [mul_comm]
  have h2 : g (i.val + 1) p - g i.val p ≤ 2 / n := by
    rw [le_div_iff₀ hn0]; linarith
  have h3 : (2 : ℚ) / n = 2 * (1 / n) := by ring
  unfold beta
  linarith

/-- The load of a cell from its straight lines. -/
lemma sum_beta (hn : 0 < n) (p : Cell n d) :
    2 * ∑ i, beta i p = 2 * d / n - G p + avg (n := n) (d := d) G := by
  have h : ∑ i : Fin d, (g (i.val + 1) p - g i.val p) = G p - avg (n := n) (d := d) G := by
    rw [Fin.sum_univ_eq_sum_range (fun i => g (i + 1) p - g i p) d,
      sum_range_sub (fun i => g i p) d, g_last hn, g_zero]
  simp only [beta, sum_sub_distrib, ← sum_div]
  rw [← sum_sub_distrib, h]
  simp
  ring

end HJ
