import Mathlib.Analysis.SpecialFunctions.Exp

/-! The function `G(X, Y) = XY(X+Y)/4 - X²Y²/(1+X+Y)`: its expansion, and its second derivatives. -/

namespace Coin

/-- A function of two distances that is at most `1 + X + Y` and changes at most `K` times as fast as
they do. -/
structure Lp (K : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  nn : ∀ X Y, 0 ≤ X → 0 ≤ Y → 0 ≤ F X Y
  le : ∀ X Y, 0 ≤ X → 0 ≤ Y → F X Y ≤ 1 + X + Y
  lip : ∀ X Y X' Y', 0 ≤ X → 0 ≤ Y → 0 ≤ X' → 0 ≤ Y' →
    |F X' Y' - F X Y| ≤ K * (|X' - X| + |Y' - Y|)

lemma lp_X : Lp 1 fun X _ => X where
  nn X Y h _ := h
  le X Y h h' := by linarith
  lip X Y X' Y' _ _ _ _ := by have := abs_nonneg (Y' - Y); linarith

lemma lp_Y : Lp 1 fun _ Y => Y where
  nn X Y _ h := h
  le X Y h h' := by linarith
  lip X Y X' Y' _ _ _ _ := by have := abs_nonneg (X' - X); linarith

lemma lp_X1 : Lp 1 fun X _ => 1 + X where
  nn X Y h _ := by linarith
  le X Y h h' := by linarith
  lip X Y X' Y' _ _ _ _ := by
    have := abs_nonneg (Y' - Y); rw [show 1 + X' - (1 + X) = X' - X by ring]; linarith

lemma lp_Y1 : Lp 1 fun _ Y => 1 + Y where
  nn X Y _ h := by linarith
  le X Y h h' := by linarith
  lip X Y X' Y' _ _ _ _ := by
    have := abs_nonneg (X' - X); rw [show 1 + Y' - (1 + Y) = Y' - Y by ring]; linarith

lemma lp_Z : Lp 1 fun X Y => X + Y where
  nn X Y h h' := by linarith
  le X Y h h' := by linarith
  lip X Y X' Y' _ _ _ _ := by
    have := abs_add_le (X' - X) (Y' - Y); rw [show X' + Y' - (X + Y) = X' - X + (Y' - Y) by ring]; linarith

/-- The share of a distance is a harmless factor. -/
lemma Lp.mul {K : ℝ} {F A : ℝ → ℝ → ℝ} (hF : Lp K F) (hA : Lp 1 A) :
    Lp (K + 2) fun X Y => F X Y * A X Y / (1 + X + Y) where
  nn X Y h h' := by have := hF.nn X Y h h'; have := hA.nn X Y h h'; positivity
  le X Y h h' := by
    have hS : 0 < 1 + X + Y := by linarith
    rw [div_le_iff₀ hS]
    exact mul_le_mul (hF.le X Y h h') (hA.le X Y h h') (hA.nn X Y h h') hS.le
  lip X Y X' Y' h1 h2 h3 h4 := by
    have hS : 0 < 1 + X + Y := by linarith
    have hS' : 0 < 1 + X' + Y' := by linarith
    have hK := (abs_nonneg _).trans (hF.lip X Y X' Y' h1 h2 h3 h4)
    have a1 := hF.lip X Y X' Y' h1 h2 h3 h4
    have a2 := hA.lip X Y X' Y' h1 h2 h3 h4
    set d := |X' - X| + |Y' - Y| with hd
    have hd0 : 0 ≤ d := by positivity
    have a3 : |(1 + X' + Y') - (1 + X + Y)| ≤ d := by
      rw [show (1 + X' + Y') - (1 + X + Y) = X' - X + (Y' - Y) by ring]; exact abs_add_le _ _
    have b1 := hF.nn X Y h1 h2
    have b2 := hF.le X Y h1 h2
    have b3 := hA.nn X' Y' h3 h4
    have b4 := hA.le X' Y' h3 h4
    generalize F X Y = f at *
    generalize F X' Y' = f' at *
    generalize A X Y = a at *
    generalize A X' Y' = a' at *
    generalize 1 + X + Y = S at *
    generalize 1 + X' + Y' = S' at *
    have e : f' * a' / S' - f * a / S = (f' - f) * (a' / S') + f / S * (a' - a) - f / S * (a' / S') * (S' - S) := by
      field_simp; ring
    have c1 : 0 ≤ a' / S' := by positivity
    have c2 : a' / S' ≤ 1 := (div_le_one hS').2 b4
    have c3 : 0 ≤ f / S := by positivity
    have c4 : f / S ≤ 1 := (div_le_one hS).2 b2
    rw [e]
    have d1 : |(f' - f) * (a' / S')| ≤ K * d := by
      rw [abs_mul, abs_of_nonneg c1]
      calc _ ≤ |f' - f| * 1 := by gcongr
        _ ≤ _ := by linarith
    have d2 : |f / S * (a' - a)| ≤ d := by
      rw [abs_mul, abs_of_nonneg c3]
      calc _ ≤ 1 * |a' - a| := by gcongr
        _ ≤ _ := by linarith
    have d3 : |f / S * (a' / S') * (S' - S)| ≤ d := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg c3 c1)]
      calc _ ≤ (1 * 1) * |S' - S| := by gcongr
        _ ≤ _ := by linarith
    have d4 := abs_sub (  (f' - f) * (a' / S') + f / S * (a' - a)) (f / S * (a' / S') * (S' - S))
    have d5 := abs_add_le ((f' - f) * (a' / S')) (f / S * (a' - a))
    linarith

/-! ### The second derivatives -/

/-- Half of the second derivative of `X²Y²/(1+X+Y)` in `X`. -/
noncomputable def dA (X Y : ℝ) : ℝ :=
  (Y * Y / (1 + X + Y)) * (1 + Y) / (1 + X + Y) * (1 + Y) / (1 + X + Y)
/-- Half of the second derivative in `Y`. -/
noncomputable def dC (X Y : ℝ) : ℝ :=
  (X * X / (1 + X + Y)) * (1 + X) / (1 + X + Y) * (1 + X) / (1 + X + Y)
noncomputable def dB1 (X Y : ℝ) : ℝ := X * Y / (1 + X + Y)
noncomputable def dB2 (X Y : ℝ) : ℝ := (X * Y / (1 + X + Y)) * (X + Y) / (1 + X + Y)
noncomputable def dB3 (X Y : ℝ) : ℝ := (X * Y / (1 + X + Y)) * X / (1 + X + Y) * Y / (1 + X + Y)

lemma lp_dA : Lp 7 dA := by
  have := ((lp_Y.mul lp_Y).mul lp_Y1).mul lp_Y1; norm_num at this; exact this
lemma lp_dC : Lp 7 dC := by
  have := ((lp_X.mul lp_X).mul lp_X1).mul lp_X1; norm_num at this; exact this
lemma lp_dB1 : Lp 3 dB1 := by have := lp_X.mul lp_Y; norm_num at this; exact this
lemma lp_dB2 : Lp 5 dB2 := by have := (lp_X.mul lp_Y).mul lp_Z; norm_num at this; exact this
lemma lp_dB3 : Lp 7 dB3 := by
  have := ((lp_X.mul lp_Y).mul lp_X).mul lp_Y; norm_num at this; exact this

/-- Half of the mixed second derivative. -/
noncomputable def dB (X Y : ℝ) : ℝ := 2 * dB1 X Y - dB2 X Y + dB3 X Y

/-- The weights of the squares of the steps of the three walkers. -/
noncomputable def ew (i : Fin 3) (X Y : ℝ) : ℝ :=
  ![Y / 4 - dA X Y, (Y / 4 - dA X Y) - 2 * ((X + Y) / 4 - dB X Y) + (X / 4 - dC X Y),
    X / 4 - dC X Y] i

/-- What is lost when the variances grow. -/
noncomputable def lam (X Y : ℝ) : ℝ := dA X Y + dC X Y - dB X Y

lemma ew_sum (X Y : ℝ) : ∑ i, ew i X Y = -(2 * lam X Y) := by
  rw [Fin.sum_univ_three]; simp [ew, lam]; ring

lemma ew_le (i : Fin 3) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : |ew i X Y| ≤ 9 * (1 + X + Y) := by
  have a1 := lp_dA.nn X Y hX hY
  have a2 := lp_dA.le X Y hX hY
  have b1 := lp_dB1.nn X Y hX hY
  have b2 := lp_dB1.le X Y hX hY
  have b3 := lp_dB2.nn X Y hX hY
  have b4 := lp_dB2.le X Y hX hY
  have b5 := lp_dB3.nn X Y hX hY
  have b6 := lp_dB3.le X Y hX hY
  have c1 := lp_dC.nn X Y hX hY
  have c2 := lp_dC.le X Y hX hY
  rw [abs_le]
  fin_cases i <;> simp [ew, dB] <;> constructor <;> linarith

lemma ew_lip (i : Fin 3) {X Y X' Y' : ℝ} (h1 : 0 ≤ X) (h2 : 0 ≤ Y) (h3 : 0 ≤ X') (h4 : 0 ≤ Y') :
    |ew i X' Y' - ew i X Y| ≤ 60 * (|X' - X| + |Y' - Y|) := by
  have a := abs_le.1 (lp_dA.lip X Y X' Y' h1 h2 h3 h4)
  have b1 := abs_le.1 (lp_dB1.lip X Y X' Y' h1 h2 h3 h4)
  have b2 := abs_le.1 (lp_dB2.lip X Y X' Y' h1 h2 h3 h4)
  have b3 := abs_le.1 (lp_dB3.lip X Y X' Y' h1 h2 h3 h4)
  have c := abs_le.1 (lp_dC.lip X Y X' Y' h1 h2 h3 h4)
  have x := abs_le.1 (le_refl |X' - X|)
  have y := abs_le.1 (le_refl |Y' - Y|)
  have x0 := abs_nonneg (X' - X)
  have y0 := abs_nonneg (Y' - Y)
  rw [abs_le]
  fin_cases i <;> simp [ew, dB] <;> constructor <;>
    linarith [a.1, a.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, c.1, c.2, x.1, x.2, y.1, y.2]

lemma lam_lip {X Y X' Y' : ℝ} (h1 : 0 ≤ X) (h2 : 0 ≤ Y) (h3 : 0 ≤ X') (h4 : 0 ≤ Y') :
    |lam X' Y' - lam X Y| ≤ 60 * (|X' - X| + |Y' - Y|) := by
  have a := abs_le.1 (lp_dA.lip X Y X' Y' h1 h2 h3 h4)
  have b1 := abs_le.1 (lp_dB1.lip X Y X' Y' h1 h2 h3 h4)
  have b2 := abs_le.1 (lp_dB2.lip X Y X' Y' h1 h2 h3 h4)
  have b3 := abs_le.1 (lp_dB3.lip X Y X' Y' h1 h2 h3 h4)
  have c := abs_le.1 (lp_dC.lip X Y X' Y' h1 h2 h3 h4)
  have x0 := abs_nonneg (X' - X)
  have y0 := abs_nonneg (Y' - Y)
  rw [abs_le]
  unfold lam dB
  constructor <;> linarith [a.1, a.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, c.1, c.2]

lemma lam_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : |lam X Y| ≤ 5 * (1 + X + Y) := by
  have a1 := lp_dA.nn X Y hX hY
  have a2 := lp_dA.le X Y hX hY
  have b1 := lp_dB1.nn X Y hX hY
  have b2 := lp_dB1.le X Y hX hY
  have b3 := lp_dB2.nn X Y hX hY
  have b4 := lp_dB2.le X Y hX hY
  have b5 := lp_dB3.nn X Y hX hY
  have b6 := lp_dB3.le X Y hX hY
  have c1 := lp_dC.nn X Y hX hY
  have c2 := lp_dC.le X Y hX hY
  rw [abs_le]
  unfold lam dB
  constructor <;> linarith

/-- **The gain**: large unless the two distances are close to each other. -/
lemma lam_ge {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X + Y - 5 * (X * Y / (1 + X + Y)) - 3 ≤ lam X Y := by
  have hS : 0 < 1 + X + Y := by linarith
  have e : lam X Y - (X + Y - 5 * (X * Y / (1 + X + Y)) - 3) =
      (X ^ 2 * Y ^ 2 + 15 * (X * Y) + 7 * (X ^ 2 * Y) + 7 * (X * Y ^ 2) + 3 + 8 * X + 8 * Y +
        7 * X ^ 2 + 7 * Y ^ 2 + 2 * X ^ 3 + 2 * Y ^ 3) / (1 + X + Y) ^ 3 := by
    unfold lam dA dC dB dB1 dB2 dB3
    field_simp
    ring
  have : 0 ≤ (X ^ 2 * Y ^ 2 + 15 * (X * Y) + 7 * (X ^ 2 * Y) + 7 * (X * Y ^ 2) + 3 + 8 * X + 8 * Y +
        7 * X ^ 2 + 7 * Y ^ 2 + 2 * X ^ 3 + 2 * Y ^ 3) / (1 + X + Y) ^ 3 := by positivity
  linarith

/-! ### The function -/

noncomputable def GG (X Y : ℝ) : ℝ := X * Y * (X + Y) / 4 - (X * Y) ^ 2 / (1 + X + Y)

lemma GG_nonneg {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ GG X Y := by
  have hS : 0 < 1 + X + Y := by linarith
  have e : GG X Y = X * Y * ((X - Y) ^ 2 + X + Y) / (4 * (1 + X + Y)) := by
    unfold GG; field_simp; ring
  rw [e]; positivity

lemma GG_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) : GG X Y ≤ (1 + X + Y) ^ 3 := by
  have hS : 0 < 1 + X + Y := by linarith
  have h1 : 0 ≤ (X * Y) ^ 2 / (1 + X + Y) := by positivity
  have h2 : X * Y * (X + Y) / 4 ≤ (1 + X + Y) ^ 3 := by
    have a : X * Y ≤ (1 + X + Y) * (1 + X + Y) := by gcongr <;> linarith
    have b : X * Y * (X + Y) ≤ (1 + X + Y) * (1 + X + Y) * (1 + X + Y) := by gcongr; linarith
    have : 0 ≤ X * Y * (X + Y) := by positivity
    linarith [show (1 + X + Y) ^ 3 = (1 + X + Y) * (1 + X + Y) * (1 + X + Y) by ring]
  unfold GG; linarith

/-- The first derivatives. -/
noncomputable def Gx (X Y : ℝ) : ℝ :=
  (2 * X * Y + Y ^ 2) / 4 - (2 * X * Y ^ 2 / (1 + X + Y) - (X * Y) ^ 2 / (1 + X + Y) ^ 2)

noncomputable def Gy (X Y : ℝ) : ℝ :=
  (2 * X * Y + X ^ 2) / 4 - (2 * X ^ 2 * Y / (1 + X + Y) - (X * Y) ^ 2 / (1 + X + Y) ^ 2)

/-- What is left of `(U + u)²/S'`, with `S' = S + σ`, after the terms of the second order. -/
lemma rest_eq {S S' U u1 u2 σ : ℝ} (hS : S ≠ 0) (hS' : S' ≠ 0) (h : S' = S + σ) :
    (U + u1 + u2) ^ 2 / S' - (U ^ 2 / S + (2 * U * u1 / S - U ^ 2 * σ / S ^ 2) +
      ((u1 ^ 2 + 2 * U * u2) / S - 2 * U * u1 * σ / S ^ 2 + U ^ 2 * σ ^ 2 / S ^ 3)) =
    (2 * (u1 / S) * u2 + u2 ^ 2 / S) -
      ((u1 / S) ^ 2 + 2 * (U / S ^ 2) * u2 + 2 * (u1 / S) * (u2 / S) + (u2 / S) ^ 2) * σ +
      (2 * (U / S ^ 2) * (u1 / S) + (u1 / S) ^ 2 / S + 2 * (U / S ^ 2) * (u2 / S) +
        2 * (u1 / S) * (u2 / S) / S + (u2 / S) ^ 2 / S) * σ ^ 2 -
      (U + u1 + u2) ^ 2 / S' / S ^ 3 * σ ^ 3 := by
  subst h
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma rest_le {X Y x y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hX' : 0 ≤ X + x) (hY' : 0 ≤ Y + y) :
    |(X * Y + (X * y + Y * x) + x * y) ^ 2 / (1 + X + Y + (x + y)) - ((X * Y) ^ 2 / (1 + X + Y) +
      (2 * (X * Y) * (X * y + Y * x) / (1 + X + Y) - (X * Y) ^ 2 * (x + y) / (1 + X + Y) ^ 2) +
      (((X * y + Y * x) ^ 2 + 2 * (X * Y) * (x * y)) / (1 + X + Y) -
        2 * (X * Y) * (X * y + Y * x) * (x + y) / (1 + X + Y) ^ 2 +
        (X * Y) ^ 2 * (x + y) ^ 2 / (1 + X + Y) ^ 3))| ≤
      13 * ((|x| + |y|) ^ 3 * (1 + (|x| + |y|)) ^ 3) := by
  have hS : 1 ≤ 1 + X + Y := by linarith
  have hS0 : 0 < 1 + X + Y := by linarith
  have hS' : 0 < 1 + X + Y + (x + y) := by linarith
  rw [rest_eq hS0.ne' hS'.ne' rfl]
  set p := |x| + |y| with hp
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  have hp0 : 0 ≤ p := by positivity
  have s1 : |x + y| ≤ p := abs_add_le _ _
  have s2 : |x * y| ≤ p ^ 2 := by
    rw [abs_mul]; nlinarith
  have hinv : 1 / (1 + X + Y) ≤ 1 := by rw [div_le_one hS0]; exact hS
  have a0 : 0 ≤ X * Y / (1 + X + Y) ^ 2 := by positivity
  have a1 : X * Y / (1 + X + Y) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc X * Y ≤ (1 + X + Y) * (1 + X + Y) := by gcongr <;> linarith
      _ = _ := by ring
  have b1 : |(X * y + Y * x) / (1 + X + Y)| ≤ p := by
    rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
    calc |X * y + Y * x| ≤ |X * y| + |Y * x| := abs_add_le _ _
      _ = X * |y| + Y * |x| := by rw [abs_mul, abs_mul, abs_of_nonneg hX, abs_of_nonneg hY]
      _ ≤ _ := by nlinarith [mul_nonneg hX hx0, mul_nonneg hY hy0]
  have b2 : |x * y / (1 + X + Y)| ≤ p ^ 2 := by
    rw [abs_div, abs_of_pos hS0]
    exact (div_le_self (abs_nonneg _) hS).trans s2
  have c0 : 0 ≤ (X * Y + (X * y + Y * x) + x * y) ^ 2 / (1 + X + Y + (x + y)) / (1 + X + Y) ^ 3 := by
    positivity
  have c1 : (X * Y + (X * y + Y * x) + x * y) ^ 2 / (1 + X + Y + (x + y)) / (1 + X + Y) ^ 3 ≤
      (1 + p) ^ 3 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have e : X * Y + (X * y + Y * x) + x * y = (X + x) * (Y + y) := by ring
    rw [e]
    have h1 : (X + x) * (Y + y) ≤ (1 + X + Y + (x + y)) * (1 + X + Y + (x + y)) :=
      mul_le_mul (by linarith) (by linarith) hY' hS'.le
    have h2 : ((X + x) * (Y + y)) ^ 2 ≤ ((1 + X + Y + (x + y)) * (1 + X + Y + (x + y))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : 1 + X + Y + (x + y) ≤ (1 + p) * (1 + X + Y) := by
      have := (abs_le.1 s1).2
      nlinarith [mul_nonneg hp0 hX, mul_nonneg hp0 hY]
    have h4 : (1 + X + Y + (x + y)) ^ 3 ≤ ((1 + p) * (1 + X + Y)) ^ 3 := pow_le_pow_left₀ hS'.le h3 3
    calc _ ≤ ((1 + X + Y + (x + y)) * (1 + X + Y + (x + y))) ^ 2 := h2
      _ = (1 + X + Y + (x + y)) * (1 + X + Y + (x + y)) ^ 3 := by ring
      _ ≤ (1 + X + Y + (x + y)) * ((1 + p) * (1 + X + Y)) ^ 3 := by gcongr
      _ = _ := by ring
  generalize (X * Y + (X * y + Y * x) + x * y) ^ 2 / (1 + X + Y + (x + y)) / (1 + X + Y) ^ 3 = V at *
  have e1 : (x * y) ^ 2 / (1 + X + Y) = (x * y / (1 + X + Y)) * (x * y) := by ring
  rw [e1]
  generalize X * Y / (1 + X + Y) ^ 2 = W at *
  generalize hv1 : (X * y + Y * x) / (1 + X + Y) = v1 at *
  generalize x * y / (1 + X + Y) = v2 at *
  generalize x * y = u2 at *
  generalize x + y = σ at *
  have hq0 : 0 ≤ 1 / (1 + X + Y) := by positivity
  have d1 : |v1 ^ 2 / (1 + X + Y)| ≤ p ^ 2 := by
    rw [abs_div, abs_of_pos hS0]
    refine (div_le_self (abs_nonneg _) hS).trans ?_
    rw [abs_pow]; gcongr
  have d2 : |2 * v1 * v2 / (1 + X + Y)| ≤ 2 * (p * p ^ 2) := by
    rw [abs_div, abs_of_pos hS0]
    refine (div_le_self (abs_nonneg _) hS).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]; gcongr
  have d3 : |v2 ^ 2 / (1 + X + Y)| ≤ (p ^ 2) ^ 2 := by
    rw [abs_div, abs_of_pos hS0]
    refine (div_le_self (abs_nonneg _) hS).trans ?_
    rw [abs_pow]; gcongr
  generalize v1 ^ 2 / (1 + X + Y) = w1 at *
  generalize 2 * v1 * v2 / (1 + X + Y) = w2 at *
  generalize v2 ^ 2 / (1 + X + Y) = w3 at *
  have t1 : |2 * v1 * u2 + v2 * u2| ≤ 2 * p * p ^ 2 + p ^ 2 * p ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  have t2 : |(v1 ^ 2 + 2 * W * u2 + 2 * v1 * v2 + v2 ^ 2) * σ| ≤
      (p ^ 2 + 2 * 1 * p ^ 2 + 2 * p * p ^ 2 + (p ^ 2) ^ 2) * p := by
    rw [abs_mul]
    gcongr
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [abs_pow]; gcongr
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg a0]; gcongr
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
    · rw [abs_pow]; gcongr
  have t3 : |(2 * W * v1 + w1 + 2 * W * v2 + w2 + w3) * σ ^ 2| ≤
      (2 * 1 * p + p ^ 2 + 2 * 1 * p ^ 2 + 2 * (p * p ^ 2) + (p ^ 2) ^ 2) * p ^ 2 := by
    rw [abs_mul, abs_pow]
    gcongr
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ d1)) ?_)) d2)) d3)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg a0]; gcongr
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg a0]; gcongr
  have t4 : |V * σ ^ 3| ≤ (1 + p) ^ 3 * p ^ 3 := by
    rw [abs_mul, abs_pow, abs_of_nonneg c0]; gcongr
  have u1 := abs_sub (2 * v1 * u2 + v2 * u2 - (v1 ^ 2 + 2 * W * u2 + 2 * v1 * v2 + v2 ^ 2) * σ +
    (2 * W * v1 + w1 + 2 * W * v2 + w2 + w3) * σ ^ 2) (V * σ ^ 3)
  have u2' := abs_add_le (2 * v1 * u2 + v2 * u2 - (v1 ^ 2 + 2 * W * u2 + 2 * v1 * v2 + v2 ^ 2) * σ)
    ((2 * W * v1 + w1 + 2 * W * v2 + w2 + w3) * σ ^ 2)
  have u3 := abs_sub (2 * v1 * u2 + v2 * u2) ((v1 ^ 2 + 2 * W * u2 + 2 * v1 * v2 + v2 ^ 2) * σ)
  have fin : 2 * p * p ^ 2 + p ^ 2 * p ^ 2 + (p ^ 2 + 2 * 1 * p ^ 2 + 2 * p * p ^ 2 + (p ^ 2) ^ 2) * p +
      (2 * 1 * p + p ^ 2 + 2 * 1 * p ^ 2 + 2 * (p * p ^ 2) + (p ^ 2) ^ 2) * p ^ 2 + (1 + p) ^ 3 * p ^ 3 ≤
      13 * (p ^ 3 * (1 + p) ^ 3) := by
    have e : 13 * (p ^ 3 * (1 + p) ^ 3) - (2 * p * p ^ 2 + p ^ 2 * p ^ 2 +
      (p ^ 2 + 2 * 1 * p ^ 2 + 2 * p * p ^ 2 + (p ^ 2) ^ 2) * p +
      (2 * 1 * p + p ^ 2 + 2 * 1 * p ^ 2 + 2 * (p * p ^ 2) + (p ^ 2) ^ 2) * p ^ 2 + (1 + p) ^ 3 * p ^ 3) =
      5 * p ^ 3 + 30 * p ^ 4 + 33 * p ^ 5 + 11 * p ^ 6 := by ring
    have : 0 ≤ 5 * p ^ 3 + 30 * p ^ 4 + 33 * p ^ 5 + 11 * p ^ 6 := by positivity
    linarith
  linarith

/-- The mixed terms. -/
noncomputable def mix (X Y : ℝ) (δ : Fin 3 → ℝ) : ℝ :=
  (2 * ((X + Y) / 4 - dB X Y) - 2 * (Y / 4 - dA X Y)) * (δ 0 * δ 1) +
    (2 * ((X + Y) / 4 - dB X Y) - 2 * (X / 4 - dC X Y)) * (δ 1 * δ 2) +
    (-(2 * ((X + Y) / 4 - dB X Y))) * (δ 0 * δ 2)

set_option maxHeartbeats 1000000 in
/-- **The expansion**, in the steps of the three walkers. -/
lemma GG_step {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (δ : Fin 3 → ℝ) (hX' : 0 ≤ X + (δ 1 - δ 0))
    (hY' : 0 ≤ Y + (δ 2 - δ 1)) :
    GG (X + (δ 1 - δ 0)) (Y + (δ 2 - δ 1)) ≤ GG X Y +
      (-Gx X Y * δ 0 + (Gx X Y - Gy X Y) * δ 1 + Gy X Y * δ 2) + (∑ i, ew i X Y * δ i ^ 2) +
      mix X Y δ + 14 * ((|δ 1 - δ 0| + |δ 2 - δ 1|) ^ 3 * (1 + (|δ 1 - δ 0| + |δ 2 - δ 1|)) ^ 3) := by
  have hS0 : 0 < 1 + X + Y := by linarith
  have h1 := (abs_le.1 (rest_le hX hY hX' hY')).1
  have h2 : (X + (δ 1 - δ 0)) * (Y + (δ 2 - δ 1)) * (X + (δ 1 - δ 0) + (Y + (δ 2 - δ 1))) / 4 -
      (X * Y * (X + Y) / 4 + ((2 * X * Y + Y ^ 2) / 4 * (δ 1 - δ 0) + (2 * X * Y + X ^ 2) / 4 * (δ 2 - δ 1)) +
        (Y / 4 * (δ 1 - δ 0) ^ 2 + 2 * ((X + Y) / 4) * ((δ 1 - δ 0) * (δ 2 - δ 1)) + X / 4 * (δ 2 - δ 1) ^ 2)) =
      (δ 1 - δ 0) * (δ 2 - δ 1) * ((δ 1 - δ 0) + (δ 2 - δ 1)) / 4 := by ring
  set p := |δ 1 - δ 0| + |δ 2 - δ 1| with hp
  have hx0 := abs_nonneg (δ 1 - δ 0)
  have hy0 := abs_nonneg (δ 2 - δ 1)
  have hp0 : 0 ≤ p := by positivity
  have h3 : (δ 1 - δ 0) * (δ 2 - δ 1) * ((δ 1 - δ 0) + (δ 2 - δ 1)) / 4 ≤ p ^ 3 * (1 + p) ^ 3 := by
    have s1 : |(δ 1 - δ 0) + (δ 2 - δ 1)| ≤ p := abs_add_le _ _
    have s2 : |(δ 1 - δ 0) * (δ 2 - δ 1)| ≤ p * p := by
      rw [abs_mul]; gcongr <;> linarith
    have s3 : (δ 1 - δ 0) * (δ 2 - δ 1) * ((δ 1 - δ 0) + (δ 2 - δ 1)) ≤ p * p * p := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; gcongr
    have s4 : (1 : ℝ) ≤ (1 + p) ^ 3 := one_le_pow₀ (by linarith)
    have s5 : p ^ 3 * 1 ≤ p ^ 3 * (1 + p) ^ 3 := by gcongr
    have s6 : 0 ≤ p ^ 3 := by positivity
    linarith [show p * p * p = p ^ 3 by ring]
  have h4 : (X + (δ 1 - δ 0)) * (Y + (δ 2 - δ 1)) =
      X * Y + (X * (δ 2 - δ 1) + Y * (δ 1 - δ 0)) + (δ 1 - δ 0) * (δ 2 - δ 1) := by ring
  have h5 : 1 + (X + (δ 1 - δ 0)) + (Y + (δ 2 - δ 1)) = 1 + X + Y + ((δ 1 - δ 0) + (δ 2 - δ 1)) := by ring
  have h6 : (2 * (X * Y) * (X * (δ 2 - δ 1) + Y * (δ 1 - δ 0)) / (1 + X + Y) -
      (X * Y) ^ 2 * ((δ 1 - δ 0) + (δ 2 - δ 1)) / (1 + X + Y) ^ 2) =
      (2 * X * Y ^ 2 / (1 + X + Y) - (X * Y) ^ 2 / (1 + X + Y) ^ 2) * (δ 1 - δ 0) +
      (2 * X ^ 2 * Y / (1 + X + Y) - (X * Y) ^ 2 / (1 + X + Y) ^ 2) * (δ 2 - δ 1) := by
    field_simp; ring
  have h7 : (((X * (δ 2 - δ 1) + Y * (δ 1 - δ 0)) ^ 2 + 2 * (X * Y) * ((δ 1 - δ 0) * (δ 2 - δ 1))) / (1 + X + Y) -
        2 * (X * Y) * (X * (δ 2 - δ 1) + Y * (δ 1 - δ 0)) * ((δ 1 - δ 0) + (δ 2 - δ 1)) / (1 + X + Y) ^ 2 +
        (X * Y) ^ 2 * ((δ 1 - δ 0) + (δ 2 - δ 1)) ^ 2 / (1 + X + Y) ^ 3) =
      dA X Y * (δ 1 - δ 0) ^ 2 + 2 * dB X Y * ((δ 1 - δ 0) * (δ 2 - δ 1)) + dC X Y * (δ 2 - δ 1) ^ 2 := by
    unfold dA dB dC dB1 dB2 dB3
    field_simp; ring
  have h8 : (∑ i, ew i X Y * δ i ^ 2) + mix X Y δ = (Y / 4 - dA X Y) * (δ 1 - δ 0) ^ 2 +
      2 * ((X + Y) / 4 - dB X Y) * ((δ 1 - δ 0) * (δ 2 - δ 1)) + (X / 4 - dC X Y) * (δ 2 - δ 1) ^ 2 := by
    rw [Fin.sum_univ_three]; simp [ew, mix]; ring
  rw [h6, h7] at h1
  have h9 : -Gx X Y * δ 0 + (Gx X Y - Gy X Y) * δ 1 + Gy X Y * δ 2 =
      Gx X Y * (δ 1 - δ 0) + Gy X Y * (δ 2 - δ 1) := by ring
  rw [h9, add_assoc (GG X Y + _) _ (mix X Y δ), h8]
  unfold GG Gx Gy
  have h10 : ((X + (δ 1 - δ 0)) * (Y + (δ 2 - δ 1))) ^ 2 /
        (1 + (X + (δ 1 - δ 0)) + (Y + (δ 2 - δ 1))) =
      (X * Y + (X * (δ 2 - δ 1) + Y * (δ 1 - δ 0)) + (δ 1 - δ 0) * (δ 2 - δ 1)) ^ 2 /
        (1 + X + Y + ((δ 1 - δ 0) + (δ 2 - δ 1))) := by rw [h4, h5]
  rw [h10]
  generalize (X * Y + (X * (δ 2 - δ 1) + Y * (δ 1 - δ 0)) + (δ 1 - δ 0) * (δ 2 - δ 1)) ^ 2 /
    (1 + X + Y + ((δ 1 - δ 0) + (δ 2 - δ 1))) = P' at *
  generalize dA X Y = a at *
  generalize dB X Y = b at *
  generalize dC X Y = c at *
  generalize (X * Y) ^ 2 / (1 + X + Y) = P at *
  generalize 2 * X * Y ^ 2 / (1 + X + Y) - (X * Y) ^ 2 / (1 + X + Y) ^ 2 = q1 at *
  generalize 2 * X ^ 2 * Y / (1 + X + Y) - (X * Y) ^ 2 / (1 + X + Y) ^ 2 = q2 at *
  generalize p ^ 3 * (1 + p) ^ 3 = R at *
  generalize δ 1 - δ 0 = x at *
  generalize δ 2 - δ 1 = y at *
  linarith

lemma mix_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    |2 * ((X + Y) / 4 - dB X Y) - 2 * (Y / 4 - dA X Y)| ≤ 12 * (1 + X + Y) ∧
    |2 * ((X + Y) / 4 - dB X Y) - 2 * (X / 4 - dC X Y)| ≤ 12 * (1 + X + Y) ∧
    |-(2 * ((X + Y) / 4 - dB X Y))| ≤ 12 * (1 + X + Y) := by
  have a1 := lp_dA.nn X Y hX hY
  have a2 := lp_dA.le X Y hX hY
  have b1 := lp_dB1.nn X Y hX hY
  have b2 := lp_dB1.le X Y hX hY
  have b3 := lp_dB2.nn X Y hX hY
  have b4 := lp_dB2.le X Y hX hY
  have b5 := lp_dB3.nn X Y hX hY
  have b6 := lp_dB3.le X Y hX hY
  have c1 := lp_dC.nn X Y hX hY
  have c2 := lp_dC.le X Y hX hY
  unfold dB
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

end Coin
