import conjectures.almost_disjoint_triangles.Signs

/-! # A dependence between five points never separates a triangle of the family -/

namespace AlmostDisjoint

/-- `c` is an affine dependence between the points with indices in `S`. -/
structure Dep (q : ℝ) (L : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) : Prop where
  one : ∑ x ∈ S, c x = 0
  idx : ∑ x ∈ S, c x * x = 0
  fst : ∑ x ∈ S, c x * U q L x = 0
  snd : ∑ x ∈ S, c x * V q L x = 0

/-- the sums that occur for the triangles of the family -/
def Good (L s : ℕ) : Prop := s + 1 = L ∨ s = L + 1 ∨ s + 1 = 2 * L ∨ s = 2 * L + 1

/-- Signs of `D` read off from linear inequalities. -/
theorem D_sign {q : ℝ} {L a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < L)
    (hq : 24 * (L : ℝ) < q) (h1 : a + b + d ≠ L) (h2 : a + c + d ≠ 2 * L) :
    (0 < D q L a b c d ∧ L < a + b + d ∧ a + c + d < 2 * L) ∨
    (D q L a b c d < 0 ∧ (a + b + d < L ∨ 2 * L < a + c + d)) := by
  rcases lt_or_gt_of_ne h1 with h | h
  · exact Or.inr ⟨D_neg_low hab hbc hcd hd hq h, Or.inl h⟩
  · rcases lt_or_gt_of_ne h2 with h' | h'
    · exact Or.inl ⟨D_pos hab hbc hcd hd hq h h', h, h'⟩
    · exact Or.inr ⟨D_neg_high hab hbc hcd hd hq h', Or.inr h'⟩

/-- Cramer's rule for neighbouring coefficients. -/
theorem cramer {q : ℝ} {L a b c d e : ℕ} {r s t u v : ℝ}
    (e1 : r + s + t + u + v = 0) (e2 : r * a + s * b + t * c + u * d + v * e = 0)
    (e3 : r * U q L a + s * U q L b + t * U q L c + u * U q L d + v * U q L e = 0)
    (e4 : r * V q L a + s * V q L b + t * V q L c + u * V q L d + v * V q L e = 0) :
    r * D q L a c d e = -(s * D q L b c d e) ∧ s * D q L a b d e = -(t * D q L a c d e) ∧
    t * D q L a b c e = -(u * D q L a b d e) ∧ u * D q L a b c d = -(v * D q L a b c e) := by
  have key : ∀ (x y z : ℕ), r * D q L a x y z + s * D q L b x y z + t * D q L c x y z
      + u * D q L d x y z + v * D q L e x y z = 0 := by
    intro x y z
    unfold D M
    linear_combination
      ((U q L x * V q L y - U q L y * V q L x) * (z : ℝ)
        - (U q L x * V q L z - U q L z * V q L x) * (y : ℝ)
        + (U q L y * V q L z - U q L z * V q L y) * (x : ℝ)) * e1
      - ((U q L x * V q L y - U q L y * V q L x) - (U q L x * V q L z - U q L z * V q L x)
        + (U q L y * V q L z - U q L z * V q L y)) * e2
      + (V q L x * ((z : ℝ) - y) - V q L y * ((z : ℝ) - x) + V q L z * ((y : ℝ) - x)) * e3
      - (U q L x * ((z : ℝ) - y) - U q L y * ((z : ℝ) - x) + U q L z * ((y : ℝ) - x)) * e4
  have rep1 : ∀ x y : ℕ, D q L x x y y = 0 := by intro x y; unfold D M; ring
  have swap12 : ∀ x y z w : ℕ, D q L y x z w = -D q L x y z w := by
    intro x y z w; unfold D M; ring
  have swap23 : ∀ x y z w : ℕ, D q L x z y w = -D q L x y z w := by
    intro x y z w; unfold D M; ring
  have swap34 : ∀ x y z w : ℕ, D q L x y w z = -D q L x y z w := by
    intro x y z w; unfold D M; ring
  have z12 : ∀ x y z : ℕ, D q L x x y z = 0 := by intro x y z; unfold D M; ring
  have z13 : ∀ x y z : ℕ, D q L x y x z = 0 := by intro x y z; unfold D M; ring
  have z14 : ∀ x y z : ℕ, D q L x y z x = 0 := by intro x y z; unfold D M; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key c d e
    rw [z12, z13, z14] at this; linarith
  · have := key a d e
    rw [z12, z13, z14, swap12 a b d e, swap12 a c d e] at this; linarith
  · have := key a b e
    rw [z12, z13, z14, swap12 a c b e, swap23 a b c e, swap12 a d b e, swap23 a b d e] at this
    linarith
  · have := key a b c
    rw [z12, z13, z14, swap12 a d b c, swap23 a b d c, swap34 a b c d, swap12 a e b c,
      swap23 a b e c, swap34 a b c e] at this
    linarith

/-- Signs of neighbouring coefficients and determinants, counted modulo 2. -/
theorem parity {r s X Y : ℝ} {P N P' N' : Prop} (h : r * X = -(s * Y)) {i j : ℕ}
    (hi : i = 1 ∧ 0 < r ∨ i = 0 ∧ r < 0) (hj : j = 1 ∧ 0 < s ∨ j = 0 ∧ s < 0)
    (hX : 0 < X ∧ P ∨ X < 0 ∧ N) (hY : 0 < Y ∧ P' ∨ Y < 0 ∧ N') :
    ((i + j) % 2 = 0 ∧ (P ∧ N' ∨ N ∧ P')) ∨ ((i + j) % 2 = 1 ∧ (P ∧ P' ∨ N ∧ N')) := by
  rcases hi with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;> rcases hj with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ <;>
  rcases hX with ⟨hX, p⟩ | ⟨hX, p⟩ <;> rcases hY with ⟨hY, p'⟩ | ⟨hY, p'⟩ <;>
  first
  | exact Or.inl ⟨rfl, Or.inl ⟨p, p'⟩⟩
  | exact Or.inl ⟨rfl, Or.inr ⟨p, p'⟩⟩
  | exact Or.inr ⟨rfl, Or.inl ⟨p, p'⟩⟩
  | exact Or.inr ⟨rfl, Or.inr ⟨p, p'⟩⟩
  | (exfalso; nlinarith [mul_pos hr hX, mul_pos hs hY])
  | (exfalso; nlinarith [mul_pos hr hX, mul_pos_of_neg_of_neg hs hY])
  | (exfalso; nlinarith [mul_neg_of_neg_of_pos hr hX, mul_neg_of_neg_of_pos hs hY])
  | (exfalso; nlinarith [mul_neg_of_neg_of_pos hr hX, mul_neg_of_pos_of_neg hs hY])
  | (exfalso; nlinarith [mul_neg_of_pos_of_neg hr hX, mul_neg_of_neg_of_pos hs hY])
  | (exfalso; nlinarith [mul_neg_of_pos_of_neg hr hX, mul_neg_of_pos_of_neg hs hY])
  | (exfalso; nlinarith [mul_pos_of_neg_of_neg hr hX, mul_pos hs hY])
  | (exfalso; nlinarith [mul_pos_of_neg_of_neg hr hX, mul_pos_of_neg_of_neg hs hY])

/-- five ordered points: the three positive ones do not form a triangle of the family -/
theorem five_ordered {q : ℝ} {L a b c d e : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (he : e < L) (hq : 24 * (L : ℝ) < q) (hL : L % 2 = 0)
    (oa : a % 2 = 1) (ob : b % 2 = 1) (oc : c % 2 = 1) (od : d % 2 = 1) (oe : e % 2 = 1)
    {r s t u v : ℝ}
    (e1 : r + s + t + u + v = 0) (e2 : r * a + s * b + t * c + u * d + v * e = 0)
    (e3 : r * U q L a + s * U q L b + t * U q L c + u * U q L d + v * U q L e = 0)
    (e4 : r * V q L a + s * V q L b + t * V q L c + u * V q L d + v * V q L e = 0)
    {i j k l m : ℕ}
    (hi : i = 1 ∧ 0 < r ∨ i = 0 ∧ r < 0) (hj : j = 1 ∧ 0 < s ∨ j = 0 ∧ s < 0)
    (hk : k = 1 ∧ 0 < t ∨ k = 0 ∧ t < 0) (hl : l = 1 ∧ 0 < u ∨ l = 0 ∧ u < 0)
    (hm : m = 1 ∧ 0 < v ∨ m = 0 ∧ v < 0) (h3 : i + j + k + l + m = 3)
    (hg : Good L (i * a + j * b + k * c + l * d + m * e)) : False := by
  obtain ⟨c1, c2, c3, c4⟩ := cramer e1 e2 e3 e4
  have hL' : (2 * L) % 2 = 0 := by omega
  have s1 := D_sign hbc hcd hde he hq (by omega) (by omega)
  have s2 := D_sign (hab.trans hbc) hcd hde he hq (by omega) (by omega)
  have s3 := D_sign hab (hbc.trans hcd) hde he hq (by omega) (by omega)
  have s4 := D_sign hab hbc (hcd.trans hde) he hq (by omega) (by omega)
  have s5 := D_sign hab hbc hcd (hde.trans he) hq (by omega) (by omega)
  have p1 := parity c1 hi hj s2 s1
  have p2 := parity c2 hj hk s3 s2
  have p3 := parity c3 hk hl s4 s3
  have p4 := parity c4 hl hm s5 s4
  have bi : i = 0 ∨ i = 1 := by omega
  have bj : j = 0 ∨ j = 1 := by omega
  have bk : k = 0 ∨ k = 1 := by omega
  have bl : l = 0 ∨ l = 1 := by omega
  have bm : m = 0 ∨ m = 1 := by omega
  clear hi hj hk hl hm s1 s2 s3 s4 s5 c1 c2 c3 c4 e1 e2 e3 e4 hq
  unfold Good at hg
  rcases bi with rfl | rfl <;> rcases bj with rfl | rfl <;> rcases bk with rfl | rfl <;>
  rcases bl with rfl | rfl <;> rcases bm with rfl | rfl <;>
  omega

end AlmostDisjoint
