import conjectures.polyhedral_genus_half.Signs

/-! # When a triangle and a segment cross -/

namespace AlmostDisjoint

/-- `c` is an affine dependence between the points with indices in `S`. -/
structure Dep (q : ℝ) (L : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) : Prop where
  one : ∑ x ∈ S, c x = 0
  idx : ∑ x ∈ S, c x * x = 0
  fst : ∑ x ∈ S, c x * U q L x = 0
  snd : ∑ x ∈ S, c x * V q L x = 0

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

/-- The triangle `t₁ < t₂ < t₃` and the segment `e₁ < e₂` cross. -/
def Crossing (L t₁ t₂ t₃ e₁ e₂ : ℕ) : Prop :=
  (t₁ < e₁ ∧ e₁ < t₂ ∧ t₂ < e₂ ∧ e₂ < t₃ ∧ (L < t₁ + e₁ + e₂ ∨ e₁ + t₂ + t₃ < L)) ∨
  (e₁ < t₁ ∧ t₁ < e₂ ∧ e₂ < t₂ ∧ e₁ + t₁ + t₂ < L ∧ L < e₁ + t₁ + t₃) ∨
  (e₁ < t₁ ∧ t₂ < e₂ ∧ e₂ < t₃ ∧ e₁ + t₁ + t₃ < L ∧ L < e₁ + t₂ + t₃) ∨
  (t₂ < e₁ ∧ e₁ < t₃ ∧ t₃ < e₂ ∧ t₁ + e₁ + e₂ < L ∧ L < t₂ + e₁ + e₂)

/-- the numbers that are used: no sum of three of them is `L` or reaches `2 L` -/
def Nice (L a : ℕ) : Prop := 3 ≤ a % 8 ∧ a % 8 ≤ 5 ∧ 3 * a < 2 * L

theorem no_tie {L N x y w : ℕ} (hN : N % 8 = 0) (ox : Nice L x) (oy : Nice L y) (ow : Nice L w) :
    x + y + w ≠ N := by
  intro h
  unfold Nice at ox oy ow
  have h1 : 8 * (((N / 8 : ℕ) : ℤ) - (x / 8 : ℕ) - (y / 8 : ℕ) - (w / 8 : ℕ)) =
      (x % 8 : ℕ) + (y % 8 : ℕ) + (w % 8 : ℕ) := by omega
  omega

/-- Five ordered points: signs of neighbouring coefficients against the five sums. -/
theorem five_ordered {q : ℝ} {L a b c d e : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hq : 24 * (L : ℝ) < q) (hL : L % 8 = 0)
    (oa : Nice L a) (ob : Nice L b) (oc : Nice L c) (od : Nice L d) (oe : Nice L e)
    {r s t u v : ℝ}
    (e1 : r + s + t + u + v = 0) (e2 : r * a + s * b + t * c + u * d + v * e = 0)
    (e3 : r * U q L a + s * U q L b + t * U q L c + u * U q L d + v * U q L e = 0)
    (e4 : r * V q L a + s * V q L b + t * V q L c + u * V q L d + v * V q L e = 0)
    {i j k l m : ℕ}
    (hi : i = 1 ∧ 0 < r ∨ i = 0 ∧ r < 0) (hj : j = 1 ∧ 0 < s ∨ j = 0 ∧ s < 0)
    (hk : k = 1 ∧ 0 < t ∨ k = 0 ∧ t < 0) (hl : l = 1 ∧ 0 < u ∨ l = 0 ∧ u < 0)
    (hm : m = 1 ∧ 0 < v ∨ m = 0 ∧ v < 0) :
    ((i + j) % 2 = 0 ∧ (L < a + c + e ∧ b + c + e < L ∨ a + c + e < L ∧ L < b + c + e) ∨
      (i + j) % 2 = 1 ∧ (L < a + c + e ∧ L < b + c + e ∨ a + c + e < L ∧ b + c + e < L)) ∧
    ((j + k) % 2 = 0 ∧ (L < a + b + e ∧ a + c + e < L ∨ a + b + e < L ∧ L < a + c + e) ∨
      (j + k) % 2 = 1 ∧ (L < a + b + e ∧ L < a + c + e ∨ a + b + e < L ∧ a + c + e < L)) ∧
    (k + l) % 2 = 1 ∧
    ((l + m) % 2 = 0 ∧ (L < a + b + d ∧ a + b + e < L ∨ a + b + d < L ∧ L < a + b + e) ∨
      (l + m) % 2 = 1 ∧ (L < a + b + d ∧ L < a + b + e ∨ a + b + d < L ∧ a + b + e < L)) := by
  obtain ⟨c1, c2, c3, c4⟩ := cramer e1 e2 e3 e4
  have sg : ∀ {x y z w : ℕ}, x < y → y < z → z < w → Nice L x → Nice L y → Nice L z → Nice L w →
      (0 < D q L x y z w ∧ L < x + y + w) ∨ (D q L x y z w < 0 ∧ x + y + w < L) := by
    intro x y z w h1 h2 h3 ox oy oz ow
    have hw : w < L := by unfold Nice at ow; omega
    have hx : x + z + w < 2 * L := by unfold Nice at ox oz ow; omega
    rcases D_sign h1 h2 h3 hw hq (no_tie hL ox oy ow) (by omega) with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr ⟨h.1, h.2.resolve_right (by omega)⟩
  have s1 := sg hbc hcd hde ob oc od oe
  have s2 := sg (hab.trans hbc) hcd hde oa oc od oe
  have s3 := sg hab (hbc.trans hcd) hde oa ob od oe
  have s4 := sg hab hbc (hcd.trans hde) oa ob oc oe
  have s5 := sg hab hbc hcd oa ob oc od
  have p1 := parity c1 hi hj s2 s1
  have p2 := parity c2 hj hk s3 s2
  have p3 := parity c3 hk hl s4 s3
  have p4 := parity c4 hl hm s5 s4
  clear hi hj hk hl hm s1 s2 s3 s4 s5 c1 c2 c3 c4 e1 e2 e3 e4 hq sg
  refine ⟨p1, p2, ?_, p4⟩
  omega

/-- A triangle and a segment that do not cross have no dependence with their signs. -/
theorem no_dep {q : ℝ} {L t₁ t₂ t₃ e₁ e₂ : ℕ} (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h : e₁ < e₂)
    (n1 : e₁ ≠ t₁) (n2 : e₁ ≠ t₂) (n3 : e₁ ≠ t₃) (n4 : e₂ ≠ t₁) (n5 : e₂ ≠ t₂) (n6 : e₂ ≠ t₃)
    (hq : 24 * (L : ℝ) < q) (hL : L % 8 = 0)
    (o1 : Nice L t₁) (o2 : Nice L t₂) (o3 : Nice L t₃) (o4 : Nice L e₁) (o5 : Nice L e₂)
    (hc : ¬ Crossing L t₁ t₂ t₃ e₁ e₂) {r s t u v : ℝ}
    (p1 : 0 < r) (p2 : 0 < s) (p3 : 0 < t) (p4 : u < 0) (p5 : v < 0)
    (e1 : r + s + t + u + v = 0) (e2 : r * t₁ + s * t₂ + t * t₃ + u * e₁ + v * e₂ = 0)
    (e3 : r * U q L t₁ + s * U q L t₂ + t * U q L t₃ + u * U q L e₁ + v * U q L e₂ = 0)
    (e4 : r * V q L t₁ + s * V q L t₂ + t * V q L t₃ + u * V q L e₁ + v * V q L e₂ = 0) :
    False := by
  have P : ∀ {x : ℝ}, 0 < x → 1 = 1 ∧ 0 < x ∨ 1 = 0 ∧ x < 0 := fun h => Or.inl ⟨rfl, h⟩
  have N : ∀ {x : ℝ}, x < 0 → 0 = 1 ∧ 0 < x ∨ 0 = 0 ∧ x < 0 := fun h => Or.inr ⟨rfl, h⟩
  unfold Crossing at hc
  rcases lt_or_gt_of_ne n1 with a1 | a1
  · rcases lt_or_gt_of_ne n4 with b1 | b1
    · have := five_ordered h b1 h12 h23 hq hL o4 o5 o1 o2 o3 (r := u) (s := v) (t := r) (u := s)
        (v := t) (by linarith) (by linarith) (by linarith) (by linarith) (N p4) (N p5) (P p1)
        (P p2) (P p3)
      omega
    rcases lt_or_gt_of_ne n5 with b2 | b2
    · have := five_ordered a1 b1 b2 h23 hq hL o4 o1 o5 o2 o3 (r := u) (s := r) (t := v) (u := s)
        (v := t) (by linarith) (by linarith) (by linarith) (by linarith) (N p4) (P p1) (N p5)
        (P p2) (P p3)
      omega
    rcases lt_or_gt_of_ne n6 with b3 | b3
    · have := five_ordered a1 h12 b2 b3 hq hL o4 o1 o2 o5 o3 (r := u) (s := r) (t := s) (u := v)
        (v := t) (by linarith) (by linarith) (by linarith) (by linarith) (N p4) (P p1) (P p2)
        (N p5) (P p3)
      omega
    · have := five_ordered a1 h12 h23 b3 hq hL o4 o1 o2 o3 o5 (r := u) (s := r) (t := s) (u := t)
        (v := v) (by linarith) (by linarith) (by linarith) (by linarith) (N p4) (P p1) (P p2)
        (P p3) (N p5)
      omega
  rcases lt_or_gt_of_ne n2 with a2 | a2
  · rcases lt_or_gt_of_ne n5 with b2 | b2
    · have := five_ordered a1 h b2 h23 hq hL o1 o4 o5 o2 o3 (r := r) (s := u) (t := v) (u := s)
        (v := t) (by linarith) (by linarith) (by linarith) (by linarith) (P p1) (N p4) (N p5)
        (P p2) (P p3)
      omega
    rcases lt_or_gt_of_ne n6 with b3 | b3
    · have := five_ordered a1 a2 b2 b3 hq hL o1 o4 o2 o5 o3 (r := r) (s := u) (t := s) (u := v)
        (v := t) (by linarith) (by linarith) (by linarith) (by linarith) (P p1) (N p4) (P p2)
        (N p5) (P p3)
      omega
    · have := five_ordered a1 a2 h23 b3 hq hL o1 o4 o2 o3 o5 (r := r) (s := u) (t := s) (u := t)
        (v := v) (by linarith) (by linarith) (by linarith) (by linarith) (P p1) (N p4) (P p2)
        (P p3) (N p5)
      omega
  rcases lt_or_gt_of_ne n3 with a3 | a3
  · rcases lt_or_gt_of_ne n6 with b3 | b3
    · have := five_ordered h12 a2 h b3 hq hL o1 o2 o4 o5 o3 (r := r) (s := s) (t := u) (u := v)
        (v := t) (by linarith) (by linarith) (by linarith) (by linarith) (P p1) (P p2) (N p4)
        (N p5) (P p3)
      omega
    · have := five_ordered h12 a2 a3 b3 hq hL o1 o2 o4 o3 o5 (r := r) (s := s) (t := u) (u := t)
        (v := v) (by linarith) (by linarith) (by linarith) (by linarith) (P p1) (P p2) (N p4)
        (P p3) (N p5)
      omega
  · have := five_ordered h12 h23 a3 h hq hL o1 o2 o3 o4 o5 (r := r) (s := s) (t := t) (u := u)
      (v := v) (by linarith) (by linarith) (by linarith) (by linarith) (P p1) (P p2) (P p3)
      (N p4) (N p5)
    omega

end AlmostDisjoint
