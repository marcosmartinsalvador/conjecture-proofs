import Mathlib.Tactic

/-! # Signs of the four-point determinants

The points are `(u x, v x, x)` for odd `x < L = 2n`, with
`u x = q^(2L-x) + q^(2x)` and `v x = q^(L+x) + q^(2L-2x)`. -/

namespace AlmostDisjoint

/-- first coordinate -/
def U (q : ℝ) (L x : ℕ) : ℝ := q ^ (2 * L - x) + q ^ (2 * x)

/-- second coordinate -/
def V (q : ℝ) (L x : ℕ) : ℝ := q ^ (L + x) + q ^ (2 * L - 2 * x)

/-- two by two minor -/
def M (q : ℝ) (L x y : ℕ) : ℝ := U q L x * V q L y - U q L y * V q L x

/-- four by four determinant of the rows `(1, x, u, v)` -/
def D (q : ℝ) (L a b c d : ℕ) : ℝ :=
  M q L a b * ((d : ℝ) - c) - M q L a c * ((d : ℝ) - b) + M q L a d * ((c : ℝ) - b)
    + M q L b c * ((d : ℝ) - a) - M q L b d * ((c : ℝ) - a) + M q L c d * ((b : ℝ) - a)

/-- the product `u x * v y` is a sum of four powers -/
theorem UV (q : ℝ) {L x y : ℕ} (hx : x < L) (hy : y < L) :
    U q L x * V q L y = q ^ (3 * L + y - x) + q ^ (4 * L - x - 2 * y) + q ^ (L + 2 * x + y)
      + q ^ (2 * L + 2 * x - 2 * y) := by
  unfold U V
  rw [add_mul, mul_add, mul_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  rw [show 2 * L - x + (L + y) = 3 * L + y - x by omega,
    show 2 * L - x + (2 * L - 2 * y) = 4 * L - x - 2 * y by omega,
    show 2 * x + (L + y) = L + 2 * x + y by omega,
    show 2 * x + (2 * L - 2 * y) = 2 * L + 2 * x - 2 * y by omega]
  ring

/-- a power with exponent at most `E` lies between `0` and `q^E` -/
theorem pw {q : ℝ} (hq : 1 ≤ q) {e E : ℕ} (h : e ≤ E) : 0 ≤ q ^ e ∧ q ^ e ≤ q ^ E :=
  ⟨by positivity, pow_le_pow_right₀ hq h⟩

/-- a minor all of whose powers have exponent at most `E` -/
theorem Msmall {q : ℝ} (hq : 1 ≤ q) {L x y E : ℕ} (hxy : x < y) (hy : y < L)
    (h1 : 3 * L + y - x ≤ E) (h2 : 4 * L - 2 * x - y ≤ E) (h3 : L + x + 2 * y ≤ E) :
    |M q L x y| ≤ 4 * q ^ E := by
  have hx : x < L := hxy.trans hy
  unfold M
  rw [UV q hx hy, UV q hy hx]
  obtain ⟨a1, b1⟩ := pw hq (show 3 * L + y - x ≤ E by omega)
  obtain ⟨a2, b2⟩ := pw hq (show 4 * L - x - 2 * y ≤ E by omega)
  obtain ⟨a3, b3⟩ := pw hq (show L + 2 * x + y ≤ E by omega)
  obtain ⟨a4, b4⟩ := pw hq (show 2 * L + 2 * x - 2 * y ≤ E by omega)
  obtain ⟨a5, b5⟩ := pw hq (show 3 * L + x - y ≤ E by omega)
  obtain ⟨a6, b6⟩ := pw hq (show 4 * L - y - 2 * x ≤ E by omega)
  obtain ⟨a7, b7⟩ := pw hq (show L + 2 * y + x ≤ E by omega)
  obtain ⟨a8, b8⟩ := pw hq (show 2 * L + 2 * y - 2 * x ≤ E by omega)
  rw [abs_le]
  constructor <;> linarith

/-- the minor is led by `+ q^(3L+y-x)` -/
theorem Mpos {q : ℝ} (hq : 1 ≤ q) {L x y E : ℕ} (hxy : x < y) (hy : y < L)
    (h1 : 3 * L + y - x = E + 1) (h2 : 4 * L - 2 * x - y ≤ E) (h3 : L + x + 2 * y ≤ E) :
    q ^ (E + 1) - 4 * q ^ E ≤ M q L x y := by
  have hx : x < L := hxy.trans hy
  unfold M
  rw [UV q hx hy, UV q hy hx, h1]
  obtain ⟨a2, b2⟩ := pw hq (show 4 * L - x - 2 * y ≤ E by omega)
  obtain ⟨a3, b3⟩ := pw hq (show L + 2 * x + y ≤ E by omega)
  obtain ⟨a4, b4⟩ := pw hq (show 2 * L + 2 * x - 2 * y ≤ E by omega)
  obtain ⟨a5, b5⟩ := pw hq (show 3 * L + x - y ≤ E by omega)
  obtain ⟨a6, b6⟩ := pw hq (show 4 * L - y - 2 * x ≤ E by omega)
  obtain ⟨a7, b7⟩ := pw hq (show L + 2 * y + x ≤ E by omega)
  obtain ⟨a8, b8⟩ := pw hq (show 2 * L + 2 * y - 2 * x ≤ E by omega)
  linarith

/-- the minor is led by `- q^(4L-2x-y)` -/
theorem MnegLow {q : ℝ} (hq : 1 ≤ q) {L x y E : ℕ} (hxy : x < y) (hy : y < L)
    (h1 : 3 * L + y - x ≤ E) (h2 : 4 * L - y - 2 * x = E + 1) (h3 : L + x + 2 * y ≤ E) :
    M q L x y ≤ -q ^ (E + 1) + 4 * q ^ E := by
  have hx : x < L := hxy.trans hy
  unfold M
  rw [UV q hx hy, UV q hy hx, h2]
  obtain ⟨a1, b1⟩ := pw hq (show 3 * L + y - x ≤ E by omega)
  obtain ⟨a2, b2⟩ := pw hq (show 4 * L - x - 2 * y ≤ E by omega)
  obtain ⟨a3, b3⟩ := pw hq (show L + 2 * x + y ≤ E by omega)
  obtain ⟨a4, b4⟩ := pw hq (show 2 * L + 2 * x - 2 * y ≤ E by omega)
  obtain ⟨a5, b5⟩ := pw hq (show 3 * L + x - y ≤ E by omega)
  obtain ⟨a7, b7⟩ := pw hq (show L + 2 * y + x ≤ E by omega)
  obtain ⟨a8, b8⟩ := pw hq (show 2 * L + 2 * y - 2 * x ≤ E by omega)
  linarith

/-- the minor is led by `- q^(L+x+2y)` -/
theorem MnegHigh {q : ℝ} (hq : 1 ≤ q) {L x y E : ℕ} (hxy : x < y) (hy : y < L)
    (h1 : 3 * L + y - x ≤ E) (h2 : 4 * L - 2 * x - y ≤ E) (h3 : L + 2 * y + x = E + 1) :
    M q L x y ≤ -q ^ (E + 1) + 4 * q ^ E := by
  have hx : x < L := hxy.trans hy
  unfold M
  rw [UV q hx hy, UV q hy hx, h3]
  obtain ⟨a1, b1⟩ := pw hq (show 3 * L + y - x ≤ E by omega)
  obtain ⟨a2, b2⟩ := pw hq (show 4 * L - x - 2 * y ≤ E by omega)
  obtain ⟨a3, b3⟩ := pw hq (show L + 2 * x + y ≤ E by omega)
  obtain ⟨a4, b4⟩ := pw hq (show 2 * L + 2 * x - 2 * y ≤ E by omega)
  obtain ⟨a5, b5⟩ := pw hq (show 3 * L + x - y ≤ E by omega)
  obtain ⟨a6, b6⟩ := pw hq (show 4 * L - y - 2 * x ≤ E by omega)
  obtain ⟨a8, b8⟩ := pw hq (show 2 * L + 2 * y - 2 * x ≤ E by omega)
  linarith

/-- a small minor times a weight between `0` and `L` -/
theorem wgt {m w B : ℝ} {L : ℝ} (hm : |m| ≤ B) (h0 : 0 ≤ w) (hw : w ≤ L) :
    |m * w| ≤ B * L := by
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul hm hw h0 ((abs_nonneg m).trans hm)

variable {q : ℝ} {L a b c d : ℕ}

theorem D_pos (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < L) (hq : 24 * (L : ℝ) < q)
    (h1 : L < a + b + d) (h2 : a + c + d < 2 * L) : 0 < D q L a b c d := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨E, hE⟩ : ∃ E, 3 * L + d - a = E + 1 := ⟨3 * L + d - a - 1, by omega⟩
  have ab : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have bc : (b : ℝ) + 1 ≤ c := by exact_mod_cast hbc
  have cd : (c : ℝ) + 1 ≤ d := by exact_mod_cast hcd
  have dL : (d : ℝ) ≤ L := by exact_mod_cast hd.le
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have t1 := wgt (Msmall (L := L) (E := E) hq1 hab (by omega) (by omega) (by omega) (by omega))
    (show (0 : ℝ) ≤ d - c by linarith) (show (d : ℝ) - c ≤ L by linarith)
  have t2 := wgt (Msmall (L := L) (E := E) hq1 (hab.trans hbc) (by omega) (by omega)
    (by omega) (by omega))
    (show (0 : ℝ) ≤ d - b by linarith) (show (d : ℝ) - b ≤ L by linarith)
  have t4 := wgt (Msmall (L := L) (E := E) hq1 hbc (by omega) (by omega) (by omega) (by omega))
    (show (0 : ℝ) ≤ d - a by linarith) (show (d : ℝ) - a ≤ L by linarith)
  have t5 := wgt (Msmall (L := L) (E := E) hq1 (hbc.trans hcd) (by omega) (by omega)
    (by omega) (by omega))
    (show (0 : ℝ) ≤ c - a by linarith) (show (c : ℝ) - a ≤ L by linarith)
  have t6 := wgt (Msmall (L := L) (E := E) hq1 hcd (by omega) (by omega) (by omega) (by omega))
    (show (0 : ℝ) ≤ b - a by linarith) (show (b : ℝ) - a ≤ L by linarith)
  have t3 := Mpos (E := E) hq1 ((hab.trans hbc).trans hcd) hd hE (by omega) (by omega)
  have hp : 0 < q ^ E := by positivity
  have h24 : 24 * (L : ℝ) * q ^ E < q ^ (E + 1) := by
    rw [pow_succ, mul_comm (q ^ E)]; exact mul_lt_mul_of_pos_right hq hp
  have hLE : q ^ E ≤ L * q ^ E := le_mul_of_one_le_left hp.le hL
  have hMpos : 0 ≤ M q L a d := by linarith
  have t3' : M q L a d ≤ M q L a d * (c - b) := le_mul_of_one_le_right hMpos (by linarith)
  rw [abs_le] at t1 t2 t4 t5 t6
  unfold D
  nlinarith [t1.1, t2.2, t4.1, t5.2, t6.1]

theorem D_neg_low (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < L) (hq : 24 * (L : ℝ) < q)
    (h1 : a + b + d < L) : D q L a b c d < 0 := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨E, hE⟩ : ∃ E, 4 * L - b - 2 * a = E + 1 := ⟨4 * L - b - 2 * a - 1, by omega⟩
  have ab : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have bc : (b : ℝ) + 1 ≤ c := by exact_mod_cast hbc
  have cd : (c : ℝ) + 1 ≤ d := by exact_mod_cast hcd
  have dL : (d : ℝ) ≤ L := by exact_mod_cast hd.le
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have t2 := wgt (Msmall (L := L) (E := E) hq1 (hab.trans hbc) (by omega) (by omega)
    (by omega) (by omega))
    (show (0 : ℝ) ≤ d - b by linarith) (show (d : ℝ) - b ≤ L by linarith)
  have t3 := wgt (Msmall (L := L) (E := E) hq1 ((hab.trans hbc).trans hcd) hd (by omega) (by omega)
    (by omega)) (show (0 : ℝ) ≤ c - b by linarith) (show (c : ℝ) - b ≤ L by linarith)
  have t4 := wgt (Msmall (L := L) (E := E) hq1 hbc (by omega) (by omega) (by omega) (by omega))
    (show (0 : ℝ) ≤ d - a by linarith) (show (d : ℝ) - a ≤ L by linarith)
  have t5 := wgt (Msmall (L := L) (E := E) hq1 (hbc.trans hcd) (by omega) (by omega)
    (by omega) (by omega))
    (show (0 : ℝ) ≤ c - a by linarith) (show (c : ℝ) - a ≤ L by linarith)
  have t6 := wgt (Msmall (L := L) (E := E) hq1 hcd (by omega) (by omega) (by omega) (by omega))
    (show (0 : ℝ) ≤ b - a by linarith) (show (b : ℝ) - a ≤ L by linarith)
  have t1 := MnegLow (E := E) hq1 hab (by omega) (by omega) hE (by omega)
  have hp : 0 < q ^ E := by positivity
  have h24 : 24 * (L : ℝ) * q ^ E < q ^ (E + 1) := by
    rw [pow_succ, mul_comm (q ^ E)]; exact mul_lt_mul_of_pos_right hq hp
  have hLE : q ^ E ≤ L * q ^ E := le_mul_of_one_le_left hp.le hL
  have hMneg : 0 ≤ -M q L a b := by linarith
  have t1' : -M q L a b ≤ -M q L a b * (d - c) := le_mul_of_one_le_right hMneg (by linarith)
  rw [abs_le] at t2 t3 t4 t5 t6
  unfold D
  nlinarith [t2.1, t3.2, t4.2, t5.1, t6.2]

theorem D_neg_high (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < L) (hq : 24 * (L : ℝ) < q)
    (h1 : 2 * L < a + c + d) : D q L a b c d < 0 := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨E, hE⟩ : ∃ E, L + 2 * d + c = E + 1 := ⟨L + 2 * d + c - 1, by omega⟩
  have ab : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have bc : (b : ℝ) + 1 ≤ c := by exact_mod_cast hbc
  have cd : (c : ℝ) + 1 ≤ d := by exact_mod_cast hcd
  have dL : (d : ℝ) ≤ L := by exact_mod_cast hd.le
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have t1 := wgt (Msmall (L := L) (E := E) hq1 hab (by omega) (by omega) (by omega) (by omega))
    (show (0 : ℝ) ≤ d - c by linarith) (show (d : ℝ) - c ≤ L by linarith)
  have t2 := wgt (Msmall (L := L) (E := E) hq1 (hab.trans hbc) (by omega) (by omega)
    (by omega) (by omega))
    (show (0 : ℝ) ≤ d - b by linarith) (show (d : ℝ) - b ≤ L by linarith)
  have t3 := wgt (Msmall (L := L) (E := E) hq1 ((hab.trans hbc).trans hcd) hd (by omega) (by omega)
    (by omega)) (show (0 : ℝ) ≤ c - b by linarith) (show (c : ℝ) - b ≤ L by linarith)
  have t4 := wgt (Msmall (L := L) (E := E) hq1 hbc (by omega) (by omega) (by omega) (by omega))
    (show (0 : ℝ) ≤ d - a by linarith) (show (d : ℝ) - a ≤ L by linarith)
  have t5 := wgt (Msmall (L := L) (E := E) hq1 (hbc.trans hcd) (by omega) (by omega)
    (by omega) (by omega))
    (show (0 : ℝ) ≤ c - a by linarith) (show (c : ℝ) - a ≤ L by linarith)
  have t6 := MnegHigh (E := E) hq1 hcd hd (by omega) (by omega) hE
  have hp : 0 < q ^ E := by positivity
  have h24 : 24 * (L : ℝ) * q ^ E < q ^ (E + 1) := by
    rw [pow_succ, mul_comm (q ^ E)]; exact mul_lt_mul_of_pos_right hq hp
  have hLE : q ^ E ≤ L * q ^ E := le_mul_of_one_le_left hp.le hL
  have hMneg : 0 ≤ -M q L c d := by linarith
  have t6' : -M q L c d ≤ -M q L c d * (b - a) := le_mul_of_one_le_right hMneg (by linarith)
  rw [abs_le] at t1 t2 t3 t4 t5
  unfold D
  nlinarith [t1.2, t2.1, t3.2, t4.2, t5.1]

end AlmostDisjoint
