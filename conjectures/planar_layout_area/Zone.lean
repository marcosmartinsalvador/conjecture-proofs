import conjectures.planar_layout_area.Win

/-! Good lines near the sides of the tiles. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

/-- the offset of the lines of a tile -/
def zo (k : ℕ) : ℝ := 100 + 2 * ((k % 8 : ℕ) : ℝ)

theorem zo_le (k : ℕ) : 100 ≤ zo k ∧ zo k ≤ 114 := by
  have h : ((k % 8 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (by omega : k % 8 ≤ 7)
  have h0 : (0 : ℝ) ≤ ((k % 8 : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold zo; constructor <;> linarith

/-- a line near the side of a tile with side `s`: index `i` across the line, `k` along it, `n` tiles in a row; `true` is the right side -/
def Zn (l : ℝ) (m : ℕ) (x0 x1 : ℤ) (s : ℝ) (i k n : ℕ) : Bool → ℤ → Prop
  | false, a => (i = 0 ∧ a = x0) ∨ (0 < i ∧ i * s - (zo k + 1) * (s / 2 ^ m) ≤ ps l x0 x1 a ∧ ps l x0 x1 a < i * s - zo k * (s / 2 ^ m))
  | true, a => (i + 1 = n ∧ a = x1) ∨ (i + 1 < n ∧ i * s + s + zo k * (s / 2 ^ m) ≤ ps l x0 x1 a ∧ ps l x0 x1 a < i * s + s + (zo k + 1) * (s / 2 ^ m))

theorem ps0 (l : ℝ) (x0 x1 : ℤ) : ps l x0 x1 x0 = 0 := by unfold ps; simp

theorem ps1 (l : ℝ) {x0 x1 : ℤ} (h : x0 < x1) : ps l x0 x1 x1 = l := by
  have : (x1 : ℝ) - x0 ≠ 0 := by have : (x0 : ℝ) < x1 := by exact_mod_cast h
                                 linarith
  unfold ps; field_simp

/-- the place of a line in units: `nom` whole units and a small offset -/
theorem Zn.unit {l τ : ℝ} {m : ℕ} {x0 x1 : ℤ} (hx : x0 < x1) {e i k n Nn : ℕ} (hN : n * 2 ^ e = Nn) (hl : (Nn : ℝ) * τ = l) (hi : i < n) {r : Bool} {a : ℤ} (h : Zn l m x0 x1 (2 ^ e * τ) i k n r a) :
    ∃ (nom : ℕ) (off : ℝ), ps l x0 x1 a = nom * τ + off * (τ / 2 ^ m) ∧ ((off = 0 ∧ ((nom = 0 ∧ a = x0) ∨ (nom = Nn ∧ a = x1))) ∨
      (r = false ∧ 0 < nom ∧ nom < Nn ∧ nom = i * 2 ^ e ∧ -((zo k + 1) * 2 ^ e) * (τ / 2 ^ m) ≤ off * (τ / 2 ^ m) ∧ off * (τ / 2 ^ m) < -(zo k * 2 ^ e) * (τ / 2 ^ m)) ∨
      (r = true ∧ 0 < nom ∧ nom < Nn ∧ nom = (i + 1) * 2 ^ e ∧ zo k * 2 ^ e * (τ / 2 ^ m) ≤ off * (τ / 2 ^ m) ∧ off * (τ / 2 ^ m) < (zo k + 1) * 2 ^ e * (τ / 2 ^ m))) := by
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have he : 0 < 2 ^ e := by positivity
  have d1 : (2 : ℝ) ^ e * τ / 2 ^ m = 2 ^ e * (τ / 2 ^ m) := by ring
  by_cases hτ : τ = 0
  · subst hτ
    cases r
    · rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
      · exact ⟨0, 0, by rw [ps0]; simp, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · simp at h2 h3; linarith
    · rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩
      · exact ⟨Nn, 0, by rw [ps1 l hx, ← hl]; simp, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
      · simp at h2 h3; linarith
  have h0 : τ / 2 ^ m ≠ 0 := div_ne_zero hτ hm.ne'
  cases r
  · rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
    · exact ⟨0, 0, by rw [ps0]; simp, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · rw [d1] at h2 h3
      refine ⟨i * 2 ^ e, (ps l x0 x1 a - i * (2 ^ e * τ)) / (τ / 2 ^ m), by rw [div_mul_cancel₀ _ h0]; push_cast; ring, Or.inr (Or.inl ⟨rfl, by positivity, by rw [← hN]; exact Nat.mul_lt_mul_of_pos_right hi he, rfl, ?_, ?_⟩)⟩ <;> rw [div_mul_cancel₀ _ h0] <;> linarith
  · rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩
    · exact ⟨Nn, 0, by rw [ps1 l hx, ← hl]; simp, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    · rw [d1] at h2 h3
      refine ⟨(i + 1) * 2 ^ e, (ps l x0 x1 a - (i + 1) * (2 ^ e * τ)) / (τ / 2 ^ m), by rw [div_mul_cancel₀ _ h0]; push_cast; ring, Or.inr (Or.inr ⟨rfl, by positivity, by rw [← hN]; exact Nat.mul_lt_mul_of_pos_right h1 he, rfl, ?_, ?_⟩)⟩ <;> rw [div_mul_cancel₀ _ h0] <;> linarith

theorem zo_eq {k k' : ℕ} (h : k < k' + 8) (h' : k' < k + 8) : k = k' ∨ zo k + 2 ≤ zo k' ∨ zo k' + 2 ≤ zo k := by
  by_cases e : k = k'
  · exact Or.inl e
  · right
    have : k % 8 + 1 ≤ k' % 8 ∨ k' % 8 + 1 ≤ k % 8 := by omega
    unfold zo
    rcases this with h | h
    · left; have : ((k % 8 : ℕ) : ℝ) + 1 ≤ ((k' % 8 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · right; have : ((k' % 8 : ℕ) : ℝ) + 1 ≤ ((k % 8 : ℕ) : ℝ) := by exact_mod_cast h
      linarith

theorem pow_cases {e : ℕ} (h : e ≤ 2) : ((e = 0 ∧ (2 : ℝ) ^ e = 1) ∨ (e = 1 ∧ (2 : ℝ) ^ e = 2)) ∨ (e = 2 ∧ (2 : ℝ) ^ e = 4) := by
  interval_cases e <;> norm_num

/-- offsets in the same direction -/
theorem offs {u z z' v v' : ℝ} {e e' : ℕ} (u0 : 0 < u) (z1 : 100 ≤ z ∧ z ≤ 114) (z1' : 100 ≤ z' ∧ z' ≤ 114) (h : z * 2 ^ e * u ≤ v ∧ v ≤ (z + 1) * 2 ^ e * u) (h' : z' * 2 ^ e' * u ≤ v' ∧ v' ≤ (z' + 1) * 2 ^ e' * u)
    (hz : e = e' → z + 2 ≤ z' ∨ z' + 2 ≤ z) : u ≤ |v - v'| := by
  have key : ∀ {z z' v v' : ℝ} {e e' : ℕ}, z ≤ 114 → 100 ≤ z' → v ≤ (z + 1) * 2 ^ e * u → z' * 2 ^ e' * u ≤ v' → e < e' → u ≤ v' - v := by
    intro z z' v v' e e' a1 a2 a3 a4 a5
    have p1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have p2 : (2 : ℝ) * 2 ^ e ≤ 2 ^ e' := by
      calc (2 : ℝ) * 2 ^ e = 2 ^ (e + 1) := by rw [pow_succ]; ring
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) a5
    obtain ⟨p, hp⟩ : ∃ p, p = (2 : ℝ) ^ e * u := ⟨_, rfl⟩
    have h1 : u ≤ p := by rw [hp]; nlinarith
    have h2 : 2 * p ≤ 2 ^ e' * u := by rw [hp]; nlinarith
    have h3 : (z + 1) * 2 ^ e * u ≤ 115 * p := by rw [hp, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : 100 * (2 ^ e' * u) ≤ z' * 2 ^ e' * u := by rw [mul_assoc z']; exact mul_le_mul_of_nonneg_right a2 (by positivity)
    linarith
  rcases Nat.lt_trichotomy e e' with hlt | heq | hgt
  · exact le_abs.2 (Or.inr (by have := key z1.2 z1'.1 h.2 h'.1 hlt; linarith))
  · subst heq
    have p1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    obtain ⟨p, hp⟩ : ∃ p, p = (2 : ℝ) ^ e * u := ⟨_, rfl⟩
    have h1 : u ≤ p := by rw [hp]; nlinarith
    rw [mul_assoc, mul_assoc, ← hp] at h h'
    have p0 : 0 < p := by linarith
    rcases hz rfl with h2 | h2
    · refine le_abs.2 (Or.inr ?_)
      have := mul_le_mul_of_nonneg_right h2 p0.le
      linarith [h.2, h'.1]
    · refine le_abs.2 (Or.inl ?_)
      have := mul_le_mul_of_nonneg_right h2 p0.le
      linarith [h'.2, h.1]
  · exact le_abs.2 (Or.inl (by have := key z1'.2 z1.1 h'.2 h.1 hgt; linarith))

/-- **Lines near each other are equal or have a distance.** -/
theorem Zn.sep {l τ : ℝ} (hτ : 0 < τ) {m : ℕ} (hm : 14 ≤ m) {x0 x1 : ℤ} (hx : x0 < x1) {e i k n e' i' k' n' Nn : ℕ} (hN : n * 2 ^ e = Nn) (hN' : n' * 2 ^ e' = Nn) (hl : (Nn : ℝ) * τ = l) (hi : i < n) (hi' : i' < n')
    (he : e ≤ 2) (he' : e' ≤ 2) (hk : e = e' → k < k' + 8 ∧ k' < k + 8) {r r' : Bool} {a a' : ℤ} (h : Zn l m x0 x1 (2 ^ e * τ) i k n r a) (h' : Zn l m x0 x1 (2 ^ e' * τ) i' k' n' r' a') :
    a = a' ∨ (e = e' ∧ i = i' ∧ k = k' ∧ r = r') ∨ τ / 2 ^ m ≤ |ps l x0 x1 a - ps l x0 x1 a'| := by
  obtain ⟨nom, off, p1, p2⟩ := h.unit hx hN hl hi
  obtain ⟨nom', off', p1', p2'⟩ := h'.unit hx hN' hl hi'
  have hm0 : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨u, hu⟩ : ∃ u, u = τ / 2 ^ m := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have hτu : 16384 * u ≤ τ := by
    have h1 : (2 : ℝ) ^ 14 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
    have h2 : τ = 2 ^ m * u := by rw [hu]; field_simp
    rw [h2]; nlinarith
  rw [← hu] at p1 p1' p2 p2' ⊢
  obtain ⟨v, hv⟩ : ∃ v, v = off * u := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = off' * u := ⟨_, rfl⟩
  have z1 := zo_le k
  have z2 := zo_le k'
  have q1 := pow_cases he
  have q2 := pow_cases he'
  obtain ⟨z, hz⟩ : ∃ z, z = zo k * u := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' = zo k' * u := ⟨_, rfl⟩
  have z1' : 100 * u ≤ z ∧ z ≤ 114 * u := by rw [hz]; constructor <;> nlinarith
  have z2' : 100 * u ≤ z' ∧ z' ≤ 114 * u := by rw [hz']; constructor <;> nlinarith
  have small : ∀ {z : ℝ} {k e : ℕ} {off : ℝ} {P Q : Prop}, z = zo k * u → 100 * u ≤ z ∧ z ≤ 114 * u → ((e = 0 ∧ (2 : ℝ) ^ e = 1) ∨ (e = 1 ∧ (2 : ℝ) ^ e = 2)) ∨ (e = 2 ∧ (2 : ℝ) ^ e = 4) →
      (off = 0 ∧ P) ∨ (Q ∧ -((zo k + 1) * 2 ^ e) * u ≤ off * u ∧ off * u < -(zo k * 2 ^ e) * u) ∨ (Q ∧ zo k * 2 ^ e * u ≤ off * u ∧ off * u < (zo k + 1) * 2 ^ e * u) → |off * u| ≤ 500 * u := by
    intro z k e off P Q hz h1 q h
    rw [abs_le]
    rcases h with ⟨h, -⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
    · rw [h]; constructor <;> linarith
    · rcases q with (⟨-, q⟩ | ⟨-, q⟩) | ⟨-, q⟩ <;> rw [q] at h2 h3 <;> constructor <;> linarith
    · rcases q with (⟨-, q⟩ | ⟨-, q⟩) | ⟨-, q⟩ <;> rw [q] at h2 h3 <;> constructor <;> linarith
  have s1 : |v| ≤ 500 * u := by
    rw [hv]
    refine small (P := True) (Q := True) hz z1' q1 ?_
    rcases p2 with ⟨h, -⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, h⟩
    · exact Or.inl ⟨h, trivial⟩
    · exact Or.inr (Or.inl ⟨trivial, h⟩)
    · exact Or.inr (Or.inr ⟨trivial, h⟩)
  have s2 : |v'| ≤ 500 * u := by
    rw [hv']
    refine small (P := True) (Q := True) hz' z2' q2 ?_
    rcases p2' with ⟨h, -⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, h⟩
    · exact Or.inl ⟨h, trivial⟩
    · exact Or.inr (Or.inl ⟨trivial, h⟩)
    · exact Or.inr (Or.inr ⟨trivial, h⟩)
  rw [abs_le] at s1 s2
  rw [p1, p1', ← hv, ← hv']
  rcases Nat.lt_trichotomy nom nom' with hlt | heq | hgt
  · right; right
    have : (nom : ℝ) + 1 ≤ nom' := by exact_mod_cast hlt
    have : (nom : ℝ) * τ + τ ≤ nom' * τ := by nlinarith
    refine le_abs.2 (Or.inr ?_); linarith
  · subst heq
    have e1 : (nom : ℝ) * τ + v - (nom * τ + v') = v - v' := by ring
    rw [e1]
    rw [← hv] at p2
    rw [← hv'] at p2'
    rcases p2 with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ <;> rcases p2' with ⟨h1', h2'⟩ | ⟨h1', h2', h3', h4', h5', h6'⟩ | ⟨h1', h2', h3', h4', h5', h6'⟩
    · have hN0 : 0 < Nn := by rw [← hN]; have : 0 < n := by omega
                              positivity
      left
      rcases h2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2' with ⟨a1', a2'⟩ | ⟨a1', a2'⟩
      · rw [a2, a2']
      · omega
      · omega
      · rw [a2, a2']
    · omega
    · omega
    · omega
    · right
      by_cases he2 : e = e' ∧ k = k'
      · obtain ⟨rfl, rfl⟩ := he2
        left
        exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by positivity) (h4.symm.trans h4'), rfl, by rw [h1, h1']⟩
      · right
        have := offs (e := e) (e' := e') (v := -v) (v' := -v') u0 z1 z2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (fun he3 => by
          obtain ⟨k1, k2⟩ := hk he3
          rcases zo_eq k1 k2 with k3 | k3 | k3
          · exact absurd ⟨he3, k3⟩ he2
          · exact Or.inl k3
          · exact Or.inr k3)
        rwa [show -v - -v' = -(v - v') by ring, abs_neg] at this
    · right; right; refine le_abs.2 (Or.inr ?_)
      rcases q1 with (⟨-, q⟩ | ⟨-, q⟩) | ⟨-, q⟩ <;> rcases q2 with (⟨-, q'⟩ | ⟨-, q'⟩) | ⟨-, q'⟩ <;> rw [q] at h5 h6 <;> rw [q'] at h5' h6' <;> linarith
    · omega
    · right; right; refine le_abs.2 (Or.inl ?_)
      rcases q1 with (⟨-, q⟩ | ⟨-, q⟩) | ⟨-, q⟩ <;> rcases q2 with (⟨-, q'⟩ | ⟨-, q'⟩) | ⟨-, q'⟩ <;> rw [q] at h5 h6 <;> rw [q'] at h5' h6' <;> linarith
    · right
      by_cases he2 : e = e' ∧ k = k'
      · obtain ⟨rfl, rfl⟩ := he2
        left
        have := Nat.eq_of_mul_eq_mul_right (by positivity) (h4.symm.trans h4')
        exact ⟨rfl, by omega, rfl, by rw [h1, h1']⟩
      · right
        exact offs (e := e) (e' := e') u0 z1 z2 ⟨h5, h6.le⟩ ⟨h5', h6'.le⟩ (fun he3 => by
          obtain ⟨k1, k2⟩ := hk he3
          rcases zo_eq k1 k2 with k3 | k3 | k3
          · exact absurd ⟨he3, k3⟩ he2
          · exact Or.inl k3
          · exact Or.inr k3)
  · right; right
    have : (nom' : ℝ) + 1 ≤ nom := by exact_mod_cast hgt
    have : (nom' : ℝ) * τ + τ ≤ nom * τ := by nlinarith
    refine le_abs.2 (Or.inl ?_); linarith

/-- the integers with a place in an interval -/
theorem rows {l : ℝ} (hl : 0 < l) {x0 x1 : ℤ} (hx : x0 < x1) (α β : ℝ) : ∃ b0 b1 : ℤ, b0 ≤ b1 ∧ ∀ b, (b0 ≤ b ∧ b < b1) ↔ (x0 ≤ b ∧ b < x1) ∧ α ≤ ps l x0 x1 b ∧ ps l x0 x1 b < β := by
  have hx' : (x0 : ℝ) < x1 := by exact_mod_cast hx
  obtain ⟨q, hq⟩ : ∃ q, q = l / ((x1 : ℝ) - x0) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact div_pos hl (by linarith)
  have e : ∀ b : ℤ, ps l x0 x1 b = (b - x0) * q := fun b => by rw [hq]; rfl
  have key : ∀ (γ : ℝ) (b : ℤ), ⌈x0 + γ / q⌉ ≤ b ↔ γ ≤ ps l x0 x1 b := by
    intro γ b
    rw [Int.ceil_le, e, ← div_le_iff₀ q0]
    constructor <;> intro h <;> linarith
  refine ⟨max x0 ⌈x0 + α / q⌉, max (max x0 ⌈x0 + α / q⌉) (min x1 ⌈x0 + β / q⌉), le_max_left _ _, fun b => ?_⟩
  have k1 := key α b
  have k2 := key β b
  rw [← k1, ← not_le (a := β), ← k2]
  omega

/-- a good line in a zone -/
theorem zone {N : Type*} {G : SimpleGraph N} {C0 : ℝ} (P : Pic G C0) (hC : 0 ≤ C0) {l : ℝ} (hl : 0 < l) {x0 x1 : ℤ} (hx : x0 < x1) {u w : ℝ} (hu : 0 < u) (huw : u + w ≤ l) (hw : 8 * l ≤ w * (x1 - x0)) {b0 b1 : ℤ} (hb : b0 ≤ b1) {M : ℝ}
    (hM : ∀ Z : Finset Cell, (∀ x ∈ Z, ((x0 ≤ x.1 ∧ x.1 < x1) ∧ u ≤ ps l x0 x1 x.1 ∧ ps l x0 x1 x.1 < u + w) ∧ b0 ≤ x.2 ∧ x.2 < b1) → P.s Z ≤ M) :
    ∃ a : ℤ, u ≤ ps l x0 x1 a ∧ ps l x0 x1 a < u + w ∧ (P.vx (a - 1) b0 b1 : ℝ) ≤ C0 * (2 * M * l / (w * (x1 - x0)) + 1) := by
  obtain ⟨a1, a2, h12, ha⟩ := rows hl hx u (u + w)
  have hx' : (0 : ℝ) < x1 - x0 := by have : (x0 : ℝ) < x1 := by exact_mod_cast hx
                                     linarith
  have w0 : 0 < w := by by_contra hh; nlinarith [not_lt.1 hh]
  have M0 : 0 ≤ M := (P.s_nonneg ∅).trans (hM ∅ (by simp))
  obtain ⟨q, hq⟩ : ∃ q, q = l / ((x1 : ℝ) - x0) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; exact div_pos hl hx'
  have e : ∀ b : ℤ, ps l x0 x1 b = (b - x0) * q := fun b => by rw [hq]; rfl
  have hwq : 8 * q ≤ w := by rw [hq, mul_div_assoc', div_le_iff₀ hx']; exact hw
  -- the number of columns
  have n1 : ps l x0 x1 (a1 - 1) < u := by
    by_contra hh
    have hh := not_lt.1 hh
    have h1 : x0 ≤ a1 - 1 := by
      by_contra h2
      have h3 := (ps_lt hl hx).2 (not_le.1 h2)
      rw [ps0] at h3; linarith
    by_cases h2 : a1 < a2
    · have h3 := (ha a1).1 ⟨le_rfl, h2⟩
      have h4 := (ps_lt hl hx).2 (show a1 - 1 < a1 by omega)
      have h5 := (ha (a1 - 1)).2 ⟨⟨h1, by omega⟩, hh, by linarith⟩
      omega
    · -- there is a column in the zone
      exfalso
      have h3 : ¬ ∃ b, a1 ≤ b ∧ b < a2 := by rintro ⟨b, h4, h5⟩; omega
      apply h3
      refine ⟨⌈x0 + u / q⌉, (ha _).2 ?_⟩
      have c1 := Int.le_ceil ((x0 : ℝ) + u / q)
      have c2 := Int.ceil_lt_add_one ((x0 : ℝ) + u / q)
      have c3 : u ≤ ps l x0 x1 ⌈x0 + u / q⌉ := by rw [e, ← div_le_iff₀ q0]; linarith
      have c4 : ps l x0 x1 ⌈x0 + u / q⌉ < u + q := by
        rw [e]
        have : ((⌈(x0 : ℝ) + u / q⌉ : ℤ) - x0) * q < (u / q + 1) * q := mul_lt_mul_of_pos_right (by linarith) q0
        calc _ < (u / q + 1) * q := this
          _ = u + q := by field_simp
      exact ⟨(ps_in hl hx).2 ⟨by linarith, by linarith⟩, c3, by linarith⟩
  have n2 : u + w ≤ ps l x0 x1 a2 := by
    by_contra hh
    have hh := not_le.1 hh
    have h1 := (ps_lt hl hx).1 (lt_of_lt_of_eq (lt_of_lt_of_le hh huw) (ps1 l hx).symm)
    have h2 : u ≤ ps l x0 x1 a2 := by
      by_contra h3
      have h3 := not_le.1 h3
      have h4 : ps l x0 x1 a1 ≤ ps l x0 x1 a2 := (ps_le hl hx).2 h12
      -- then no column at all
      have c1 := Int.le_ceil ((x0 : ℝ) + u / q)
      have c2 := Int.ceil_lt_add_one ((x0 : ℝ) + u / q)
      have c3 : u ≤ ps l x0 x1 ⌈x0 + u / q⌉ := by rw [e, ← div_le_iff₀ q0]; linarith
      have c4 : ps l x0 x1 ⌈x0 + u / q⌉ < u + q := by
        rw [e]
        have : ((⌈(x0 : ℝ) + u / q⌉ : ℤ) - x0) * q < (u / q + 1) * q := mul_lt_mul_of_pos_right (by linarith) q0
        calc _ < (u / q + 1) * q := this
          _ = u + q := by field_simp
      have h5 := (ha _).2 ⟨(ps_in hl hx).2 ⟨by linarith, by linarith⟩, c3, by linarith⟩
      have h6 := (ps_lt hl hx).2 h5.2
      linarith
    have h7 := (ps_in hl hx).2 ⟨by linarith, by linarith⟩
    have := (ha a2).2 ⟨h7, h2, hh⟩
    omega
  have n3 : w ≤ (a2 - a1 + 1) * q := by
    rw [e] at n1 n2
    push_cast at n1
    nlinarith
  have n4 : (7 : ℝ) ≤ a2 - a1 := by
    by_contra hh
    have hh := not_le.1 hh
    nlinarith
  have n5 : a1 + 7 ≤ a2 := by exact_mod_cast (by linarith : (a1 : ℝ) + 7 ≤ a2)
  -- the line
  obtain ⟨i, i1, i2, i3⟩ := P.line hC (a1 := a1) (a2 := a2 - 1) (by omega) hb
  have h3 := (ha (i + 1)).1 ⟨by omega, by omega⟩
  refine ⟨i + 1, h3.2.1, h3.2.2, ?_⟩
  rw [show i + 1 - 1 = i by ring]
  refine i3.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ 1) hC)
  have h4 : P.s (Finset.Ico a1 (a2 - 1) ×ˢ Finset.Ico b0 b1) ≤ M := hM _ fun x hx => by
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hx
    exact ⟨(ha x.1).1 ⟨hx.1.1, by omega⟩, hx.2⟩
  have h5 : (0 : ℝ) < ((a2 - 1 : ℤ) : ℝ) - a1 := by push_cast; linarith
  rw [div_le_div_iff₀ h5 (by positivity)]
  have h6 : w * (x1 - x0) ≤ 2 * l * (((a2 - 1 : ℤ) : ℝ) - a1) := by
    have e2 : l = q * (x1 - x0) := by rw [hq]; field_simp
    have : w ≤ 2 * q * (((a2 - 1 : ℤ) : ℝ) - a1) := by push_cast; nlinarith
    rw [e2]; nlinarith
  calc _ ≤ M * (w * (x1 - x0)) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ ≤ M * (2 * l * (((a2 - 1 : ℤ) : ℝ) - a1)) := mul_le_mul_of_nonneg_left h6 M0
    _ = _ := by ring

end PlanarLayout
