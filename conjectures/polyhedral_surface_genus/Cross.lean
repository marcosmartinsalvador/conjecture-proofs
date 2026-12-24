import Mathlib.Tactic

/-! # The inequalities: two triangles meet only in a common face -/

namespace PolyhedralSurface

/-- One dominant power of `q` with a weight that is not too small cannot be balanced by lower
powers. -/
theorem dom {q N W t u v : ℝ} {T n₁ n₂ : ℕ} (hN : 0 < N) (hq1 : 1 ≤ q) (hq : 4 * N < q)
    (hW : 0 < W) (ht : W ≤ t * (2 * N)) (_hu0 : 0 ≤ u) (hu : u ≤ W) (_hv0 : 0 ≤ v) (hv : v ≤ W)
    (h₁ : n₁ < T) (h₂ : n₂ < T) (h : t * q ^ T ≤ u * q ^ n₁ + v * q ^ n₂) : False := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have hD : 0 < q ^ S := by positivity
  have h1 : q ^ n₁ ≤ q ^ S := pow_le_pow_right₀ hq1 (by omega)
  have h2 : q ^ n₂ ≤ q ^ S := pow_le_pow_right₀ hq1 (by omega)
  have ht0 : 0 < t := by
    by_contra hc
    push Not at hc
    nlinarith
  have e1 : u * q ^ n₁ ≤ W * q ^ S := mul_le_mul hu h1 (by positivity) hW.le
  have e2 : v * q ^ n₂ ≤ W * q ^ S := mul_le_mul hv h2 (by positivity) hW.le
  have e3 : W * q ^ S ≤ t * (2 * N) * q ^ S := mul_le_mul_of_nonneg_right ht hD.le
  have e4 : t * q ^ (S + 1) = t * q * q ^ S := by ring
  have e5 : (t * q) * q ^ S ≤ (t * (4 * N)) * q ^ S := by nlinarith
  have e6 := le_of_mul_le_mul_right e5 hD
  have e7 := le_of_mul_le_mul_left e6 ht0
  linarith

theorem wt {t N P W : ℝ} (ht : 0 ≤ t) (hP : P ≤ 2 * N) (h : W ≤ t * P) : W ≤ t * (2 * N) :=
  h.trans (mul_le_mul_of_nonneg_left hP ht)

/-- The two weights agree, and if they are not zero they sit at the same place. -/
def Same (a a' : ℝ) (n n' : ℕ) : Prop := a = a' ∧ (a = 0 ∨ n = n')

theorem Same.symm {a a' : ℝ} {n n' : ℕ} (h : Same a a' n n') : Same a' a n' n :=
  ⟨h.1.symm, h.2.elim (fun h0 => Or.inl (h.1 ▸ h0)) fun h1 => Or.inr h1.symm⟩

theorem same_top {q a a' : ℝ} {n n' : ℕ} (hq : 1 < q) (h1 : a = a')
    (h2 : a * q ^ n = a' * q ^ n') : Same a a' n n' := by
  refine ⟨h1, ?_⟩
  subst h1
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (pow_right_injective₀ (by linarith) hq.ne' (mul_left_cancel₀ ha h2))

section
variable {q N : ℝ} (hN : 0 < N) (hq1 : 1 < q) (hq : 4 * N < q)
include hN hq1 hq

/-- Two triangles of the main kind, `z < z'` or `z = z'`, `x ≤ x'`. -/
theorem mainPair_aux {a b c a' b' c' : ℝ} {i z x i' z' x' : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (hz : (z : ℝ) + 1 ≤ N) (hx : (x : ℝ) + 1 ≤ N) (hz' : (z' : ℝ) + 1 ≤ N) (hx' : (x' : ℝ) + 1 ≤ N)
    (hi : i % 4 = 0) (hi' : i' % 4 = 0) (h : i + x = z + 2 ∨ i + x + 2 = z)
    (h' : i' + x' = z' + 2 ∨ i' + x' + 2 = z')
    (hord : z < z' ∨ z = z' ∧ x ≤ x')
    (e1 : b + c = b' + c')
    (e2 : -(b * (z + 1)) + c * (x + 1) = -(b' * (z' + 1)) + c' * (x' + 1))
    (e3 : c * q ^ x + a = c' * q ^ x' + a')
    (e4 : b * q ^ z + a * q ^ i = b' * q ^ z' + a' * q ^ i') :
    Same a a' i i' ∧ Same b b' z z' ∧ Same c c' x x' := by
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hz0' : (0 : ℝ) ≤ z' := Nat.cast_nonneg _
  have hx0' : (0 : ℝ) ≤ x' := Nat.cast_nonneg _
  have hq0 : 0 < q := by linarith
  rcases (add_nonneg hb hc).eq_or_lt with hW | hW
  · have b0 : b = 0 := by linarith
    have c0 : c = 0 := by linarith
    have b0' : b' = 0 := by linarith
    have c0' : c' = 0 := by linarith
    subst b0 c0 b0' c0'
    exact ⟨same_top hq1 (by linarith) (by linarith), ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inl rfl⟩⟩
  -- the two eliminations
  have E1 : b * q ^ z + c' * q ^ (i + x') + a' * q ^ i
      = b' * q ^ z' + c * q ^ (i + x) + a' * q ^ i' := by
    rw [pow_add, pow_add]; linear_combination e4 - q ^ i * e3
  have E2 : b * q ^ z + c' * q ^ (i' + x') + a * q ^ i
      = b' * q ^ z' + c * q ^ (i' + x) + a * q ^ i' := by
    rw [pow_add, pow_add]; linear_combination e4 - q ^ i' * e3
  have mono : ∀ {k l : ℕ}, k ≤ l → q ^ k ≤ q ^ l := fun hkl => pow_le_pow_right₀ hq1.le hkl
  have p0 : ∀ k : ℕ, 0 < q ^ k := fun k => pow_pos hq0 k
  rcases hord with hlt | ⟨rfl, hle⟩
  · have hltR : (z : ℝ) + 1 ≤ z' := by exact_mod_cast hlt
    have Hc' : b + c ≤ c' * (2 * N) := by
      have k : c' * (z' + 1 + (x' + 1)) = b * (z' - z) + c * (z' + 1 + (x + 1)) := by
        linear_combination (-(z' + 1 : ℝ)) * e1 - e2
      have k1 := mul_nonneg hb (show (0 : ℝ) ≤ z' - z - 1 by linarith)
      have k2 := mul_nonneg hc (show (0 : ℝ) ≤ z' + x + 1 by linarith)
      exact wt hc' (P := z' + 1 + (x' + 1)) (by linarith) (by rw [k]; linarith)
    rcases lt_trichotomy x x' with hxx | rfl | hxx
    · have hxxR : (x : ℝ) + 1 ≤ x' := by exact_mod_cast hxx
      have Hb' : b + c ≤ b' * (2 * N) := by
        have k : b' * (z' + 1 + (x' + 1)) = b * (x' + 1 + (z + 1)) + c * (x' - x) := by
          linear_combination (-(x' + 1 : ℝ)) * e1 + e2
        have k1 := mul_nonneg hc (show (0 : ℝ) ≤ x' - x - 1 by linarith)
        have k2 := mul_nonneg hb (show (0 : ℝ) ≤ x' + z + 1 by linarith)
        exact wt hb' (P := z' + 1 + (x' + 1)) (by linarith) (by rw [k]; linarith)
      exfalso
      rcases lt_or_ge (i + x') z' with hT | hT
      · have hii : i ≤ i' := by omega
        have := mul_le_mul_of_nonneg_left (mono hii) ha'
        have := mul_nonneg hc (p0 (i + x)).le
        exact dom (n₁ := z) (n₂ := i + x') hN hq1.le hq hW Hb' hb (by linarith) hc' (by linarith)
          hlt hT (by linarith)
      · have hii : i' ≤ i := by omega
        have := mul_le_mul_of_nonneg_left (mono hii) ha'
        have := mul_nonneg hb (p0 z).le
        exact dom (T := i + x') (n₁ := z') (n₂ := i + x) hN hq1.le hq hW Hc' hb' (by linarith) hc
          (by linarith) (by omega) (by omega) (by linarith)
    · have hii : i ≤ i' := by omega
      have k1 : b * (z + 1 + (x + 1)) = b' * (z' + 1 + (x + 1)) := by
        linear_combination (x + 1 : ℝ) * e1 - e2
      have Hb' : b ≤ b' * (2 * N) := by
        have k2 := mul_nonneg hb (show (0 : ℝ) ≤ z + x + 1 by linarith)
        exact wt hb' (P := z' + 1 + (x + 1)) (by linarith) (by rw [← k1]; linarith)
      have hb0 : b = 0 := by
        by_contra hne
        have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
        have := mul_le_mul_of_nonneg_left (mono hii) ha'
        have h5 := mul_nonneg hb' (p0 (i + x)).le
        have h6 : c' * q ^ (i + x) - c * q ^ (i + x) = b * q ^ (i + x) - b' * q ^ (i + x) := by
          linear_combination (-q ^ (i + x)) * e1
        exact dom (T := z') (n₁ := z) (n₂ := i + x) hN hq1.le hq hbpos Hb' hb le_rfl hb le_rfl
          hlt (by omega) (by linarith)
      have hb0' : b' = 0 := by
        subst hb0
        have : b' * (z' + 1 + (x + 1)) = 0 := by linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · exact h0
        · linarith
      subst hb0 hb0'
      have hcc : c = c' := by linarith
      subst hcc
      exact ⟨same_top hq1 (by linarith) (by linarith), ⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩⟩
    · exfalso
      have hxxR : (x' : ℝ) + 1 ≤ x := by exact_mod_cast hxx
      have hii : i ≤ i' := by omega
      have hcb : b + c ≤ b' * (2 * N) ∨ b + c ≤ c * (2 * N) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨h1, h2⟩ := hcon
        have k1 : b' * (z' + 1 + (x' + 1)) = b' * (z' + 1) + b' * (x' + 1) := by ring
        have k2 : c * (z + 1 + (x + 1)) = c * (z + 1) + c * (x + 1) := by ring
        have k3 : b' * (z' + 1 + (x' + 1)) + c * (z + 1 + (x + 1))
            = (b + c) * (z + 1 + (x' + 1)) := by
          linear_combination (-(x' + 1 : ℝ)) * e1 + e2
        have k4 : b' * (z' + 1 + (x' + 1)) ≤ b' * (2 * N) :=
          mul_le_mul_of_nonneg_left (by linarith) hb'
        have k5 : c * (z + 1 + (x + 1)) ≤ c * (2 * N) :=
          mul_le_mul_of_nonneg_left (by linarith) hc
        have k6 := mul_nonneg hW.le (show (0 : ℝ) ≤ z + x' by linarith)
        have k7 : (b + c) * (z + 1 + (x' + 1)) = 2 * (b + c) + (b + c) * (z + x') := by ring
        linarith
      have m1 := mul_le_mul_of_nonneg_left (mono hii) ha'
      have m2 := mul_le_mul_of_nonneg_left (mono hii) ha
      rcases hcb with H | H
      · have := mul_nonneg hc (p0 (i + x)).le
        exact dom (n₁ := z) (n₂ := i + x') hN hq1.le hq hW H hb (by linarith) hc' (by linarith)
          hlt (by omega) (by linarith)
      · have := mul_nonneg hb' (p0 z').le
        exact dom (T := i' + x) (n₁ := z) (n₂ := i' + x') hN hq1.le hq hW H hb (by linarith) hc'
          (by linarith) (by omega) (by omega) (by linarith)
  · rcases hle.eq_or_lt with rfl | hxx
    · have k1 : (c - c') * (z + 1 + (x + 1)) = 0 := by
        linear_combination (z + 1 : ℝ) * e1 + e2
      have hcc : c = c' := by
        rcases mul_eq_zero.1 k1 with h0 | h0
        · linarith
        · linarith
      subst hcc
      have hbb : b = b' := by linarith
      subst hbb
      exact ⟨same_top hq1 (by linarith) (by linarith), ⟨rfl, Or.inr rfl⟩, ⟨rfl, Or.inr rfl⟩⟩
    · have hii : i' ≤ i := by omega
      have k1 : c * (z + 1 + (x + 1)) = c' * (z + 1 + (x' + 1)) := by
        linear_combination (z + 1 : ℝ) * e1 + e2
      have Hc' : c ≤ c' * (2 * N) := by
        have k2 := mul_nonneg hc (show (0 : ℝ) ≤ z + x + 1 by linarith)
        exact wt hc' (P := z + 1 + (x' + 1)) (by linarith) (by rw [← k1]; linarith)
      have hc0 : c = 0 := by
        by_contra hne
        have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
        have := mul_le_mul_of_nonneg_left (mono hii) ha'
        have h5 := mul_nonneg hc' (p0 z).le
        have h6 : b' * q ^ z - b * q ^ z = c * q ^ z - c' * q ^ z := by
          linear_combination (-q ^ z) * e1
        exact dom (T := i + x') (n₁ := i + x) (n₂ := z) hN hq1.le hq hcpos Hc' hc le_rfl hc le_rfl
          (by omega) (by omega) (by linarith)
      have hc0' : c' = 0 := by
        subst hc0
        have : c' * (z + 1 + (x' + 1)) = 0 := by linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · exact h0
        · linarith
      subst hc0 hc0'
      have hbb : b = b' := by linarith
      subst hbb
      exact ⟨same_top hq1 (by linarith) (by linarith), ⟨rfl, Or.inr rfl⟩, ⟨rfl, Or.inl rfl⟩⟩

/-- Two triangles of the main kind. -/
theorem mainPair {a b c a' b' c' : ℝ} {i z x i' z' x' : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (hz : (z : ℝ) + 1 ≤ N) (hx : (x : ℝ) + 1 ≤ N) (hz' : (z' : ℝ) + 1 ≤ N) (hx' : (x' : ℝ) + 1 ≤ N)
    (hi : i % 4 = 0) (hi' : i' % 4 = 0) (h : i + x = z + 2 ∨ i + x + 2 = z)
    (h' : i' + x' = z' + 2 ∨ i' + x' + 2 = z')
    (e1 : b + c = b' + c')
    (e2 : -(b * (z + 1)) + c * (x + 1) = -(b' * (z' + 1)) + c' * (x' + 1))
    (e3 : c * q ^ x + a = c' * q ^ x' + a')
    (e4 : b * q ^ z + a * q ^ i = b' * q ^ z' + a' * q ^ i') :
    Same a a' i i' ∧ Same b b' z z' ∧ Same c c' x x' := by
  by_cases hord : z < z' ∨ z = z' ∧ x ≤ x'
  · exact mainPair_aux hN hq1 hq ha hb hc ha' hb' hc' hz hx hz' hx' hi hi' h h' hord e1 e2 e3 e4
  · obtain ⟨r1, r2, r3⟩ := mainPair_aux hN hq1 hq ha' hb' hc' ha hb hc hz' hx' hz hx hi' hi h' h
      (by omega) e1.symm e2.symm e3.symm e4.symm
    exact ⟨r1.symm, r2.symm, r3.symm⟩

/-- A closing triangle over `z, z + 1` against a main triangle. -/
theorem leftPair {a b₀ b₁ a' b' c' : ℝ} {i z i' z' x' : ℕ}
    (_ha : 0 ≤ a) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (hz : (z : ℝ) + 2 ≤ N) (hz' : (z' : ℝ) + 1 ≤ N) (hx' : (x' : ℝ) + 1 ≤ N)
    (hi : i % 4 = 0) (hi' : i' % 4 = 0)
    (h' : i' + x' = z' + 2 ∨ i' + x' + 2 = z')
    (hs : z' = z + 1 → i' ≤ i ∧ z' < i + x' ∨ i ≤ i' ∧ i + x' < z')
    (e1 : b₀ + b₁ = b' + c')
    (e2 : -(b₀ * (z + 1)) - b₁ * (z + 2) = -(b' * (z' + 1)) + c' * (x' + 1))
    (e3 : a = c' * q ^ x' + a')
    (e4 : b₀ * q ^ z + b₁ * q ^ (z + 1) + a * q ^ i = b' * q ^ z' + a' * q ^ i') :
    Same a a' i i' ∧ Same b₀ b' z z' ∧ b₁ = 0 ∧ c' = 0 ∨
    Same a a' i i' ∧ Same b₁ b' (z + 1) z' ∧ b₀ = 0 ∧ c' = 0 := by
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
  have hz0' : (0 : ℝ) ≤ z' := Nat.cast_nonneg _
  have hx0' : (0 : ℝ) ≤ x' := Nat.cast_nonneg _
  have hq0 : 0 < q := by linarith
  have mono : ∀ {k l : ℕ}, k ≤ l → q ^ k ≤ q ^ l := fun hkl => pow_le_pow_right₀ hq1.le hkl
  have p0 : ∀ k : ℕ, 0 < q ^ k := fun k => pow_pos hq0 k
  have zero : b₀ + b₁ = 0 → Same a a' i i' ∧ Same b₀ b' z z' ∧ b₁ = 0 ∧ c' = 0 := by
    intro hW
    have b0 : b₀ = 0 := by linarith
    have c0 : b₁ = 0 := by linarith
    have b0' : b' = 0 := by linarith
    have c0' : c' = 0 := by linarith
    subst b0 c0 b0' c0'
    exact ⟨same_top hq1 (by linarith) (by linarith), ⟨rfl, Or.inl rfl⟩, rfl, rfl⟩
  have E1 : b₀ * q ^ z + b₁ * q ^ (z + 1) + c' * q ^ (i + x') + a' * q ^ i
      = b' * q ^ z' + a' * q ^ i' := by
    rw [pow_add q i x']; linear_combination e4 - q ^ i * e3
  rcases (add_nonneg hb₀ hb₁).eq_or_lt with hW | hW
  · exact Or.inl (zero hW.symm)
  have k1 : c' * (z' + 1 + (x' + 1)) = b₀ * (z' - z) + b₁ * (z' - z - 1) := by
    linear_combination (-(z' + 1 : ℝ)) * e1 - e2
  rcases lt_trichotomy z' z with hzz | rfl | hzz
  · have hR : (z' : ℝ) + 1 ≤ z := by exact_mod_cast hzz
    nlinarith
  · left
    have h3 := mul_nonneg hc' (show (0 : ℝ) ≤ z' + x' + 1 by linarith)
    have k2 : c' + c' * (z' + x' + 1) + b₁ = 0 := by linear_combination k1
    have hb1 : b₁ = 0 := by linarith
    have hc1 : c' = 0 := by linarith
    subst hb1 hc1
    have hbb : b₀ = b' := by linarith
    subst hbb
    exact ⟨same_top hq1 (by linarith) (by linarith), ⟨rfl, Or.inr rfl⟩, rfl, rfl⟩
  · rcases Nat.lt_or_ge (z + 1) z' with hzz2 | hzz2
    · exfalso
      have hR : (z : ℝ) + 1 + 1 ≤ z' := by exact_mod_cast hzz2
      have Hc' : b₀ + b₁ ≤ c' * (2 * N) := by
        have h1 := mul_nonneg hb₀ (show (0 : ℝ) ≤ z' - z - 1 by linarith)
        have h2 := mul_nonneg hb₁ (show (0 : ℝ) ≤ z' - z - 2 by linarith)
        exact wt hc' (P := z' + 1 + (x' + 1)) (by linarith) (by rw [k1]; linarith)
      have Hb' : b₀ + b₁ ≤ b' * (2 * N) := by
        have k : b' * (z' + 1 + (x' + 1))
            = b₀ * (x' + 1 + (z + 1)) + b₁ * (x' + 1 + (z + 2)) := by
          linear_combination (-(x' + 1 : ℝ)) * e1 + e2
        have h1 := mul_nonneg hb₀ (show (0 : ℝ) ≤ x' + z + 1 by linarith)
        have h2 := mul_nonneg hb₁ (show (0 : ℝ) ≤ x' + z + 2 by linarith)
        exact wt hb' (P := z' + 1 + (x' + 1)) (by linarith) (by rw [k]; linarith)
      have m0 := mul_le_mul_of_nonneg_left (mono (Nat.le_succ z)) hb₀
      rw [Nat.succ_eq_add_one] at m0
      rcases lt_or_ge (i + x') z' with hT | hT
      · have hii : i ≤ i' := by omega
        have := mul_le_mul_of_nonneg_left (mono hii) ha'
        exact dom (T := z') (n₁ := z + 1) (n₂ := i + x') (u := b₀ + b₁) hN hq1.le hq hW Hb' hW.le
          le_rfl hc' (by linarith) hzz2 hT (by linarith)
      · have hii : i' ≤ i := by omega
        have := mul_le_mul_of_nonneg_left (mono hii) ha'
        have := mul_nonneg hb₀ (p0 z).le
        have := mul_nonneg hb₁ (p0 (z + 1)).le
        exact dom (T := i + x') (n₁ := z') (n₂ := 0) (v := 0) hN hq1.le hq hW Hc' hb'
          (by linarith) le_rfl hW.le (by omega) (by omega) (by linarith)
    · obtain rfl : z' = z + 1 := by omega
      right
      push_cast at k1 hz0' hz'
      have k2 : c' * (z + 1 + 1 + (x' + 1)) = b₀ := by linarith
      have hb0 : b₀ = 0 := by
        by_contra hne
        have hpos : 0 < b₀ := lt_of_le_of_ne hb₀ (Ne.symm hne)
        rcases hs rfl with ⟨hii, hT⟩ | ⟨hii, hT⟩
        · have := mul_le_mul_of_nonneg_left (mono hii) ha'
          have h5 := mul_nonneg hb₀ (p0 z).le
          have h6 := mul_nonneg hc' (p0 (z + 1)).le
          have h7 : b' * q ^ (z + 1) = (b₀ + b₁ - c') * q ^ (z + 1) := by rw [e1]; ring
          exact dom (T := i + x') (n₁ := z + 1) (n₂ := 0) (v := 0) (t := c') hN hq1.le hq hpos
            (wt hc' (P := z + 1 + 1 + (x' + 1)) (by linarith) k2.ge) hb₀ le_rfl le_rfl hpos.le hT
            (by omega) (by linarith)
        · have := mul_le_mul_of_nonneg_left (mono hii) ha'
          have h7 : b' * q ^ (z + 1) = (b₀ - c') * q ^ (z + 1) + b₁ * q ^ (z + 1) := by
            linear_combination (-q ^ (z + 1)) * e1
          have h8 := mul_nonneg hc' (show (0 : ℝ) ≤ z + x' by linarith)
          have h9 : c' * (z + x') + 3 * c' = b₀ := by linear_combination k2
          have h10 := mul_nonneg hc' (show (0 : ℝ) ≤ 2 * N - 2 by linarith)
          exact dom (T := z + 1) (n₁ := z) (n₂ := i + x') (t := b₀ - c') hN hq1.le hq hpos
            (wt (P := 2) (by linarith) (by linarith) (by linarith)) hb₀ le_rfl hc' (by linarith)
            (by omega) hT (by linarith)
      subst hb0
      have hc0 : c' = 0 := by
        rcases mul_eq_zero.1 k2 with h0 | h0
        · exact h0
        · linarith
      subst hc0
      have hbb : b₁ = b' := by linarith
      subst hbb
      exact ⟨same_top hq1 (by linarith) (by linarith), ⟨rfl, Or.inr rfl⟩, rfl, rfl⟩

/-- A closing triangle over `x, x + 1` against a main triangle. -/
theorem rightPair {a c₀ c₁ a' b' c' : ℝ} {i x i' z' x' : ℕ}
    (_ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (hx : (x : ℝ) + 2 ≤ N) (hz' : (z' : ℝ) + 1 ≤ N) (hx' : (x' : ℝ) + 1 ≤ N)
    (hi : i % 4 = 0) (hi' : i' % 4 = 0)
    (h' : i' + x' = z' + 2 ∨ i' + x' + 2 = z')
    (hs : x' = x + 1 → i' ≤ i ∧ z' < i + x' ∨ i ≤ i' ∧ i + x' < z')
    (e1 : c₀ + c₁ = b' + c')
    (e2 : c₀ * (x + 1) + c₁ * (x + 2) = -(b' * (z' + 1)) + c' * (x' + 1))
    (e3 : c₀ * q ^ x + c₁ * q ^ (x + 1) + a = c' * q ^ x' + a')
    (e4 : a * q ^ i = b' * q ^ z' + a' * q ^ i') :
    Same a a' i i' ∧ Same c₀ c' x x' ∧ c₁ = 0 ∧ b' = 0 ∨
    Same a a' i i' ∧ Same c₁ c' (x + 1) x' ∧ c₀ = 0 ∧ b' = 0 := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hz0' : (0 : ℝ) ≤ z' := Nat.cast_nonneg _
  have hx0' : (0 : ℝ) ≤ x' := Nat.cast_nonneg _
  have hq0 : 0 < q := by linarith
  have mono : ∀ {k l : ℕ}, k ≤ l → q ^ k ≤ q ^ l := fun hkl => pow_le_pow_right₀ hq1.le hkl
  have p0 : ∀ k : ℕ, 0 < q ^ k := fun k => pow_pos hq0 k
  have zero : c₀ + c₁ = 0 → Same a a' i i' ∧ Same c₀ c' x x' ∧ c₁ = 0 ∧ b' = 0 := by
    intro hW
    have b0 : c₀ = 0 := by linarith
    have c0 : c₁ = 0 := by linarith
    have b0' : b' = 0 := by linarith
    have c0' : c' = 0 := by linarith
    subst b0 c0 b0' c0'
    exact ⟨same_top hq1 (by linarith) (by linarith), ⟨rfl, Or.inl rfl⟩, rfl, rfl⟩
  have E1 : c₀ * q ^ (i + x) + c₁ * q ^ (i + (x + 1)) + b' * q ^ z' + a' * q ^ i'
      = c' * q ^ (i + x') + a' * q ^ i := by
    rw [pow_add q i x', pow_add q i x, pow_add q i (x + 1)]; linear_combination q ^ i * e3 - e4
  rcases (add_nonneg hc₀ hc₁).eq_or_lt with hW | hW
  · exact Or.inl (zero hW.symm)
  have k1 : b' * (z' + 1 + (x' + 1)) = c₀ * (x' - x) + c₁ * (x' - x - 1) := by
    linear_combination (-(x' + 1 : ℝ)) * e1 + e2
  rcases lt_trichotomy x' x with hzz | rfl | hzz
  · have hR : (x' : ℝ) + 1 ≤ x := by exact_mod_cast hzz
    have h1 := mul_nonneg hc₀ (show (0 : ℝ) ≤ x - x' - 1 by linarith)
    have h2 := mul_nonneg hc₁ (show (0 : ℝ) ≤ x - x' by linarith)
    have h3 := mul_nonneg hb' (show (0 : ℝ) ≤ z' + 1 + (x' + 1) by linarith)
    exfalso
    linarith
  · left
    have h3 := mul_nonneg hb' (show (0 : ℝ) ≤ z' + x' + 1 by linarith)
    have k2 : b' + b' * (z' + x' + 1) + c₁ = 0 := by linear_combination k1
    have hb1 : c₁ = 0 := by linarith
    have hc1 : b' = 0 := by linarith
    subst hb1 hc1
    have hbb : c₀ = c' := by linarith
    subst hbb
    exact ⟨same_top hq1 (by linarith) (by linarith), ⟨rfl, Or.inr rfl⟩, rfl, rfl⟩
  · rcases Nat.lt_or_ge (x + 1) x' with hzz2 | hzz2
    · exfalso
      have hR : (x : ℝ) + 1 + 1 ≤ x' := by exact_mod_cast hzz2
      have Hb' : c₀ + c₁ ≤ b' * (2 * N) := by
        have h1 := mul_nonneg hc₀ (show (0 : ℝ) ≤ x' - x - 1 by linarith)
        have h2 := mul_nonneg hc₁ (show (0 : ℝ) ≤ x' - x - 2 by linarith)
        exact wt hb' (P := z' + 1 + (x' + 1)) (by linarith) (by rw [k1]; linarith)
      have Hc' : c₀ + c₁ ≤ c' * (2 * N) := by
        have k : c' * (z' + 1 + (x' + 1))
            = c₀ * (z' + 1 + (x + 1)) + c₁ * (z' + 1 + (x + 2)) := by
          linear_combination (-(z' + 1 : ℝ)) * e1 - e2
        have h1 := mul_nonneg hc₀ (show (0 : ℝ) ≤ z' + x + 1 by linarith)
        have h2 := mul_nonneg hc₁ (show (0 : ℝ) ≤ z' + x + 2 by linarith)
        exact wt hc' (P := z' + 1 + (x' + 1)) (by linarith) (by rw [k]; linarith)
      have m0 := mul_le_mul_of_nonneg_left (mono (show i + x ≤ i + (x + 1) by omega)) hc₀
      rcases lt_or_ge (i + x') z' with hT | hT
      · have hii : i ≤ i' := by omega
        have := mul_le_mul_of_nonneg_left (mono hii) ha'
        have := mul_nonneg hc₀ (p0 (i + x)).le
        have := mul_nonneg hc₁ (p0 (i + (x + 1))).le
        exact dom (T := z') (n₁ := i + x') (n₂ := 0) (v := 0) hN hq1.le hq hW Hb' hc'
          (by linarith) le_rfl hW.le hT (by omega) (by linarith)
      · have hii : i' ≤ i := by omega
        have := mul_le_mul_of_nonneg_left (mono hii) ha'
        exact dom (T := i + x') (n₁ := i + (x + 1)) (n₂ := z') (u := c₀ + c₁) hN hq1.le hq hW Hc'
          hW.le le_rfl hb' (by linarith) (by omega) (by omega) (by linarith)
    · obtain rfl : x' = x + 1 := by omega
      right
      push_cast at k1 hx0' hx'
      have k2 : b' * (z' + 1 + (x + 1 + 1)) = c₀ := by linarith
      have hb0 : c₀ = 0 := by
        by_contra hne
        have hpos : 0 < c₀ := lt_of_le_of_ne hc₀ (Ne.symm hne)
        have h7 : c' * q ^ (i + (x + 1)) = (c₀ - b') * q ^ (i + (x + 1))
            + c₁ * q ^ (i + (x + 1)) := by
          linear_combination (-q ^ (i + (x + 1))) * e1
        rcases hs rfl with ⟨hii, hT⟩ | ⟨hii, hT⟩
        · have := mul_le_mul_of_nonneg_left (mono hii) ha'
          have h8 := mul_nonneg hb' (show (0 : ℝ) ≤ z' + x by linarith)
          have h9 : b' * (z' + x) + 3 * b' = c₀ := by linear_combination k2
          exact dom (T := i + (x + 1)) (n₁ := i + x) (n₂ := z') (t := c₀ - b') hN hq1.le hq hpos
            (wt (P := 2) (by linarith) (by linarith) (by linarith)) hc₀ le_rfl hb' (by linarith)
            (by omega) hT (by linarith)
        · have := mul_le_mul_of_nonneg_left (mono hii) ha'
          have h5 := mul_nonneg hc₀ (p0 (i + x)).le
          have h6 := mul_nonneg hb' (p0 (i + (x + 1))).le
          exact dom (T := z') (n₁ := i + (x + 1)) (n₂ := 0) (v := 0) (t := b') hN hq1.le hq hpos
            (wt hb' (P := z' + 1 + (x + 1 + 1)) (by linarith) k2.ge) hc₀ le_rfl le_rfl hpos.le hT
            (by omega) (by linarith)
      subst hb0
      have hc0 : b' = 0 := by
        rcases mul_eq_zero.1 k2 with h0 | h0
        · exact h0
        · linarith
      subst hc0
      have hbb : c₁ = c' := by linarith
      subst hbb
      exact ⟨same_top hq1 (by linarith) (by linarith), ⟨rfl, Or.inr rfl⟩, rfl, rfl⟩

end

end PolyhedralSurface
