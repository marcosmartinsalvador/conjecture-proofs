import conjectures.complete_bipartite_pages.Checks
import conjectures.complete_bipartite_pages.Word

/-! The choice of the numbers, and the theorem. -/

namespace CompleteBipartitePages

/-- For a good `q` the word with `n' = s b m q^(2s)` beads of each colour needs at most
`(2 θ + 6 / s) n'` pages. -/
theorem word_pages' {θ lam : ℝ} {a b s q m : ℕ} (ha : 0 < a) (hab : a < b)
    (hl : (a : ℝ) = lam * b) (hθ : lam ≤ θ) (hθ1 : 2 * θ ≤ 1)
    (hθ2 : 2 * θ + θ / (1 - lam) = 1) (hs : 0 < s) (hq : q = (2 * s + 4) * (9 + 3 * b))
    (hm : 0 < m) {n : ℕ} (hn : n ≤ s * (b * m * q ^ (2 * s))) :
    ∃ k : ℕ, (k : ℝ) ≤ (2 * θ + 6 / s) * (s * (b * m * q ^ (2 * s) : ℕ)) ∧
      HasBookEmbedding (completeBipartiteGraph (Fin n) (Fin n)) k := by
  have hq0 : 0 < q := by rw [hq]; positivity
  refine ⟨_, ?_, word_pages ha hab hl hθ hθ1 hθ2 hq0 hm hn⟩
  have hb : 0 < b := ha.trans hab
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have l0 : 0 < lam := by by_contra hc; nlinarith
  have hθ0 : 0 ≤ θ := l0.le.trans hθ
  have hbig : s + 2 ≤ 2 * b * m * q ^ (2 * s) := by
    have h1 : q ≤ q ^ (2 * s) := Nat.le_self_pow (by omega) q
    have h2 : s + 2 ≤ q := by rw [hq]; nlinarith
    have h3 : 1 ≤ 2 * b * m := by have := Nat.mul_pos hb hm; nlinarith
    calc s + 2 ≤ q ^ (2 * s) := h2.trans h1
      _ ≤ 2 * b * m * q ^ (2 * s) := Nat.le_mul_of_pos_left _ h3
  have hH : ((2 * b * m * q ^ (2 * s) : ℕ) : ℝ) = 2 * ((b * m * q ^ (2 * s) : ℕ) : ℝ) := by
    push_cast; ring
  have hbigr : (s : ℝ) + 2 ≤ ((2 * b * m * q ^ (2 * s) : ℕ) : ℝ) := by exact_mod_cast hbig
  set h := ((2 * b * m * q ^ (2 * s) : ℕ) : ℝ) with hhdef
  have hh0 : 0 ≤ h := by positivity
  have hqe : (q : ℝ) = (2 * s + 4) * (9 + 3 * b) := by exact_mod_cast hq
  have hE : (2 * s + 4) * ((9 + 3 * b) * h / q) = h := by
    rw [hqe]; field_simp
  have hnn : 0 ≤ θ * (s * h) + (s + 1) * (1 + 2 * ((9 + 3 * b) * h / q)) +
      2 * ((9 + 3 * b) * h / q) := by positivity
  have hfl := Nat.floor_le hnn
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ← hhdef]
  have h1 : θ * (s * h) + (s + 1) * (1 + 2 * ((9 + 3 * b) * h / q)) +
      2 * ((9 + 3 * b) * h / q) = θ * (s * h) + (s + 1) + h := by linarith
  have h2 : (2 * θ + 6 / s) * (s * ((b * m * q ^ (2 * s) : ℕ) : ℝ)) = θ * (s * h) + 3 * h := by
    rw [hH]; field_simp; ring
  rw [h2]
  linarith

/-- The amount of dust: a rational number just below `1 - √2 / 2`. -/
theorem exists_dust {ε : ℝ} (hε : 0 < ε) : ∃ (a b : ℕ) (θ lam : ℝ), 0 < a ∧ a < b ∧
    (a : ℝ) = lam * b ∧ lam ≤ θ ∧ 2 * θ ≤ 1 ∧ 2 * θ + θ / (1 - lam) = 1 ∧
    2 * θ ≤ 2 - √2 + ε := by
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have r1 : √2 < 3 / 2 := by nlinarith
  have r3 : 1 < √2 := by nlinarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
    (max_lt (by linarith : (0 : ℝ) < 1 - √2 / 2) (by linarith : 1 - √2 / 2 - ε / 2 < 1 - √2 / 2))
  have hr0 : (0 : ℝ) < r := (le_max_left _ _).trans_lt hr1
  have hrε : 1 - √2 / 2 - ε / 2 < r := (le_max_right _ _).trans_lt hr1
  have hr0' : 0 < r := by exact_mod_cast hr0
  have hr3 : (r : ℝ) < 1 := by linarith
  have hr3' : r < 1 := by exact_mod_cast hr3
  have hnum : 0 < r.num := Rat.num_pos.2 hr0'
  have hcast : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum.le
  have hD : (0 : ℝ) < 3 - 2 * r := by linarith
  refine ⟨r.num.toNat, r.den, (1 - r) / (3 - 2 * r), r, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : r * r.den = r.num := Rat.mul_den_eq_num r
    have h2 : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
    have h3 : (r.num : ℚ) < r.den := by rw [← h1]; nlinarith
    have h4 : r.num < r.den := by exact_mod_cast h3
    omega
  · have h1 : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
    rw [h1]
    exact_mod_cast hcast
  · rw [le_div_iff₀ hD]
    nlinarith
  · rw [← mul_div_assoc, div_le_one hD]; linarith
  · have : (1 : ℝ) - r ≠ 0 := by linarith
    field_simp
    ring
  · rw [← mul_div_assoc, div_le_iff₀ hD]
    nlinarith

end CompleteBipartitePages

open CompleteBipartitePages in
theorem result : Claim := by
  intro ε hε
  obtain ⟨a, b, θ, lam, ha, hab, hl, hθ, hθ1, hθ2, hθ3⟩ := exists_dust (half_pos (half_pos hε))
  obtain ⟨s, hs⟩ := exists_nat_gt (6 / (ε / 4))
  have hs0r : (0 : ℝ) < s := lt_trans (by positivity) hs
  have hs0 : 0 < s := by exact_mod_cast hs0r
  have hs1 : 6 / (s : ℝ) ≤ ε / 4 := by
    rw [div_lt_iff₀ (by positivity)] at hs
    rw [div_le_iff₀ hs0r]; linarith
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r1 : √2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  obtain ⟨q, hq⟩ : ∃ q, q = (2 * s + 4) * (9 + 3 * b) := ⟨_, rfl⟩
  have hb : 0 < b := ha.trans hab
  have hq0 : 0 < q := by rw [hq]; positivity
  set M := s * (b * q ^ (2 * s)) with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((2 - √2 + ε / 2) * M / (ε / 2))
  refine ⟨n₀, fun n hn => ?_⟩
  have hm : 0 < n / M + 1 := Nat.succ_pos _
  have e : s * (b * (n / M + 1) * q ^ (2 * s)) = (n / M + 1) * M := by rw [hM]; ring
  have hle : n ≤ s * (b * (n / M + 1) * q ^ (2 * s)) := by
    have h1 := Nat.div_add_mod n M
    have h2 := Nat.mod_lt n hM0
    rw [e, add_mul, one_mul, mul_comm (n / M) M]; omega
  obtain ⟨k, hk, hbook⟩ := word_pages' ha hab hl hθ hθ1 hθ2 hs0 hq hm hle
  refine ⟨k, hk.trans ?_, hbook⟩
  have e2 : (s : ℝ) * ((b * (n / M + 1) * q ^ (2 * s) : ℕ) : ℝ) ≤ n + M := by
    have h1 : s * (b * (n / M + 1) * q ^ (2 * s)) ≤ n + M := by
      rw [e, add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self n M) M
    exact_mod_cast h1
  have hn' : (2 - √2 + ε / 2) * M ≤ ε / 2 * n := by
    have h1 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := hn₀.trans h1
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hlam0 : 0 ≤ 2 * θ + 6 / (s : ℝ) := by
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    have har : (0 : ℝ) < a := by exact_mod_cast ha
    have l0 : 0 < lam := by by_contra hc; nlinarith
    have : 0 ≤ 6 / (s : ℝ) := by positivity
    linarith
  calc (2 * θ + 6 / s) * (s * ((b * (n / M + 1) * q ^ (2 * s) : ℕ) : ℝ))
      ≤ (2 * θ + 6 / s) * (n + M) := mul_le_mul_of_nonneg_left e2 hlam0
    _ ≤ (2 - √2 + ε / 2) * (n + M) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    _ ≤ (2 - √2 + ε) * n := by linarith
