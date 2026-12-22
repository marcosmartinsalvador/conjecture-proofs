import conjectures.online_chains.Blocks

/-! The local game of size `n` is won for ever with `17340 * n ^ 21` colours on each pair. -/

namespace OnlineChains
open Finset
open scoped Classical

variable {n : ℕ}

/-- The constants. -/
noncomputable def par (hn : 1 ≤ n) : Par n where
  N := 8670 * n ^ 20
  q := 40 * n ^ 4 / (2890 * n ^ 16) ^ 2
  s := 7220 * n ^ 18 + 5 * n + 1
  B := 2890 * n ^ 16
  K := 17340 * n ^ 23
  k := 17340 * n ^ 21
  hN := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    have := one_le_pow₀ this (n := 20)
    linarith
  hq := by positivity
  hBpos := by positivity
  hKpos := by positivity
  hs := by
    have h : (0:ℝ) < n := by exact_mod_cast hn
    refine le_of_eq ?_
    push_cast
    field_simp
    ring
  hgain := by
    have h : (0:ℝ) < n := by exact_mod_cast hn
    refine le_of_eq ?_
    push_cast
    field_simp
    ring
  hk := le_of_eq (by ring)
  hstart := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (0:ℝ) < n := by linarith
    have e : 40 * (n:ℝ) ^ 4 / (2890 * n ^ 16) ^ 2 * ((17340 * n ^ 23 : ℕ) : ℝ) ^ 2
        = 1440 * n ^ 18 := by
      push_cast
      field_simp
      ring
    rw [e]
    have a1 : (n:ℝ) ^ 18 ≤ n ^ 20 := pow_le_pow_right₀ h (by norm_num)
    have a2 : (n:ℝ) ^ 3 ≤ n ^ 20 := pow_le_pow_right₀ h (by norm_num)
    have a3 : (n:ℝ) ^ 2 ≤ n ^ 20 := pow_le_pow_right₀ h (by norm_num)
    have a4 : (n:ℝ) ≤ n ^ 20 := le_self_pow₀ h (by norm_num)
    have : 8670 * (n:ℝ) ^ 20 + (7220 * n ^ 18 + 5 * n + 1) * (n * n) + 1440 * n ^ 18 + 2 * (2 * n)
        ≤ 17340 * n ^ 20 := by
      have e2 : (7220 * (n:ℝ) ^ 18 + 5 * n + 1) * (n * n) = 7220 * n ^ 20 + 5 * n ^ 3 + n ^ 2 := by
        ring
      rw [e2]
      linarith
    push_cast
    calc _ ≤ (n:ℝ) * (17340 * n ^ 20) := mul_le_mul_of_nonneg_left this h0.le
      _ = _ := by ring

theorem Par.start (p : Par n) : p.Inv (fun _ _ => True) (fun _ _ => p.k) := by
  refine Good.inv p ⟨fun a b h => absurd trivial h, ?_, ?_⟩
  · simpa [mul_assoc] using p.hk
  · have ht : ∑ _a : Fin n, ∑ _b : Fin n, p.k ≤ p.K := by simpa [mul_assoc] using p.hk
    have hp := p.R_pos (fun _ _ => True) (fun _ _ => p.k)
    have hsz : (sz (fun _ _ : Fin n => True) : ℝ) = n * n := by
      unfold sz; simp
    have hR : n * p.R (fun _ _ => True) (fun _ _ => p.k) ≤ p.k := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) p.hstart
      have a1 := mul_le_mul_of_nonneg_left (p.psi_le ht) p.hq
      have a2 : 2 * (n:ℝ) * stage (fun _ _ => True) (fun _ _ : Fin n => p.k) ≤ 2 * n * 2 :=
        mul_le_mul_of_nonneg_left (stage_le _ _) (by positivity)
      unfold Par.R
      rw [hsz]
      linarith
    refine ⟨fun a b _ => ?_, hp, fun D hD => ?_⟩
    · have : 0 < n := a.pos
      have h1 : (0:ℝ) < n := by exact_mod_cast this
      exact lt_of_lt_of_le (mul_pos h1 hp) hR
    · have : ∑ a, ∑ b, D a b / up (fun _ _ : Fin n => p.k) a b = n / p.k := by
        simp only [up, ← Finset.sum_div, hD.row]
        simp
      rw [this]
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp only [Nat.cast_zero, zero_div]
        exact (one_div_pos.2 hp).le
      · have h1 : (0:ℝ) < n := by exact_mod_cast h
        have hk : (0:ℝ) < p.k := lt_of_lt_of_le (mul_pos h1 hp) hR
        rw [div_le_div_iff₀ hk hp, one_mul]
        exact hR

/-- The local game is won. -/
theorem local_strategy (n : ℕ) (hn : 1 ≤ n) : Nonempty (Strategy n (17340 * n ^ 21)) := by
  let p := par hn
  refine ⟨⟨p.Inv, p.start, ?_, ?_, ?_⟩⟩
  · rintro G c c' ⟨d, h1, h2⟩ h
    exact ⟨d, fun a b => (h1 a b).trans (h a b), h2⟩
  · rintro G c _ ⟨d, h1, h2⟩ a b hab
    have : (0:ℝ) < d a b := h2.val.pos a b hab
    exact lt_of_lt_of_le (by exact_mod_cast this) (h1 a b)
  · rintro H c G₁ G₂ hH h1 h2 hc ⟨d, h3, h4⟩
    obtain ⟨x, x1, x2, x3, x4⟩ := p.answer hH h1 h2 hc h4
    exact ⟨x, x1, fun l t => (x2 l t).trans (h3 l t), x3, x4⟩

end OnlineChains
