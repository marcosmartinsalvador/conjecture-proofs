import conjectures.polyhedra_simple_grid.Step

/-! The numbers `Y, B, k, H, K` of `PROOF.md` for a given number of faces `N`, all bounded by a fixed power of `N`. -/

namespace PolyhedraGrid

/-- the largest shift of a normal -/
def shift (Y B : ℕ) : ℕ := 36 + 2 * (216000 * primorial Y) * B ^ 4

theorem exists_sizes : ∃ C : ℕ, ∀ N : ℕ, 4 ≤ N → ∃ Y B k H K : ℕ, Sizes Y H B k N ∧ 216000 * primorial Y ∣ K ∧
    K * N ^ 2282 + shift Y B ≤ H ∧ 336 * shift Y B * (N ^ 2282) ^ 2 < K ∧
    216000 * (6 * 26) * (6 * H ^ 3) ^ 6 * H ^ 5 ≤ N ^ C := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, κ = 2 ^ (194 * 258) := ⟨_, rfl⟩
  have hκ1 : 4096 ≤ κ := by
    rw [hκ, show 4096 = 2 ^ 12 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  refine ⟨1120 * κ, fun N hN => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 N + 1 := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by omega
  have hNl : N ≤ 2 ^ l := by rw [hl]; exact (Nat.lt_pow_succ_log_self (by norm_num) N).le
  have hlN : 2 ^ l ≤ N ^ 2 := by
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    rw [hl, pow_succ, pow_two]; exact Nat.mul_le_mul this (by omega)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = κ * l := ⟨_, rfl⟩
  have hY1 : κ ≤ Y := by rw [hY]; exact Nat.le_mul_of_pos_right _ hl1
  have hlY : 2282 * l ≤ Y := by rw [hY]; exact Nat.mul_le_mul_right _ (by omega)
  -- everything is a power of `Q = 2 ^ Y`
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ Y := ⟨_, rfl⟩
  have hQ1 : 2 ^ 20 ≤ Q := by rw [hQ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hYQ : Y ≤ Q := by rw [hQ]; exact Nat.lt_two_pow_self.le
  have hQpos : 0 < Q := by omega
  have hR : N ^ 2282 ≤ Q := by
    calc N ^ 2282 ≤ (2 ^ l) ^ 2282 := Nat.pow_le_pow_left hNl _
      _ = 2 ^ (2282 * l) := by rw [← pow_mul, mul_comm]
      _ ≤ Q := by rw [hQ]; exact Nat.pow_le_pow_right (by norm_num) hlY
  have hNQ : N ≤ Q := (Nat.le_self_pow (by norm_num) N).trans hR
  have hP : 216000 * primorial Y ≤ Q ^ 3 := by
    have h1 := primorial_le_four_pow Y
    have h2 : 4 ^ Y = Q ^ 2 := by rw [hQ, show 4 = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    rw [h2] at h1
    calc _ ≤ Q * Q ^ 2 := Nat.mul_le_mul (by omega) h1
      _ = _ := by ring
  obtain ⟨B, hB⟩ : ∃ B, B = Y + 6 * (43 + (N * N + N)) + 1 := ⟨_, rfl⟩
  have hBQ : B ≤ Q ^ 3 := by
    have h1 : N * N ≤ Q * Q := Nat.mul_le_mul hNQ hNQ
    have h2 : Q ≤ Q * Q := Nat.le_mul_of_pos_left _ hQpos
    have h3 : 100 * (Q * Q) ≤ Q * (Q * Q) := Nat.mul_le_mul_right _ (by omega)
    have h4 : 259 ≤ Q := by omega
    calc B ≤ 100 * (Q * Q) := by omega
      _ ≤ _ := h3
      _ = _ := by ring
  have hE : shift Y B ≤ Q ^ 16 := by
    unfold shift
    have h1 : 2 * (216000 * primorial Y) * B ^ 4 ≤ 2 * Q ^ 3 * (Q ^ 3) ^ 4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) (Nat.pow_le_pow_left hBQ 4)
    have h2 : 2 * Q ^ 3 * (Q ^ 3) ^ 4 = 2 * Q ^ 15 := by ring
    have h3 : 38 * Q ^ 15 ≤ Q * Q ^ 15 := Nat.mul_le_mul_right _ (by omega)
    have h4 : 1 ≤ Q ^ 15 := Nat.one_le_pow _ _ hQpos
    have h5 : Q * Q ^ 15 = Q ^ 16 := by ring
    omega
  obtain ⟨K, hK⟩ : ∃ K, K = 216000 * primorial Y * (337 * shift Y B * (N ^ 2282) ^ 2) := ⟨_, rfl⟩
  have hKQ : K ≤ Q ^ 22 := by
    calc K ≤ Q ^ 3 * (Q * Q ^ 16 * Q ^ 2) := by
          rw [hK]; exact Nat.mul_le_mul hP (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hE) (Nat.pow_le_pow_left hR 2))
      _ = _ := by ring
  obtain ⟨H, hH⟩ : ∃ H, H = K * N ^ 2282 + shift Y B := ⟨_, rfl⟩
  have hHQ : H ≤ Q ^ 24 := by
    have h1 : K * N ^ 2282 ≤ Q ^ 22 * Q := Nat.mul_le_mul hKQ hR
    have h2 : Q ^ 16 ≤ Q ^ 22 * Q := by rw [← pow_succ]; exact Nat.pow_le_pow_right hQpos (by norm_num)
    have h3 : 2 * (Q ^ 22 * Q) ≤ Q * (Q ^ 22 * Q) := Nat.mul_le_mul_right _ (by omega)
    have h4 : Q * (Q ^ 22 * Q) = Q ^ 24 := by ring
    omega
  have hshift : 36 ≤ shift Y B := by unfold shift; omega
  refine ⟨Y, B, Y / 258, H, K, ⟨by omega, ?_, ?_⟩, hK ▸ Dvd.intro _ rfl, hH ▸ le_rfl, ?_, ?_⟩
  · have h1 : 36 * (2 * H ^ 2) ^ 4 ≤ Q ^ 193 := by
      calc 36 * (2 * H ^ 2) ^ 4 = 576 * H ^ 8 := by ring
        _ ≤ Q * (Q ^ 24) ^ 8 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hHQ 8)
        _ = _ := by ring
    have h2 : Q ^ 193 < Q ^ 194 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    have h3 : Q ^ 194 ≤ κ ^ (Y / 258 + 1) := by
      rw [hQ, hκ, ← pow_mul, ← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have : Y ≤ 258 * (Y / 258 + 1) := by omega
      calc Y * 194 ≤ 258 * (Y / 258 + 1) * 194 := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    exact h1.trans_lt (h2.trans_le (h3.trans (Nat.pow_le_pow_left hY1 _)))
  · have h1 : 258 * (Y / 258) ≤ Y := Nat.mul_div_le _ _
    have h2 : B / Y * Y ≤ B := Nat.div_mul_le_self _ _
    have h3 : 258 * (Y / 258) * (B / Y + 1) ≤ Y * (B / Y + 1) := Nat.mul_le_mul_right _ h1
    have h4 : Y * (B / Y + 1) = B / Y * Y + Y := by ring
    have h5 : 2 * (3 * (43 * (Y / 258)) * (B / Y + 1)) = 258 * (Y / 258) * (B / Y + 1) := by ring
    omega
  · have h1 : 336 * shift Y B * (N ^ 2282) ^ 2 < 337 * shift Y B * (N ^ 2282) ^ 2 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (Nat.pow_pos (by omega)))
    refine h1.trans_le ?_
    rw [hK]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (primorial_pos Y))
  · calc 216000 * (6 * 26) * (6 * H ^ 3) ^ 6 * H ^ 5 ≤ Q ^ 2 * (Q * (Q ^ 24) ^ 3) ^ 6 * (Q ^ 24) ^ 5 := by
          refine Nat.mul_le_mul (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hHQ 3)) 6))
            (Nat.pow_le_pow_left hHQ 5)
          exact le_trans (by norm_num) (Nat.pow_le_pow_left hQ1 2)
      _ = Q ^ 560 := by ring
      _ = (2 ^ l) ^ (560 * κ) := by rw [hQ, hY, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (N ^ 2) ^ (560 * κ) := Nat.pow_le_pow_left hlN _
      _ = N ^ (1120 * κ) := by rw [← pow_mul]; congr 1; ring

end PolyhedraGrid
