import conjectures.round_sorting.NumRound
import conjectures.round_sorting.Step

/-!
The upper bound for every fixed number of rounds, by induction on it. `y` stands for `(n / log n) ^ (1 / (k + 1))`.
-/

namespace Rounds

open Real

lemma sorts_mono {k n : ℕ} {m m' : ℝ} (h : SortsInRounds k n m) (hm : m ≤ m') : SortsInRounds k n m' := by
  obtain ⟨Q, h1, h2, h3⟩ := h
  exact ⟨Q, h1, h2, fun σ => (h3 σ).trans hm⟩

/-- Asking everything at once. -/
lemma all_pairs (k n : ℕ) : SortsInRounds (k + 1) n (n * n) := by
  classical
  refine ⟨Fin.cons (fun _ => ⊤) fun _ _ => ⊥, fun i σ τ _ => ?_, fun σ τ h => eq_of_blocks fun x y _ => ?_, fun σ => ?_⟩
  · exact Fin.cases rfl (fun i => by simp) i
  · rcases eq_or_ne x y with rfl | hne
    · simp
    · exact h 0 x y hne
  · have h1 : (⊤ : SimpleGraph (Fin n)).edgeSet ⊆
        (((Finset.univ : Finset (Fin n × Fin n)).image fun p => s(p.1, p.2)) : Finset (Sym2 (Fin n))) := by
      intro e
      induction e using Sym2.ind with | _ x y => ?_
      intro _
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩)
    have h2 : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard ≤ n * n := by
      calc _ ≤ _ := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
        _ = _ := Set.ncard_coe_finset _
        _ ≤ _ := Finset.card_image_le
        _ = _ := by simp
    have h3 : ((⊤ : SimpleGraph (Fin n)).edgeSet.ncard : ℝ) ≤ n * n := by exact_mod_cast h2
    rw [Fin.sum_univ_succ]
    simpa using h3

/-- The size in the theorem. -/
noncomputable def size (k n : ℕ) : ℝ := (n : ℝ) ^ (1 + 1 / k : ℝ) * (log n) ^ (1 - 1 / k : ℝ)

lemma log_le_sqrt {n : ℕ} (hn : 1 ≤ n) : log n ≤ 2 * √n := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := log_le_sub_one_of_pos (sqrt_pos.mpr h0)
  have h2 : log √n = log n / 2 := log_sqrt h0.le
  linarith

/-- `n / log n` is as large as we want. -/
lemma large {n : ℕ} {K : ℝ} (hK : 0 ≤ K) (hn : 1 ≤ n) (h : 4 * K ^ 2 ≤ n) : K * log n ≤ n := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 2 * K ≤ √n := by
    refine le_sqrt_of_sq_le ?_; linarith [show (2 * K) ^ 2 = 4 * K ^ 2 by ring]
  have h2 := sq_sqrt h0.le
  have h3 := log_le_sqrt hn
  nlinarith [sqrt_nonneg (n : ℝ)]

/-- The size, written with `y`. -/
lemma size_y {k n : ℕ} {y : ℝ} (hn : 2 ≤ n) (hy : 0 < y) (h : y ^ (k + 1) * log n = n) :
    size (k + 1) n = n * (y * log n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < log n := log_pos (by linarith)
  have h1 : (n : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) = y * (log n) ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
    conv_lhs => rw [← h]
    rw [mul_rpow (by positivity) hL.le, one_div, pow_rpow_inv_natCast hy.le (by omega)]
  rw [size, rpow_add (by linarith), rpow_one, h1, rpow_sub hL, rpow_one]
  have : (log n) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≠ 0 := (rpow_pos_of_pos hL _).ne'
  field_simp

lemma size_big {k n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ≤ 2 * size (k + 1) n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 / 2 ≤ log n := by
    have a1 : log 2 ≤ log n := log_le_log (by norm_num) hn'
    have := log_two_gt_d9; linarith
  have h0 : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; have : (0 : ℝ) ≤ k := by positivity
    linarith
  have h2 : (n : ℝ) ≤ (n : ℝ) ^ (1 + 1 / ((k + 1 : ℕ) : ℝ)) := by
    conv_lhs => rw [← rpow_one (n : ℝ)]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3 : 1 / 2 ≤ (log n) ^ (1 - 1 / ((k + 1 : ℕ) : ℝ)) := by
    rcases le_total 1 (log n) with a | a
    · exact le_trans (by norm_num) (one_le_rpow a (by linarith))
    · calc 1 / 2 ≤ log n := hL
        _ = (log n) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ _ := rpow_le_rpow_of_exponent_ge (by linarith) a (by linarith)
  unfold size
  nlinarith [mul_le_mul h2 h3 (by norm_num) (by positivity)]

/-- The size grows. -/
lemma size_le {k w : ℕ} {W L : ℝ} (hw : 2 ≤ w) (h1 : (w : ℝ) ≤ W) (h2 : log w ≤ L) :
    size (k + 1) w ≤ W ^ (1 + 1 / ((k + 1 : ℕ) : ℝ)) * L ^ (1 - 1 / ((k + 1 : ℕ) : ℝ)) := by
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hL : 0 < log w := log_pos (by linarith)
  have h3 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; have : (0 : ℝ) ≤ k := by positivity
    linarith
  exact mul_le_mul (rpow_le_rpow (by positivity) h1 (by positivity)) (rpow_le_rpow hL.le h2 (by linarith))
    (by positivity) (rpow_nonneg (by linarith) _)

set_option maxHeartbeats 1000000 in
theorem upper (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → SortsInRounds (k + 1) n (C * size (k + 1) n) := by
  classical
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun n _ => sorts_mono (all_pairs 0 n) (le_of_eq ?_)⟩
    simp only [size, zero_add, Nat.cast_one, div_one, sub_self, rpow_zero, mul_one, one_mul]
    rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
  | succ k ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨A, N0, hA1, hN01, hround⟩ := round_big
    have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    set D : ℝ := 12 * A + 4 with hD
    have hD1 : 1 ≤ D := by linarith
    -- from here on `n` is large
    set K : ℝ := (N0 + 64) ^ 2 + D ^ (k + 2) with hK
    have hK0 : 0 ≤ K := by positivity
    have hn0 := Nat.le_ceil (4 * K ^ 2)
    set n0 := ⌈4 * K ^ 2⌉₊
    refine ⟨2 * A + 4 * (C * D ^ 2) + 2 * n0, by positivity, fun n hn => ?_⟩
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hsz := size_big (k := k + 1) hn
    rcases lt_or_ge n n0 with hsmall | hbig
    · refine sorts_mono (all_pairs _ n) ?_
      have a1 : (n : ℝ) ≤ n0 := by exact_mod_cast hsmall.le
      have a2 : 0 ≤ size (k + 1 + 1) n := by linarith
      calc (n * n : ℝ) ≤ n0 * (2 * size (k + 1 + 1) n) := mul_le_mul a1 hsz (by positivity) (by positivity)
        _ = (2 * n0) * size (k + 1 + 1) n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by have : 0 ≤ 2 * (A : ℝ) + 4 * (C * D ^ 2) := by positivity
                                                linarith) a2
    have hKn : K * log n ≤ n := large hK0 (by omega) (hn0.trans (by exact_mod_cast hbig))
    clear hn0 hbig
    set L := log n with hL
    have hL0 : 0 < L := log_pos (by linarith)
    have hq : K ≤ n / L := by rw [le_div_iff₀ hL0]; exact hKn
    have hq0 : 0 < n / L := by positivity
    -- the number `y`
    set y := (n / L) ^ (1 / ((k + 1 + 1 : ℕ) : ℝ)) with hy
    have hy0 : 0 < y := rpow_pos_of_pos hq0 _
    have hyp : y ^ (k + 1 + 1) = n / L := by
      rw [hy, one_div, rpow_inv_natCast_pow hq0.le (by omega)]
    have hyn : y ^ (k + 1 + 1) * L = n := by rw [hyp]; field_simp
    have hyD : D ≤ y := by
      refine le_of_pow_le_pow_left₀ (n := k + 1 + 1) (by omega) hy0.le ?_
      rw [hyp]; refine le_trans ?_ hq
      rw [hK]; have : (0 : ℝ) ≤ (N0 + 64) ^ 2 := by positivity
      exact le_add_of_nonneg_left this
    have hy1 : 1 ≤ y := hD1.trans hyD
    set Z := y ^ (k + 1) with hZ
    have hZ0 : 0 < Z := by positivity
    have hZy : Z * y = n / L := by rw [← hyp, hZ, ← pow_succ]
    have hZ2 : n / L ≤ Z ^ 2 := by
      rw [← hyp, hZ, ← pow_mul]; exact pow_le_pow_right₀ hy1 (by omega)
    have hZN : (N0 : ℝ) + 64 ≤ Z := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hZ0.le (le_trans ?_ hZ2)
      refine le_trans ?_ hq; rw [hK]; have : 0 ≤ D ^ (k + 2) := by positivity
      linarith
    have hZL : Z * L ≤ n := by
      have : Z * L * 1 ≤ Z * L * y := mul_le_mul_of_nonneg_left hy1 (by positivity)
      have e : Z * L * y = n := by rw [mul_right_comm, hZy]; field_simp
      linarith
    have hZLy : Z * L * y = n := by rw [mul_right_comm, hZy]; field_simp
    have hL1 : 1 ≤ L := by
      by_contra hcon
      push Not at hcon
      have a1 : log n < 1 := hcon
      rw [log_lt_iff_lt_exp (by linarith)] at a1
      have a2 := exp_one_lt_d9
      have a3 : K * (1 / 2) ≤ K * L := mul_le_mul_of_nonneg_left (by
        have a1 : log 2 ≤ log n := log_le_log (by norm_num) hn'
        have := log_two_gt_d9; linarith) hK0
      have a4 : (64 : ℝ) ^ 2 ≤ K := by
        rw [hK]; have : 0 ≤ D ^ (k + 2) := by positivity
        have : (64 : ℝ) ^ 2 ≤ (N0 + 64) ^ 2 := pow_le_pow_left₀ (by norm_num) (by
          have : (0 : ℝ) ≤ N0 := by positivity
          linarith) 2
        linarith
      linarith
    -- the number of colours
    set N := ⌊Z⌋₊ with hN
    have hN1 : (N : ℝ) ≤ Z := Nat.floor_le hZ0.le
    have hN2 := Nat.lt_floor_add_one Z
    rw [← hN] at hN2
    have hN3 : (N0 : ℝ) + 63 ≤ N := by linarith
    have hN4 : Z / 2 ≤ N := by have : (0 : ℝ) ≤ N0 := by positivity
                               linarith
    have hNr : (0 : ℝ) < N := by linarith
    have hNn : N ≤ n := by
      have : (N : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have hnN : (n : ℝ) ≤ 4 * N ^ 2 * L := by
      have a1 : n ≤ Z ^ 2 * L := by rwa [div_le_iff₀ hL0] at hZ2
      have a2 : Z ^ 2 ≤ 4 * N ^ 2 := by nlinarith
      exact a1.trans (mul_le_mul_of_nonneg_right a2 hL0.le)
    have hn5 : n ≤ N ^ 5 := by
      have a1 : L ≤ 2 * √n := log_le_sqrt (by omega)
      have a0 : 0 < √(n : ℝ) := sqrt_pos.mpr (by linarith)
      have a2 : √(n : ℝ) * √n = n := mul_self_sqrt (by linarith)
      have a3 : √(n : ℝ) ≤ 8 * N ^ 2 := by
        have : √(n : ℝ) * √n ≤ (8 * N ^ 2) * √n := by
          rw [a2]; refine hnN.trans ?_
          calc 4 * (N : ℝ) ^ 2 * L ≤ 4 * N ^ 2 * (2 * √n) := mul_le_mul_of_nonneg_left a1 (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_right this a0
      have a4 : (n : ℝ) ≤ N ^ 5 := by
        have b1 : (n : ℝ) ≤ (8 * N ^ 2) * (8 * N ^ 2) := by
          rw [← a2]; exact mul_le_mul a3 a3 a0.le (by positivity)
        have b2 : (64 : ℝ) ≤ N := by have : (1 : ℝ) ≤ N0 := by exact_mod_cast hN01
                                     linarith
        calc (n : ℝ) ≤ 64 * N ^ 4 := b1.trans (le_of_eq (by ring))
          _ ≤ N * N ^ 4 := mul_le_mul_of_nonneg_right b2 (by positivity)
          _ = _ := by ring
      exact_mod_cast a4
    obtain ⟨G, B, hG1, hB1, hG2⟩ := hround n N (by
      have : (N0 : ℝ) ≤ N := by linarith
      exact_mod_cast this) hNn hn5 hnN
    -- the blocks
    set M := Z * L with hM
    have hM1 : 1 ≤ M := by
      have : (1 : ℝ) ≤ Z := by have : (0 : ℝ) ≤ N0 := by positivity
                               linarith
      nlinarith
    have hBM : (B : ℝ) ≤ A * M := hB1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN1 hL0.le) (by positivity))
    set m := ⌈M⌉₊ with hm
    have hm1 : M ≤ m := Nat.le_ceil _
    have hm2 : (m : ℝ) ≤ M + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hm0 : 0 < m := by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this
    set w := m + 12 * B + 2 with hw
    have hwD : (w : ℝ) ≤ D * M := by
      rw [hw, hD]; push_cast
      nlinarith
    have hDM : D * M ≤ n := by
      rw [← hZLy]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left hyD (by linarith)
    have hwn : w ≤ n := by
      have : (w : ℝ) ≤ n := hwD.trans hDM
      exact_mod_cast this
    have hw2 : 2 ≤ w := by omega
    have hstep := step (k := k + 1) (m := m) (B := B) hm0 le_rfl hwn G hG2 (hC w hw2)
    refine sorts_mono hstep ?_
    rw [size_y hn hy0 hyn]
    -- the edges of round one
    have c1 : (G.edgeSet.ncard : ℝ) ≤ 2 * A * (n * (y * L)) := by
      have a1 : (G.edgeSet.ncard : ℝ) * (Z / 2) ≤ A * n ^ 2 :=
        (mul_le_mul_of_nonneg_left hN4 (by positivity)).trans hG1
      have a2 : (A * n ^ 2 : ℝ) = 2 * A * (n * (y * L)) * (Z / 2) := by
        have : (n : ℝ) ^ 2 = n * (Z * L * y) := by rw [hZLy]; ring
        rw [this]; ring
      rw [a2] at a1
      exact le_of_mul_le_mul_right a1 (by positivity)
    -- the other rounds
    have c2 : ((n / m + 1 : ℕ) : ℝ) ≤ 2 * (y : ℝ) := by
      have a1 : ((n / m : ℕ) : ℝ) ≤ n / m := Nat.cast_div_le
      have a2 : (n / m : ℝ) ≤ n / M := div_le_div_of_nonneg_left (by positivity) (by linarith) hm1
      have a3 : (n / M : ℝ) = y := by rw [← hZLy]; field_simp
      push_cast; linarith
    have c3 : size (k + 1) w ≤ D ^ 2 * (n * L) := by
      have hk1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; push_cast; have : (0 : ℝ) ≤ k := by positivity
        linarith
      refine (size_le (L := L) hw2 hwD (log_le_log (by positivity) (by exact_mod_cast hwn))).trans ?_
      have a1 : (D * M) ^ (1 / ((k + 1 : ℕ) : ℝ)) = D ^ (1 / ((k + 1 : ℕ) : ℝ)) * (y * L ^ (1 / ((k + 1 : ℕ) : ℝ))) := by
        rw [mul_rpow (by positivity) (by positivity), hM, mul_rpow (by positivity) hL0.le, hZ, one_div,
          pow_rpow_inv_natCast hy0.le (by omega)]
      have a2 : D ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ D := by
        conv_rhs => rw [← rpow_one D]
        exact rpow_le_rpow_of_exponent_le hD1 hk1
      have a3 : L ^ (1 / ((k + 1 : ℕ) : ℝ)) * L ^ (1 - 1 / ((k + 1 : ℕ) : ℝ)) = L := by
        rw [← rpow_add hL0]; simp
      rw [rpow_add (by positivity), rpow_one, a1]
      calc D * M * (D ^ (1 / ((k + 1 : ℕ) : ℝ)) * (y * L ^ (1 / ((k + 1 : ℕ) : ℝ)))) * L ^ (1 - 1 / ((k + 1 : ℕ) : ℝ))
          = D * D ^ (1 / ((k + 1 : ℕ) : ℝ)) * (M * y) * (L ^ (1 / ((k + 1 : ℕ) : ℝ)) * L ^ (1 - 1 / ((k + 1 : ℕ) : ℝ))) := by ring
        _ = D * D ^ (1 / ((k + 1 : ℕ) : ℝ)) * n * L := by rw [a3, hZLy]
        _ ≤ D * D * n * L := by gcongr
        _ = _ := by ring
    have c4 : ((n / m + 1 : ℕ) : ℝ) * (C * size (k + 1) w) ≤ 4 * (C * D ^ 2) * (n * (y * L)) := by
      have a1 : C * size (k + 1) w ≤ C * (D ^ 2 * (n * L)) := mul_le_mul_of_nonneg_left c3 hC0
      have a0 : 0 ≤ C * (D ^ 2 * (n * L)) := by positivity
      calc _ ≤ (2 * y) * (C * (D ^ 2 * (n * L))) := by
            refine mul_le_mul c2 a1 (mul_nonneg hC0 (by unfold size; positivity)) (by positivity)
        _ = 2 * (C * D ^ 2) * (n * (y * L)) := by ring
        _ ≤ _ := by
          have : 0 ≤ (C * D ^ 2) * (n * (y * L)) := by positivity
          linarith
    have c5 : 0 ≤ 2 * (n0 : ℝ) * (n * (y * L)) := by positivity
    calc _ ≤ 2 * A * (n * (y * L)) + 4 * (C * D ^ 2) * (n * (y * L)) := add_le_add c1 c4
      _ ≤ _ := by linarith

end Rounds
