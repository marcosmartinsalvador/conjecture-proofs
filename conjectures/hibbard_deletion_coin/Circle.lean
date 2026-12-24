import conjectures.hibbard_deletion_coin.Sums2

/-! **The main theorem on the circle**: the sum over all ages of the gain is small against the sum
of the distances. -/

namespace Coin

open Finset Function

/-- The distances at the end of the sum. -/
lemma fin_zz : ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M →
    ∀ (o : Way) (W : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      (itr T o W fun A s => zz M s * Real.exp (1 / 24 * DD A s)) A s ≤ C * In A s := by
  have hKr := Kr_ge 3
  have hKn := Kn_ge (ι := Fin 3)
  have hK3 : 1 ≤ K3 3 1 := K3_ge (by norm_num)
  set c := 24 * (1 + 1 / (1 / 24 : ℝ)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨1 + (K3 3 1 * (1 + 6 * Kn (Fin 3)) + c * (1 + Kr 3)), by positivity, ?_⟩
  intro n M _ _ hn hnM o W A s hs
  have hn2 : 2 ≤ n := by omega
  have hz := hs.zz_ge
  have hI := In_one hs
  have hD := In_D hs
  have h1 := forget hn2 o W (B := fun A s => zz M s * Real.exp (1 / 24 * DD A s))
    (b := fun A s => K3 3 1 * (fun _ s => zz M s) A s + c * (fun A s => Real.exp (1 / 12 * DD A s)) A s)
    (β := (K3 3 1 * (1 + 6 * Kn (Fin 3)) + c * (1 + Kr 3)) * In A s) hs (by positivity) (by positivity)
    (fun t _ A s h => by
      have h2 := T_zz_exp (κ := 1 / 24) (by norm_num) (by norm_num) (by omega) hnM (o.at t) h
      refine h2.trans (le_of_eq ?_)
      rw [← hc, show (2 : ℝ) * (1 / 24) = 1 / 12 by norm_num]
      beta_reduce
      ring)
    (fun t _ => by
      rw [T_iter_add o t (fun A s => K3 3 1 * (fun _ s => zz M s) A s), T_iter_mul, T_iter_mul]
      have h2 : (itr T o t fun _ s => zz M s) A s = 1 + ZN o t A s := by
        have e : (fun (_ : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) => zz M s) =
            fun A s => (fun _ _ => (1 : ℝ)) A s + (fun A s => (fun _ (s : Fin 3 → Walker) => ((s 2).loc : ℝ) / M) A s +
              (-1) * (fun _ (s : Fin 3 → Walker) => ((s 0).loc : ℝ) / M) A s) A s := by
          funext A s; unfold zz; ring
        rw [e, T_iter_add o t (fun _ _ => (1 : ℝ)), T_iter_const,
          T_iter_add o t (fun _ (s : Fin 3 → Walker) => ((s 2).loc : ℝ) / M), T_iter_mul]
        beta_reduce
        rw [T_iter_loc hn2 o t hs.ok 2, T_iter_loc hn2 o t hs.ok 0]
        unfold ZN; ring
      have h3 := (abs_le.1 (ZN_near hn hnM o t hs.ok)).2
      have h4 := T_iter_exp hn2 o (θ := 1 / 12) (by norm_num) (by norm_num) t hs.ok hs.wf
      rw [Fintype.card_fin] at h4
      have h5 := In_exp (θ := 1 / 12) (by norm_num) hs
      have h6 := In_z hs
      beta_reduce
      rw [h2]
      have h7 : 1 + ZN o t A s ≤ (1 + 6 * Kn (Fin 3)) * In A s := by
        have : 2 * Kn (Fin 3) * (1 + DD A s) ≤ 2 * Kn (Fin 3) * (3 * In A s) := by gcongr; linarith
        linarith
      have h8 : (itr T o t fun A s => Real.exp (1 / 12 * DD A s)) A s ≤ (1 + Kr 3) * In A s := by
        have : Kr 3 * 1 ≤ Kr 3 * In A s := by gcongr
        linarith
      calc _ ≤ K3 3 1 * ((1 + 6 * Kn (Fin 3)) * In A s) + c * ((1 + Kr 3) * In A s) := by gcongr
        _ = _ := by ring)
  have h2 := In_ge (θ := 1 / 24) (by norm_num) hs
  refine h1.trans ?_
  linarith

/-- The potential at the start. -/
lemma psi_up : ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M →
    ∀ (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      Psi o r A s ≤ C * In A s := by
  obtain ⟨C1, hC1, H1⟩ := psi_abs (κ := 1 / 24) (by norm_num) (by norm_num)
  have hKn := Kn_ge (ι := Fin 3)
  set c := 3 * Kn (Fin 3) * (1 + 1 / (1 / 24)) with hc
  have hc0 : 0 < c := by positivity
  clear_value c
  refine ⟨c ^ 3 + C1, by positivity, ?_⟩
  intro n M _ _ hn hnM o r A s hs
  have hn2 : 2 ≤ n := by omega
  have hX := hs.Xn_nonneg hn2 o r
  have hY := hs.Yn_nonneg hn2 o r
  have hz := hs.zz_ge
  have h1 := (abs_le.1 (H1 n M hn hnM o r A s hs)).2
  have h2 := GG_le hX hY
  have h3 := Sum_near (κ := 1 / 24) (by norm_num) hn hnM o r hs
  rw [← hc] at h3
  have h4 : (1 + Xn o r A s + Yn o r A s) ^ 3 ≤ c ^ 3 * In A s := by
    refine (pow_le_pow_left₀ (by linarith) h3 3).trans ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    unfold In
    have hD := DD_nonneg A s
    have h7 : Real.exp (((3 : ℕ) : ℝ) * (1 / 24 * DD A s)) ≤ Real.exp (1 / 2 * DD A s) := by
      apply Real.exp_le_exp.2; push_cast; linarith
    gcongr
  have h5 := In_ge (θ := 1 / 24) (by norm_num) hs
  have h6 := mul_le_mul_of_nonneg_left h5 hC1.le
  unfold Psi
  linarith

lemma SS_sum {n M : ℕ} [NeZero n] [NeZero M] (o : Way) (W J : ℕ)
    (g : ℕ → ℕ → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : Fin 3 → Walker) :
    ∑ h ∈ range J, SS o W (g h) A s = SS o W (fun t A s => ∑ h ∈ range J, g h t A s) A s := by
  induction J with
  | zero =>
    simp only [range_zero, sum_empty]
    unfold SS
    simp only [mul_zero, T_iter_const, sum_const_zero]
  | succ J ih =>
    simp only [sum_range_succ]
    rw [ih, ← SS_add]

set_option maxHeartbeats 1000000 in
/-- **The main theorem on the circle.** -/
theorem circle {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∃ n1 : ℕ, 0 < C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], n1 ≤ n → n ≤ M →
      ∀ (o : Way) (W : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      SS o W (fun _ _ s => lam (xd M s) (yd M s)) A s ≤ ε * SS o W (fun _ _ s => zz M s) A s +
        C * (n * In A s + SS o W (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s) * wr n M s) A s) := by
  obtain ⟨Cs, hCs, Hs⟩ := psi_step (κ := 1 / 24) (by norm_num) (by norm_num)
  obtain ⟨Cp, hCp, Hp⟩ := psi_abs (κ := 1 / 24) (by norm_num) (by norm_num)
  obtain ⟨Cu, hCu, Hu⟩ := psi_up
  obtain ⟨Cf, hCf, Hf⟩ := fin_zz
  obtain ⟨Cτ, hCτ, Hτ⟩ := Pv_add (τ := ε / 40) (by positivity)
  obtain ⟨k, n1, hk, Hk⟩ := Pv_large (40 * Cτ / ε + 1)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨L, Ce, n2, hL, hCe, He⟩ := SS_Er (η := ε / (k * Cs)) (by positivity)
  refine ⟨k * (Cu + Cp * Cf) + k * Cs * Ce + k * Cs, max n1 n2, by positivity, ?_⟩
  intro n M _ _ hn hnM o W A s hs
  obtain ⟨hn16, hLn, He⟩ := He n M (le_trans (le_max_right _ _) hn) hnM
  have hP := Hk n M (le_trans (le_max_left _ _) hn) hnM o
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set J := k * n with hJ
  set P := Pv n M o J with hPd
  have hP1 : 1 ≤ P := by have : 0 < 40 * Cτ / ε := by positivity
                         linarith
  have hPτ : Cτ ≤ ε / 40 * P := by
    have : 40 * Cτ / ε ≤ P := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  have hI := In_one hs
  have hal0 := al_nonneg (n := n) s
  have hal1 := al_le (n := n) s
  -- one horizon
  have one : ∀ h ∈ range J, SS o W (fun t A s => 2 * (Pv n M o (W + h - t - 1 + 1) - Pv n M o (W + h - t - 1)) *
      lam (xd M s) (yd M s) + (-(Cs / n)) * Er L A s) A s ≤ (Cu + Cp * Cf) * In A s := by
    intro h _
    have h1 := lyap hn2 W o (fun t A s => Psi (o.at t) (W + h - t) A s)
      (fun t A s => 2 * (Pv n M o (W + h - t - 1 + 1) - Pv n M o (W + h - t - 1)) *
        lam (xd M s) (yd M s) + (-(Cs / n)) * Er L A s) (fun t ht A s h' ha => by
        have h2 := Hs n M hn16 hnM L hL hLn (o.at t) (W + h - t - 1) A s h' ha
        rw [Pv_at, Pv_at] at h2
        have e1 : W + h - (t + 1) = W + h - t - 1 := by omega
        have e2 : W + h - t = W + h - t - 1 + 1 := by omega
        rw [Way.at_succ', e1]
        rw [← e2] at h2 ⊢
        refine h2.trans (le_of_eq ?_)
        unfold Er
        ring) A s hs
    have h2 : -(Cp * (itr T o W fun A s => zz M s * Real.exp (1 / 24 * DD A s)) A s) ≤
        (itr T o W fun A s => al n s * Psi (o.at W) (W + h - W) A s) A s := by
      have h3 := T_iter_class hn2 (tr_closed (n := n) (M := M) o) W
        (B := fun A s => (-Cp) * (fun A s => zz M s * Real.exp (1 / 24 * DD A s)) A s)
        (B' := fun A s => al n s * Psi (o.at W) (W + h - W) A s) (fun A s h' => by
          have h4 := (abs_le.1 (Hp n M hn16 hnM (o.at W) (W + h - W) A s h')).1
          have h5 := GG_nonneg (h'.Xn_nonneg hn2 (o.at W) (W + h - W)) (h'.Yn_nonneg hn2 (o.at W) (W + h - W))
          have h6 : -(Cp * (zz M s * Real.exp (1 / 24 * DD A s))) ≤ Psi (o.at W) (W + h - W) A s := by
            unfold Psi; linarith
          have h7 := al_nonneg (n := n) s
          have h8 := al_le (n := n) s
          have h9 := h'.zz_ge
          have h10 : 0 ≤ Cp * (zz M s * Real.exp (1 / 24 * DD A s)) := by positivity
          beta_reduce
          nlinarith [mul_le_mul_of_nonneg_left h6 h7]) A s hs
      rw [T_iter_mul] at h3
      linarith
    have h3 := mul_le_mul_of_nonneg_left (Hf n M hn16 hnM o W A s hs) hCp.le
    have h4 := Hu n M hn16 hnM o (W + h) A s hs
    have h5 : al n s * Psi (o.at 0) (W + h - 0) A s ≤ Cu * In A s := by
      rw [Way.at_zero, Nat.sub_zero]
      have : 0 ≤ Cu * In A s := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4 hal0]
    linarith
  -- all horizons
  have all := sum_le_sum one
  rw [SS_sum, sum_const, card_range, nsmul_eq_mul] at all
  have hZ1 : ∀ (g : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ), (∀ A s, Tr A s → 0 ≤ g A s) →
      0 ≤ SS o W (fun _ A s => g A s) A s := fun g hg => SS_nonneg hn2 o W (fun _ _ A s h _ => hg A s h) hs
  have hEr0 : 0 ≤ SS o W (fun _ A s => Er L A s) A s := hZ1 _ fun A s h => by
    have := h.zz_ge
    have := FF_nonneg A s
    have := nr_nonneg (n := n) (M := M) L s
    have : 0 < L := by linarith
    unfold Er; positivity
  have hZ0 : 0 ≤ SS o W (fun _ _ s => zz M s) A s := hZ1 _ fun A s h => by have := h.zz_ge; linarith
  have hwr0 : 0 ≤ SS o W (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s) * wr n M s) A s :=
    hZ1 _ fun A s h => by have := h.zz_ge; have := wr_nonneg n M s; positivity
  have key := SS_mono hn2 o W (g := fun t A s => 2 * P * (fun _ _ s => lam (xd M s) (yd M s)) t A s)
    (g' := fun t A s => (fun t A s => ∑ h ∈ range J, (2 * (Pv n M o (W + h - t - 1 + 1) - Pv n M o (W + h - t - 1)) *
      lam (xd M s) (yd M s) + (-(Cs / n)) * Er L A s)) t A s + (fun t A s => (k * Cs) * (fun _ A s => Er L A s) t A s +
        (ε / 2 * P) * (fun _ _ s => zz M s) t A s) t A s) (fun t ht A s h _ => by
      beta_reduce
      set r := W - 1 - t with hr
      have e1 : ∀ h : ℕ, W + h - t - 1 = r + h := fun h => by omega
      simp only [e1]
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, ← mul_sum,
        show ∑ h ∈ range J, (Pv n M o (r + h + 1) - Pv n M o (r + h)) = Pv n M o (r + J) - Pv n M o r from
          sum_range_sub (fun h => Pv n M o (r + h)) J]
      have h1 := Hτ n M hn16 hnM o r J
      have h2 := lam_le h.xd_nonneg h.yd_nonneg
      rw [← zz_eq] at h2
      have h3 : |(Pv n M o (r + J) - Pv n M o r - P) * lam (xd M s) (yd M s)| ≤ (ε / 20 * P) * (5 * zz M s) := by
        rw [abs_mul]
        exact mul_le_mul (h1.trans (by linarith)) h2 (abs_nonneg _) (by positivity)
      have h4 := (abs_le.1 h3).1
      have e2 : (J : ℝ) * (-(Cs / n) * Er L A s) = -(k * Cs * Er L A s) := by
        rw [hJ]; push_cast; field_simp
      rw [e2]
      linarith) hs
  rw [SS_mul, SS_add o W (fun t A s => ∑ h ∈ range J, (2 * (Pv n M o (W + h - t - 1 + 1) - Pv n M o (W + h - t - 1)) *
      lam (xd M s) (yd M s) + (-(Cs / n)) * Er L A s)) (fun t A s => (k * Cs) * (fun _ A s => Er L A s) t A s +
        (ε / 2 * P) * (fun _ _ s => zz M s) t A s), SS_add o W (fun t A s => (k * Cs) * (fun _ A s => Er L A s) t A s),
    SS_mul, SS_mul] at key
  have hE := He o W A s hs
  beta_reduce at key
  generalize SS o W (fun _ _ s => lam (xd M s) (yd M s)) A s = X at *
  generalize SS o W (fun _ _ s => zz M s) A s = Z at *
  generalize SS o W (fun _ A s => Er L A s) A s = E at *
  generalize SS o W (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s) * wr n M s) A s = V at *
  have f1 : 2 * P * X ≤ J * ((Cu + Cp * Cf) * In A s) + (k * Cs * E + ε / 2 * P * Z) := by linarith
  have f2 : k * Cs * E ≤ ε * Z + k * Cs * (Ce * (n * In A s)) + k * Cs * V := by
    calc k * Cs * E ≤ k * Cs * (ε / (k * Cs) * Z + Ce * (n * In A s) + V) := by gcongr
      _ = _ := by field_simp
  have f3 : (J : ℝ) * ((Cu + Cp * Cf) * In A s) = k * (Cu + Cp * Cf) * (n * In A s) := by
    rw [hJ]; push_cast; ring
  rw [f3] at f1
  set N := (n : ℝ) * In A s with hN
  have hN0 : 0 ≤ N := by positivity
  set R := k * (Cu + Cp * Cf) * N + k * Cs * (Ce * N) + k * Cs * V with hR
  have hR0 : 0 ≤ R := by positivity
  have f4 : 2 * P * X ≤ 2 * P * (3 / 4 * ε * Z + R) := by
    have g1 : ε * Z ≤ P * (ε * Z) := le_mul_of_one_le_left (by positivity) hP1
    have g2 : R ≤ P * R := le_mul_of_one_le_left hR0 hP1
    linarith
  have f5 := le_of_mul_le_mul_left f4 (by linarith)
  have f6 : R ≤ (k * (Cu + Cp * Cf) + k * Cs * Ce + k * Cs) * (N + V) := by
    have e : (k * (Cu + Cp * Cf) + k * Cs * Ce + k * Cs) * (N + V) =
      R + (k * Cs * N + k * (Cu + Cp * Cf) * V + k * Cs * Ce * V) := by rw [hR]; ring
    rw [e]
    have : 0 ≤ k * Cs * N + k * (Cu + Cp * Cf) * V + k * Cs * Ce * V := by positivity
    linarith
  have f7 : 0 ≤ ε * Z := by positivity
  linarith

end Coin
