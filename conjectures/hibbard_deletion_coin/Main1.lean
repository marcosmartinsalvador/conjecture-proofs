import conjectures.hibbard_deletion_coin.Err

/-! **The main step**: the potential loses a multiple of the gain, up to small errors. -/

namespace Coin

open Finset Function

/-- The two distances, in units of the mean distance. -/
noncomputable def xd (M : ℕ) (s : Fin 3 → Walker) : ℝ := (((s 1).loc : ℝ) - (s 0).loc) / M
noncomputable def yd (M : ℕ) (s : Fin 3 → Walker) : ℝ := (((s 2).loc : ℝ) - (s 1).loc) / M

section
variable {n M : ℕ} [NeZero n] [NeZero M]

lemma zz_eq (s : Fin 3 → Walker) : zz M s = 1 + xd M s + yd M s := by
  unfold zz xd yd; rw [add_assoc, ← add_div]; congr 2; ring

lemma Tr.xd_nonneg {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) : 0 ≤ xd M s := by
  have : ((s 0).loc : ℝ) ≤ (s 1).loc := by exact_mod_cast h.l01
  exact div_nonneg (by linarith) (Nat.cast_nonneg M)

lemma Tr.yd_nonneg {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) : 0 ≤ yd M s := by
  have : ((s 1).loc : ℝ) ≤ (s 2).loc := by exact_mod_cast h.l12
  exact div_nonneg (by linarith) (Nat.cast_nonneg M)

lemma Xn_near (hn : 16 ≤ n) (hnM : n ≤ M) (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 3 → Walker} (h : Ok A s) :
    |Xn o r A s - xd M s| ≤ 2 * Kn (Fin 3) * (1 + DD A s) ∧
    |Yn o r A s - yd M s| ≤ 2 * Kn (Fin 3) * (1 + DD A s) := by
  have h0 := abs_le.1 (Nx_near hn hnM o r h 0)
  have h1 := abs_le.1 (Nx_near hn hnM o r h 1)
  have h2 := abs_le.1 (Nx_near hn hnM o r h 2)
  unfold Xn Yn xd yd
  rw [sub_div, sub_div, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

end

/-- The part of the potential with the variances. -/
lemma psi_abs {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M → ∀ (o : Way) (r : ℕ)
      (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      |∑ i, ew i (Xn o r A s) (Yn o r A s) * Wn o r A s i| ≤ C * (zz M s * Real.exp (κ * DD A s)) := by
  have hθ0 : 0 < κ / 2 := by positivity
  obtain ⟨C2, hC2, H2⟩ := Vx_univ (Fin 3) (θ := κ / 2) hθ0 (by linarith)
  have hK := Kn_ge (ι := Fin 3)
  refine ⟨3 * (9 * (3 * Kn (Fin 3) * (1 + 1 / (κ / 2)))) * C2, by positivity, ?_⟩
  intro n M _ _ hn hnM o r A s h
  have hS := Sum_near hθ0 hn hnM o r h
  have hX := h.Xn_nonneg (by omega) o r
  have hY := h.Yn_nonneg (by omega) o r
  have hz := h.zz_ge
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e : Real.exp (κ * DD A s) = Real.exp (κ / 2 * DD A s) * Real.exp (κ / 2 * DD A s) := by
    rw [← Real.exp_add]; ring_nf
  calc _ ≤ ∑ _i : Fin 3, (9 * (3 * Kn (Fin 3) * (1 + 1 / (κ / 2)) * (zz M s * Real.exp (κ / 2 * DD A s)))) *
        (C2 * Real.exp (κ / 2 * DD A s)) := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        refine mul_le_mul ((ew_le i hX hY).trans ?_) (H2 n M hn hnM o r A s h.ok i) (abs_nonneg _)
          (by positivity)
        gcongr
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, e]; push_cast; ring

/-- **The main step.** -/
theorem psi_step {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M → ∀ L : ℝ, 1 ≤ L → 8 * L ≤ n →
      ∀ (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s → Al n s →
      T o (fun A s => al n s * Psi o.sw r A s) A s ≤
        Psi o (r + 1) A s - 2 * (Pv n M o (r + 1) - Pv n M o r) * lam (xd M s) (yd M s) +
        C * ((1 + zz M s * (1 / L + L / n + FF A s + nr n M L s)) * Real.exp (κ * DD A s)) / n := by
  have hκ : 0 < κ / 6 := by positivity
  obtain ⟨C1, hC1, H1⟩ := err_small h0 (by linarith)
  obtain ⟨C2, hC2, H2⟩ := mix_T h0 (by linarith)
  obtain ⟨C3, hC3, H3⟩ := psi_abs hκ (by linarith)
  obtain ⟨C4, hC4, H4⟩ := Pv_step
  have hK := Kn_ge (ι := Fin 3)
  have hKs := Ks_pos (θ := 3 * (κ / 6)) (ι := Fin 3) (by linarith)
  set C5 := 12 * (1 + 1 / (κ / 6)) ^ 2 * Ks (3 * (κ / 6)) (Fin 3) with hC5
  have hC50 : 0 < C5 := by positivity
  set C6 := 2 * C4 * (60 * (4 * Kn (Fin 3) * (1 + 1 / κ))) with hC6
  have hC60 : 0 < C6 := by positivity
  refine ⟨C1 + C2 + C3 * C5 + C6, by positivity, ?_⟩
  intro n M _ _ hn hnM L hL hLn o r A s h ha
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hL0 : 0 < L := by linarith
  have hD := DD_nonneg A s
  have hF := FF_nonneg A s
  have hnr := nr_nonneg (n := n) (M := M) L s
  have hz := h.zz_ge
  have a1 : T o (fun A s => al n s * Psi o.sw r A s) A s ≤ T o (fun A s => Psi o.sw r A s +
      C3 * ((1 - al n s) * (zz M s * Real.exp (κ / 6 * DD A s)))) A s := by
    refine T_class hn2 (tr_closed o) (fun A' s' h' => ?_) h
    obtain ⟨q0, q1⟩ := one_sub_al (n := n) s'
    have h2 := (abs_le.1 (H3 n M hn hnM o.sw r A' s' h')).1
    have h3 := GG_nonneg (h'.Xn_nonneg hn2 o.sw r) (h'.Yn_nonneg hn2 o.sw r)
    have h4 : -(C3 * (zz M s' * Real.exp (κ / 6 * DD A' s'))) ≤ Psi o.sw r A' s' := by
      unfold Psi; linarith
    have h5 := mul_le_mul_of_nonneg_left h4 q0
    linarith
  rw [T_add, T_mul] at a1
  have a2 := T_dead_le hκ (by linarith) (by omega) hnM o hL h ha
  rw [show 6 * (κ / 6) = κ by ring, ← hC5] at a2
  have a3 : T o (fun A s => Psi o.sw r A s) A s ≤ _ := psi_T hn2 o r h
  have a4 := H1 n M hn hnM o r A s h
  have a5 := H2 n M hn hnM L hL hLn o r A s h ha
  -- the gain at the places themselves
  have a6 : -(2 * (Pv n M o (r + 1) - Pv n M o r) * lam (Xn o (r + 1) A s) (Yn o (r + 1) A s)) ≤
      -(2 * (Pv n M o (r + 1) - Pv n M o r) * lam (xd M s) (yd M s)) + C6 * Real.exp (κ * DD A s) / n := by
    obtain ⟨b1, b2⟩ := Xn_near hn hnM o (r + 1) h.ok
    have b3 := lam_lip h.xd_nonneg h.yd_nonneg (h.Xn_nonneg hn2 o (r + 1)) (h.Yn_nonneg hn2 o (r + 1))
    have b4 := one_add_le_fx h0 hD
    have b5 : |lam (Xn o (r + 1) A s) (Yn o (r + 1) A s) - lam (xd M s) (yd M s)| ≤
        60 * (4 * Kn (Fin 3) * (1 + 1 / κ)) * Real.exp (κ * DD A s) := by
      refine b3.trans ?_
      calc _ ≤ 60 * (4 * Kn (Fin 3) * (1 + DD A s)) := by linarith
        _ ≤ 60 * (4 * Kn (Fin 3) * ((1 + 1 / κ) * Real.exp (κ * DD A s))) := by gcongr
        _ = _ := by ring
    have b6 := H4 n M hn hnM o r
    have b7 : |(Pv n M o (r + 1) - Pv n M o r) * (lam (Xn o (r + 1) A s) (Yn o (r + 1) A s) -
        lam (xd M s) (yd M s))| ≤ C4 / n * (60 * (4 * Kn (Fin 3) * (1 + 1 / κ)) * Real.exp (κ * DD A s)) := by
      rw [abs_mul]
      exact mul_le_mul b6 b5 (abs_nonneg _) (by positivity)
    have b8 := (abs_le.1 b7).1
    have e : C6 * Real.exp (κ * DD A s) / n =
        2 * (C4 / n * (60 * (4 * Kn (Fin 3) * (1 + 1 / κ)) * Real.exp (κ * DD A s))) := by rw [hC6]; ring
    rw [e]; linarith
  set e := Real.exp (κ * DD A s) with he
  have he0 : 0 < e := Real.exp_pos _
  set q := 1 / L + L / n + FF A s + nr n M L s with hq
  have hq0 : 0 ≤ q := by positivity
  have c1 : C1 * e / n ≤ C1 * ((1 + zz M s * q) * e) / n := by
    have : 1 * e ≤ (1 + zz M s * q) * e := by
      have : 0 ≤ zz M s * q := by positivity
      gcongr; linarith
    gcongr; linarith
  have c2 : C2 * (zz M s * q) * e / n ≤ C2 * ((1 + zz M s * q) * e) / n := by
    rw [mul_assoc]; gcongr; linarith
  have c3 : C3 * (C5 * (zz M s * (1 / L + nr n M L s)) * e / n) ≤ C3 * C5 * ((1 + zz M s * q) * e) / n := by
    have h2 : zz M s * (1 / L + nr n M L s) ≤ 1 + zz M s * q := by
      have : zz M s * (1 / L + nr n M L s) ≤ zz M s * q := by
        have : 0 ≤ L / n := by positivity
        gcongr; rw [hq]; linarith
      linarith
    calc _ = C3 * C5 * ((zz M s * (1 / L + nr n M L s)) * e) / n := by ring
      _ ≤ _ := by gcongr
  have c4 : C6 * e / n ≤ C6 * ((1 + zz M s * q) * e) / n := by
    have : 1 * e ≤ (1 + zz M s * q) * e := by
      have : 0 ≤ zz M s * q := by positivity
      gcongr; linarith
    gcongr; linarith
  have c5 := mul_le_mul_of_nonneg_left a2 hC3.le
  have e1 : (C1 + C2 + C3 * C5 + C6) * ((1 + zz M s * q) * e) / n = C1 * ((1 + zz M s * q) * e) / n +
      C2 * ((1 + zz M s * q) * e) / n + C3 * C5 * ((1 + zz M s * q) * e) / n +
      C6 * ((1 + zz M s * q) * e) / n := by ring
  rw [e1]
  linarith

end Coin
