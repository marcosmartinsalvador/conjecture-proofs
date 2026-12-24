import conjectures.hibbard_deletion_coin.Dead

/-! **One update and the main potential**: the gain, and the size of all errors. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι]
variable {θ θ' C C' : ℝ} {A : Fin n → Finset (Fin M)} {s : ι → Walker} {out : ℤ → Bool}
  {B B' : (Fin n → Finset (Fin M)) → (ι → Walker) → ℝ}

lemma Sm.sub (h : Sm θ C A s out B) (h' : Sm θ C' A s out B') :
    Sm θ (C + C') A s out fun A s => B A s - B' A s where
  fresh j hj := by
    refine (abs_sub _ _).trans ((add_le_add (h.fresh j hj) (h'.fresh j hj)).trans (le_of_eq ?_))
    ring
  hop a b A' z hl := by
    refine (abs_sub _ _).trans ((add_le_add (h.hop a b A' z hl) (h'.hop a b A' z hl)).trans
      (le_of_eq ?_))
    ring

end

/-- The variance grows slowly. -/
lemma Pv_step : ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M →
    ∀ (o : Way) (r : ℕ), |Pv n M o (r + 1) - Pv n M o r| ≤ C / n := by
  classical
  obtain ⟨C1, hC1, H1⟩ := dN_sm Unit (θ := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨C2, hC2, H2⟩ := Vx_univ Unit (θ := 1 / 4) (by norm_num) (by norm_num)
  have hKs := Ks_pos (θ := 1 / 4) (ι := Unit) (by norm_num)
  refine ⟨(C1 * (2 * C1) + C2) * Ks (1 / 4) Unit, by positivity, ?_⟩
  intro n M _ _ hn hnM o r
  have hok := ok_full (n := n) (M := M) 0
  have hD : DD (full (n := n) (M := M) 0) (wk 0) = 0 := DD_full 0
  have hd := H1 n M hn (by simp; omega) hnM o r _ _ hok ()
  have h2 : Sm (1 / 4) C2 (full (n := n) (M := M) 0) (wk 0) o
      (fun A' s' => Vx o.sw r A' (s' ()).loc - Pv n M o.sw r) := by
    refine ⟨fun j hj => ?_, fun a b A' z hl => ?_⟩
    · have e : update (full (n := n) (M := M) 0) j univ = full 0 := by
        have : j ≠ slot n 0 := fun hh => hj (mem_slots.2 ⟨(), hh.symm⟩)
        funext i
        by_cases hi : i = j
        · subst hi; rw [update_self]; simp [full, this]
        · rw [update_of_ne hi]
      rw [e]
      change |Vx o.sw r (full 0) 0 - _| ≤ _
      rw [Vx_full, sub_self, abs_zero]
      have := cj_add_nonneg (full (n := n) (M := M) 0) j
      positivity
    · refine (H2 n M hn hnM o.sw r _ _ (hok.hop o hl) ()).trans ?_
      have := mul_le_mul_of_nonneg_left (DD_hop hok o hl) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      gcongr
  have h3 := (hd.mul hC1.le (hd.bd hC1.le)).add (h2.mono hC2.le le_rfl (by norm_num : (1 / 4 : ℝ) ≤ 1 / 8 + 1 / 8))
  have h4 := h3.T_le (by omega) hok (by norm_num) (by norm_num) (by positivity)
  have h5 := T_step_sq (by omega) o r hok ()
  have h6 := T_add o (fun (A' : Fin n → Finset (Fin M)) (s' : Unit → Walker) => (Nx o.sw r A' (s' ()).loc - Nx o (r + 1) (full (n := n) (M := M) 0) (wk 0 ()).loc) *
    (Nx o.sw r A' (s' ()).loc - Nx o (r + 1) (full (n := n) (M := M) 0) (wk 0 ()).loc))
    (fun A' (s' : Unit → Walker) => Vx o.sw r A' (s' ()).loc - Pv n M o.sw r) (full 0) (wk 0)
  have h7 := T_add o (fun (A' : Fin n → Finset (Fin M)) (s' : Unit → Walker) => Vx o.sw r A' (s' ()).loc) (fun _ _ => -Pv n M o.sw r)
    (full 0) (wk 0)
  rw [T_const] at h7
  simp only [← sub_eq_add_neg] at h7
  simp only [pow_two] at h5
  rw [h6, h7, h5, hD, mul_zero, Real.exp_zero, mul_one, Pv_sw] at h4
  have h8 : Vx o (r + 1) (full (n := n) (M := M) 0) (wk 0 ()).loc = Pv n M o (r + 1) := Vx_full o (r + 1) 0
  rw [h8] at h4
  rw [show (1 / 8 + 1 / 8 : ℝ) = 1 / 4 by norm_num] at h4
  refine le_trans (le_of_eq ?_) h4
  congr 1; ring

/-- The errors that do not grow with the distances. -/
lemma err_small {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M → ∀ (o : Way) (r : ℕ)
      (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      T o (fun A' s' => 14 * (pp o r A s A' s' ^ 3 * (1 + pp o r A s A' s') ^ 3) +
        60 * (pp o r A s A' s' * ∑ i, |Wn o.sw r A' s' i|)) A s ≤ C * Real.exp (κ * DD A s) / n := by
  classical
  set θ := κ / 12 with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨C1, hC1, H1⟩ := dN_sm (Fin 3) (θ := θ) hθ0 (by linarith)
  obtain ⟨C2, hC2, H2⟩ := Vx_univ (Fin 3) (θ := θ) hθ0 (by linarith)
  have hKs := Ks_pos (θ := 6 * θ) (ι := Fin 3) (by linarith)
  set P := C1 + C1 + (C1 + C1) with hP
  have hP0 : 0 < P := by positivity
  set Q := P * (2 * P) * (2 * P) * (1 + 2 * P) * (1 + 2 * P) * (1 + 2 * P) with hQ
  have hQ0 : 0 < Q := by positivity
  set V := 1 * C2 + (1 * C2 + 1 * C2) with hV
  refine ⟨(14 * Q + 60 * (P * V)) * Ks (6 * θ) (Fin 3), by positivity, ?_⟩
  intro n M _ _ hn hnM o r A s h
  have hd := fun i => H1 n M hn (by simp; omega) hnM o r A s h.ok i
  have hp : Sm θ P A s o (pp o r A s) :=
    (((hd 1).sub (hd 0)).abs).add (((hd 2).sub (hd 1)).abs)
  have hW : ∀ i, Bd θ (1 * C2) A s o (fun A' s' => |Wn o.sw r A' s' i|) := fun i =>
    (((Bd.exp hθ0.le h.ok).mul (by norm_num) (Bd.const (θ := 0) (C := C2) le_rfl
      (by rw [abs_of_pos hC2]))).mono (by positivity) le_rfl (by linarith)).of_le h.ok fun A' s' h' => by
        rw [abs_abs]
        refine (H2 n M hn hnM o.sw r A' s' h' i).trans ?_
        rw [abs_of_pos (by positivity)]; linarith
  have hWs : Bd θ V A s o (fun A' s' => ∑ i, |Wn o.sw r A' s' i|) := by
    have := (hW 0).add ((hW 1).add (hW 2))
    simp only [Fin.sum_univ_three, add_assoc]
    exact this
  have h2 := ((hp.cube hP0.le hθ0.le).const_mul 14)
  have h3 := (hp.mul hP0.le hWs).const_mul 60
  rw [abs_of_pos (by norm_num)] at h2 h3
  have h4 := (h2.mono (by positivity) le_rfl (by linarith : _ ≤ 6 * θ)).add
    (h3.mono (by positivity) le_rfl (by linarith : _ ≤ 6 * θ))
  have h5 := (abs_le.1 (h4.T_le (by omega) h.ok (by linarith) (by linarith) (by positivity))).2
  refine h5.trans (le_of_eq ?_)
  have : 2 * (6 * θ) = κ := by rw [hθ]; ring
  rw [this]

lemma Sum_near {n M : ℕ} [NeZero n] [NeZero M] {κ : ℝ} (h0 : 0 < κ) (hn : 16 ≤ n) (hnM : n ≤ M)
    (o : Way) (r : ℕ) {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) :
    1 + Xn o r A s + Yn o r A s ≤ 3 * Kn (Fin 3) * (1 + 1 / κ) * (zz M s * Real.exp (κ * DD A s)) := by
  have hK := Kn_ge (ι := Fin 3)
  have h1 := (abs_le.1 (ZN_near hn hnM o r h.ok)).2
  have hz := h.zz_ge
  have hD := DD_nonneg A s
  have h2 := one_add_le_fx h0 hD
  have e : 1 + Xn o r A s + Yn o r A s = 1 + ZN o r A s := by unfold Xn Yn ZN; ring
  rw [e]
  calc 1 + ZN o r A s ≤ zz M s + 2 * Kn (Fin 3) * (1 + DD A s) := by linarith
    _ ≤ zz M s * (1 + DD A s) * 1 + 2 * Kn (Fin 3) * (zz M s * (1 + DD A s)) := by
      have a1 : zz M s ≤ zz M s * (1 + DD A s) * 1 := by nlinarith
      have a2 : 1 * (1 + DD A s) ≤ zz M s * (1 + DD A s) := by gcongr
      have a3 : 2 * Kn (Fin 3) * (1 + DD A s) ≤ 2 * Kn (Fin 3) * (zz M s * (1 + DD A s)) := by
        gcongr; linarith
      linarith
    _ ≤ 3 * Kn (Fin 3) * (zz M s * (1 + DD A s)) := by
      have : 0 ≤ zz M s * (1 + DD A s) := by positivity
      nlinarith
    _ ≤ 3 * Kn (Fin 3) * (zz M s * ((1 + 1 / κ) * Real.exp (κ * DD A s))) := by gcongr
    _ = _ := by ring

/-- The mean of the mixed terms. -/
lemma mix_T {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M → ∀ L : ℝ, 1 ≤ L → 8 * L ≤ n →
      ∀ (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s → Al n s →
      T o (fun A' s' => mix (Xn o (r + 1) A s) (Yn o (r + 1) A s) fun i => dd o r A s i A' s') A s ≤
        C * (zz M s * (1 / L + L / n + FF A s + nr n M L s)) * Real.exp (κ * DD A s) / n := by
  classical
  set θ := κ / 8 with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨C1, hC1, H1⟩ := dN_sm (Fin 3) (θ := θ) hθ0 (by linarith)
  obtain ⟨C2, hC2, H2⟩ := cross (Fin 3) (θ := θ) hθ0 (by linarith)
  have hKs := Ks_pos (θ := 2 * θ) (ι := Fin 3) (by linarith)
  have hK := Kn_ge (ι := Fin 3)
  set C3 := C1 * (2 * C1) * Ks (2 * θ) (Fin 3) + C2 with hC3
  refine ⟨36 * (3 * Kn (Fin 3) * (1 + 1 / θ)) * C3, by positivity, ?_⟩
  intro n M _ _ hn hnM L hL hLn o r A s h ha
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hι : 2 * (Fintype.card (Fin 3) + 1) ≤ n := by simp; omega
  have hd := fun i => H1 n M hn hι hnM o r A s h.ok i
  have hD := DD_nonneg A s
  have hF := FF_nonneg A s
  have hnr := nr_nonneg (n := n) (M := M) L s
  have hz := h.zz_ge
  set q := 1 / L + L / n + FF A s + nr n M L s with hq
  have hq0 : 0 ≤ q := by have : 0 < L := by linarith
                         positivity
  have key : ∀ i k, i ≠ k → |T o (fun A' s' => dd o r A s i A' s' * dd o r A s k A' s') A s| ≤
      C3 * q * Real.exp (4 * θ * DD A s) / n := by
    intro i k hik
    by_cases hf : Nr n M L s
    · have h2 : nr n M L s = 1 := by unfold nr; rw [ite_eq_left hf]
      have h3 : 1 ≤ q := by
        rw [hq, h2]
        have : 0 < L := by linarith
        have : 0 ≤ 1 / L + L / n + FF A s := by positivity
        linarith
      have h4 := ((hd i).mul hC1.le ((hd k).bd hC1.le)).T_le (by omega) h.ok (by linarith) (by linarith)
        (by positivity)
      refine h4.trans ?_
      rw [show 2 * (θ + θ) = 4 * θ by ring, show θ + θ = 2 * θ by ring]
      have h5 : C1 * (2 * C1) * Ks (2 * θ) (Fin 3) ≤ C3 * q := by
        calc C1 * (2 * C1) * Ks (2 * θ) (Fin 3) ≤ C3 * 1 := by rw [hC3]; linarith
          _ ≤ C3 * q := by gcongr
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le) hn0.le
    · have h4 := H2 n M hn hι hnM L hL hLn A s h.ok (sep_far (by linarith) h ha hf) r o i k hik
      refine h4.trans ?_
      gcongr
      · rw [hC3]; have : 0 < C1 * (2 * C1) * Ks (2 * θ) (Fin 3) := by positivity
        linarith
      · rw [hq]; linarith
      · linarith
  have hX := h.Xn_nonneg (by omega) o (r + 1)
  have hY := h.Yn_nonneg (by omega) o (r + 1)
  obtain ⟨m1, m2, m3⟩ := mix_le hX hY
  have hS := Sum_near hθ0 hn hnM o (r + 1) h
  set X := Xn o (r + 1) A s
  set Y := Yn o (r + 1) A s
  unfold mix
  rw [T_add o (fun A' s' => (2 * ((X + Y) / 4 - dB X Y) - 2 * (Y / 4 - dA X Y)) *
      (dd o r A s 0 A' s' * dd o r A s 1 A' s') + (2 * ((X + Y) / 4 - dB X Y) - 2 * (X / 4 - dC X Y)) *
      (dd o r A s 1 A' s' * dd o r A s 2 A' s')),
    T_add o (fun A' s' => (2 * ((X + Y) / 4 - dB X Y) - 2 * (Y / 4 - dA X Y)) *
      (dd o r A s 0 A' s' * dd o r A s 1 A' s')), T_mul, T_mul, T_mul]
  have key2 : ∀ (c : ℝ) i k, i ≠ k → |c| ≤ 12 * (1 + X + Y) →
      c * T o (fun A' s' => dd o r A s i A' s' * dd o r A s k A' s') A s ≤
      12 * (3 * Kn (Fin 3) * (1 + 1 / θ) * (zz M s * Real.exp (θ * DD A s))) *
        (C3 * q * Real.exp (4 * θ * DD A s) / n) := by
    intro c i k hik hc
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hc.trans ?_) (key i k hik) (abs_nonneg _) (by positivity)
    gcongr
  have k1 := key2 _ 0 1 (by decide) m1
  have k2 := key2 _ 1 2 (by decide) m2
  have k3 := key2 _ 0 2 (by decide) m3
  have e1 : Real.exp (θ * DD A s) * Real.exp (4 * θ * DD A s) ≤ Real.exp (κ * DD A s) := by
    rw [← Real.exp_add]
    have : 0 ≤ θ * DD A s := by positivity
    gcongr
    have : κ = 8 * θ := by rw [hθ]; ring
    rw [this]; linarith
  have e2 : 12 * (3 * Kn (Fin 3) * (1 + 1 / θ) * (zz M s * Real.exp (θ * DD A s))) *
        (C3 * q * Real.exp (4 * θ * DD A s) / n) ≤
      12 * (3 * Kn (Fin 3) * (1 + 1 / θ)) * C3 * (zz M s * q) * Real.exp (κ * DD A s) / n := by
    calc _ = 12 * (3 * Kn (Fin 3) * (1 + 1 / θ)) * C3 * (zz M s * q) *
          (Real.exp (θ * DD A s) * Real.exp (4 * θ * DD A s)) / n := by ring
      _ ≤ _ := by gcongr
  refine (add_le_add (add_le_add (k1.trans e2) (k2.trans e2)) (k3.trans e2)).trans (le_of_eq ?_)
  ring

end Coin
