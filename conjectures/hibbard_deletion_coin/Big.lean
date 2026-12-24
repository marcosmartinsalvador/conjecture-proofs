import conjectures.hibbard_deletion_coin.Circle

/-! Three walkers that are nearly all round the circle: they count little, as long as the ages are
small against `n ^ 3`. -/

namespace Coin

open Finset Function

lemma zn_le {n M : ℕ} [NeZero n] [NeZero M] (hn : 16 ≤ n) (hnM : n ≤ M) (o : Way) (r : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) {κ : ℝ} (h0 : 0 < κ) :
    1 + ZN o r A s ≤ 4 * Kn (Fin 3) * (1 + 1 / κ) * (zz M s * Real.exp (κ * DD A s)) := by
  have h1 := (abs_le.1 (ZN_near hn hnM o r h.ok)).2
  have hK := Kn_ge (ι := Fin 3)
  have hz := h.zz_ge
  have hD := DD_nonneg A s
  have h2 := one_add_le_fx h0 hD
  have h3 : 1 + ZN o r A s ≤ 4 * Kn (Fin 3) * (zz M s * (1 + DD A s)) := by
    have a1 : 1 + DD A s ≤ zz M s * (1 + DD A s) := le_mul_of_one_le_left (by linarith) hz
    have a2 : zz M s ≤ zz M s * (1 + DD A s) := le_mul_of_one_le_right (by linarith) (by linarith)
    have a3 : 2 * Kn (Fin 3) * (1 + DD A s) ≤ 2 * Kn (Fin 3) * (zz M s * (1 + DD A s)) := by gcongr
    have a4 : zz M s ≤ 2 * Kn (Fin 3) * (zz M s * (1 + DD A s)) := by
      refine a2.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    linarith
  refine h3.trans ?_
  calc _ ≤ 4 * Kn (Fin 3) * (zz M s * ((1 + 1 / κ) * Real.exp (κ * DD A s))) := by gcongr
    _ = _ := by ring

lemma ZN_nonneg' {n M : ℕ} [NeZero n] [NeZero M] (hn : 2 ≤ n) (o : Way) (r : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Tr A s) : 1 ≤ 1 + ZN o r A s := by
  have := h.ZN_nonneg hn o r
  linarith

/-- The cube of the mean distance hardly grows. -/
lemma cube_step : ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M →
    ∀ (o : Way) (r : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      T o (fun A' s' => (1 + ZN o.sw r A' s') ^ 3) A s ≤ (1 + ZN o (r + 1) A s) ^ 3 +
        C * (zz M s * Real.exp (1 / 24 * DD A s)) / n := by
  obtain ⟨C1, hC1, H1⟩ := dN_sm (Fin 3) (θ := 1 / 192) (by norm_num) (by norm_num)
  have hk2 := Ks_pos (θ := (1 / 192 : ℝ) + 1 / 192) (ι := Fin 3) (by norm_num)
  have hk3 := Ks_pos (θ := (1 / 192 : ℝ) + 1 / 192 + 1 / 192) (ι := Fin 3) (by norm_num)
  have hK := Kn_ge (ι := Fin 3)
  set c := C1 + C1 with hc
  have hc0 : 0 < c := by positivity
  set q2 := c * (2 * c) * Ks ((1 / 192 : ℝ) + 1 / 192) (Fin 3) with hq2
  set q3 := c * (2 * c) * (2 * c) * Ks ((1 / 192 : ℝ) + 1 / 192 + 1 / 192) (Fin 3) with hq3
  have hq20 : 0 < q2 := by positivity
  have hq30 : 0 < q3 := by positivity
  set k := 4 * Kn (Fin 3) * (1 + 1 / (1 / 48 : ℝ)) with hk
  have hk0 : 0 < k := by positivity
  refine ⟨3 * k * q2 + q3, by positivity, ?_⟩
  intro n M _ _ hn hnM o r A s h
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hz := h.zz_ge
  have hD := DD_nonneg A s
  set z := 1 + ZN o (r + 1) A s with hzd
  have hz1 : 1 ≤ z := ZN_nonneg' hn2 o (r + 1) h
  have hz2 : z ≤ k * (zz M s * Real.exp (1 / 48 * DD A s)) := zn_le hn hnM o (r + 1) h (by norm_num)
  set δ : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ := fun A' s' =>
    (Nx o.sw r A' (s' 2).loc - Nx o (r + 1) A (s 2).loc) -
      (Nx o.sw r A' (s' 0).loc - Nx o (r + 1) A (s 0).loc) with hδ
  have hs1 : Sm (1 / 192) c A s o δ :=
    (H1 n M hn (by simp; omega) hnM o r A s h.ok 2).sub (H1 n M hn (by simp; omega) hnM o r A s h.ok 0)
  have hs2 := hs1.mul hc0.le (hs1.bd hc0.le)
  have hs3 := hs2.mul (by positivity) (hs1.bd hc0.le)
  have t2 := (abs_le.1 (hs2.T_le hn2 h.ok (by norm_num) (by norm_num) (by positivity))).2
  have t3 := (abs_le.1 (hs3.T_le hn2 h.ok (by norm_num) (by norm_num) (by positivity))).2
  have t1 : T o δ A s = 0 := by
    have a2 := T_dd hn2 o r h.ok 2
    have a0 := T_dd hn2 o r h.ok 0
    have e : δ = fun A' s' => dd o r A s 2 A' s' + (-1) * dd o r A s 0 A' s' := by
      funext A' s'; rw [hδ]; unfold dd; ring
    rw [e, T_add, T_mul, a2, a0]; ring
  have e : (fun A' s' => (1 + ZN o.sw r A' s') ^ 3) = fun A' s' => (z ^ 3) + (3 * z ^ 2 * δ A' s' +
      (3 * z * (fun A' s' => δ A' s' * δ A' s') A' s' +
        (fun A' s' => δ A' s' * δ A' s' * δ A' s') A' s')) := by
    funext A' s'
    have : 1 + ZN o.sw r A' s' = z + δ A' s' := by rw [hzd, hδ]; unfold ZN; ring
    rw [this]; ring
  rw [e, T_const_add, T_add, T_add, T_mul, T_mul, t1, mul_zero, zero_add]
  have e2 : 3 * z * T o (fun A' s' => δ A' s' * δ A' s') A s ≤
      3 * k * q2 * (zz M s * Real.exp (1 / 24 * DD A s)) / n := by
    calc _ ≤ 3 * z * (q2 * Real.exp (2 * (1 / 192 + 1 / 192) * DD A s) / n) :=
          mul_le_mul_of_nonneg_left t2 (by positivity)
      _ ≤ 3 * (k * (zz M s * Real.exp (1 / 48 * DD A s))) *
          (q2 * Real.exp (2 * (1 / 192 + 1 / 192) * DD A s) / n) := by
          gcongr
      _ = 3 * k * q2 * (zz M s * (Real.exp (1 / 48 * DD A s) * Real.exp (2 * (1 / 192 + 1 / 192) * DD A s))) / n := by
          ring
      _ = _ := by rw [← Real.exp_add]; congr 4; ring_nf
  have e3 : T o (fun A' s' => δ A' s' * δ A' s' * δ A' s') A s ≤
      q3 * (zz M s * Real.exp (1 / 24 * DD A s)) / n := by
    refine t3.trans ?_
    have a1 : Real.exp (2 * (1 / 192 + 1 / 192 + 1 / 192) * DD A s) ≤ Real.exp (1 / 24 * DD A s) :=
      Real.exp_le_exp.2 (by linarith)
    have a2 : Real.exp (1 / 24 * DD A s) ≤ zz M s * Real.exp (1 / 24 * DD A s) :=
      le_mul_of_one_le_left (Real.exp_pos _).le hz
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (a1.trans a2) hq30.le) hn0.le
  calc _ ≤ z ^ 3 + (3 * k * q2 * (zz M s * Real.exp (1 / 24 * DD A s)) / n +
        q3 * (zz M s * Real.exp (1 / 24 * DD A s)) / n) := by linarith
    _ = _ := by ring

lemma SS_anti_W {n M : ℕ} [NeZero n] [NeZero M] (hn : 2 ≤ n) (o : Way) {t W : ℕ} (htW : t ≤ W)
    {g : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ} (hg : ∀ A s, Tr A s → 0 ≤ g A s)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : Tr A s) :
    SS o t (fun _ => g) A s ≤ SS o W (fun _ => g) A s := by
  unfold SS
  refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 htW) fun k _ _ => ?_
  have h1 := T_iter_class hn (tr_closed (n := n) (M := M) o) k (B := fun _ _ => 0)
    (B' := fun A s => al n s * g A s) (fun A s h => mul_nonneg (al_nonneg s) (hg A s h)) A s hs
  rwa [T_iter_const] at h1

/-- The sum of the cubes of the distances. -/
lemma cube_sum : ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M →
    ∀ (o : Way) (W : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      SS o W (fun _ _ s => zz M s ^ 3) A s ≤ W * (C * In A s +
        C / n * SS o W (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s)) A s) := by
  obtain ⟨C1, hC1, H1⟩ := cube_step
  have hK := Kn_ge (ι := Fin 3)
  set k := 4 * Kn (Fin 3) * (1 + 1 / (1 / 6 : ℝ)) with hk
  have hk0 : 0 < k := by positivity
  clear_value k
  refine ⟨k ^ 3 + C1, by positivity, ?_⟩
  intro n M _ _ hn hnM o W A s hs
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hI := In_one hs
  set S := SS o W (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s)) A s with hS
  have hS0 : 0 ≤ S := SS_nonneg hn2 o W (fun _ _ A s h _ => by have := h.zz_ge; positivity) hs
  have one : ∀ t ∈ range W, (itr T o t (fun A s => al n s * zz M s ^ 3)) A s ≤
      (k ^ 3 + C1) * In A s + (k ^ 3 + C1) / n * S := by
    intro t ht
    have h1 := lyap hn2 t o (fun u A s => (1 + ZN (o.at u) (t - u) A s) ^ 3)
      (fun _ A s => (-(C1 / n)) * (zz M s * Real.exp (1 / 24 * DD A s))) (fun u hu A s h ha => by
        have h2 := H1 n M hn hnM (o.at u) (t - u - 1) A s h
        have e1 : t - (u + 1) = t - u - 1 := by omega
        have e2 : t - u = t - u - 1 + 1 := by omega
        rw [Way.at_succ', e1]
        rw [← e2] at h2
        have h3 : T (o.at u) (fun A s => al n s * (1 + ZN (o.at u).sw (t - u - 1) A s) ^ 3) A s ≤
            T (o.at u) (fun A s => (1 + ZN (o.at u).sw (t - u - 1) A s) ^ 3) A s :=
          T_class hn2 (tr_closed _) (fun A s h => by
            have := ZN_nonneg' hn2 (o.at u).sw (t - u - 1) h
            exact mul_le_of_le_one_left (by positivity) (al_le s)) h
        refine h3.trans (h2.trans (le_of_eq ?_))
        ring) A s hs
    rw [SS_mul] at h1
    have h2 := T_iter_class hn2 (tr_closed (n := n) (M := M) o) t (B := fun A s => al n s * zz M s ^ 3)
      (B' := fun A s => al n s * (1 + ZN (o.at t) (t - t) A s) ^ 3) (fun A s h => le_of_eq (by
        rw [Nat.sub_self]
        congr 2
        have e2 := T_iter_loc hn2 (o.at t) 0 h.ok 2
        have e0 := T_iter_loc hn2 (o.at t) 0 h.ok 0
        rw [itr_zero] at e2 e0
        unfold ZN zz
        rw [← e2, ← e0]; ring)) A s hs
    beta_reduce at h1
    rw [Way.at_zero, Nat.sub_zero] at h1
    have h3 := SS_anti_W hn2 o (mem_range.1 ht).le (g := fun A s => zz M s * Real.exp (1 / 24 * DD A s))
      (fun A s h => by have := h.zz_ge; positivity) hs
    rw [← hS] at h3
    have h4 := zn_le hn hnM o t hs (κ := 1 / 6) (by norm_num)
    rw [← hk] at h4
    have h5 := ZN_nonneg' hn2 o t hs
    have h6 : (1 + ZN o t A s) ^ 3 ≤ k ^ 3 * In A s := by
      refine (pow_le_pow_left₀ (by linarith) h4 3).trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
      unfold In
      congr 3
      push_cast; ring
    have h7 : al n s * (1 + ZN o t A s) ^ 3 ≤ (1 + ZN o t A s) ^ 3 :=
      mul_le_of_le_one_left (by positivity) (al_le s)
    have h8 : C1 / n * SS o t (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s)) A s ≤ C1 / n * S := by
      gcongr
    have h9 : 0 ≤ C1 * In A s := by positivity
    have h10 : 0 ≤ k ^ 3 / n * S := by positivity
    have e3 : (k ^ 3 + C1) / n * S = k ^ 3 / n * S + C1 / n * S := by ring
    rw [e3]
    linarith
  have h1 := sum_le_sum one
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  exact h1

/-- Walkers nearly all round the circle count little. -/
theorem big_sum {η : ℝ} (hη : 0 < η) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M →
    ∀ (o : Way) (W : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s → (W : ℝ) ≤ δ * n ^ 3 →
      SS o W (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s) * wr n M s) A s ≤
        η * SS o W (fun _ _ s => zz M s) A s + C * (n * In A s) := by
  obtain ⟨C1, hC1, H1⟩ := cube_sum
  obtain ⟨C2, hC2, H2⟩ := SS_zz_le (θ := 1 / 12) (by norm_num) (by norm_num)
  obtain ⟨C3, hC3, H3⟩ := SS_zz_le (θ := 1 / 24) (by norm_num) (by norm_num)
  set τ := η / (2 * C2) with hτ
  have hτ0 : 0 < τ := by positivity
  set δ := η * τ / (8 * C1 * C3) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, η + 4 * δ / τ * C1, hδ0, by positivity, ?_⟩
  intro n M _ _ hn hnM o W A s hs hW
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hI := In_one hs
  have hZ0 : 0 ≤ SS o W (fun _ _ s => zz M s) A s :=
    SS_nonneg hn2 o W (fun _ _ A s h _ => by have := h.zz_ge; linarith) hs
  have h1 := H1 n M hn hnM o W A s hs
  have h2 := H2 n M (by omega) hnM o W A s hs
  have h3 := H3 n M (by omega) hnM o W A s hs
  have h4 := SS_mono hn2 o W (g := fun _ A s => zz M s * Real.exp (1 / 24 * DD A s) * wr n M s)
    (g' := fun t A s => (fun t A s => τ * (fun _ A s => zz M s * Real.exp (1 / 12 * DD A s)) t A s) t A s +
      (fun t A s => (4 / (τ * n ^ 2)) * (fun _ _ s => zz M s ^ 3) t A s) t A s) (fun _ _ A s h _ => by
      beta_reduce
      have hz := h.zz_ge
      set e := Real.exp (1 / 24 * DD A s) with he
      have he0 : 0 < e := Real.exp_pos _
      have e2 : Real.exp (1 / 12 * DD A s) = e * e := by rw [he, ← Real.exp_add]; ring_nf
      rw [e2]
      unfold wr
      split_ifs with hw
      · have a1 : e ≤ τ * (e * e) + 1 / τ := by
          have : 0 ≤ (τ * e - 1) ^ 2 := sq_nonneg _
          have a2 : τ * e ≤ τ * (τ * (e * e) + 1 / τ) := by
            have : τ * (1 / τ) = 1 := by field_simp
            nlinarith
          exact le_of_mul_le_mul_left a2 hτ0
        have a3 : 1 ≤ 4 / (n : ℝ) ^ 2 * zz M s ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
        have hz0 : 0 < zz M s := by linarith
        have a4 : zz M s * (1 / τ) ≤ 4 / (τ * n ^ 2) * zz M s ^ 3 := by
          calc zz M s * (1 / τ) ≤ zz M s * (1 / τ) * (4 / (n : ℝ) ^ 2 * zz M s ^ 2) :=
                le_mul_of_one_le_right (by positivity) a3
            _ = _ := by field_simp
        calc zz M s * e * 1 ≤ zz M s * (τ * (e * e) + 1 / τ) * 1 := by
              rw [mul_one, mul_one]; exact mul_le_mul_of_nonneg_left a1 hz0.le
          _ = τ * (zz M s * (e * e)) + zz M s * (1 / τ) := by ring
          _ ≤ _ := by linarith
      · have hz0 : 0 < zz M s := by linarith
        rw [mul_zero]
        positivity) hs
  rw [SS_add o W (fun t A s => τ * (fun _ A s => zz M s * Real.exp (1 / 12 * DD A s)) t A s)
    (fun t A s => (4 / (τ * n ^ 2)) * (fun _ _ s => zz M s ^ 3) t A s), SS_mul, SS_mul] at h4
  beta_reduce at h4
  generalize SS o W (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s) * wr n M s) A s = V at *
  generalize SS o W (fun _ _ s => zz M s) A s = Z at *
  generalize SS o W (fun _ _ s => zz M s ^ 3) A s = Y at *
  generalize SS o W (fun _ A s => zz M s * Real.exp (1 / 12 * DD A s)) A s = E at *
  generalize SS o W (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s)) A s = F at *
  set N := (n : ℝ) * In A s with hN
  have hN0 : 0 ≤ N := by positivity
  have f1 : τ * E ≤ η / 2 * (Z + N) := by
    calc τ * E ≤ τ * (C2 * (Z + N)) := by gcongr
      _ = _ := by rw [hτ]; field_simp
  have f2 : 4 / (τ * n ^ 2) * Y ≤ 4 * δ / τ * C1 * N + η / 2 * (Z + N) := by
    have g1 : Y ≤ δ * n ^ 3 * (C1 * In A s + C1 / n * (C3 * (Z + N))) := by
      have g2 : C1 * In A s + C1 / n * F ≤ C1 * In A s + C1 / n * (C3 * (Z + N)) := by gcongr
      have g3 : 0 ≤ C1 * In A s + C1 / n * (C3 * (Z + N)) := by positivity
      exact (h1.trans (mul_le_mul_of_nonneg_left g2 (Nat.cast_nonneg W))).trans
        (mul_le_mul_of_nonneg_right hW g3)
    calc _ ≤ 4 / (τ * n ^ 2) * (δ * n ^ 3 * (C1 * In A s + C1 / n * (C3 * (Z + N)))) := by gcongr
      _ = 4 * δ / τ * C1 * N + 4 * δ / τ * (C1 * C3 * (Z + N)) := by rw [hN]; field_simp
      _ = _ := by rw [hδ]; field_simp; ring
  linarith

/-- **The main theorem on the circle, for ages small against `n ^ 3`.** -/
theorem circle_small {ε : ℝ} (hε : 0 < ε) : ∃ δ C : ℝ, ∃ n1 : ℕ, 0 < δ ∧ 0 < C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], n1 ≤ n → n ≤ M →
      ∀ (o : Way) (W : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      (W : ℝ) ≤ δ * n ^ 3 →
      SS o W (fun _ _ s => lam (xd M s) (yd M s)) A s ≤ ε * SS o W (fun _ _ s => zz M s) A s +
        C * (n * In A s) := by
  obtain ⟨C1, n1, hC1, H1⟩ := circle (ε := ε / 2) (by positivity)
  obtain ⟨δ, C2, hδ, hC2, H2⟩ := big_sum (η := ε / (2 * C1)) (by positivity)
  refine ⟨δ, C1 + C1 * C2, max n1 16, hδ, by positivity, ?_⟩
  intro n M _ _ hn hnM o W A s hs hW
  have h1 := H1 n M (le_trans (le_max_left _ _) hn) hnM o W A s hs
  have h2 := H2 n M (le_trans (le_max_right _ _) hn) hnM o W A s hs hW
  have h3 := mul_le_mul_of_nonneg_left h2 hC1.le
  have e : C1 * (ε / (2 * C1) * SS o W (fun _ _ s => zz M s) A s + C2 * (n * In A s)) =
      ε / 2 * SS o W (fun _ _ s => zz M s) A s + C1 * C2 * (n * In A s) := by field_simp
  rw [e] at h3
  linarith

end Coin
