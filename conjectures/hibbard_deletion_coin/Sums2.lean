import conjectures.hibbard_deletion_coin.Sums

/-! All errors together count little in a sum over ages. -/

namespace Coin

open Finset Function

open Classical in
/-- One if the walkers are nearly all round the circle. -/
noncomputable def wr (n M : ℕ) (s : Fin 3 → Walker) : ℝ := if (n : ℝ) / 2 < zz M s then 1 else 0

lemma wr_nonneg (n M : ℕ) (s : Fin 3 → Walker) : 0 ≤ wr n M s := by unfold wr; split_ifs <;> norm_num

section
variable {n M : ℕ} [NeZero n] [NeZero M]

lemma SS_le_comb6 (hn : 2 ≤ n) (o : Way) (W : ℕ)
    {f g1 g2 g3 g4 g5 g6 : ℕ → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ}
    {c1 c2 c3 c4 c5 c6 : ℝ} {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : Tr A s)
    (h : ∀ t < W, ∀ A s, Tr A s → Al n s → f t A s ≤ c1 * g1 t A s + (c2 * g2 t A s + (c3 * g3 t A s +
      (c4 * g4 t A s + (c5 * g5 t A s + c6 * g6 t A s))))) :
    SS o W f A s ≤ c1 * SS o W g1 A s + (c2 * SS o W g2 A s + (c3 * SS o W g3 A s +
      (c4 * SS o W g4 A s + (c5 * SS o W g5 A s + c6 * SS o W g6 A s)))) := by
  refine (SS_mono hn o W h hs).trans (le_of_eq ?_)
  rw [SS_add o W (fun t A s => c1 * g1 t A s) (fun t A s => c2 * g2 t A s + (c3 * g3 t A s +
      (c4 * g4 t A s + (c5 * g5 t A s + c6 * g6 t A s)))),
    SS_add o W (fun t A s => c2 * g2 t A s) (fun t A s => c3 * g3 t A s +
      (c4 * g4 t A s + (c5 * g5 t A s + c6 * g6 t A s))),
    SS_add o W (fun t A s => c3 * g3 t A s) (fun t A s => c4 * g4 t A s +
      (c5 * g5 t A s + c6 * g6 t A s)),
    SS_add o W (fun t A s => c4 * g4 t A s) (fun t A s => c5 * g5 t A s + c6 * g6 t A s),
    SS_add o W (fun t A s => c5 * g5 t A s) (fun t A s => c6 * g6 t A s),
    SS_mul, SS_mul, SS_mul, SS_mul, SS_mul, SS_mul]

/-- The errors in one update, up to a constant and to `1/n`. -/
noncomputable def Er (L : ℝ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : ℝ :=
  (1 + zz M s * (1 / L + L / n + FF A s + nr n M L s)) * Real.exp (1 / 24 * DD A s)

lemma Er_le {L d : ℝ} (hL : 1 ≤ L) (hLn : 8 * L ≤ n) (hd : 0 ≤ d) {A : Fin n → Finset (Fin M)}
    {s : Fin 3 → Walker} (h : Tr A s) :
    Er L A s ≤ 1 * Real.exp (1 / 24 * DD A s) + ((1 / L + L / n) * (zz M s * Real.exp (1 / 24 * DD A s)) +
      (Real.exp (1 / 24 * d) * (zz M s * FF A s) + (Real.exp (1 / 24 * d) * (zz M s * Ne (2 * L) d A s) +
        (25 * Real.exp (-(1 / 24 * d)) * (zz M s * Real.exp (1 / 8 * DD A s)) +
          1 * (zz M s * Real.exp (1 / 24 * DD A s) * wr n M s))))) := by
  have hM := M_pos' (M := M)
  have hz := h.zz_ge
  have hD := DD_nonneg A s
  have hF := FF_nonneg A s
  have hF2 := FF_le_DD A s
  have hw := wr_nonneg n M s
  have hN := Ne_nonneg (2 * L) d A s
  have hnr := nr_nonneg (n := n) (M := M) L s
  set z := zz M s with hzd
  set e := Real.exp (1 / 24 * DD A s) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have e3 : Real.exp (1 / 8 * DD A s) = e * e * e := by
    rw [he, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hDe : DD A s ≤ 24 * e := by have := Real.add_one_le_exp (1 / 24 * DD A s); linarith
  -- the squares
  have k1 : z * FF A s * e ≤ Real.exp (1 / 24 * d) * (z * FF A s) +
      24 * Real.exp (-(1 / 24 * d)) * (z * Real.exp (1 / 8 * DD A s)) := by
    by_cases h2 : DD A s ≤ d
    · have : e ≤ Real.exp (1 / 24 * d) := by rw [he]; gcongr
      have h3 : z * FF A s * e ≤ z * FF A s * Real.exp (1 / 24 * d) := by gcongr
      have : 0 ≤ 24 * Real.exp (-(1 / 24 * d)) * (z * Real.exp (1 / 8 * DD A s)) := by positivity
      linarith
    · push Not at h2
      have h5 : 1 ≤ Real.exp (-(1 / 24 * d)) * e := by
        rw [he, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have h6 : 0 ≤ Real.exp (1 / 24 * d) * (z * FF A s) := by positivity
      calc z * FF A s * e ≤ z * (24 * e) * e * 1 := by rw [mul_one]; gcongr; linarith
        _ ≤ z * (24 * e) * e * (Real.exp (-(1 / 24 * d)) * e) := by gcongr
        _ = 24 * Real.exp (-(1 / 24 * d)) * (z * (e * e * e)) := by ring
        _ ≤ _ := by rw [e3]; linarith
  -- near neighbours
  have k2 : z * nr n M L s * e ≤ Real.exp (1 / 24 * d) * (z * Ne (2 * L) d A s) +
      Real.exp (-(1 / 24 * d)) * (z * Real.exp (1 / 8 * DD A s)) + z * e * wr n M s := by
    have p1 : 0 ≤ Real.exp (1 / 24 * d) * (z * Ne (2 * L) d A s) := by positivity
    have p2 : 0 ≤ Real.exp (-(1 / 24 * d)) * (z * Real.exp (1 / 8 * DD A s)) := by positivity
    have p3 : 0 ≤ z * e * wr n M s := by positivity
    by_cases h1 : Nr n M L s
    swap
    · have : nr n M L s = 0 := by unfold nr; rw [ite_eq_right h1]
      rw [this, mul_zero, zero_mul]; linarith
    have h1' : nr n M L s = 1 := by unfold nr; rw [ite_eq_left h1]
    rw [h1', mul_one]
    by_cases hw1 : (n : ℝ) / 2 < zz M s
    · have : wr n M s = 1 := by unfold wr; rw [ite_eq_left hw1]
      rw [this]; linarith
    by_cases h2 : DD A s ≤ d
    · have h4 : Ne (2 * L) d A s = 1 := by
        unfold Ne; rw [ite_eq_left]
        refine ⟨h2, ?_⟩
        rcases h1 with h1 | h1 | h1
        · left; linarith
        · right; linarith
        · exfalso
          apply hw1
          unfold zz
          have : (n : ℝ) - 2 * L < (((s 2).loc : ℝ) - (s 0).loc) / M := by
            rw [lt_div_iff₀ hM]; linarith
          linarith
      have : e ≤ Real.exp (1 / 24 * d) := by rw [he]; gcongr
      have h3 : z * e ≤ z * Real.exp (1 / 24 * d) := by gcongr
      rw [h4]
      rw [h4] at p1
      linarith
    · push Not at h2
      have h5 : 1 ≤ Real.exp (-(1 / 24 * d)) * e := by
        rw [he, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have : z * e ≤ Real.exp (-(1 / 24 * d)) * (z * Real.exp (1 / 8 * DD A s)) := by
        calc z * e = z * e * 1 * 1 := by ring
          _ ≤ z * e * (Real.exp (-(1 / 24 * d)) * e) * e := by gcongr
          _ = _ := by rw [e3]; ring
      linarith
  unfold Er
  linarith

end

set_option maxHeartbeats 1000000 in
/-- **All errors together count little.** -/
theorem SS_Er {η : ℝ} (hη : 0 < η) : ∃ L C : ℝ, ∃ n1 : ℕ, 1 ≤ L ∧ 0 < C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], n1 ≤ n → n ≤ M →
      16 ≤ n ∧ 8 * L ≤ n ∧ ∀ (o : Way) (W : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      SS o W (fun _ A s => Er L A s) A s ≤ η * SS o W (fun _ _ s => zz M s) A s + C * (n * In A s) +
        SS o W (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s) * wr n M s) A s := by
  have hKr := Kr_ge 3
  obtain ⟨C1, hC1, H1⟩ := SS_zz_le (θ := 1 / 24) (by norm_num) (by norm_num)
  obtain ⟨C2, hC2, H2⟩ := SS_zz_le (θ := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨C3, hC3, H3⟩ := SS_zz_le (θ := 1 / 12) (by norm_num) (by norm_num)
  -- the choice of `d`
  obtain ⟨d, hd⟩ := exists_nat_ge (24 * (25 * C2 * 6 / η))
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set q := Real.exp (-(1 / 24 * d)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : 25 * q * C2 ≤ η / 6 := by
    have h2 := Real.add_one_le_exp (1 / 24 * (d : ℝ))
    have h3 : 25 * C2 * 6 / η ≤ Real.exp (1 / 24 * d) := by linarith
    have h4 : q * Real.exp (1 / 24 * d) = 1 := by rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h5 := mul_le_mul_of_nonneg_left h3 hq0.le
    rw [h4] at h5
    have h6 : 25 * q * C2 = q * (25 * C2 * 6 / η) * (η / 6) := by field_simp
    rw [h6]
    calc _ ≤ 1 * (η / 6) := by gcongr
      _ = _ := one_mul _
  set p := Real.exp (1 / 24 * d) with hp
  have hp1 : 1 ≤ p := Real.one_le_exp (by positivity)
  -- the choice of `L`
  set L := 1 + 6 * C1 / η with hL
  have hL1 : 1 ≤ L := by rw [hL]; have : 0 < 6 * C1 / η := by positivity
                         linarith
  have hL0 : 0 < L := by linarith
  have hL2 : 1 / L * C1 ≤ η / 6 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hL0, hL]
    have : η / 6 * (1 + 6 * C1 / η) = η / 6 + C1 := by field_simp
    rw [this]; linarith
  -- the squares and the ages
  set c4 := 24 * (1 + 1 / (1 / 24 : ℝ)) ^ 2 with hc4
  set c5 := 120 * (1 + 1 / (1 / 24 : ℝ)) ^ 3 with hc5
  have hc40 : 0 < c4 := by positivity
  have hc50 : 0 < c5 := by positivity
  set k := Kr 3 + p * c5 * Kr 3 with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨C6, hC6, H6⟩ := SS_one (η := η / 6 / k) (by positivity)
  obtain ⟨C7, hC7, H7⟩ := near_sum (R := 2 * L) (d := d) (by positivity) hd0
  obtain ⟨n1, hn1⟩ := exists_nat_ge (8 * L + 6 * L * C1 / η + 6 * p * c4 * C3 / η)
  refine ⟨L, (1 + k * C6) + (1 + L) * C1 + p * (2 + c4 * C3 + c5) + p * (3 * C7) + η, max (max N0 16) n1,
    hL1, by positivity, ?_⟩
  intro n M _ _ hn hnM
  have hN : N0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn16 : 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnl : 8 * L + 6 * L * C1 / η + 6 * p * c4 * C3 / η ≤ n :=
    hn1.trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hn2 : 2 ≤ n := by omega
  have hn8 : 8 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hnn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  have j1 : 0 < 6 * L * C1 / η := by positivity
  have j2 : 0 < 6 * p * c4 * C3 / η := by positivity
  have hLn : 8 * L ≤ n := by linarith
  refine ⟨hn16, hLn, ?_⟩
  intro o W A s hs
  have h1 := SS_le_comb6 hn2 o W (f := fun _ A s => Er L A s) hs
    (fun t _ A s h _ => Er_le hL1 hLn hd0 h)
  have a1 := SS_exp hn2 W o (θ := 1 / 24) (by norm_num) (by norm_num) hs
  have a2 := H1 n M hn8 hnM o W A s hs
  have a3 := SS_zz_FF (κ := 1 / 24) (by norm_num) (by norm_num) hn8 hnM W o hs
  have a4 := H7 n M hN hnM o W A s hs
  have a5 := H2 n M hn8 hnM o W A s hs
  have a6 := H6 n M hN hnM o W A s hs
  have a7 := H3 n M hn8 hnM o W A s hs
  have a8 := SS_exp hn2 W o (θ := 1 / 8) (by norm_num) (by norm_num) hs
  rw [show (2 : ℝ) * (1 / 24) = 1 / 12 by norm_num, show (3 : ℝ) * (1 / 24) = 1 / 8 by norm_num] at a3
  have b1 := In_exp (θ := 1 / 24) (by norm_num) hs
  have b2 := In_z hs
  have b3 := In_D hs
  have b4 := In_zD hs
  have b5 := In_exp (θ := 1 / 8) (by norm_num) hs
  have b6 := In_one hs
  have hz := hs.zz_ge
  have hZ : 0 ≤ SS o W (fun _ _ s => zz M s) A s :=
    SS_nonneg hn2 o W (fun _ _ _ _ h _ => by have := h.zz_ge; linarith) hs
  have h10 : 0 ≤ SS o W (fun _ _ _ => 1) A s := SS_nonneg hn2 o W (fun _ _ _ _ _ _ => zero_le_one) hs
  rw [← hc4, ← hc5] at a3
  rw [← hp, ← hq] at h1
  beta_reduce at h1
  generalize SS o W (fun _ _ s => zz M s) A s = Z at *
  generalize SS o W (fun _ _ _ => 1) A s = O at *
  generalize SS o W (fun _ A s => Er L A s) A s = E at *
  generalize SS o W (fun _ A s => Real.exp (1 / 24 * DD A s)) A s = S1 at *
  generalize SS o W (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s)) A s = S2 at *
  generalize SS o W (fun _ A s => zz M s * FF A s) A s = S3 at *
  generalize SS o W (fun _ A s => zz M s * Ne (2 * L) (d : ℝ) A s) A s = S4 at *
  generalize SS o W (fun _ A s => zz M s * Real.exp (1 / 8 * DD A s)) A s = S5 at *
  generalize SS o W (fun _ A s => zz M s * Real.exp (1 / 24 * DD A s) * wr n M s) A s = S6 at *
  generalize SS o W (fun _ A s => zz M s * Real.exp (1 / 12 * DD A s)) A s = S7 at *
  generalize SS o W (fun _ A s => Real.exp (1 / 8 * DD A s)) A s = S8 at *
  set N := (n : ℝ) * In A s with hNd
  have hN0 : 0 ≤ N := by positivity
  clear H1 H2 H3 H6 H7
  clear_value c4 c5 p q L k
  clear hc4 hc5 hp hq hL
  -- each part
  have f1 : S1 ≤ N + Kr 3 * O := by
    refine a1.trans ?_
    have : (n : ℝ) * Real.exp (1 / 24 * DD A s) ≤ n * In A s := by gcongr
    linarith
  have f8 : S8 ≤ N + Kr 3 * O := by
    refine a8.trans ?_
    have : (n : ℝ) * Real.exp (1 / 8 * DD A s) ≤ n * In A s := by gcongr
    linarith
  have f2 : (1 / L + L / n) * S2 ≤ η / 3 * Z + (1 + L) * C1 * N := by
    have g1 : L / n * C1 ≤ η / 6 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
      have : 6 * L * C1 / η ≤ n := by linarith [mul_pos (by norm_num : (0:ℝ) < 8) hL0]
      rw [div_le_iff₀ hη] at this; linarith
    have g2 : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
    have g3 : L / n ≤ L := div_le_self hL0.le hnn1
    calc (1 / L + L / n) * S2 ≤ (1 / L + L / n) * (C1 * (Z + N)) := by gcongr
      _ = (1 / L * C1 + L / n * C1) * Z + (1 / L + L / n) * C1 * N := by ring
      _ ≤ (η / 6 + η / 6) * Z + (1 + L) * C1 * N := by gcongr
      _ = _ := by ring
  have f3 : p * S3 ≤ η / 6 * Z + p * (2 + c4 * C3 + c5) * N + p * c5 * Kr 3 * O := by
    have g1 : p * (c4 / n * C3) ≤ η / 6 := by
      have e : p * (c4 / n * C3) = p * c4 * C3 / n := by ring
      rw [e, div_le_iff₀ hn0]
      have : 6 * p * c4 * C3 / η ≤ n := by linarith [mul_pos (by norm_num : (0:ℝ) < 8) hL0]
      rw [div_le_iff₀ hη] at this; linarith
    have g2 : (n : ℝ) * (zz M s * FF A s) ≤ 2 * N := by
      have : zz M s * FF A s ≤ zz M s * DD A s := by gcongr; exact FF_le_DD A s
      calc (n : ℝ) * (zz M s * FF A s) ≤ n * (2 * In A s) :=
            mul_le_mul_of_nonneg_left (by linarith) hn0.le
        _ = _ := by rw [hNd]; ring
    have g3 : c4 / n ≤ c4 := div_le_self hc40.le hnn1
    calc p * S3 ≤ p * (2 * N + (c4 / n * (C3 * (Z + N)) + c5 * (N + Kr 3 * O))) := by
          gcongr
          refine a3.trans ?_
          gcongr
      _ = p * (c4 / n * C3) * Z + p * (2 + c4 / n * C3 + c5) * N + p * c5 * Kr 3 * O := by ring
      _ ≤ _ := by gcongr
  have f4 : p * S4 ≤ p * (3 * C7) * N := by
    calc p * S4 ≤ p * (C7 * n * (3 * In A s)) := by
          gcongr; refine a4.trans ?_; gcongr; linarith
      _ = _ := by rw [hNd]; ring
  have f5 : 25 * q * S5 ≤ η / 6 * Z + η * N := by
    calc 25 * q * S5 ≤ 25 * q * (C2 * (Z + N)) := by gcongr
      _ = 25 * q * C2 * (Z + N) := by ring
      _ ≤ η / 6 * (Z + N) := by gcongr
      _ ≤ _ := by nlinarith
  have f6 : k * O ≤ η / 6 * Z + k * C6 * N := by
    calc k * O ≤ k * (η / 6 / k * Z + C6 * N) := by gcongr
      _ = _ := by field_simp
  have f7 : k * O = Kr 3 * O + p * c5 * Kr 3 * O := by rw [hk]; ring
  have f9 : (0 : ℝ) ≤ η / 6 * Z := by positivity
  linarith

end Coin
