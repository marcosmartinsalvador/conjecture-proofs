import conjectures.hibbard_deletion_coin.Far2

/-! A key that is far from a walker has little influence on its mean later place: the end. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

/-- Far from the start the bound is trivial. -/
lemma infl_far (hn : 16 ≤ n) (hnM : n ≤ M) {θ K B B' L : ℝ} (h0 : 0 < θ)
    (hK : 2 * 10 ^ 7 * (1 + 2 / θ) ≤ K) (hB1 : 1 ≤ B) (hB'0 : 0 < B') (hL0 : 0 < L)
    {u : Fin n} {Y Y' : Finset (Fin M)} (hY : Y.Nonempty) (hY' : Y'.Nonempty) {x0 : ℤ} (r : ℕ)
    (o : Way) {x : ℤ} {A : Fin n → Finset (Fin M)} (hA : ∀ i, i ≠ u → (A i).Nonempty)
    (hx : A (slot n x) = {lev n M x}) (hu : slot n x ≠ u) (hd : L / 2 ≤ |((x : ℝ) - x0) / M|) :
    Nx o r (update A u Y) x - Nx o r (update A u Y') x ≤
      K / L * ((((x : ℝ) - x0) / M) ^ 2 + B * Real.exp (θ * D {slot n x, u} A) + B') := by
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have b1 := (abs_le.1 (Nx_near_u hn hnM o r hA hY hx hu)).2
  have b2 := (abs_le.1 (Nx_near_u hn hnM o r hA hY' hx hu)).1
  set d := D {slot n x, u} A with hdd
  have hd0 : 0 ≤ d := D_nonneg _ _
  have b3 := one_add_le_fx (θ := θ / 2) (by linarith) hd0
  have b4 : Real.exp (θ * d) = Real.exp (θ / 2 * d) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  set e := Real.exp (θ / 2 * d) with he
  have he0 : 0 < e := Real.exp_pos _
  have b5 : (L / 2) ^ 2 ≤ (((x : ℝ) - x0) / M) ^ 2 := by
    rw [← sq_abs (((x : ℝ) - x0) / M)]; exact pow_le_pow_left₀ (by linarith) hd 2
  have b6 : L * e ≤ (((x : ℝ) - x0) / M) ^ 2 + B * Real.exp (θ * d) + B' := by
    rw [b4]
    have : 1 * e ^ 2 ≤ B * e ^ 2 := mul_le_mul_of_nonneg_right hB1 (by positivity)
    nlinarith [sq_nonneg (L / 2 - e)]
  have b7 : K * e ≤ K / L * ((((x : ℝ) - x0) / M) ^ 2 + B * Real.exp (θ * d) + B') := by
    calc K * e = K / L * (L * e) := by field_simp
      _ ≤ _ := by gcongr
  have b8 : 1 + 1 / (θ / 2) = 1 + 2 / θ := by field_simp
  rw [b8] at b3
  have b9 : 2 * 10 ^ 7 * (1 + d) ≤ K * e := by
    calc 2 * 10 ^ 7 * (1 + d) ≤ 2 * 10 ^ 7 * ((1 + 2 / θ) * e) := by gcongr
      _ = 2 * 10 ^ 7 * (1 + 2 / θ) * e := by ring
      _ ≤ _ := by gcongr
  linarith

/-- The refreshed slots. -/
lemma infl_fresh (hn : 16 ≤ n) {θ K B B' L : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2)
    (hK0 : 0 < K) (hB0 : 0 < B) (hL0 : 0 < L)
    {u : Fin n} {Y Y' : Finset (Fin M)} {x0 : ℤ} (r : ℕ) (o : Way)
    (ih : ∀ (x : ℤ) (A : Fin n → Finset (Fin M)), (∀ i, i ≠ u → (A i).Nonempty) →
      A (slot n x) = {lev n M x} → slot n x ≠ u →
        Nx o r (update A u Y) x - Nx o r (update A u Y') x ≤
          K / L * ((((x : ℝ) - x0) / M) ^ 2 + B * Real.exp (θ * D {slot n x, u} A) + B'))
    {x : ℤ} {A : Fin n → Finset (Fin M)} (hA : ∀ i, i ≠ u → (A i).Nonempty)
    (hx : A (slot n x) = {lev n M x}) (hu : slot n x ≠ u) :
    ∑ j ∈ (slots n (wk x))ᶜ, (Nx o r (update (update A u Y) j univ) x -
        Nx o r (update (update A u Y') j univ) x) ≤
      K / L * ((n - 2) * ((((x : ℝ) - x0) / M) ^ 2 + B') + B * (Real.exp (θ * D {slot n x, u} A) *
        (n - 2 - θ * D {slot n x, u} A / 2))) := by
  set ξ := ((x : ℝ) - x0) / M with hξ
  set S : Finset (Fin n) := {slot n x, u} with hS
  set d := D S A with hdd
  have hcard : ((Sᶜ).card : ℝ) = n - 2 := by
    rw [card_compl, Fintype.card_fin, hS, card_pair hu, Nat.cast_sub (by omega)]; simp
  have hu' : u ∈ (slots n (wk x))ᶜ := by
    rw [mem_compl, slots_unit, mem_singleton]; exact fun h => hu h.symm
  have hSe : ((slots n (wk x))ᶜ).erase u = Sᶜ := by
    ext i
    rw [mem_erase, mem_compl, slots_unit, mem_singleton, hS, mem_compl, mem_insert,
      mem_singleton, not_or]
    exact and_comm
  rw [← add_sum_erase _ _ hu', update_idem, update_idem, sub_self, zero_add, hSe]
  have c1 : ∀ j ∈ Sᶜ, Nx o r (update (update A u Y) j univ) x -
      Nx o r (update (update A u Y') j univ) x ≤
      K / L * (ξ ^ 2 + B * Real.exp (θ * (d - cj A j)) + B') := by
    intro j hj
    rw [mem_compl, hS, mem_insert, mem_singleton, not_or] at hj
    rw [update_comm (Ne.symm hj.2), update_comm (Ne.symm hj.2)]
    have := ih x (update A j univ) (fun i hi' => by
      by_cases hi : i = j
      · subst hi; simp
      · rw [update_of_ne hi]; exact hA i hi') (by rw [update_of_ne (Ne.symm hj.1)]; exact hx) hu
    rw [D_univ A (by rw [mem_insert, mem_singleton, not_or]; exact hj)] at this
    exact this
  refine (sum_le_sum c1).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, hcard]
  have c2 := sum_exp_le h0.le h1 S A
  rw [hcard] at c2
  have c3 := mul_le_mul_of_nonneg_left c2 hB0.le
  have : 0 ≤ K / L := by positivity
  refine mul_le_mul_of_nonneg_left ?_ this
  linarith

end

/-- **The influence of a far key.** -/
theorem infl {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], 16 ≤ n → n ≤ M →
      ∀ (L : ℝ), 0 < L → ∀ (u : Fin n) (Y Y' : Finset (Fin M)), Y.Nonempty → Y'.Nonempty →
      ∀ x0 : ℤ, FarS L x0 u Y → FarS L x0 u Y' →
      ∀ (r : ℕ) (o : Way) (x : ℤ) (A : Fin n → Finset (Fin M)), (∀ i, i ≠ u → (A i).Nonempty) →
        A (slot n x) = {lev n M x} → slot n x ≠ u →
        Nx o r (update A u Y) x - Nx o r (update A u Y') x ≤
          C / L * ((((x : ℝ) - x0) / M) ^ 2 + Real.exp (θ * D {slot n x, u} A)) := by
  set cθ : ℝ := (1 + 2 / θ) ^ 2 with hcθ
  have hcθ1 : 1 ≤ cθ := one_le_pow₀ (by have : 0 ≤ 2 / θ := by positivity
                                        linarith)
  have hsq : ∀ {d : ℝ}, 0 ≤ d → (1 + d) ^ 2 ≤ cθ * Real.exp (θ * d) := by
    intro d hd
    have := pow_le_fx h0 hd 1
    norm_num at this
    exact this
  set K : ℝ := 2 * 10 ^ 7 * (1 + 2 / θ) with hK
  have hK1 : 2 * 10 ^ 7 ≤ K := by
    have : 0 ≤ 2 / θ := by positivity
    rw [hK]; linarith
  have hK0 : 0 < K := by linarith
  set B : ℝ := 80 * cθ / θ with hB
  have hB0 : 0 < B := by positivity
  have hB1 : 1 ≤ B := by
    rw [hB, le_div_iff₀ h0]; linarith
  set B' : ℝ := 80 * cθ with hB'
  have hB'0 : 0 < B' := by positivity
  set C3 : ℝ := (8 * K + 4 * 10 ^ 7) * cθ with hC3
  have hC30 : 0 < C3 := by positivity
  have hC3K : C3 ≤ 10 * K * cθ := by
    rw [hC3]; gcongr; linarith
  refine ⟨K * (B + B' + 1), by positivity, ?_⟩
  intro n M _ _ hn hnM L hL0 u Y Y' hY hY' x0 hfY hfY'
  have hM := M_pos' (M := M)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have key : ∀ (r : ℕ) (o : Way) (x : ℤ) (A : Fin n → Finset (Fin M)),
      (∀ i, i ≠ u → (A i).Nonempty) → A (slot n x) = {lev n M x} → slot n x ≠ u →
        Nx o r (update A u Y) x - Nx o r (update A u Y') x ≤
          K / L * ((((x : ℝ) - x0) / M) ^ 2 + B * Real.exp (θ * D {slot n x, u} A) + B') := by
    intro r
    induction r with
    | zero =>
      intro o x A hA hx hu
      unfold Nx
      rw [Fx_zero _ _ (ok_u hA hY hx hu).ne, Fx_zero _ _ (ok_u hA hY' hx hu).ne, sub_self]
      positivity
    | succ r ih =>
      intro o x A hA hx hu
      by_cases hd : L / 2 ≤ |((x : ℝ) - x0) / M|
      · exact infl_far hn hnM h0 le_rfl hB1 hB'0 hL0 hY hY' (r + 1) o hA hx hu hd
      push Not at hd
      have c1 := infl_fresh hn h0 h1 hK0 hB0 hL0 r o.sw (ih o.sw) hA hx hu
      have c2 := infl_hop hn hnM h0 h1 hsq (by linarith) hK0 hB0 hB'0 le_rfl hL0 hY hY' hfY hfY'
        r o.sw (ih o.sw) hA hx hu hd
      set ξ := ((x : ℝ) - x0) / M with hξ
      set d := D {slot n x, u} A with hdd
      have hd0 : 0 ≤ d := D_nonneg _ _
      set e := Real.exp (θ * d) with he
      have he0 : 0 < e := Real.exp_pos _
      have t1 := T_Nx (by omega) o r (ok_u hA hY hx hu) ()
      have t2 := T_Nx (by omega) o r (ok_u hA hY' hx hu) ()
      rw [T_eq o _ _ (unit_inj _), Fintype.sum_unique] at t1 t2
      change _ = Nx o (r + 1) (update A u Y) x at t1
      change _ = Nx o (r + 1) (update A u Y') x at t2
      rw [← t1, ← t2, ← sub_div, div_le_iff₀ hn0]
      have hh : ∀ Y : Finset (Fin M), hop2 o (fun A (s : Unit → Walker) => Nx o.sw r A (s ()).loc)
          (update A u Y) (wk x) default = ∑ b, o.wt b * hopE x b (update A u Y) (fun A1 z =>
            Nx o.sw r (update A1 (slot n x) univ) (x + sg b * z)) := by
        intro Y
        unfold hop2
        refine sum_congr rfl fun b _ => ?_
        congr 2
        funext A1 z
        congr 1
        simp [wk, mv, Walker.go]
      rw [hh, hh]
      have c3 := o.sum_le fun b => sub_le_iff_le_add'.2 (c2 b)
      have c4 : ∀ f g : Bool → ℝ, ∑ b, o.wt b * (f b - g b) = ∑ b, o.wt b * f b - ∑ b, o.wt b * g b := by
        intro f g; rw [← sum_sub_distrib]; refine sum_congr rfl fun b _ => by ring
      rw [c4] at c3
      rw [sum_sub_distrib] at c1
      change ∑ j ∈ (slots n (wk x))ᶜ, Nx o.sw r (update (update A u Y) j univ) x + _ -
        (∑ j ∈ (slots n (wk x))ᶜ, Nx o.sw r (update (update A u Y') j univ) x + _) ≤ _
      have c5 : 4 * C3 * e ≤ K * (B' + B * (θ * d / 2) * e) := by
        have c6 : 40 * cθ * e ≤ B' + B * (θ * d / 2) * e := by
          have c7 : B * (θ * d / 2) * e = 40 * cθ * d * e := by rw [hB]; field_simp; ring
          rw [c7]
          by_cases hd1 : 1 ≤ d
          · have : 40 * cθ * e * 1 ≤ 40 * cθ * e * d := mul_le_mul_of_nonneg_left hd1 (by positivity)
            linarith
          · push Not at hd1
            have c8 : e ≤ 2 := by
              refine (Real.exp_le_exp.2 (by nlinarith : θ * d ≤ 1 / 2)).trans ?_
              have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
              refine this.trans (by norm_num)
            have : 40 * cθ * e ≤ 40 * cθ * 2 := by gcongr
            have : 0 ≤ 40 * cθ * d * e := by positivity
            linarith
        calc 4 * C3 * e ≤ 4 * (10 * K * cθ) * e := by gcongr
          _ = K * (40 * cθ * e) := by ring
          _ ≤ _ := by gcongr
      have c9 : K / L * ((n - 2) * (ξ ^ 2 + B') + B * (e * (n - 2 - θ * d / 2))) +
          (1 / L * (2 * K * ξ ^ 2 + K * B' + (K * B + C3) * (2 * e)) + 1 / L * (C3 * (2 * e))) ≤
          K / L * (ξ ^ 2 + B * e + B') * n := by
        have : K / L * (ξ ^ 2 + B * e + B') * n -
            (K / L * ((n - 2) * (ξ ^ 2 + B') + B * (e * (n - 2 - θ * d / 2))) +
            (1 / L * (2 * K * ξ ^ 2 + K * B' + (K * B + C3) * (2 * e)) + 1 / L * (C3 * (2 * e)))) =
            1 / L * (K * (B' + B * (θ * d / 2) * e) - 4 * C3 * e) := by ring
        have h2 : 0 ≤ 1 / L * (K * (B' + B * (θ * d / 2) * e) - 4 * C3 * e) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      linarith
  intro r o x A hA hx hu
  refine (key r o x A hA hx hu).trans ?_
  have he : 1 ≤ Real.exp (θ * D {slot n x, u} A) := Real.one_le_exp (mul_nonneg h0.le (D_nonneg _ _))
  set e := Real.exp (θ * D {slot n x, u} A)
  set ξ := (((x : ℝ) - x0) / M) ^ 2
  have hξ : 0 ≤ ξ := sq_nonneg _
  have : K * (B + B' + 1) / L * (ξ + e) = K / L * ((B + B' + 1) * (ξ + e)) := by ring
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : B' * 1 ≤ B' * e := by gcongr
  have h3 : 0 ≤ (B + B') * ξ := by positivity
  linarith

end Coin
