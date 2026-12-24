import conjectures.hibbard_deletion_coin.Stay

/-! The square of the way of a walker, weighted with what is known: one update. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sq_tri (a b c : ℝ) : (a - c) ^ 2 ≤ 2 * (b - c) ^ 2 + 2 * (a - b) ^ 2 := by
  nlinarith [sq_nonneg (a - b - (b - c))]

/-- The weighted square. -/
noncomputable def wG (i : ι) (z : ℝ) (A : Fin n → Finset (Fin M)) (s : ι → Walker) : ℝ :=
  (((s i).rest : ℝ) / M - z) ^ 2 * fx (1 / 8) A s

/-- The constant of one step. -/
noncomputable def Kwg (r : ℕ) : ℝ := (32 * r) * Real.exp (2 * (32 * r))

set_option maxHeartbeats 1000000 in
lemma wG_hop (hn : 2 * (Fintype.card ι + 3) ≤ n) (hnM : n ≤ M) (out : Way) (i : ι) (z : ℝ) {u v : ι} {e : Bool}
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (hw : Wf s) (a : ι) :
    rv (s a).loc (s v).loc e A (fun A3 zp zm zv =>
      ∑ b, out.wt (b == e) * ((if isC u v e (slot n (s a).loc) b zp zm s then (1 : ℝ) else 1) *
        wG i z (update A3 (slot n (s a).loc) univ)
          (stt true out u v e (slot n (s a).loc) b zp zm zv s))) ≤
      32 * ((((s i).rest : ℝ) / M - z) ^ 2 * fx (1 / 8) A s) + 50000 * fx (1 / 4) A s := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hq : 0 ≤ (((s i).rest : ℝ) / M - z) ^ 2 := sq_nonneg _
  have h1 := rv_exp (θ := 1 / 8) (by norm_num) (by norm_num) hn2 (s := s) (x := (s a).loc)
    (y := (s v).loc) (e := e) h.ne (h.occ a)
  have h2 := rv_exp (θ := 1 / 4) (by norm_num) (by norm_num) hn2 (s := s) (x := (s a).loc)
    (y := (s v).loc) (e := e) h.ne (h.occ a)
  have h3 : rv (s a).loc (s v).loc e A (fun A3 zp zm zv =>
      4 * (((s i).rest : ℝ) / M - z) ^ 2 * Real.exp (1 / 8 * D3 A3 s (s a).loc (s v).loc e zp zm zv) +
      6000 * Real.exp (1 / 4 * D3 A3 s (s a).loc (s v).loc e zp zm zv)) ≤
      32 * ((((s i).rest : ℝ) / M - z) ^ 2 * fx (1 / 8) A s) + 50000 * fx (1 / 4) A s := by
    rw [rv_add, rv_mul, rv_mul]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (((s i).rest : ℝ) / M - z) ^ 2)
    have h4 := Real.exp_pos (1 / 4 * DD A s)
    unfold fx; linarith
  refine le_trans (rv_mono hn2 h.ne (h.occ a) (h.occ v) fun A3 zp zm zv hl => ?_) h3
  have hd := D3_nonneg A3 s (s a).loc (s v).loc e zp zm zv
  set d := D3 A3 s (s a).loc (s v).loc e zp zm zv with hd'
  have key : ∀ b, wG i z (update A3 (slot n (s a).loc) univ)
      (stt true out u v e (slot n (s a).loc) b zp zm zv s) ≤
      4 * (((s i).rest : ℝ) / M - z) ^ 2 * Real.exp (1 / 8 * d) + 6000 * Real.exp (1 / 4 * d) := by
    intro b
    have h5 := (DD_stt (A3 := A3) h true out u v a e b zp zm zv).2
    have h6 := way_g (u := u) hn hnM true out e hw a b hl i
    have h7 : (((stt true out u v e (slot n (s a).loc) b zp zm zv s i).rest : ℝ) / M - z) ^ 2 ≤
        2 * (((s i).rest : ℝ) / M - z) ^ 2 + 2 * (1 + 2 * d) ^ 2 := by
      have h8 : |((stt true out u v e (slot n (s a).loc) b zp zm zv s i).rest : ℝ) / M -
          (s i).rest / M| ≤ 1 + 2 * d := by
        rw [h6.2]
        split_ifs with hl1
        · rw [hw i hl1]; exact h6.1
        · rw [sub_self, abs_zero]; linarith
      have h9 := pow_le_pow_left₀ (abs_nonneg _) h8 2
      rw [sq_abs] at h9
      exact (sq_tri _ (((s i).rest : ℝ) / M) _).trans (by linarith)
    have h10 : fx (1 / 8) (update A3 (slot n (s a).loc) univ)
        (stt true out u v e (slot n (s a).loc) b zp zm zv s) ≤ 2 * Real.exp (1 / 8 * d) := by
      have k1 : fx (1 / 8) (update A3 (slot n (s a).loc) univ)
        (stt true out u v e (slot n (s a).loc) b zp zm zv s) ≤ Real.exp (3 / 8 + 1 / 8 * d) := by
        unfold fx; apply Real.exp_le_exp.2; linarith
      rw [Real.exp_add] at k1
      have k2 : Real.exp (3 / 8) ≤ 2 := by
        have k3 : Real.exp (3 / 8) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by norm_num)
        have k4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have k5 := Real.exp_one_lt_d9
        have k6 := Real.exp_pos (1 / 2)
        nlinarith
      exact k1.trans (by gcongr)
    have h11 : (1 + 2 * d) ^ 2 ≤ 1156 * Real.exp (1 / 8 * d) := by
      have := pow_le_fx (θ := 1 / 8) (by norm_num) hd 1
      norm_num at this
      norm_num
      nlinarith
    have hE : Real.exp (1 / 4 * d) = Real.exp (1 / 8 * d) * Real.exp (1 / 8 * d) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE0 := Real.exp_pos (1 / 8 * d)
    unfold wG
    calc _ ≤ (2 * (((s i).rest : ℝ) / M - z) ^ 2 + 2 * (1156 * Real.exp (1 / 8 * d))) *
          (2 * Real.exp (1 / 8 * d)) := by
          refine mul_le_mul (h7.trans (by linarith)) h10 (fx_pos _ _ _).le (by positivity)
      _ ≤ _ := by rw [hE]; nlinarith [mul_pos hE0 hE0]
  simp only [ite_self, one_mul]
  exact out.sum_le' e key

/-- One update of the weighted square. -/
lemma TT_wG (hn : 2 * (Fintype.card ι + 3) ≤ n) (hnM : n ≤ M) (out : Way) (i : ι) (z : ℝ) {u v : ι} {e : Bool}
    {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (hw : Wf s) :
    TT 1 1 true out u v e (wG i z) A s ≤ (1 - 1 / n) * wG i z A s +
      (Kwg (Fintype.card ι) / n * (((s i).rest : ℝ) / M - z) ^ 2 + 50000 * Fintype.card ι / n * fx (1 / 4) A s) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set q := (((s i).rest : ℝ) / M - z) ^ 2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  refine (TT_le (κ0 := 1) (κ1 := 1)
    (w := fun j => q * Real.exp (1 / 8 * (DD A s - cj A j)))
    (x := 32 * (q * fx (1 / 8) A s) + 50000 * fx (1 / 4) A s) ?_ (fun a => wG_hop hn hnM out i z h hw a)).trans ?_
  · intro j hj
    unfold wG fx
    rw [one_mul, DD_fresh hj]
  · rw [← mul_sum]
    have h1 := sum_free_exp (θ := 1 / 8) (by norm_num) (by norm_num) A s
    have h2 := mul_le_mul_of_nonneg_left h1 hq0
    have h6 : ((slots n s).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_slots_le s
    have h7 : (1 : ℝ) ≤ (slots n s).card := by
      have : 0 < (slots n s).card := card_pos.2 ⟨_, mem_slots.2 ⟨i, rfl⟩⟩
      exact_mod_cast this
    have hD := DD_nonneg A s
    have h8 := exp_top (x := fx (1 / 8) A s) (t := 1 / 8 * DD A s) (ρ := 32 * Fintype.card ι - 1) (by positivity) rfl
      (by linarith)
    have hx := fx_pos (1 / 8) A s
    have hx4 := fx_pos (1 / 4) A s
    have e1 : Real.exp (1 / 8 * DD A s) = fx (1 / 8) A s := rfl
    rw [e1] at h2
    rw [sub_add_cancel] at h8
    change _ ≤ Kwg (Fintype.card ι) at h8
    set r : ℝ := (Fintype.card ι : ℝ)
    set K := Kwg (Fintype.card ι)
    set x := fx (1 / 8) A s
    set y := fx (1 / 4) A s
    set k : ℝ := ((slots n s).card : ℝ)
    have e2 : (1 - 1 / (n : ℝ)) * wG i z A s + (K / n * q + 50000 * r / n * y) =
        ((n - 1) * (q * x) + K * q + 50000 * r * y) / n := by
      have : wG i z A s = q * x := rfl
      rw [this]; field_simp; ring
    rw [e2]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    have h10 := mul_le_mul_of_nonneg_left h8 hq0
    have h11 : 0 ≤ q * x := by positivity
    have h12 := mul_le_mul_of_nonneg_right h6 h11
    have h13 := mul_le_mul_of_nonneg_right h7 h11
    have h14 := mul_le_mul_of_nonneg_right h6 hx4.le
    nlinarith

/-- Many updates of the weighted square, from a bound for the square itself. -/
lemma wG_iter (hn : 2 * (Fintype.card ι + 3) ≤ n) (hnM : n ≤ M) (out : Way) (i : ι) (z : ℝ)
    {u v : ι} {e : Bool} {A : Fin n → Finset (Fin M)} {s : ι → Walker} (h : Ok A s) (hw : Wf s)
    {X : ℝ} (w : ℕ) (hX : ∀ k ≤ w,
      (itr (fun o => TT 1 1 true o u v e) out k fun _ s => (((s i).rest : ℝ) / M - z) ^ 2) A s ≤ X) :
    (itr (fun o => TT 1 1 true o u v e) out w (wG i z)) A s ≤ wG i z A s + (Kwg (Fintype.card ι) * X +
      50000 * Fintype.card ι * (fx (1 / 4) A s + Kq (Fintype.card ι))) := by
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hcl := cl_ok (M := M) hn3 true out u v e
  have hKw : 0 ≤ Kwg (Fintype.card ι) := by unfold Kwg; positivity
  have hKq := Kq_ge (Fintype.card ι)
  have hX0 : 0 ≤ X := le_trans (sq_nonneg _) (hX 0 (Nat.zero_le _))
  have hy1 := fx_pos (1 / 4) A s
  have hW0 : 0 ≤ wG i z A s := mul_nonneg (sq_nonneg _) (fx_pos _ _ _).le
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Kwg (Fintype.card ι) * X +
      50000 * Fintype.card ι * (fx (1 / 4) A s + Kq (Fintype.card ι)) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  rw [← hY]
  have key : ∀ k ≤ w, (itr (fun o => TT 1 1 true o u v e) out k (wG i z)) A s ≤ wG i z A s + Y := by
    intro k
    induction k with
    | zero => intro _; simp only [itr_zero]; linarith
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rw [itr_last (fun o => TT 1 1 true o u v e)]
      have h2 := TT_iter_class (κ0 := 1) (κ1 := 1) (by omega) zero_le_one zero_le_one hcl k
        (fun A s h => TT_wG hn hnM (out.at k) i z (u := u) (v := v) (e := e) h.1 h.2) A s ⟨h, hw⟩
      refine h2.trans ?_
      rw [TT_iter_add, TT_iter_add, TT_iter_mul, TT_iter_mul, TT_iter_mul]
      have h3 := hX k (by omega)
      have h4 := TT_iter_exp hn3 (tr := true) out u v e (θ := 1 / 4) (by norm_num) (by norm_num) k
        h hw
      change (itr (fun o => TT 1 1 true o u v e) out k (fx (1 / 4))) A s ≤ (1 - 1 / (n : ℝ)) ^ k * fx (1 / 4) A s + _ at h4
      obtain ⟨h7, h8⟩ := one_sub_inv' n
      have h5 : (1 - 1 / (n : ℝ)) ^ k * fx (1 / 4) A s ≤ fx (1 / 4) A s := by
        have := pow_le_one₀ h7 h8 (n := k)
        nlinarith
      set X' := (itr (fun o => TT 1 1 true o u v e) out k fun _ s => (((s i).rest : ℝ) / M - z) ^ 2) A s
      set Z := (itr (fun o => TT 1 1 true o u v e) out k (fx (1 / 4))) A s
      have h6 : Kwg (Fintype.card ι) * X' + 50000 * Fintype.card ι * Z ≤ Y := by
        have k2 := mul_le_mul_of_nonneg_left h3 hKw
        have k3 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add_left h5 _))
          (by positivity : (0 : ℝ) ≤ 50000 * Fintype.card ι)
        rw [hY]; linarith
      have h9 := mul_le_mul_of_nonneg_left h1 h7
      have h10 : Kwg (Fintype.card ι) / n * X' + 50000 * Fintype.card ι / n * Z ≤ Y / n := by
        rw [show Kwg (Fintype.card ι) / n * X' + 50000 * Fintype.card ι / n * Z =
          (Kwg (Fintype.card ι) * X' + 50000 * Fintype.card ι * Z) / n by ring]
        gcongr
      have h11 : (1 - 1 / (n : ℝ)) * (wG i z A s + Y) + Y / n =
        (1 - 1 / (n : ℝ)) * wG i z A s + Y := by ring
      have h12 : (1 - 1 / (n : ℝ)) * wG i z A s ≤ 1 * wG i z A s := by gcongr
      linarith
  exact key w le_rfl

end Coin
