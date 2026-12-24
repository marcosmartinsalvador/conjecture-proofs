import conjectures.hibbard_deletion_coin.Chance

/-! Three walkers: the weighted square of the way of one of them. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The square of the way of walker `a`, seen from `r`. -/
noncomputable def way (a : Fin 3) (r : ℝ) (s : Fin 3 → Walker) : ℝ := ((s a).rest / M - r) ^ 2

lemma way_nonneg (a : Fin 3) (r : ℝ) (s : Fin 3 → Walker) : 0 ≤ way (M := M) a r s :=
  sq_nonneg _

lemma DD_comp_le {κ : Type*} [Fintype κ] (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker)
    (g : κ → Fin 3) : DD A (s ∘ g) ≤ DD A s + 3 := by
  refine (D_le_add (slots n s) _ A).trans ?_
  have := card_slots_le (n := n) s
  simp only [Fintype.card_fin] at this
  have h3 : ((slots n s).card : ℝ) ≤ 3 := by exact_mod_cast this
  unfold DD; linarith

lemma ex_add_three (d : ℝ) : ex (d + 3) ≤ 2 * ex d := by
  unfold ex
  have h1 : 1 / 8 * (d + 3) = 1 / 8 * d + 3 / 8 := by ring
  rw [h1, Real.exp_add, mul_comm]
  have h2 : Real.exp (3 / 8) ≤ 2 := by
    have h3 := Real.add_one_le_exp (-(3 / 8 : ℝ))
    have h4 : Real.exp (3 / 8) * Real.exp (-(3 / 8)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h5 := Real.exp_pos (3 / 8)
    nlinarith
  have := Real.exp_pos (1 / 8 * d)
  nlinarith

lemma Cs_nonneg : 0 ≤ Cs := by
  have h4 : 0 ≤ Cv := by unfold Cv; have := K3_ge (r := 1) (κ := 1) zero_le_one; positivity
  have h5 := Kr_ge 1
  unfold Cs; linarith

lemma stop_way (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (w : ℕ) (a : Fin 3)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s) :
    E out w (fun _ s' => way (M := M) a ((s a).rest / M) s') A s ≤
      2 * Cs * (w / n + ex (DD A s)) := by
  have h1 := stop hn hnM out w (h.comp fun _ : Unit => a) (fun _ hl => hw a hl)
  rw [← E_comp out w _ (fun _ : Unit => a) A s] at h1
  have h2 := ex_mono (DD_comp_le A s fun _ : Unit => a)
  have h3 := ex_add_three (DD A s)
  have h4 := Cs_nonneg
  have h5 : (0 : ℝ) ≤ w / n := by positivity
  have h6 : Cs * (w / n + ex (DD A (s ∘ fun _ : Unit => a))) ≤
      Cs * (2 * (w / n + ex (DD A s))) := by
    gcongr; linarith
  refine le_trans ?_ (h6.trans (le_of_eq (by ring)))
  exact h1

/-- The weighted square of the way. -/
noncomputable def wT (a : Fin 3) (r : ℝ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : ℝ :=
  way (M := M) a r s * ex (DD A s)

lemma way_hop {s : Fin 3 → Walker} (hw : Wf s) (out : ℤ → Bool) (a i : Fin 3) (r : ℝ) (b : Bool)
    {z : ℕ} {t : ℝ} (ht : 0 ≤ t) (hz : (z : ℝ) / M ≤ 1 + 2 * t) :
    way (M := M) a r (mv out (slot n (s i).loc) (sg b * z) s) ≤
      2 * way (M := M) a r s + 8 * (1 + t) ^ 2 := by
  unfold way
  have h10 : (0 : ℝ) ≤ z / M := by positivity
  set r' := (((mv out (slot n (s i).loc) (sg b * z) s) a).rest : ℝ) / M with hr'
  by_cases hl2 : (s a).live = true ∧ slot n (s a).loc = slot n (s i).loc
  · obtain ⟨hl2, hl3⟩ := hl2
    have e : r' = (s a).rest / M + sg b * (z / M) := by
      rw [hr', hw a hl2]
      simp only [mv, hl3, ite_true, Walker.go, hl2]
      push_cast; ring
    have h13 : ((z : ℝ) / M) ^ 2 ≤ (2 * (1 + t)) ^ 2 := by gcongr; linarith
    have h14 := sg_sq b
    have h16 : ((sg b : ℝ) * (z / M)) ^ 2 = (z / M : ℝ) ^ 2 := by
      rw [mul_pow, h14, one_mul]
    rw [e]
    have h17 := sq_nonneg (((s a).rest / M - r) - (sg b : ℝ) * (z / M))
    nlinarith
  · have e : r' = (s a).rest / M := by
      rw [hr']
      by_cases hl3 : slot n (s a).loc = slot n (s i).loc
      · have : (s a).live = false := by
          by_contra hc; exact hl2 ⟨by simpa using hc, hl3⟩
        simp [mv, Walker.go, this, hl3]
      · simp [mv, hl3]
    rw [e]
    nlinarith [sq_nonneg ((s a).rest / M - r), sq_nonneg (1 + t)]

lemma T_wT (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (a : Fin 3) (r : ℝ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s) :
    T out (wT a r) A s ≤ (1 - 1 / n) * wT a r A s +
      (K3 3 2 * way (M := M) a r s + 6144 * Real.exp (1 / 4 * DD A s)) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h2 := T_le_exp (B := wT a r) (θ := 1 / 8) (θ' := 1 / 4)
    (a := 0) (C := way (M := M) a r s) (κ := 2) (C' := 1024) (by omega) out
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h (way_nonneg _ _ _) (by norm_num)
    (by norm_num) (fun j hj => by
      unfold wT ex
      rw [DD_fresh hj, zero_add])
    (fun i b A' z hl => by
      have h6 := DD_hop h out hl
      have h7 := hop_len hnM (by simp only [Fintype.card_fin]; omega) hl
      unfold wT
      set t := D (insert (slot n ((s i).loc + sg b * z)) (slots n s)) A' with ht
      have ht0 : 0 ≤ t := D_nonneg _ _
      have h8 := ex_mono h6
      have h9 := sq_le_ex ht0
      have h11 : Real.exp (1 / 4 * t) = ex t * ex t := by
        unfold ex; rw [← Real.exp_add]; ring_nf
      have h12 := ex_pos t
      have h13 := way_hop (n := n) (M := M) hw out a i r b ht0 h7
      have h14 := way_nonneg (M := M) a r s
      change _ ≤ 0 + 2 * way (M := M) a r s * ex t + 1024 * Real.exp (1 / 4 * t)
      rw [h11]
      calc way (M := M) a r (mv out (slot n (s i).loc) (sg b * z) s) *
            ex (DD (update A' (slot n (s i).loc) univ)
              (mv out (slot n (s i).loc) (sg b * z) s))
          ≤ (2 * way (M := M) a r s + 8 * (128 * ex t)) * ex t :=
            mul_le_mul (by linarith) h8 (ex_pos _).le (by positivity)
        _ = _ := by ring)
  refine h2.trans (le_of_eq ?_)
  unfold wT ex
  simp only [Fintype.card_fin]
  push_cast
  field_simp
  ring

/-- The constant of the weighted bound. -/
noncomputable def Cw3 : ℝ := K3 3 2 * (2 * Cs) + 6144 * (1 + Kr 3)

lemma Cw3_pos : 0 < Cw3 := by
  have h1 := Cs_nonneg
  have h2 := K3_ge (r := 3) (κ := 2) (by norm_num)
  have h3 := Kr_ge 3
  unfold Cw3; positivity

lemma one_sub_inv (n : ℕ) [NeZero n] : (0 : ℝ) ≤ 1 - 1 / n ∧ 1 - 1 / (n : ℝ) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  refine ⟨by rw [sub_nonneg, div_le_one hn0]; exact hn1, ?_⟩
  have : (0 : ℝ) ≤ 1 / n := by positivity
  linarith

/-- The weighted square of the way after `k` updates. -/
lemma weighted3 (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (m : ℕ) (a : Fin 3)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s) :
    ((T out)^[m] (wT a ((s a).rest / M))) A s ≤
      Cw3 * (m / n + Real.exp (1 / 4 * DD A s)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set r : ℝ := (s a).rest / M with hr
  have hD := DD_nonneg A s
  have hCs := Cs_nonneg
  have h5 := Kr_ge 3
  have hK3 := K3_ge (r := 3) (κ := 2) (by norm_num)
  have hE1 : 1 ≤ Real.exp (1 / 4 * DD A s) := Real.one_le_exp (by positivity)
  have hE2 : ex (DD A s) ≤ Real.exp (1 / 4 * DD A s) := by unfold ex; gcongr; norm_num
  have key : ∀ k ≤ m, ((T out)^[k] (wT a r)) A s ≤
      Cw3 * (m / n + Real.exp (1 / 4 * DD A s)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : wT a r A s = 0 := by unfold wT way; rw [← hr]; ring
      simp only [iterate_zero, id, this]
      have := Cw3_pos; positivity
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rw [iterate_succ_apply]
      have h2 := T_iter_mono (B := T out (wT a r)) (B' := fun A s =>
        (fun A s => (1 - 1 / (n : ℝ)) * wT a r A s) A s +
        (fun A s => (fun A s => K3 3 2 / n * (fun _ s => way (M := M) a r s) A s) A s +
          (fun A s => 6144 / n * (fun A s => Real.exp (1 / 4 * DD A s)) A s) A s) A s)
        (by omega) out k (fun A s h hw => (T_wT hn hnM out a r h hw).trans (le_of_eq (by ring)))
        A s h hw
      refine h2.trans ?_
      rw [T_iter_add, T_iter_add, T_iter_mul, T_iter_mul, T_iter_mul]
      have h6 := T_iter_eq_E (n := n) (M := M) (by omega) out k
        (fun s : Fin 3 → Walker => way (M := M) a r s) A s h
      have h7 := stop_way hn hnM out k a h hw
      rw [← hr, ← h6] at h7
      have h8 := T_iter_exp (θ := 1 / 4) (by omega) out (by norm_num) (by norm_num) k h hw
      simp only [Fintype.card_fin] at h8
      have hkm : (k : ℝ) / n ≤ m / n := by gcongr; omega
      set X := ((T out)^[k] fun _ s => way (M := M) a r s) A s
      set Y := ((T out)^[k] fun A s => Real.exp (1 / 4 * DD A s)) A s
      set W := ((T out)^[k] (wT a r)) A s
      set u := (m : ℝ) / n
      set e := Real.exp (1 / 4 * DD A s)
      have hu : 0 ≤ u := by positivity
      have h9 : X ≤ 2 * Cs * (u + e) := h7.trans (by gcongr)
      have h10 : K3 3 2 * X + 6144 * Y ≤ Cw3 * (u + e) := by
        unfold Cw3
        have h11 := mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ K3 3 2)
        have h12 : Kr 3 ≤ Kr 3 * (u + e) := by
          have : 1 ≤ u + e := by linarith
          nlinarith
        nlinarith
      have h13 := (one_sub_inv n).1
      have h14 := mul_le_mul_of_nonneg_left h1 h13
      have h15 : K3 3 2 / n * X + 6144 / n * Y = (K3 3 2 * X + 6144 * Y) / n := by ring
      have h16 : (K3 3 2 * X + 6144 * Y) / n ≤ Cw3 * (u + e) / n := by gcongr
      have h17 : (1 - 1 / (n : ℝ)) * (Cw3 * (u + e)) + Cw3 * (u + e) / n = Cw3 * (u + e) := by
        ring
      change (1 - 1 / (n : ℝ)) * W + (K3 3 2 / n * X + 6144 / n * Y) ≤ _
      linarith
  exact key m le_rfl

/-- What is known is forgotten at a steady rate. -/
lemma T_iter_exp_decay (hn : 2 ≤ n) {ι : Type*} [Fintype ι] (out : ℤ → Bool) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (k : ℕ) :
    ∀ (A : Fin n → Finset (Fin M)) (s : ι → Walker), Ok A s → Wf s →
    ((T out)^[k] fun A s => Real.exp (θ * DD A s)) A s ≤
      (1 - 1 / (n : ℝ)) ^ k * Real.exp (θ * DD A s) + Kr (Fintype.card ι) := by
  have hK := Kr_ge (Fintype.card ι)
  set K := Kr (Fintype.card ι)
  obtain ⟨hq0, hq1⟩ := one_sub_inv n
  have key : ∀ (A : Fin n → Finset (Fin M)) (s : ι → Walker), Ok A s → Wf s →
      ((T out)^[k] fun A s => Real.exp (θ * DD A s)) A s ≤
      (1 - 1 / (n : ℝ)) ^ k * Real.exp (θ * DD A s) + K * (1 - (1 - 1 / (n : ℝ)) ^ k) := by
    induction k with
    | zero => intro A s _ _; simp
    | succ k ih =>
      intro A s h hw
      rw [iterate_succ_apply']
      refine (T_mono_succ (B' := fun A s => (fun A s => (1 - 1 / (n : ℝ)) ^ k *
        (fun A s => Real.exp (θ * DD A s)) A s) A s +
        (fun _ _ => K * (1 - (1 - 1 / (n : ℝ)) ^ k)) A s) hn out h
        (fun j hj => ih _ _ (h.fresh fun hh => hj (mem_slots.2 hh)) hw)
        fun a b A' z hl => ih _ _ (h.hop out hl) (hw.mv out _ _)).trans ?_
      rw [T_add, T_const, T_mul]
      have h3 := mul_le_mul_of_nonneg_left (T_exp hn out h0 h1 h) (pow_nonneg hq0 k)
      refine (add_le_add_left h3 _).trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  intro A s h hw
  refine (key A s h hw).trans ?_
  have h5 := pow_nonneg hq0 k
  nlinarith

end Coin
