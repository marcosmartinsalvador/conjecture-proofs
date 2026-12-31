import conjectures.robot_wall_lower_bound.Top1

/-! What the randomness of one level gives against every robot. -/

namespace WallLower

open Finset

noncomputable section

variable {T N : ℕ} [NeZero N] {m m' M : ℕ}

/-- the first opening of a slot does not depend on the small copies of that slot, and the second
opening does not depend on the second small copy -/
lemma rob_indep (r : Rob T Bool) {β β' : Fin T → Bool → Bool} {t : Fin T} {σ : Bool}
    (h : ∀ t' σ', (t', σ') ≠ (t, σ) → β t' σ' = β' t' σ') :
    r.sd β t = r.sd β' t ∧ (r.sd β t = (!σ) → r.op β t = r.op β' t) := by
  have h1 : r.sd β t = r.sd β' t := r.causal _ _ t fun t' ht' => funext fun σ' =>
    h t' σ' fun h2 => ht'.ne (Prod.mk.inj h2).1
  refine ⟨h1, fun h2 => ?_⟩
  have key : ∀ β β' : Fin T → Bool → Bool, (∀ t' σ', (t', σ') ≠ (t, σ) → β t' σ' = β' t' σ') →
      r.sd β t = (!σ) → r.op β t = false → r.op β' t = false := by
    intro β β' h h2 h3
    have := (r.view β β' (fun t' => h _ _ fun h4 => ?_) (fun t' ht' => h _ _ fun h4 => ?_)).2
    · rw [this]; exact h3
    · obtain ⟨rfl, h5⟩ := Prod.mk.inj h4
      rw [h2] at h5; cases σ <;> simp at h5
    · obtain ⟨rfl, h5⟩ := Prod.mk.inj h4
      rw [h3] at ht'; simp at ht'
  cases h3 : r.op β t with
  | false => exact (key β β' h h2 h3).symm
  | true =>
    cases h4 : r.op β' t with
    | true => rfl
    | false =>
      have := key β' β (fun t' σ' h5 => (h t' σ' h5).symm) (h1 ▸ h2) h4
      rw [h3] at this; simp at this

lemma onn_upd_die (b : Bool) (x : Ix T → ZMod N) (x' : Fin T → ZMod N) (r : Fin T × Bool → Fin 4)
    (B B' : Fin T × Bool) (v : Fin 4) (h : B' ≠ B) :
    onn M ((b, x, x', Function.update r B v) : Tht T N) B'.1 B'.2 = onn M (b, x, x', r) B'.1 B'.2 := by
  unfold onn; dsimp only; rw [Function.update_of_ne h]

lemma onn_upd_noise (b : Bool) (x : Ix T → ZMod N) (x' : Fin T → ZMod N) (r : Fin T × Bool → Fin 4)
    (B B' : Fin T × Bool) (v : ZMod N) (h : B' ≠ B) :
    onn M ((b, Function.update x (.inr B) v, x', r) : Tht T N) B'.1 B'.2
      = onn M (b, x, x', r) B'.1 B'.2 := by
  unfold onn lev; dsimp only
  rw [Function.update_of_ne (by simpa using h)]
  simp

lemma sd_die (r : Rob T Bool) (t : Fin T) (b : Bool) (x : Ix T → ZMod N) (x' : Fin T → ZMod N)
    (d : Fin T × Bool → Fin 4) (σ : Bool) (v : Fin 4) :
    r.sd (onn M ((b, x, x', Function.update d (t, σ) v) : Tht T N)) t
      = r.sd (onn M (b, x, x', d)) t :=
  (rob_indep r (σ := σ) fun t' σ' h => onn_upd_die b x x' d (t, σ) (t', σ') v h).1

lemma sd_noise (r : Rob T Bool) (t : Fin T) (b : Bool) (x : Ix T → ZMod N) (x' : Fin T → ZMod N)
    (d : Fin T × Bool → Fin 4) (σ : Bool) (v : ZMod N) :
    r.sd (onn M ((b, Function.update x (.inr (t, σ)) v, x', d) : Tht T N)) t
      = r.sd (onn M (b, x, x', d)) t :=
  (rob_indep r (σ := σ) fun t' σ' h => onn_upd_noise b x x' d (t, σ) (t', σ') v h).1

/-- a second opening finds a small copy with chance at least 1/4 -/
lemma Ex_op (r : Rob T Bool) (t : Fin T) :
    1 / 4 * Ex m m' (fun θ : Tht T N => if r.op (onn M θ) t = true then 1 else 0)
      ≤ Ex m m' (fun θ : Tht T N => if r.op (onn M θ) t = true then
          b2r (onn M θ t (!r.sd (onn M θ) t)) else 0) := by
  have e2 : ∀ θ : Tht T N, (if r.op (onn M θ) t = true then b2r (onn M θ t (!r.sd (onn M θ) t)) else 0)
      = ∑ σ, if r.sd (onn M θ) t = (!σ) ∧ r.op (onn M θ) t = true then b2r (onn M θ t σ) else 0 := by
    intro θ
    rw [Fintype.sum_bool]
    cases r.sd (onn M θ) t <;> cases r.op (onn M θ) t <;> simp
  have e3 : ∀ θ : Tht T N, (if r.op (onn M θ) t = true then (1 : ℝ) else 0)
      = ∑ σ, if r.sd (onn M θ) t = (!σ) ∧ r.op (onn M θ) t = true then 1 else 0 := by
    intro θ
    rw [Fintype.sum_bool]
    cases r.sd (onn M θ) t <;> cases r.op (onn M θ) t <;> simp
  simp_rw [e2, e3]
  rw [Ex_sum, Ex_sum, mul_sum]
  refine sum_le_sum fun σ _ => ?_
  have h3 := Ex_die (m := m) (m' := m') (t, σ) (fun (θ : Tht T N) v =>
    if r.sd (onn M θ) t = (!σ) ∧ r.op (onn M θ) t = true then
      b2r (die M v (lev (wr θ.2.2.1) θ.1 θ.2.1 t σ)) else 0)
    (fun b x x' d v u => by
      dsimp only
      have h1 := rob_indep r (σ := σ) (t := t)
        fun t' σ' h => onn_upd_die (M := M) b x x' d (t, σ) (t', σ') v h
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨h4, h5⟩; exact ⟨h1.1 ▸ h4, h1.2 h4 ▸ h5⟩
      · rintro ⟨h4, h5⟩
        have h6 := h1.1.trans h4
        exact ⟨h6, (h1.2 h6).trans h5⟩)
  refine le_trans ?_ h3.ge
  rw [← Ex_mul]
  refine Ex_mono fun θ => ?_
  by_cases h : r.sd (onn M θ) t = (!σ) ∧ r.op (onn M θ) t = true
  · simp only [if_pos h]
    rw [die_sum]
    split_ifs <;> norm_num
  · simp [if_neg h]

/-- the average number of small copies on the good side -/
def AA (T N : ℕ) [NeZero N] (M m m' : ℕ) : ℝ :=
  ∑ t : Fin T, Ex m m' (fun θ : Tht T N => 1 / 4 + 1 / 2 * GG M m' (YY θ t))

lemma AA_good : Ex m m' (fun θ : Tht T N => ∑ t, b2r (onn M θ t (!θ.1))) = AA T N M m m' := by
  rw [Ex_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Ex_on M t (fun θ => !θ.1) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)]
  congr 1; funext θ
  simp

lemma AA_ge : (T : ℝ) / 4 ≤ AA T N M m m' := by
  have : ∀ t : Fin T, (1 : ℝ) / 4 ≤ Ex m m' (fun θ : Tht T N => 1 / 4 + 1 / 2 * GG M m' (YY θ t)) := by
    intro t
    refine (Ex_const (T := T) (N := N) (m := m) (m' := m') (1 / 4)).ge.trans ?_
    exact Ex_mono fun θ => by have := GG_nonneg M (m' : ℝ) (YY θ t); linarith
  have h := sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin T))) => this t
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold AA; linarith

lemma AA_le : AA T N M m m' ≤ 3 * T / 4 := by
  have : ∀ t : Fin T, Ex m m' (fun θ : Tht T N => 1 / 4 + 1 / 2 * GG M m' (YY θ t)) ≤ 3 / 4 := by
    intro t
    refine le_trans ?_ (Ex_const (T := T) (N := N) (m := m) (m' := m') (3 / 4)).le
    exact Ex_mono fun θ => by have := GG_le_one M (m' : ℝ) (YY θ t); linarith
  have h := sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin T))) => this t
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold AA; linarith

/-- average distance of a walk from 0 -/
lemma mwalk_mean {X : Type*} [Fintype X] {W : X → ℝ} (hW : ∀ x, 0 ≤ W x) (y : X → ℕ → ZMod N)
    {k : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (hy : ∀ j < 2 ^ k, ∑ x, W x * nm (y x j) ≤ μ) (t : ℕ) :
    ∀ j ≤ k, 2 ^ j ∣ t → t < 2 ^ k → ∑ x, W x * nm (mwalk (y x) t) ≤ (1 + (k - j : ℝ)) * μ := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro j hj hdvd ht
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
    by_cases h0 : t = 0
    · subst h0
      simp_rw [mwalk_zero]
      refine (hy 0 ht).trans ?_
      nlinarith
    · have hpos := Nat.pos_of_ne_zero h0
      set v := multiplicity 2 t with hv
      have h1 : 2 ^ v ∣ t := pow_val_dvd t
      have h2 : v < k := by
        by_contra h
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.1 h)
        have h9 := pow_val_le hpos
        rw [← hv] at h9; omega
      have h3 : 2 ^ (v + 1) ∣ rho t := by
        obtain ⟨a, ha⟩ := h1
        have h4 : ¬ 2 ∣ a := by
          rintro ⟨c, rfl⟩
          have h5 : 2 ^ (v + 1) ∣ t := ⟨c, by rw [ha, pow_succ]; ring⟩
          have h6 : FiniteMultiplicity 2 t := Nat.finiteMultiplicity_iff.2 ⟨by norm_num, hpos⟩
          have := h6.pow_dvd_iff_le_multiplicity.1 h5
          omega
        have h5 : a % 2 = 1 := by omega
        refine ⟨a / 2, ?_⟩
        unfold rho
        rw [← hv]
        have h6 : a = 2 * (a / 2) + 1 := by omega
        have h7 : t = 2 ^ v * (2 * (a / 2) + 1) := by rw [← h6]; exact ha
        rw [h7, pow_succ, Nat.mul_add, mul_one, Nat.add_sub_cancel, mul_assoc]
      have h4 := ih (rho t) (rho_lt hpos) (v + 1) (by omega) h3 ((rho_lt hpos).trans ht)
      have h5 : j ≤ v := by
        have h6 : FiniteMultiplicity 2 t := Nat.finiteMultiplicity_iff.2 ⟨by norm_num, hpos⟩
        exact h6.pow_dvd_iff_le_multiplicity.1 hdvd
      have h5' : (j : ℝ) ≤ v := by exact_mod_cast h5
      have h6 : ∑ x, W x * (nm (mwalk (y x) t) : ℝ)
          ≤ ∑ x, W x * (nm (mwalk (y x) (rho t)) : ℝ) + ∑ x, W x * (nm (y x t) : ℝ) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun x _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hW x)
        rw [mwalk_pos _ h0]
        exact_mod_cast nm_add _ _
      have h7 := hy t ht
      push_cast at h4
      nlinarith

end

end WallLower
