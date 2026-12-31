import conjectures.robot_wall_lower_bound.Top2

/-! The randomness of one level satisfies the inequality that the induction step needs. -/

namespace WallLower

open Finset

noncomputable section

variable {T N : ℕ} [NeZero N] {m m' M : ℕ}

lemma ext0_lt (x : Fin T → ZMod N) {j : ℕ} (h : j < T) : ext0 x j = x ⟨j, h⟩ := by
  unfold ext0; rw [dif_pos h]

/-- both walks stay within distance `m'` of 0, most of the time -/
lemma tail_le {k : ℕ} (hT : T = 2 ^ k) (hm : 0 < m) (hN : m ≤ N) (hm' : 0 < m') (t : Fin T) :
    Ex m m' (fun θ : Tht T N => if m' < nm (YY θ t + 1) then 1 else 0)
      ≤ (72 * (k + 1) * m + 1) / m' := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hm'r : (0 : ℝ) < m' := by exact_mod_cast hm'
  have h1 : Ex m m' (fun θ : Tht T N => (nm (mwalk (ext0 fun i => θ.2.1 (.inl i)) t) : ℝ))
      ≤ (1 + (k - (0 : ℕ) : ℝ)) * (36 * m) := by
    refine mwalk_mean (W := ww m m') (fun θ => ww_nonneg _ _ θ)
      (fun θ => ext0 fun i => θ.2.1 (.inl i)) (by positivity) (fun j hj => ?_) t 0 (Nat.zero_le _)
      (by simp) (hT ▸ t.2)
    have hj' : j < T := hT ▸ hj
    simp_rw [ext0_lt _ hj']
    have := Ex_noise (T := T) (N := N) (m := m) (m' := m') (.inl ⟨j, hj'⟩) (fun _ v => (nm v : ℝ))
      (fun _ _ _ _ _ _ => rfl)
    unfold Ex at this
    refine this.le.trans ?_
    have h2 := Ex_const (T := T) (N := N) (m := m) (m' := m') (∑ v : ZMod N, pw (m : ℝ) v * nm v)
    unfold Ex at h2
    exact h2.le.trans (mean_nm hm hN)
  have h2 : Ex m m' (fun θ : Tht T N => (nm (wr θ.2.2.1 t) : ℝ))
      ≤ (1 + (k - (0 : ℕ) : ℝ)) * (36 * m) := by
    refine mwalk_mean (W := ww m m') (fun θ => ww_nonneg _ _ θ)
      (fun θ => ext0 θ.2.2.1) (by positivity) (fun j hj => ?_) (T - 1 - t) 0 (Nat.zero_le _)
      (by simp) (by have := t.2; omega)
    have hj' : j < T := hT ▸ hj
    simp_rw [ext0_lt _ hj']
    have := Ex_noise' (T := T) (N := N) (m := m) (m' := m') ⟨j, hj'⟩ (fun v => (nm v : ℝ))
    unfold Ex at this
    exact this.le.trans (mean_nm hm hN)
  have h3 : Ex m m' (fun θ : Tht T N => if m' < nm (YY θ t + 1) then 1 else 0)
      ≤ Ex m m' (fun θ : Tht T N => 1 / m' * ((nm (mwalk (ext0 fun i => θ.2.1 (.inl i)) t) : ℝ)
        + (nm (wr θ.2.2.1 t) + 1))) := by
    refine Ex_mono fun θ => ?_
    have h4 : nm (YY θ t + 1) ≤ nm (mwalk (ext0 fun i => θ.2.1 (.inl i)) t)
        + (nm (wr θ.2.2.1 t) + 1) := by
      have h5 := nm_add (YY θ t) 1
      have h6 := nm_add (mwalk (ext0 fun i => θ.2.1 (.inl i)) t) (wr θ.2.2.1 t)
      have h7 := nm_cast (N := N) 1
      rw [Nat.cast_one] at h7
      unfold YY at h5 ⊢
      omega
    have h4' : (nm (YY θ t + 1) : ℝ) ≤ nm (mwalk (ext0 fun i => θ.2.1 (.inl i)) t)
        + (nm (wr θ.2.2.1 t) + 1) := by exact_mod_cast h4
    split_ifs with h
    · have h' : (m' : ℝ) ≤ nm (YY θ t + 1) := by exact_mod_cast h.le
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm'r]; linarith
    · positivity
  refine h3.trans ?_
  rw [Ex_mul, Ex_add, Ex_add, Ex_const, one_div, ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ hm'r.le
  push_cast at h1 h2
  linarith

lemma Ex_inner (F : Tht T N → ℝ) : Ex m m' F = ∑ x', ∑ d,
    wt (fun _ => pw (m : ℝ)) x' * wt quarter d * ∑ b, ∑ x, wt (PP m m') x / 2 * F (b, x, x', d) := by
  rw [Ex_eq]
  have e1 : ∀ b : Bool, ∑ x, ∑ x', ∑ r, 1 / 2 * wt (PP m m') x * wt (fun _ => pw (m : ℝ)) x' *
      wt quarter r * F (b, x, x', r) = ∑ x', ∑ r, ∑ x, 1 / 2 * wt (PP m m') x *
        wt (fun _ => pw (m : ℝ)) x' * wt quarter r * F (b, x, x', r) := by
    intro b; rw [sum_comm]; exact sum_congr rfl fun x' _ => sum_comm
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- the information lemma, on average -/
lemma Ex_info {k : ℕ} (hT : T = 2 ^ k) (hm : 0 < m) (hN : m ≤ N) (hmm : m ≤ m') (hN' : m' ≤ N)
    (r : Rob T Bool) (t : Fin T) :
    1 / 4 - 3 / 2 * (24 / (m : ℝ) ^ 2 * (1 + k * Ex m m' (fun θ : Tht T N => (chg (r.sd (onn M θ)) : ℝ))
        + Ex m m' (fun θ : Tht T N => (opn (r.op (onn M θ)) : ℝ))))
      ≤ Ex m m' (fun θ : Tht T N => if r.sd (onn M θ) t = θ.1 then 1 else 0) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : ∀ (c : Ix T), ∀ d ∈ ({0, 1, -1, 1 + 1, -(1 + 1)} : Set (ZMod N)),
      ∑ v, PP m m' c v * (Real.log (PP m m' c v) - Real.log (PP m m' c (v + d))) ≤ 24 / (m : ℝ) ^ 2 := by
    intro c d hd
    have h1 := nm_cast (N := N) 1
    rw [Nat.cast_one] at h1
    have h2 : nm d ≤ 2 := by
      have h3 := nm_add (N := N) 1 1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [nm_zero]; omega
      · omega
      · rw [nm_neg]; omega
      · omega
      · rw [nm_neg]; omega
    cases c with
    | inl _ => exact pw_kl hm hN d h2
    | inr _ =>
      refine (pw_kl (by omega) hN' d h2).trans ?_
      have : (m : ℝ) ≤ m' := by exact_mod_cast hmm
      gcongr
  have e1 : 1 / 4 - 3 / 2 * (24 / (m : ℝ) ^ 2 * (1 + k * Ex m m' (fun θ : Tht T N =>
      (chg (r.sd (onn M θ)) : ℝ)) + Ex m m' (fun θ : Tht T N => (opn (r.op (onn M θ)) : ℝ))))
      = Ex m m' (fun θ : Tht T N => 1 / 4 + (-(3 / 2 * (24 / (m : ℝ) ^ 2))) *
        (1 + (k * chg (r.sd (onn M θ)) + opn (r.op (onn M θ))))) := by
    rw [Ex_add, Ex_mul, Ex_add, Ex_add, Ex_mul, Ex_const, Ex_const]; ring
  rw [e1, Ex_inner, Ex_inner]
  refine sum_le_sum fun x' _ => sum_le_sum fun d _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (wt_nonneg (fun _ v => (pw_pos _ v).le) _)
    (wt_nonneg (fun _ _ => by norm_num [quarter]) _))
  have h1 := info_bound (H := fun t σ g => die M (d (t, σ)) g) (r := r) (w := wr x') k hT
    (PP_pos m m') (PP_sum m m') hK (by positivity) t
  refine le_trans (le_of_eq ?_) h1
  have h2 : ∑ _b : Bool, ∑ x, wt (PP (T := T) (N := N) m m') x / 2 = 1 := by
    simp_rw [← sum_div, sum_wt (PP_sum (T := T) (N := N) m m')]
    simp
  have e2 : ∀ b x, wt (PP m m') x / 2 * (1 / 4 + (-(3 / 2 * (24 / (m : ℝ) ^ 2))) *
      (1 + (k * chg (r.sd (onn M ((b, x, x', d) : Tht T N))) + opn (r.op (onn M ((b, x, x', d) : Tht T N))))))
      = 1 / 4 * (wt (PP m m') x / 2) - 3 / 2 * (wt (PP m m') x / 2 * (24 / (m : ℝ) ^ 2 *
        (1 + k * chg (r.sd (onn M ((b, x, x', d) : Tht T N)))
          + opn (r.op (onn M ((b, x, x', d) : Tht T N)))))) := by
    intro b x; ring
  simp_rw [e2, sum_sub_distrib, ← mul_sum]
  rw [h2, mul_one]
  rfl

end

end WallLower
