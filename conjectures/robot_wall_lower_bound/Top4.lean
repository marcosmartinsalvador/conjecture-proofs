import conjectures.robot_wall_lower_bound.Top3

/-! The law of one level, and its inequality for robots from the left and from the right. -/

namespace WallLower

open Finset

noncomputable section

variable {T N : ℕ} [NeZero N] {m m' M : ℕ}

/-- on average the robot finds more small copies than there are on the good side -/
lemma Ex_first {k : ℕ} (hT : T = 2 ^ k) (hN : N = 2 * M) (hm : 24 ≤ m)
    (hmm : 8000 * (k + 1) * m ≤ m') (hM : 4 * m' ≤ M) (r : Rob T Bool) :
    AA T N M m m' + T / ZZ N m' / 80 - 4 * (T * k / ZZ N m' / (m : ℝ) ^ 2) *
        Ex m m' (fun θ : Tht T N => (chg (r.sd (onn M θ)) : ℝ))
      - 4 * (T / ZZ N m' / (m : ℝ) ^ 2) * Ex m m' (fun θ : Tht T N => (opn (r.op (onn M θ)) : ℝ))
      ≤ Ex m m' (fun θ : Tht T N => ∑ t, b2r (onn M θ t (r.sd (onn M θ) t))) := by
  have hm0 : 0 < m := by omega
  have hmr : (24 : ℝ) ≤ m := by exact_mod_cast hm
  have hle : m ≤ m' := by nlinarith
  have hm'0 : 0 < m' := by omega
  have hm'r : (0 : ℝ) < m' := by exact_mod_cast hm'0
  have hZ := ZZ_pos (N := N) (m' : ℝ)
  set e := Ex m m' (fun θ : Tht T N => (chg (r.sd (onn M θ)) : ℝ)) with he
  set o := Ex m m' (fun θ : Tht T N => (opn (r.op (onn M θ)) : ℝ)) with ho
  have key : ∀ t : Fin T, Ex m m' (fun θ : Tht T N => 1 / 4 + 1 / 2 * GG M m' (YY θ t))
      + 1 / 2 / ZZ N m' * (1 / 40 - 3 / 10 * (24 / (m : ℝ) ^ 2) * (k * e + o))
      ≤ Ex m m' (fun θ : Tht T N => b2r (onn M θ t (r.sd (onn M θ) t))) := by
    intro t
    rw [Ex_on M t (fun θ => r.sd (onn M θ) t) (fun b x x' d σ v => sd_die r t b x x' d σ v)
      (fun b x x' d σ v => sd_noise r t b x x' d σ v)]
    have h1 : Ex m m' (fun θ : Tht T N => 1 / 4 + 1 / 2 * GG M m' (YY θ t)
        + (1 / 10 / ZZ N m' * (if r.sd (onn M θ) t = θ.1 then 1 else 0)
          + -(3 / 5 / ZZ N m') * (if m' < nm (YY θ t + 1) then 1 else 0)))
        ≤ Ex m m' (fun θ : Tht T N => 1 / 4 + 1 / 2 * GG M m' (YY θ t +
          if r.sd (onn M θ) t = θ.1 then 1 else 0)) := by
      refine Ex_mono fun θ => ?_
      by_cases h : r.sd (onn M θ) t = θ.1
      · simp only [if_pos h]
        have h2 := GG_gain (N := N) hN hm'0 hM (YY θ t)
        have e1 : 1 / 10 / ZZ N m' = 1 / 2 * (1 / 5 / ZZ N m') := by ring
        have e2 : 3 / 5 / ZZ N m' = 1 / 2 * (6 / 5 / ZZ N m') := by ring
        rw [e1, e2]
        split_ifs at h2 ⊢ <;> linarith
      · simp only [if_neg h, add_zero, mul_zero, zero_add]
        have : 0 ≤ 3 / 5 / ZZ N m' := by positivity
        split_ifs <;> linarith
    refine le_trans ?_ h1
    rw [Ex_add (fun θ : Tht T N => 1 / 4 + 1 / 2 * GG M m' (YY θ t))]
    rw [Ex_add (fun θ : Tht T N => 1 / 10 / ZZ N m' * (if r.sd (onn M θ) t = θ.1 then 1 else 0)),
      Ex_mul (1 / 10 / ZZ N m'), Ex_mul (-(3 / 5 / ZZ N m'))]
    have h2 := Ex_info (N := N) (M := M) hT hm0 (by omega) hle (by omega) r t
    have h3 := tail_le (T := T) (N := N) (m := m) (m' := m') hT hm0 (by omega) hm'0 t
    have h4 : (72 * (k + 1) * m + 1) / (m' : ℝ) ≤ 1 / 96 := by
      have h5 : (8000 : ℝ) * (k + 1) * m ≤ m' := by exact_mod_cast hmm
      rw [div_le_div_iff₀ hm'r (by norm_num)]
      have h6 : (1 : ℝ) ≤ (k + 1) * m := by
        have : (0 : ℝ) ≤ k := by positivity
        nlinarith
      nlinarith
    have h5 : 24 / (m : ℝ) ^ 2 ≤ 1 / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    set I := Ex m m' (fun θ : Tht T N => if r.sd (onn M θ) t = θ.1 then (1 : ℝ) else 0)
    set τ := Ex m m' (fun θ : Tht T N => if m' < nm (YY θ t + 1) then (1 : ℝ) else 0)
    have h6 : 1 / 10 / ZZ N m' * I + -(3 / 5 / ZZ N m') * τ
        = 1 / 2 / ZZ N m' * (1 / 5 * I - 6 / 5 * τ) := by ring
    rw [h6]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h7 : τ ≤ 1 / 96 := h3.trans h4
    nlinarith
  rw [Ex_sum]
  have h8 := sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin T))) => key t
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h8
  refine le_trans (le_of_le_of_eq ?_ rfl) h8
  have he0 : 0 ≤ e := by
    rw [he, ← Ex_const (T := T) (N := N) (m := m) (m' := m') 0]; exact Ex_mono fun θ => by positivity
  have ho0 : 0 ≤ o := by
    rw [ho, ← Ex_const (T := T) (N := N) (m := m) (m' := m') 0]; exact Ex_mono fun θ => by positivity
  have e3 : (T : ℝ) * (1 / 2 / ZZ N m' * (1 / 40 - 3 / 10 * (24 / (m : ℝ) ^ 2) * (k * e + o)))
      = T / ZZ N m' / 80 - 36 / 10 * (T * k / ZZ N m' / (m : ℝ) ^ 2) * e
        - 36 / 10 * (T / ZZ N m' / (m : ℝ) ^ 2) * o := by
    ring
  rw [e3]
  have h9 : 0 ≤ (T * k / ZZ N m' / (m : ℝ) ^ 2) * e := by positivity
  have h10 : 0 ≤ (T / ZZ N m' / (m : ℝ) ^ 2) * o := by positivity
  unfold AA
  linarith

/-- exchange the two walks and read everything from the other end -/
def Rv (θ : Tht T N) : Tht T N :=
  (θ.1, fun c => match c with
    | .inl t => θ.2.2.1 t
    | .inr (t, σ) => θ.2.1 (.inr (Fin.rev t, σ)),
    fun t => θ.2.1 (.inl t), fun B => θ.2.2.2 (Fin.rev B.1, B.2))

lemma Rv_Rv : Function.Involutive (Rv : Tht T N → Tht T N) := by
  rintro ⟨b, x, x', r⟩
  unfold Rv
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · funext c
    rcases c with t | ⟨t, σ⟩
    · rfl
    · simp
  · funext B; simp

lemma ww_Rv (θ : Tht T N) : ww m m' (Rv θ) = ww m m' θ := by
  obtain ⟨b, x, x', r⟩ := θ
  unfold ww Rv
  have e1 : wt (quarter (T := T)) (fun B => r (Fin.rev B.1, B.2)) = wt quarter r := by
    unfold wt quarter; simp
  have e2 : ∀ y : Ix T → ZMod N, wt (PP m m') y
      = wt (fun _ => pw (m : ℝ)) (fun t => y (.inl t)) * ∏ B : Fin T × Bool, pw (m' : ℝ) (y (.inr B)) := by
    intro y; unfold wt; rw [Fintype.prod_sum_type]; rfl
  dsimp only
  rw [e1, e2, e2 x]
  have e3 : ∏ B : Fin T × Bool, pw (m' : ℝ) (x (.inr (Fin.rev B.1, B.2)))
      = ∏ B : Fin T × Bool, pw (m' : ℝ) (x (.inr B)) :=
    Equiv.prod_comp (Equiv.prodCongr Fin.revPerm (Equiv.refl Bool))
      fun B : Fin T × Bool => pw (m' : ℝ) (x (.inr B))
  dsimp only
  rw [e3]; ring

lemma onn_Rv (θ : Tht T N) (t : Fin T) (σ : Bool) : onn M (Rv θ) t σ = onn M θ (Fin.rev t) σ := by
  obtain ⟨b, x, x', r⟩ := θ
  unfold onn lev wr Rv
  dsimp only
  congr 2
  have h1 : T - 1 - (Fin.rev t : ℕ) = t := by rw [Fin.val_rev]; have := t.2; omega
  have h2 : (Fin.rev t : ℕ) = T - 1 - t := by rw [Fin.val_rev]; omega
  rw [h1, h2]
  exact congrArg₂ (· + ·) (add_comm _ _) rfl

lemma Ex_Rv (F : Tht T N → ℝ) : Ex m m' (fun θ => F (Rv θ)) = Ex m m' F := by
  unfold Ex
  rw [← Equiv.sum_comp (Rv_Rv (T := T) (N := N)).toPerm]
  exact sum_congr rfl fun θ _ => by
    simp only [Function.Involutive.coe_toPerm]
    rw [ww_Rv, Rv_Rv θ]

variable (T N) in
/-- the randomness of one level -/
def LL (M m m' : ℕ) : TopLaw T where
  Θ := Tht T N
  w := ww m m'
  w_nonneg := ww_nonneg m m'
  w_sum := by have := Ex_one (T := T) (N := N) (m := m) (m' := m'); unfold Ex at this; simpa using this
  on := onn M
  surj β := ⟨(false, 0, 0, fun B => if β B.1 B.2 = true then 1 else 0), by
    funext t σ
    unfold onn die
    dsimp only
    by_cases h : β t σ = true
    · simp [h]
    · simp [h]⟩

/-- **The inequality for one level.** -/
theorem top_ineq {k : ℕ} (hT : T = 2 ^ k) (hk : 1 ≤ k) (hN : N = 2 * M) (hm : 24 ≤ m)
    (hmm : 8000 * (k + 1) * m ≤ m') (hM : 4 * m' ≤ M)
    (hq : 16 * (T * k) ≤ ZZ N m' * (m : ℝ) ^ 2) {R R' D M₁ : ℝ} (hR : 0 ≤ R)
    (hD : 2 * M₁ + R ≤ D / 2) (hR' : R' + D / 2 ≤ R * (AA T N M m m' + T / ZZ N m' / 80)) :
    TopIneq (LL T N M m m') R R' D M₁ := by
  have hZ := ZZ_pos (N := N) (m' : ℝ)
  have hmr : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have main : ∀ r : Rob T Bool, R' + D / 2 ≤ Ex m m' (fun θ : Tht T N =>
      R * cntOn (onn M θ) (r.sd (onn M θ)) (r.op (onn M θ))
        + (D / 2 - 2 * M₁) * chg (r.sd (onn M θ))) := by
    intro r
    have h1 := Ex_first (N := N) (M := M) hT hN hm hmm hM r
    have h2 : 1 / 4 * Ex m m' (fun θ : Tht T N => (opn (r.op (onn M θ)) : ℝ))
        ≤ Ex m m' (fun θ : Tht T N => ∑ t, if r.op (onn M θ) t = true then
          b2r (onn M θ t (!r.sd (onn M θ) t)) else 0) := by
      have e1 : ∀ θ : Tht T N, (opn (r.op (onn M θ)) : ℝ)
          = ∑ t, if r.op (onn M θ) t = true then (1 : ℝ) else 0 := by
        intro θ; unfold opn; simp
      simp_rw [e1]
      rw [Ex_sum, Ex_sum, mul_sum]
      exact sum_le_sum fun t _ => Ex_op r t
    have e2 : Ex m m' (fun θ : Tht T N => R * cntOn (onn M θ) (r.sd (onn M θ)) (r.op (onn M θ))
        + (D / 2 - 2 * M₁) * chg (r.sd (onn M θ)))
        = R * (Ex m m' (fun θ : Tht T N => ∑ t, b2r (onn M θ t (r.sd (onn M θ) t)))
          + Ex m m' (fun θ : Tht T N => ∑ t, if r.op (onn M θ) t = true then
          b2r (onn M θ t (!r.sd (onn M θ) t)) else 0))
          + (D / 2 - 2 * M₁) * Ex m m' (fun θ : Tht T N => (chg (r.sd (onn M θ)) : ℝ)) := by
      rw [← Ex_add, ← Ex_mul, ← Ex_mul, ← Ex_add]
      congr 1; funext θ
      unfold cntOn; rw [sum_add_distrib]
    rw [e2]
    set e := Ex m m' (fun θ : Tht T N => (chg (r.sd (onn M θ)) : ℝ)) with he
    set o := Ex m m' (fun θ : Tht T N => (opn (r.op (onn M θ)) : ℝ)) with ho
    have he0 : 0 ≤ e := by
      rw [he, ← Ex_const (T := T) (N := N) (m := m) (m' := m') 0]
      exact Ex_mono fun θ => by positivity
    have ho0 : 0 ≤ o := by
      rw [ho, ← Ex_const (T := T) (N := N) (m := m) (m' := m') 0]
      exact Ex_mono fun θ => by positivity
    have h3 : T * k / ZZ N m' / (m : ℝ) ^ 2 ≤ 1 / 16 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h4 : T / ZZ N m' / (m : ℝ) ^ 2 ≤ 1 / 16 := by
      refine le_trans ?_ h3
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : (T : ℝ) ≤ T * k := le_mul_of_one_le_right (by positivity) hk'
      gcongr
    have h5 := mul_le_mul_of_nonneg_right h3 he0
    have h6 := mul_le_mul_of_nonneg_right h4 ho0
    have h7 : AA T N M m m' + T / ZZ N m' / 80 - 1 / 4 * e
        ≤ Ex m m' (fun θ : Tht T N => ∑ t, b2r (onn M θ t (r.sd (onn M θ) t)))
          + Ex m m' (fun θ : Tht T N => ∑ t, if r.op (onn M θ) t = true then
          b2r (onn M θ t (!r.sd (onn M θ) t)) else 0) := by
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hR
    have h9 : R * e ≤ (D / 2 - 2 * M₁) * e := mul_le_mul_of_nonneg_right (by linarith) he0
    have h10 : 0 ≤ R * e := mul_nonneg hR he0
    nlinarith
  intro ι hι r
  rcases hι with rfl | rfl
  · exact main r
  · have h1 := main r
    rw [← Ex_Rv] at h1
    have e : ∀ θ : Tht T N, onn M (Rv θ) = fun t => onn M θ (Fin.revPerm t) := by
      intro θ; funext t σ; rw [onn_Rv]; rfl
    simp_rw [e] at h1
    exact h1

end

end WallLower
