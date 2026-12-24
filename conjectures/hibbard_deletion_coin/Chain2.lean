import conjectures.hibbard_deletion_coin.Chain

/-! The square of the way of `V`: the bound. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The variance of the expected number of contacts to come. -/
lemma vr_occ (hn : 3 ≤ n) (out : Way) (r : ℕ) {θ : ℝ} {e : Bool}
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (_ : PC 0 1 e A s) :
    vr out e (occ out.sw e r (fx θ)) A s ≤
      TT 1 1 true out 0 1 e (fun A s => occ out.sw e r (fx θ) A s ^ 2) A s -
        occ out e (r + 1) (fx θ) A s ^ 2 +
        2 * TT 0 1 true out 0 1 e (fx θ) A s * occ out e (r + 1) (fx θ) A s := by
  have e2 : occ out e (r + 1) (fx θ) A s = TT 0 1 true out 0 1 e (fx θ) A s +
      TT 1 1 true out 0 1 e (occ out.sw e r (fx θ)) A s := by rw [occ_succ]
  unfold vr
  have e3 : TT 1 1 true out 0 1 e (occ out.sw e r (fx θ)) A s =
    occ out e (r + 1) (fx θ) A s - TT 0 1 true out 0 1 e (fx θ) A s := by linarith
  rw [e3]
  nlinarith [sq_nonneg (TT 0 1 true out 0 1 e (fx θ) A s)]

lemma fx_two (θ : ℝ) (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) :
    fx θ A s ^ 2 = fx (2 * θ) A s := by
  have := fx_pow θ 2 A s
  exact_mod_cast this

/-- What is known before a contact is known after it. -/
lemma fx_TC (hn : 3 ≤ n) (out : Way) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {e : Bool}
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    fx θ A s * TT 0 1 true out 0 1 e (fx θ) A s ≤
      Real.exp 3 * TT 0 1 true out 0 1 e (fx (2 * θ)) A s := by
  rw [← TT_mul, ← TT_mul]
  refine TC_mono (by omega) h.ok fun a b A3 zp zm zv hl _ => ?_
  have h2 := DD_le_after h.ok true out 0 1 a e b zp zm zv hl
  unfold fx
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith

/-- The sum of what is known along the way. -/
noncomputable def sfx (out : Way) (e : Bool) (θ : ℝ) (r : ℕ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : ℝ :=
  ∑ k ∈ range r, (itr (fun o => TT 1 1 true o 0 1 e) out k (fx θ)) A s / n

lemma sfx_succ (out : Way) (e : Bool) (θ : ℝ) (r : ℕ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : sfx out e θ (r + 1) A s =
      fx θ A s / n + TT 1 1 true out 0 1 e (sfx out.sw e θ r) A s := by
  have h1 : sfx (n := n) (M := M) out.sw e θ r = fun A s => ∑ k ∈ range r,
      (fun A s => 1 / (n : ℝ) * (itr (fun o => TT 1 1 true o 0 1 e) out.sw k (fx θ)) A s) A s := by
    funext A s; unfold sfx; exact sum_congr rfl fun k _ => by ring
  rw [h1, TT_sum]
  unfold sfx
  rw [sum_range_succ', add_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [TT_mul, itr_succ]; ring

/-- The sum of the variances is bounded by the number of contacts. -/
lemma RR_le (hn : 16 ≤ n) (hnM : n ≤ M) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) (out : Way)
    {a B : ℝ} (w : ℕ) {e : Bool}
    (hW : ∀ o : Way, o.out = out.out → ∀ r ≤ w, ∀ (A : Fin n → Finset (Fin M))
      (s : Fin 2 → Walker), PC 0 1 e A s → occ o e r (fx θ) A s ≤ B + fx θ A s) :
    ∀ r ≤ w, ∀ (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker), PC 0 1 e A s →
      RR out e θ a r A s ≤ 4 * Cvr θ * sfx out e θ r A s + (8 * a ^ 2 * B * occ out e r (fx θ) A s +
        (8 * a ^ 2 * Real.exp 3 * occ out e r (fx (2 * θ)) A s +
          -(4 * a ^ 2) * occ out e r (fx θ) A s ^ 2)) := by
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have hcl := cl_pc (M := M) hn3 out (u := (0 : Fin 2)) (v := 1) (by decide) e
  intro r
  induction r generalizing out with
  | zero => intro _ A s _; simp [RR, RA, sfx, occ]
  | succ r ih =>
    intro hr A s h
    have h2 := TT_class (κ0 := 1) (κ1 := 1) (by omega) zero_le_one zero_le_one hcl
      (fun A s h => ih out.sw hW hcl (by omega) A s h) h
    rw [TT_add, TT_add, TT_add, TT_mul, TT_mul, TT_mul, TT_mul] at h2
    have h3 := vr_add_le hn3 out (XX out.sw r) (occ out.sw e r (fx θ)) a h
    have h4 := vr_add_le hn3 out (XX out.sw r) (occ out.sw e r (fx θ)) (-a) h
    have h5 := vr_XX hn hnM out out.sw r h0 h1 h
    have h6 := vr_occ hn3 out r (θ := θ) h
    have h7 := hW out rfl (r + 1) hr A s h
    have h8 := fx_TC hn3 out h0.le (by linarith) h
    have hg : 0 ≤ TT 0 1 true out 0 1 e (fx θ) A s :=
      TT_nonneg (by omega) le_rfl zero_le_one hcl (fun A s _ => (fx_pos θ A s).le) h
    have e1 : ∀ θ, occ out e (r + 1) (fx θ) A s = TT 0 1 true out 0 1 e (fx θ) A s +
      TT 1 1 true out 0 1 e (occ out.sw e r (fx θ)) A s := fun θ => by rw [occ_succ]
    have e2 : RR out e θ a (r + 1) A s = TT 1 1 true out 0 1 e (RR out.sw e θ a r) A s +
      (vr out e (YY out.sw e θ a r) A s + vr out e (YY out.sw e θ (-a) r) A s) := rfl
    rw [e2, sfx_succ, mul_add, e1 (2 * θ)]
    change vr out e (YY out.sw e θ a r) A s ≤ _ at h3
    change vr out e (YY out.sw e θ (-a) r) A s ≤ _ at h4
    have h9 : TT 0 1 true out 0 1 e (fx θ) A s * occ out e (r + 1) (fx θ) A s ≤
        TT 0 1 true out 0 1 e (fx θ) A s * B +
          Real.exp 3 * TT 0 1 true out 0 1 e (fx (2 * θ)) A s := by
      have := mul_le_mul_of_nonneg_left h7 hg
      linarith
    have ha : 0 ≤ a ^ 2 := sq_nonneg a
    have h10 := mul_le_mul_of_nonneg_left h9 ha
    have h11 := mul_le_mul_of_nonneg_left h6 ha
    have h12 : a ^ 2 * B * occ out e (r + 1) (fx θ) A s = a ^ 2 * B * TT 0 1 true out 0 1 e (fx θ) A s +
      a ^ 2 * B * TT 1 1 true out 0 1 e (occ out.sw e r (fx θ)) A s := by rw [e1 θ]; ring
    have h13 : 4 * Cvr θ * (fx θ A s / n) = 4 * (Cvr θ * fx θ A s / n) := by ring
    rw [h13]
    have h14 : (-a) ^ 2 = a ^ 2 := by ring
    rw [h14] at h4
    generalize Real.exp 3 = E3 at *
    generalize TT 0 1 true out 0 1 e (fx θ) A s = g at *
    generalize TT 0 1 true out 0 1 e (fx (2 * θ)) A s = g2 at *
    generalize occ out e (r + 1) (fx θ) A s = W at *
    generalize vr out e (YY out.sw e θ a r) A s = v1 at *
    generalize vr out e (YY out.sw e θ (-a) r) A s = v2 at *
    generalize vr out e (XX out.sw r) A s = v3 at *
    generalize vr out e (occ out.sw e r (fx θ)) A s = v4 at *
    generalize TT 1 1 true out 0 1 e (RR out.sw e θ a r) A s = R1 at *
    generalize a ^ 2 = α at *
    nlinarith

end Coin
