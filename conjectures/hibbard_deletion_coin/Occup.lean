import conjectures.hibbard_deletion_coin.Alive2

/-! The number of contacts in `w` updates is at most of order `√(w/n + 1)`. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The expected sum of `B` over the contacts in `w` updates. -/
noncomputable def occ (out : ℤ → Bool) (e : Bool) (w : ℕ)
    (B : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : ℝ :=
  ∑ k ∈ range w, ((TT 1 1 true out 0 1 e)^[k] (TT 0 1 true out 0 1 e B)) A s

lemma TT_sum {κ : Type*} (s' : Finset κ) (κ0 κ1 : ℝ) (tr : Bool) (out : ℤ → Bool) (u v : Fin 2)
    (e : Bool) (B : κ → (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) :
    TT κ0 κ1 tr out u v e (fun A s => ∑ k ∈ s', B k A s) =
      fun A s => ∑ k ∈ s', TT κ0 κ1 tr out u v e (B k) A s := by
  classical
  induction s' using Finset.induction_on with
  | empty =>
    funext A s
    simp only [sum_empty]
    have := TT_mul κ0 κ1 tr out u v e 0 (fun _ _ => (0 : ℝ)) A s
    simpa using this
  | insert a t ha ih =>
    funext A s
    simp only [sum_insert ha]
    rw [TT_add, ih]

lemma occ_succ (out : ℤ → Bool) (e : Bool) (w : ℕ)
    (B : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) :
    occ out e (w + 1) B = fun A s => TT 0 1 true out 0 1 e B A s +
      TT 1 1 true out 0 1 e (occ out e w B) A s := by
  funext A s
  have h1 : occ out e w B = fun A s => ∑ k ∈ range w,
      ((TT 1 1 true out 0 1 e)^[k] (TT 0 1 true out 0 1 e B)) A s := rfl
  rw [h1, TT_sum]
  unfold occ
  rw [sum_range_succ', add_comm]
  simp only [iterate_succ_apply', iterate_zero_apply]

lemma occ_add (out : ℤ → Bool) (e : Bool) (w : ℕ)
    (B B' : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) :
    occ out e w (fun A s => B A s + B' A s) A s = occ out e w B A s + occ out e w B' A s := by
  unfold occ
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h1 : TT 0 1 true out 0 1 e (fun A s => B A s + B' A s) =
      fun A s => TT 0 1 true out 0 1 e B A s + TT 0 1 true out 0 1 e B' A s := by
    funext A s; rw [TT_add]
  rw [h1, TT_iter_add]

lemma occ_mul (out : ℤ → Bool) (e : Bool) (w : ℕ) (r : ℝ)
    (B : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) :
    occ out e w (fun A s => r * B A s) A s = r * occ out e w B A s := by
  unfold occ
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h1 : TT 0 1 true out 0 1 e (fun A s => r * B A s) =
      fun A s => r * TT 0 1 true out 0 1 e B A s := by
    funext A s; rw [TT_mul]
  rw [h1, TT_iter_mul]

lemma occ_nonneg (hn : 3 ≤ n) (out : ℤ → Bool) {e : Bool} (w : ℕ)
    {B : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ} (hB : ∀ A s, PC 0 1 e A s → 0 ≤ B A s)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    0 ≤ occ out e w B A s := by
  have hcl := cl_pc (M := M) hn out (u := (0 : Fin 2)) (v := 1) (by decide) e
  exact sum_nonneg fun k _ => TT_iter_nonneg (by omega) zero_le_one zero_le_one hcl
    (fun A s h => TT_nonneg (by omega) le_rfl zero_le_one hcl hB h) k A s h

lemma fc_add (out : ℤ → Bool) (e : Bool) (w : ℕ)
    (B B' : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) :
    fc out e w (fun A s => B A s + B' A s) A s = fc out e w B A s + fc out e w B' A s := by
  unfold fc
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h1 : TT 0 1 true out 0 1 e (fun A s => B A s + B' A s) =
      fun A s => TT 0 1 true out 0 1 e B A s + TT 0 1 true out 0 1 e B' A s := by
    funext A s; rw [TT_add]
  rw [h1, TT_iter_add]

lemma fc_mul (out : ℤ → Bool) (e : Bool) (w : ℕ) (r : ℝ)
    (B : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) :
    fc out e w (fun A s => r * B A s) A s = r * fc out e w B A s := by
  unfold fc
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h1 : TT 0 1 true out 0 1 e (fun A s => r * B A s) =
      fun A s => r * TT 0 1 true out 0 1 e B A s := by
    funext A s; rw [TT_mul]
  rw [h1, TT_iter_mul]

/-- The chance of a contact. -/
lemma fc_one (out : ℤ → Bool) (e : Bool) (w : ℕ) (A : Fin n → Finset (Fin M))
    (s : Fin 2 → Walker) : fc out e w (fun _ _ => 1) A s = 1 - rho out e w A s := by
  unfold fc rho
  have h1 : TT 0 1 true out 0 1 e (fun (_ : Fin n → Finset (Fin M)) (_ : Fin 2 → Walker) => 1) =
      fun A s => 1 + -1 * TT 1 0 true out 0 1 e (fun _ _ => 1) A s := by
    funext A s
    have h2 := TT_const (n := n) (M := M) 1 true out (0 : Fin 2) 1 e A s
    rw [TT_split] at h2; linarith
  have h2 : ∀ k, ((TT 1 0 true out 0 1 e)^[k]
      (TT 0 1 true out 0 1 e (fun (_ : Fin n → Finset (Fin M)) (_ : Fin 2 → Walker) => 1))) A s =
      ((TT 1 0 true out 0 1 e)^[k] fun _ _ => 1) A s -
        ((TT 1 0 true out 0 1 e)^[k + 1] fun _ _ => 1) A s := by
    intro k
    rw [h1, TT_iter_add, TT_iter_mul, iterate_succ_apply]
    ring
  simp only [h2]
  rw [sum_range_sub']
  rfl

/-- After a contact the two walkers are near. -/
lemma after_contact (hn : 10 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) {e : Bool}
    {A A3 : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s) {a : Fin 2} {b : Bool}
    {zp zm zv : ℕ} (hl : L3 (s a).loc (s 1).loc e A A3 zp zm zv)
    (hc : isC 0 1 e (slot n (s a).loc) b zp zm s) :
    gq M e (stt true out 0 1 e (slot n (s a).loc) b zp zm zv s) ≤
      3 + 6 * DD (update A3 (slot n (s a).loc) univ)
        (stt true out 0 1 e (slot n (s a).loc) b zp zm zv s) := by
  have hM := M_pos' (M := M)
  have h1 := h.gap (by decide) true out b hl
  obtain ⟨h2, h3, h4⟩ := hl.len (s := s) hnM (by simp; omega)
  have h5 := (DD_stt (A3 := A3) h.ok true out 0 1 a e b zp zm zv).1
  have h6 : sg e * ((stt true out 0 1 e (slot n (s a).loc) b zp zm zv s 1).loc -
      (stt true out 0 1 e (slot n (s a).loc) b zp zm zv s 0).loc) ≤ zp + zm + zv := by
    exact h1.2.2.2.2 hc
  have h7 : gq M e (stt true out 0 1 e (slot n (s a).loc) b zp zm zv s) ≤
      (zp : ℝ) / M + zm / M + zv / M := by
    unfold gq
    rw [← add_div, ← add_div]
    gcongr
    exact_mod_cast h6
  linarith

/-- **Decomposition at the first contact.** -/
lemma occ_le_fc (hn : 10 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) {e : Bool}
    {B H : (Fin n → Finset (Fin M)) → (Fin 2 → Walker) → ℝ} (w : ℕ)
    (hH : ∀ r < w, ∀ A s, PC 0 1 e A s → gq M e s ≤ 3 + 6 * DD A s → occ out e r B A s ≤ H A s) :
    ∀ r ≤ w, ∀ A s, PC 0 1 e A s → occ out e r B A s ≤ fc out e r (fun A s => B A s + H A s) A s := by
  have hn3 : 3 ≤ n := by omega
  have hcl := cl_pc (M := M) hn3 out (u := (0 : Fin 2)) (v := 1) (by decide) e
  intro r
  induction r with
  | zero => intro _ A s _; simp [occ, fc]
  | succ r ih =>
    intro hr A s h
    rw [occ_succ, fc_succ]
    simp only []
    rw [TT_split 1 1, TT_add 0 1]
    have h1 : TT 0 1 true out 0 1 e (occ out e r B) A s ≤ TT 0 1 true out 0 1 e H A s :=
      TC_mono (by omega) h.ok fun a b A3 zp zm zv hl hc =>
        hH r (by omega) _ _ (hcl.hop h a b _ _ _ _ hl) (after_contact hn hnM out h hl hc)
    have h2 : TT 1 0 true out 0 1 e (occ out e r B) A s ≤
        TT 1 0 true out 0 1 e (fc out e r fun A s => B A s + H A s) A s :=
      TT_class (by omega) zero_le_one le_rfl hcl (fun A s h => ih (by omega) A s h) h
    linarith

/-- **The number of contacts.** -/
theorem contacts {θ : ℝ} (h0 : 0 < θ) (h1 : 17 * θ ≤ 1 / 2) :
    ∃ N : ℕ, ∃ C : ℝ, 4 * L0 + 4 ≤ N ∧ 1 ≤ C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], N ≤ n → n ≤ M →
      ∀ (out : ℤ → Bool) (e : Bool) (w : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker),
        PC 0 1 e A s → occ out e w (fx θ) A s ≤ C * tt n w + fx θ A s := by
  obtain ⟨C, hC1, hfc⟩ := first_contact h0 h1
  obtain ⟨N, c, hN0, hc0, hc1, hal⟩ := alive_all
  have hC0 : 0 < C := by linarith
  set q := θ / (28 * C) with hq
  have hq0 : 0 < q := by positivity
  set C3 := 4 * C * (4 * q + 1 / (4 * q)) with hC3
  have hC30 : 0 < C3 := by positivity
  set B := C3 * Real.exp (4 * (C3 / θ)) / c with hB
  have hB0 : 0 < B := by positivity
  refine ⟨N, 4 * C + B, hN0, by linarith, ?_⟩
  intro n M _ _ hN hnM out e
  have hn := hN0.trans hN
  have hL0 : 10 ^ 7 = L0 := rfl
  have hn3 : 3 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  -- one step, from the bound after a contact
  have step : ∀ w, (∀ r < w, ∀ A s, PC (n := n) (M := M) 0 1 e A s → gq M e s ≤ 3 + 6 * DD A s →
      occ out e r (fx θ) A s ≤ B * tt n w + 3 * fx θ A s) → ∀ A s, PC (n := n) (M := M) 0 1 e A s →
      occ out e w (fx θ) A s ≤ 4 * fc out e w (fx θ) A s + B * tt n w * (1 - rho out e w A s) := by
    intro w hw A s h
    have h2 := occ_le_fc hn10 hnM out w hw w le_rfl A s h
    have h3 : (fun (A : Fin n → Finset (Fin M)) (s : Fin 2 → Walker) =>
        fx θ A s + (B * tt n w + 3 * fx θ A s)) =
        fun A s => 4 * fx θ A s + (B * tt n w) * 1 := by funext A s; ring
    rw [h3, fc_add, fc_mul, fc_mul, fc_one] at h2
    exact h2
  have near : ∀ w, ∀ A s, PC (n := n) (M := M) 0 1 e A s → gq M e s ≤ 3 + 6 * DD A s →
      occ out e w (fx θ) A s ≤ B * tt n w + 3 * fx θ A s := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro A s h hg
      have h2 := step w (fun r hr A s h hg => (ih r hr A s h hg).trans (by
        have := tt_mono n hr.le
        have := mul_le_mul_of_nonneg_left this hB0.le
        linarith)) A s h
      have h3 := (hfc n M hn hnM out e w A s h).1
      have hD := DD_nonneg A s
      have ht := tt_pos n w
      have hrho := hal n M hN hnM out e w A s h
      have h4 : √(gq M e s + 1 + DD A s) ≤ q * (4 + 7 * DD A s) + 1 / (4 * q) := by
        have h5 : √(gq M e s + 1 + DD A s) ≤ √(4 + 7 * DD A s) := Real.sqrt_le_sqrt (by linarith)
        have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 4 + 7 * DD A s by linarith)
        set y := √(4 + 7 * DD A s) with hy
        have h7 : q * y ^ 2 + 1 / (4 * q) - y = q * (y - 1 / (2 * q)) ^ 2 := by field_simp; ring
        have h8 : 0 ≤ q * (y - 1 / (2 * q)) ^ 2 := by positivity
        rw [← h6]; linarith
      have hf : 1 + θ * DD A s ≤ fx θ A s := by
        unfold fx; linarith [Real.add_one_le_exp (θ * DD A s)]
      have h5 : 4 * (C * √(gq M e s + 1 + DD A s)) ≤ fx θ A s + C3 := by
        calc 4 * (C * √(gq M e s + 1 + DD A s))
            ≤ 4 * (C * (q * (4 + 7 * DD A s) + 1 / (4 * q))) := by gcongr
          _ = 28 * C * q * DD A s + C3 := by rw [hC3]; ring
          _ = θ * DD A s + C3 := by rw [hq]; congr 1; field_simp
          _ ≤ _ := by linarith
      have h6 : C3 ≤ fx θ A s + B * tt n w * rho out e w A s := by
        have h7 : B * c * Real.exp (-(4 * DD A s)) ≤ B * tt n w * rho out e w A s := by
          rw [div_le_iff₀ ht] at hrho
          have := mul_le_mul_of_nonneg_left hrho hB0.le
          linarith
        by_cases hK : C3 / θ ≤ DD A s
        · have h8 : C3 ≤ θ * DD A s := by rwa [div_le_iff₀' h0] at hK
          have h9 : 0 ≤ B * c * Real.exp (-(4 * DD A s)) := by positivity
          linarith
        · push Not at hK
          have h8 : C3 ≤ B * c * Real.exp (-(4 * DD A s)) := by
            have h9 : B * c = C3 * Real.exp (4 * (C3 / θ)) := by rw [hB]; field_simp
            rw [h9, mul_assoc, ← Real.exp_add]
            have : 1 ≤ Real.exp (4 * (C3 / θ) + -(4 * DD A s)) := Real.one_le_exp (by linarith)
            nlinarith
          have := fx_pos θ A s
          linarith
      have h7 : B * tt n w * (1 - rho out e w A s) = B * tt n w - B * tt n w * rho out e w A s := by
        ring
      rw [h7] at h2
      linarith
  intro w A s h
  have h2 := step w (fun r hr A s h hg => (near r A s h hg).trans (by
        have := tt_mono n hr.le
        have := mul_le_mul_of_nonneg_left this hB0.le
        linarith)) A s h
  have h3 := (hfc n M hn hnM out e w A s h).2
  have h4 := rho_nonneg hn3 out w h
  have ht := tt_pos n w
  have h5 : 0 ≤ B * tt n w * rho out e w A s := by positivity
  nlinarith

end Coin
