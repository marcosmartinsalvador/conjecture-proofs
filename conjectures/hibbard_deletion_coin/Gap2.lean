import conjectures.hibbard_deletion_coin.Kill

/-! The second moment of the gap of two fair walkers. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The gap of walkers that have met does not change. -/
lemma gp_met_closed (out : Way) (r : ℝ) : Closed (n := n) (M := M) out
    (fun A (s : Fin 3 → Walker) => Ok A s ∧ slot n (s 1).loc = slot n (s 2).loc ∧ gp M s = r) := by
  refine ⟨fun h => h.1, fun h j hj => ⟨h.1.fresh fun hh => hj (mem_slots.2 hh), h.2⟩, ?_⟩
  rintro A s ⟨h1, h2, h3⟩ a b A' z hl
  refine ⟨h1.hop out hl, ?_⟩
  by_cases ha : slot n (s 1).loc = slot n (s a).loc
  · have hb : slot n (s 2).loc = slot n (s a).loc := h2 ▸ ha
    rw [mv_loc_eq out _ ha, mv_loc_eq out _ hb, (slot_lift h1 ha _).1, (slot_lift h1 hb _).1]
    refine ⟨rfl, ?_⟩
    rw [← h3]; unfold gp
    rw [mv_loc_eq out _ ha, mv_loc_eq out _ hb]
    push_cast; ring
  · have hb : slot n (s 2).loc ≠ slot n (s a).loc := h2 ▸ ha
    rw [mv_loc_ne out _ ha, mv_loc_ne out _ hb]
    refine ⟨h2, ?_⟩
    rw [← h3]; unfold gp
    rw [mv_loc_ne out _ ha, mv_loc_ne out _ hb]

lemma gp_met (hn : 2 ≤ n) (out : Way) (m : ℕ) {A : Fin n → Finset (Fin M)}
    {s : Fin 3 → Walker} (h : Ok A s) (hs : slot n (s 1).loc = slot n (s 2).loc) :
    (itr T out m fun _ s' => gp M s' ^ 2) A s ≤ gp M s ^ 2 := by
  have h1 := T_iter_class hn (gp_met_closed (M := M) out (gp M s)) m (B := fun _ s' => gp M s' ^ 2)
    (B' := fun _ _ => gp M s ^ 2) (fun A s' hs' => by rw [hs'.2.2]) A s ⟨h, hs, rfl⟩
  rwa [T_iter_const] at h1

/-- The square of the way of one walker. -/
lemma loc_sq (hn : 16 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ) (a : Fin 3)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) :
    E out w (fun _ s' => (((s' a).loc : ℝ) / M - (s a).loc / M) ^ 2) A s ≤
      Cv * (w / n) + 4 * 10 ^ 15 * ex (DD A s) := by
  have h1 := speed hn hnM out w A (s ∘ fun _ : Unit => a) (h.comp fun _ : Unit => a)
  rw [← E_comp out w _ (fun _ : Unit => a) A s] at h1
  have h2 := ex_mono (DD_comp_le A s fun _ : Unit => a)
  have h3 := ex_add_three (DD A s)
  refine le_trans ?_ (h1.trans ?_)
  · exact le_rfl
  · linarith

/-- The constant of one step. -/
noncomputable def Cg0 : ℝ := 8 * Cv + 10 ^ 18

lemma Cv_nonneg : 0 ≤ Cv := by
  unfold Cv; have := K3_ge (r := 1) (κ := 1) (by norm_num); positivity

lemma Cg0_pos : 0 < Cg0 := by unfold Cg0; have := Cv_nonneg; positivity

/-- One long step. -/
lemma gp_step (hn : 16 ≤ n) (hnM : n ≤ M) (out : Way) (m : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) :
    (itr T out m fun _ s' => gp M s' ^ 2) A s ≤
      9 / 8 * gp M s ^ 2 + Cg0 * (m / n) * uu n s + Cg0 * ex (DD A s) := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hC := Cg0_pos
  have hex := ex_pos (DD A s)
  by_cases hm : slot n (s 1).loc = slot n (s 2).loc
  · have h1 := gp_met hn2 out m h hm
    have h2 : uu n s = 0 := by unfold uu; rw [if_pos hm]
    rw [h2, mul_zero, add_zero]
    nlinarith [mul_pos hC hex, sq_nonneg (gp M s)]
  · have h2 : uu n s = 1 := by unfold uu; rw [if_neg hm]
    rw [h2, mul_one, T_iter_eq_E hn2 out m (fun s' => gp M s' ^ 2) A s h]
    set g := gp M s with hg
    set F1 : (Fin n → Fin M) → (Fin 3 → Walker) → ℝ :=
      fun _ s' => (((s' 1).loc : ℝ) / M - (s 1).loc / M) ^ 2
    set F2 : (Fin n → Fin M) → (Fin 3 → Walker) → ℝ :=
      fun _ s' => (((s' 2).loc : ℝ) / M - (s 2).loc / M) ^ 2
    set F0 : (Fin n → Fin M) → (Fin 3 → Walker) → ℝ := fun _ s' => gp M s'
    have h3 : E out m (fun _ s' => gp M s' ^ 2) A s ≤
        E out m (fun c s' => (2 * g * F0 c s' + 2 * F1 c s') + (2 * F2 c s' + (-g ^ 2))) A s := by
      refine E_mono out m (fun c s' => ?_) A s
      have e1 : gp M s' = g + (((s' 2).loc : ℝ) / M - (s 2).loc / M) -
          (((s' 1).loc : ℝ) / M - (s 1).loc / M) := by rw [hg]; unfold gp; ring
      simp only [F0, F1, F2]
      rw [e1]
      nlinarith [sq_nonneg ((((s' 2).loc : ℝ) / M - (s 2).loc / M) +
        (((s' 1).loc : ℝ) / M - (s 1).loc / M))]
    rw [E_add, E_add, E_add, E_mul, E_mul, E_mul, E_const out m _ h.ne] at h3
    have h4 := loc_sq hn hnM out m 1 h
    have h5 := loc_sq hn hnM out m 2 h
    have h6 := gap_drift hn hnM out m (h.comp two)
    have h7 : E out m gapF A (s ∘ two) = E out m F0 A s := by
      rw [← E_comp out m gapF two A s]; rfl
    have h8 : (((((s ∘ two) 1).loc : ℝ)) - ((s ∘ two) 0).loc) / M = g := rfl
    rw [h7, h8] at h6
    have h10 := DD_comp_le A s two
    have hD := DD_nonneg A s
    have h11 : |E out m F0 A s - g| ≤ 12000000 * (1 + DD A s) := by linarith
    have h12 : (E out m F0 A s - g) ^ 2 ≤ (12000000 * (1 + DD A s)) ^ 2 :=
      sq_le_sq' (abs_le.1 h11).1 (abs_le.1 h11).2
    have h13 := sq_le_ex hD
    have h14 : 2 * g * E out m F0 A s ≤ 2 * g ^ 2 + g ^ 2 / 8 + 8 * (E out m F0 A s - g) ^ 2 := by
      nlinarith [sq_nonneg (g / 8 - (E out m F0 A s - g))]
    have hw0 : (0 : ℝ) ≤ m / n := by positivity
    have hCv := Cv_nonneg
    have h15 : Cg0 * (m / n) = 8 * Cv * (m / n) + 10 ^ 18 * (m / n) := by unfold Cg0; ring
    have h16 : Cg0 * ex (DD A s) = 8 * Cv * ex (DD A s) + 10 ^ 18 * ex (DD A s) := by
      unfold Cg0; ring
    have h17 : 0 ≤ Cv * ex (DD A s) := by positivity
    have h18 : 0 ≤ Cv * (m / n) := by positivity
    rw [h15, h16]
    linarith

/-- The constant of the second moment. -/
noncomputable def Cg : ℝ := 1000 * (Cg0 + 1) * (128 * Cm + 1 + Kr 3)

set_option maxHeartbeats 1000000 in
/-- **The second moment of the gap.** -/
theorem gp_sq (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) (w : ℕ) :
    (itr T out w fun _ s' => gp M s' ^ 2) A s ≤ Cg * tt n w * G0 A s + 2 * gp M s ^ 2 := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have hn16 : 16 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hC := Cg0_pos
  have hCm := Cm_pos
  have hK := Kr_ge 3
  obtain ⟨hG1, hG2⟩ := G0_ge (A := A) (M := M) hs
  have hg0 := gp_nonneg (M := M) hs
  have hG3 : ex (DD A s) ≤ G0 A s := by unfold G0; linarith
  have hG4 : gp M s ≤ G0 A s := by unfold G0; linarith [ex_pos (DD A s)]
  have hCg : 1000 * (Cg0 + 1) ≤ Cg := by unfold Cg; nlinarith
  have hCg0 : 0 ≤ Cg := by linarith
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    have ht1 := one_le_tt n w
    have hstep := gp_step hn16 hnM out w h
    have hu1 := uu_le (n := n) s
    have hu0 := uu_nonneg (n := n) s
    have hw0 : (0 : ℝ) ≤ w / n := by positivity
    have hs1 : (itr T out w fun _ s' => gp M s' ^ 2) A s ≤
        9 / 8 * gp M s ^ 2 + Cg0 * (w / n) + Cg0 * G0 A s := by
      have h1 : Cg0 * (w / n) * uu n s ≤ Cg0 * (w / n) * 1 := by gcongr
      have h2 : Cg0 * ex (DD A s) ≤ Cg0 * G0 A s := by gcongr
      linarith
    by_cases hwn : w ≤ 10 * n
    · have h3 : (w : ℝ) / n ≤ 10 := by rw [div_le_iff₀ hnp]; exact_mod_cast hwn
      have h4 : Cg0 * (w / n) ≤ Cg0 * 10 := by gcongr
      have h5 : 1000 * (Cg0 + 1) * 1 * G0 A s ≤ Cg * tt n w * G0 A s := by gcongr
      nlinarith [sq_nonneg (gp M s)]
    · push Not at hwn
      by_cases hgt : tt n w ≤ gp M s
      · have h3 := tt_sq n w
        have h4 : (w : ℝ) / n ≤ tt n w * G0 A s := by
          have : tt n w * tt n w ≤ tt n w * G0 A s := by gcongr; linarith
          nlinarith
        have h5 : 1000 * (Cg0 + 1) * (tt n w * G0 A s) ≤ Cg * (tt n w * G0 A s) := by gcongr
        have h6 : G0 A s ≤ tt n w * G0 A s := by nlinarith
        have h7 : Cg0 * (w / n) ≤ Cg0 * (tt n w * G0 A s) := by gcongr
        have h8 : Cg0 * G0 A s ≤ Cg0 * (tt n w * G0 A s) := by gcongr
        nlinarith [sq_nonneg (gp M s)]
      · push Not at hgt
        obtain ⟨m, m', hmm, hm1, hm2⟩ : ∃ m m' : ℕ, w = m + m' ∧ 2 * m ≤ w ∧ m' ≤ m + 1 :=
          ⟨w / 2, w - w / 2, by omega, by omega, by omega⟩
        have ihm := ih m (by omega)
        have htm := tt_pos n m
        have h2 := T_iter_mono hn2 out m (B := itr T (out.at m) m' fun _ s' => gp M s' ^ 2)
          (B' := fun A' s' => 9 / 8 * gp M s' ^ 2 + Cg0 * (m' / n) * uu n s' +
            Cg0 * ex (DD A' s') + 0 * 0) (fun A' s' h' _ => by
              rw [mul_zero, add_zero]; exact gp_step hn16 hnM (out.at m) m' h') A s h hw
        rw [hmm, itr_add]
        rw [T_iter_comb out m (9 / 8) (Cg0 * (m' / n)) Cg0 0
          (fun _ s' => gp M s' ^ 2) (fun _ s' => uu n s')
          (fun A' s' => ex (DD A' s')) (fun _ _ => 0)] at h2
        rw [← hmm]
        refine h2.trans ?_
        have h3 := meet3 hn hnM out m h hw hs
        have h4 := T_iter_exp (θ := 1 / 8) hn2 out (by norm_num) (by norm_num) m h hw
        simp only [Fintype.card_fin] at h4
        change (itr T out m fun A' s' => ex (DD A' s')) A s ≤ ex (DD A s) + Kr 3 at h4
        have h5 : (m' : ℝ) / n ≤ tt n m ^ 2 := by
          rw [tt_sq, div_add_one hnp.ne']
          have : (m' : ℝ) ≤ m + n := by
            have : m' ≤ m + n := by omega
            exact_mod_cast this
          gcongr
        have h6 : (m' : ℝ) / n * (itr T out m fun _ s' => uu n s') A s ≤
            128 * Cm * tt n m * G0 A s := by
          have h7 : (itr T out m fun _ s' => uu n s') A s ≤ 128 * Cm * G0 A s / tt n m := by
            refine h3.trans ?_
            rw [show 128 * Cm * G0 A s = Cm * (128 * G0 A s) by ring]
            gcongr
          calc (m' : ℝ) / n * (itr T out m fun _ s' => uu n s') A s
              ≤ tt n m ^ 2 * (128 * Cm * G0 A s / tt n m) :=
                mul_le_mul h5 h7 (by
                  have := T_iter_mono hn2 out m (B := fun _ _ => 0) (B' := fun _ s => uu n s)
                    (fun A s _ _ => uu_nonneg s) A s h hw
                  rwa [T_iter_const] at this) (by positivity)
            _ = _ := by field_simp
        have h7 : tt n m ≤ 3 / 4 * tt n w := by
          have e1 := tt_sq n m
          have e2 := tt_sq n w
          have e3 : (2 : ℝ) * (m / n) ≤ w / n := by
            rw [← mul_div_assoc]; gcongr; exact_mod_cast hm1
          have e4 : (10 : ℝ) ≤ w / n := by
            rw [le_div_iff₀ hnp]; exact_mod_cast hwn.le
          refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
          rw [mul_pow, e1, e2]; linarith
        set X := tt n w * G0 A s with hX
        have hXG : G0 A s ≤ X := by rw [hX]; nlinarith
        have k1 : tt n m * G0 A s ≤ 3 / 4 * X := by
          have := mul_le_mul_of_nonneg_right h7 (by linarith : 0 ≤ G0 A s)
          linarith
        have k2 : gp M s ^ 2 ≤ X := by rw [sq, hX]; gcongr
        have k3 : Cg * (tt n m * G0 A s) ≤ Cg * (3 / 4 * X) := by gcongr
        have k4 := mul_le_mul_of_nonneg_left h6 hC.le
        have k5 : Cg0 * (128 * Cm * (tt n m * G0 A s)) ≤ Cg0 * (128 * Cm * (3 / 4 * X)) := by gcongr
        have k6 : Cg0 * (itr T out m fun A' s' => ex (DD A' s')) A s ≤ Cg0 * ((1 + Kr 3) * X) := by
          have : (itr T out m fun A' s' => ex (DD A' s')) A s ≤ (1 + Kr 3) * X := by nlinarith
          gcongr
        have hX0 : 0 ≤ X := by linarith
        have k7 : Cg * X = 1000 * (Cg0 * (128 * Cm * X)) + 1000 * (Cg0 * ((1 + Kr 3) * X)) +
            1000 * ((128 * Cm + 1 + Kr 3) * X) := by unfold Cg; ring
        have k8 : X ≤ (128 * Cm + 1 + Kr 3) * X := by nlinarith
        have k9 : 0 ≤ Cg0 * (128 * Cm * X) := by positivity
        have k10 : 0 ≤ Cg0 * ((1 + Kr 3) * X) := by
          have : 0 ≤ 1 + Kr 3 := by linarith
          positivity
        have k11 : Cg * tt n w * G0 A s = Cg * X := by rw [hX]; ring
        rw [k11]
        linarith [sq_nonneg (gp M s)]

/-- The same for two walkers in any order. -/
lemma gq_sq (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) {e : Bool} (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    E out w (fun _ s' => gq M e s' ^ 2) A s ≤
      Cg * tt n w * (gq M e s + ex (DD A s)) + 2 * gq M e s ^ 2 := by
  have h1 := gp_sq hn hnM out (h.ok.comp (tri e)) (fun a => h.wf (tri e a)) (tri_le h) w
  rw [T_iter_eq_E (by have := N0_ge'; omega) out w (fun s => gp M s ^ 2) A _ (h.ok.comp (tri e)), ← E_comp] at h1
  unfold G0 at h1
  simp only [gp_tri, DD_tri] at h1
  exact h1

end Coin
