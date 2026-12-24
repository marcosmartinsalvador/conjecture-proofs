import conjectures.hibbard_deletion_coin.Count4

/-! The mean contribution of a cell, with the walker `V` of the pair as the bound. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The gap of the last two, and what is known, with the weight `1 / 4`. -/
noncomputable def G4 (A : Fin n → Finset (Fin M)) (s : Fin 4 → Walker) : ℝ :=
  gp M (s ∘ g23) + Real.exp (1 / 4 * DD A s)

/-- The same with the weight `1 / 16`. -/
noncomputable def H4 (A : Fin n → Finset (Fin M)) (s : Fin 4 → Walker) : ℝ :=
  gp M (s ∘ g23) + e16 (DD A s)

lemma ex_le_quarter {d : ℝ} (h : 0 ≤ d) : ex d ≤ Real.exp (1 / 4 * d) := by
  unfold ex; gcongr; norm_num

lemma ex_add_four (d : ℝ) : ex (d + 4) ≤ 2 * ex d := by
  unfold ex
  have h1 : 1 / 8 * (d + 4) = 1 / 2 + 1 / 8 * d := by ring
  rw [h1, Real.exp_add]
  have k4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have k5 := Real.exp_one_lt_d9
  have k6 := Real.exp_pos (1 / 2)
  have k7 : Real.exp (1 / 2) ≤ 2 := by nlinarith
  gcongr

lemma G0_G4 {A : Fin n → Finset (Fin M)} {s : Fin 4 → Walker} (hs : (s 2).loc ≤ (s 3).loc) :
    G0 A (s ∘ g23) ≤ 2 * G4 A s := by
  have h1 := gp_nonneg (M := M) (s := s ∘ g23) hs
  have h2 := DD_sub A s g23
  simp only [Fintype.card_fin] at h2
  have h3 := (ex_mono h2).trans (ex_add_four _)
  have h4 := ex_le_quarter (DD_nonneg A s)
  unfold G0 G4; linarith

lemma H4_ge {A : Fin n → Finset (Fin M)} {s : Fin 4 → Walker} (hs : (s 2).loc ≤ (s 3).loc) :
    gp M (s ∘ g23) + 1 + DD A (s ∘ g23) ≤ 80 * H4 A s := by
  have h1 := gp_nonneg (M := M) (s := s ∘ g23) hs
  have h2 := DD_sub A s g23
  simp only [Fintype.card_fin] at h2
  push_cast at h2
  have h3 := one_add_le_e16 (DD_nonneg A s)
  have h4 := one_le_e16 (DD_nonneg A s)
  unfold H4; linarith

/-- The way of the key, with the weight. -/
lemma wa_ex (hn : 16 ≤ n) (hnM : n ≤ M) (out : Way) {e : Bool} (w : ℕ)
    {A : Fin n → Finset (Fin M)} {s : Fin 4 → Walker} (h : PC 0 1 e A s) :
    (itr (fun o => TT 1 1 true o 0 1 e) out w fun A' s' =>
      wa (M := M) ((s 2).rest / M) s' * ex (DD A' s')) A s ≤
      (3 * Kwg 4 * Cs + 200000 * (1 + Kq 4)) * (tt n w ^ 2 * Real.exp (1 / 4 * DD A s)) := by
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hCs := Cs_nonneg
  have hK := Kq_ge 4
  have hKw : 0 ≤ Kwg 4 := by unfold Kwg; positivity
  set E4 := Real.exp (1 / 4 * DD A s) with hE4
  have hE1 : 1 ≤ E4 := Real.one_le_exp (by have := DD_nonneg A s; positivity)
  have ht := one_le_tt n w
  have hts := tt_sq n w
  have hX : ∀ k ≤ w, (itr (fun o => TT 1 1 true o (0 : Fin 4) 1 e) out k
      fun _ s' => (((s' 2).rest : ℝ) / M - (s 2).rest / M) ^ 2) A s ≤ 3 * Cs * (tt n w ^ 2 * E4) := by
    intro k hk
    have h1 := TT_iter_other hn3 out (u := (0 : Fin 4)) (v := 1) e (g := fun _ : Unit => 2)
      (by decide) k (fun s' => (((s' ()).rest : ℝ) / M - (s 2).rest / M) ^ 2) h.ok h.wf
    refine le_trans (le_of_eq h1) ?_
    rw [T_iter_eq_E (by omega) out k _ A _ (h.ok.comp _)]
    have h2 := stop hn hnM out k (h.ok.comp fun _ : Unit => (2 : Fin 4)) (fun _ hl => h.wf 2 hl)
    refine le_trans h2 ?_
    have h3 := DD_sub A s (fun _ : Unit => (2 : Fin 4))
    simp only [Fintype.card_fin] at h3
    have h4 := (ex_mono h3).trans (ex_add_four _)
    have h5 := ex_le_quarter (DD_nonneg A s)
    have h6 : (k : ℝ) / n ≤ w / n := by gcongr
    have h7 : (k : ℝ) / n + ex (DD A (s ∘ fun _ : Unit => (2 : Fin 4))) ≤ 3 * (tt n w ^ 2 * E4) := by
      have h8 : 0 ≤ (w : ℝ) / n := by positivity
      rw [hts]; nlinarith
    calc _ ≤ Cs * (3 * (tt n w ^ 2 * E4)) := by gcongr
      _ = _ := by ring
  have h1 := wG_iter (by simp only [Fintype.card_fin]; omega) hnM out (2 : Fin 4) ((s 2).rest / M)
    h.ok h.wf w hX
  simp only [Fintype.card_fin] at h1
  have h2 : wG 2 ((s 2).rest / M : ℝ) A s = 0 := by unfold wG; ring
  rw [h2] at h1
  refine le_trans (le_of_eq rfl) (h1.trans ?_)
  have h3 : fx (1 / 4) A s = E4 := rfl
  rw [h3]
  have h4 : E4 ≤ tt n w ^ 2 * E4 := by
    have : 1 ≤ tt n w ^ 2 := by nlinarith
    nlinarith
  have h5 : 1 ≤ tt n w ^ 2 * E4 := by linarith
  push_cast
  nlinarith

lemma far4_alg {Ch C Cm c1 K t G q x1 x2 x3' x4' x5 : ℝ} (hCh : 0 ≤ Ch) (hC : 0 ≤ C) (hCm : 0 ≤ Cm)
    (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (ht : 1 ≤ t) (hG : 1 ≤ G) (hq : 0 ≤ q)
    (a1 : x1 ≤ Ch * t * (2 * G)) (a2 : x2 ≤ C * t * (2 * G)) (a3 : x3' ≤ 336960 * Cm * q)
    (a4 : x4' ≤ 36864 * c1 * G) (a5 : x5 ≤ G + K) :
    156 * x1 + 4212 * x2 + (x3' + (x4' + 55296 * x5)) ≤
      (312 * Ch + 8424 * C + 336960 * Cm + 36864 * c1 + 55296 * (1 + K)) * (t * G + q) := by
  have h1 : G ≤ t * G := by nlinarith
  have h2 : G + K ≤ (1 + K) * (t * G) := by
    have : K * 1 ≤ K * (t * G) := by gcongr; linarith
    linarith
  have h3 : c1 * G ≤ c1 * (t * G) := by gcongr
  have p0 : 0 ≤ Cm * (t * G) := by positivity
  have p1 : 0 ≤ Ch * q := by positivity
  have p2 : 0 ≤ C * q := by positivity
  have p3 : 0 ≤ c1 * q := by positivity
  have p4 : 0 ≤ (1 + K) * q := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- **The mean contribution of a cell.** -/
theorem E_far4 : ∃ N : ℕ, ∃ C : ℝ, N0 ≤ N ∧ 1 ≤ C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M],
    N ≤ n → n ≤ M → ∀ (out : Way) (e : Bool) (w : ℕ) (z : ℤ) (A : Fin n → Finset (Fin M))
      (s : Fin 4 → Walker), PC 0 1 e A s → (s 2).loc ≤ (s 3).loc →
        EE 1 out 0 1 e w (farF4 (tt n w) z) A s ≤
          1 / (((s 2).rest / M - z / M) ^ 2 + tt n w ^ 2) *
            (C * (tt n w * G4 A s + wv (M := M) (z / M) s * H4 A s / tt n w)) := by
  obtain ⟨N, C, hN, hC, hS⟩ := four_v
  have hCm := Cm_pos
  have hK := Kq_ge 4
  have hCs := Cs_nonneg
  have hKw : 0 ≤ Kwg 4 := by unfold Kwg; positivity
  have hKr := Kr_ge 3
  have hCh : 0 ≤ Ch := by unfold Ch; positivity
  set c1 := 3 * Kwg 4 * Cs + 200000 * (1 + Kq 4) with hc1
  have hc1' : 0 ≤ c1 := by positivity
  refine ⟨N, 312 * Ch + 8424 * C + 336960 * Cm + 36864 * c1 + 55296 * (1 + Kq 4), hN, by
    nlinarith, ?_⟩
  intro n M _ _ hNn hnM out e w z A s h hs
  have hn := hN.trans hNn
  have hn16 : 16 ≤ n := by have := N0_ge'; omega
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have hcl := cl_pc (n := n) (M := M) (ι := Fin 4) hn3 out (u := 0) (v := 1) (by decide) e
  have ht1 := one_le_tt n w
  set t := tt n w with ht
  have t0 : 0 < t := by linarith
  set k0 : ℝ := (s 2).rest / M with hk0
  set r0 : ℝ := (s 1).rest / M with hr0
  set κ := 1 / ((k0 - z / M) ^ 2 + t ^ 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set W := wv (M := M) (z / M) s with hW
  have hW0 : 0 ≤ W := sq_nonneg _
  set E4 := Real.exp (1 / 4 * DD A s) with hE4
  have hE1 : 1 ≤ E4 := Real.one_le_exp (by have := DD_nonneg A s; positivity)
  have hg := gp_nonneg (M := M) (s := s ∘ g23) hs
  have hG : E4 ≤ G4 A s := by unfold G4; linarith
  have hH : 0 < H4 A s := by have := e16_pos (DD A s); unfold H4; linarith
  have hGG := G0_G4 (A := A) hs
  have h1 := EE_le (by omega : 2 ≤ n) zero_le_one hcl (F := farF4 t z)
    (H := fun A s' => κ * (fun A s' => (fun A s' => 156 *
      (fun _ s' => u4 n s' * wa (M := M) k0 s') A s' + 4212 *
        (fun _ s' => u4 n s' * (((s' 1).rest : ℝ) / M - r0) ^ 2) A s') A s' +
      (fun A s' => 4212 * (r0 - z / M) ^ 2 * (fun _ s' => u4 n s') A s' + (fun A s' =>
        36864 / t ^ 2 * (fun A s' => wa (M := M) k0 s' * ex (DD A s')) A s' +
          55296 * (fun A s' => ex (DD A s')) A s') A s') A s') A s')
    (fun A s' h' => by
      refine (cav_far4 hnM ht1 z k0 h'.ok).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hκ0
      have h2 : wv (M := M) (z / M) s' ≤ 2 * (((s' 1).rest : ℝ) / M - r0) ^ 2 +
          2 * (r0 - z / M) ^ 2 := by
        unfold wv; nlinarith [sq_nonneg (((s' 1).rest : ℝ) / M - r0 - (r0 - z / M))]
      have h3 := mul_le_mul_of_nonneg_left h2 (u4_nonneg (n := n) s')
      have e1 : 18432 * (2 * (wa (M := M) k0 s' * ex (DD A s')) / t ^ 2 + 3 * ex (DD A s')) =
        36864 / t ^ 2 * (wa (M := M) k0 s' * ex (DD A s')) + 55296 * ex (DD A s') := by ring
      rw [e1]
      beta_reduce
      linarith) w A s h
  rw [TT_iter_mul, TT_iter_add, TT_iter_add, TT_iter_add, TT_iter_add, TT_iter_mul, TT_iter_mul,
    TT_iter_mul, TT_iter_mul, TT_iter_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hκ0)
  beta_reduce
  have a1 : (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' => u4 n s' * wa (M := M) k0 s') A s ≤
      Ch * t * (2 * G4 A s) := by
    have b1 := TT_iter_other hn3 out (u := (0 : Fin 4)) (v := 1) e g23_ne w
      (fun s' => uu n s' * way (M := M) 1 k0 s') h.ok h.wf
    have b2 := way_uu hn hnM out 1 (h.ok.comp g23) (fun a => h.wf _) hs w
    refine le_trans (le_of_eq b1) (b2.trans ?_)
    gcongr
  have a2 := hS n M hNn hnM out e A s h hs w
  have a3 : (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' => u4 n s') A s ≤ Cm * (80 * H4 A s) / t := by
    have b1 := TT_iter_other hn3 out (u := (0 : Fin 4)) (v := 1) e g23_ne w (fun s => uu n s) h.ok h.wf
    have b2 := meet3 hn hnM out w (h.ok.comp g23) (fun a => h.wf _) hs
    refine le_trans (le_of_eq b1) (b2.trans ?_)
    have := H4_ge (A := A) hs
    gcongr
  have a4 := wa_ex hn16 hnM out w h
  have a5 : (itr (fun o => TT 1 1 true o 0 1 e) out w fun A' s' => ex (DD A' s')) A s ≤ E4 + Kq 4 := by
    have h4 := TT_iter_exp (θ := 1 / 8) hn3 (tr := true) out (0 : Fin 4) 1 e (by norm_num)
      (by norm_num) w h.ok h.wf
    simp only [Fintype.card_fin] at h4
    refine le_trans h4 ?_
    have k1 := one_sub_inv' n
    have k2 := pow_le_one₀ k1.1 k1.2 (n := w)
    have k3 := ex_pos (DD A s)
    have k4 := ex_le_quarter (DD_nonneg A s)
    change (1 - 1 / (n : ℝ)) ^ w * ex (DD A s) + Kq 4 ≤ _
    nlinarith
  have a2' : (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' => u4 n s' * (((s' 1).rest : ℝ) / M - r0) ^ 2) A s ≤
      C * t * (2 * G4 A s) := a2.trans (by gcongr)
  have hW' : (r0 - z / M) ^ 2 = W := rfl
  rw [hW']
  rw [← hc1] at a4
  have a4' : 36864 / t ^ 2 * (itr (fun o => TT 1 1 true o 0 1 e) out w fun A' s' =>
      wa (M := M) k0 s' * ex (DD A' s')) A s ≤ 36864 * c1 * G4 A s := by
    have : 36864 / t ^ 2 * (itr (fun o => TT 1 1 true o 0 1 e) out w fun A' s' =>
      wa (M := M) k0 s' * ex (DD A' s')) A s ≤ 36864 / t ^ 2 * (c1 * (t ^ 2 * E4)) := by gcongr
    refine this.trans ?_
    have e1 : 36864 / t ^ 2 * (c1 * (t ^ 2 * E4)) = 36864 * c1 * E4 := by field_simp
    rw [e1]; gcongr
  have a3' : 4212 * W * (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' => u4 n s') A s ≤
      336960 * Cm * (W * H4 A s / t) := by
    refine (mul_le_mul_of_nonneg_left a3 (by positivity)).trans (le_of_eq ?_)
    ring
  have hq : 0 ≤ W * H4 A s / t := by positivity
  have hG1 : 1 ≤ G4 A s := by linarith
  have h6 : E4 + Kq 4 ≤ G4 A s + Kq 4 := by linarith
  have h7 := a5.trans h6
  clear_value W κ E4 t c1
  generalize (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' => u4 n s' * wa (M := M) k0 s') A s = x1 at a1 ⊢
  generalize (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' =>
    u4 n s' * (((s' 1).rest : ℝ) / M - r0) ^ 2) A s = x2 at a2' ⊢
  generalize (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' => u4 n s') A s = x3 at a3' ⊢
  generalize (itr (fun o => TT 1 1 true o 0 1 e) out w fun A' s' =>
      wa (M := M) k0 s' * ex (DD A' s')) A s = x4 at a4' ⊢
  generalize (itr (fun o => TT 1 1 true o 0 1 e) out w fun A' s' => ex (DD A' s')) A s = x5 at h7 ⊢
  exact far4_alg hCh (by linarith) hCm.le hc1' (by linarith) ht1 hG1 hq a1 a2' a3' a4' h7

end Coin
