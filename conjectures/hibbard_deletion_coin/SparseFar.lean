import conjectures.hibbard_deletion_coin.Far4

/-! The mean contribution of a cell when the walkers start at keys of some of the slots only, so that
the ways between them are of the order `l`. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

lemma farL_alg {Ch C c1 K t l μ E W x1 x2 x3 x4 x5 : ℝ} (hCh : 0 ≤ Ch) (hC : 0 ≤ C)
    (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (ht : 1 ≤ t) (hl : 1 ≤ l) (hμ : μ = t + l) (hE : 1 ≤ E)
    (a1 : x1 ≤ Ch * t * (1026 * l * E)) (a2 : x2 ≤ C * t * (1026 * l * E))
    (a3 : x3 ≤ 1) (hW0 : 0 ≤ W) (hW : W ≤ 32768 * l ^ 2 * E)
    (a4 : x4 ≤ c1 * (t ^ 2 * E)) (a5 : x5 ≤ E + K) :
    156 * x1 + 4212 * x2 + (4212 * W * x3 + (36864 / μ ^ 2 * x4 + 55296 * x5)) ≤
      (160056 * Ch + 4321512 * C + 138018816 + 36864 * c1 + 55296 * (1 + K)) * (μ * l * E) := by
  have hμ1 : 1 ≤ μ := by linarith
  have hμ0 : 0 < μ := by linarith
  have h1 : t * l ≤ μ * l := by gcongr; linarith
  have h2 : l ^ 2 ≤ μ * l := by rw [sq]; gcongr; linarith
  have h3 : 1 ≤ μ * l := by nlinarith
  have h4 : t * l * E ≤ μ * l * E := by gcongr
  have h5 : l ^ 2 * E ≤ μ * l * E := by gcongr
  have h6 : E ≤ μ * l * E := by nlinarith
  have h7 : 1 ≤ μ * l * E := by linarith
  have b3 : W * x3 ≤ 32768 * (μ * l * E) := by
    calc W * x3 ≤ W * 1 := by gcongr
      _ ≤ _ := by linarith
  have b4 : 36864 / μ ^ 2 * x4 ≤ 36864 * c1 * E := by
    calc _ ≤ 36864 / μ ^ 2 * (c1 * (μ ^ 2 * E)) := by
          have : t ^ 2 ≤ μ ^ 2 := by gcongr; linarith
          have h8 : c1 * (t ^ 2 * E) ≤ c1 * (μ ^ 2 * E) := by gcongr
          gcongr; linarith
      _ = _ := by field_simp
  set Z := μ * l * E
  have c2 : Ch * (t * l * E) ≤ Ch * Z := by gcongr
  have c3 : C * (t * l * E) ≤ C * Z := by gcongr
  have c4 : c1 * E ≤ c1 * Z := by gcongr
  have c5 : K * 1 ≤ K * Z := by gcongr
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The mean contribution of a cell, when all ways are at most of the order `l` at first. -/
theorem E_farL : ∃ N : ℕ, ∃ C : ℝ, N0 ≤ N ∧ 1 ≤ C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M],
    N ≤ n → n ≤ M → ∀ (out : Way) (e : Bool) (w : ℕ) (z : ℤ) (l : ℝ)
      (A : Fin n → Finset (Fin M)) (s : Fin 4 → Walker), 1 ≤ l → PC 0 1 e A s →
        (s 2).loc ≤ (s 3).loc → gp M (s ∘ g23) ≤ 8 * l * (1 + DD A s) →
        |((s 1).rest : ℝ) / M - z / M| ≤ 16 * l * (1 + DD A s) →
        EE 1 out 0 1 e w (farF4 (tt n w + l) z) A s ≤
          1 / (((s 2).rest / M - z / M) ^ 2 + (tt n w + l) ^ 2) *
            (C * ((tt n w + l) * l * Real.exp (1 / 4 * DD A s))) := by
  obtain ⟨N, C, hN, hC, hS⟩ := four_v
  have hK := Kq_ge 4
  have hCs := Cs_nonneg
  have hKw : 0 ≤ Kwg 4 := by unfold Kwg; positivity
  have hKr := Kr_ge 3
  have hCm := Cm_pos
  have hCh : 0 ≤ Ch := by unfold Ch; positivity
  set c1 := 3 * Kwg 4 * Cs + 200000 * (1 + Kq 4) with hc1
  have hc1' : 0 ≤ c1 := by positivity
  refine ⟨N, 160056 * Ch + 4321512 * C + 138018816 + 36864 * c1 + 55296 * (1 + Kq 4), hN, by
    nlinarith, ?_⟩
  intro n M _ _ hNn hnM out e w z l A s hl h hs hgp hV
  have hn := hN.trans hNn
  have hn16 : 16 ≤ n := by have := N0_ge'; omega
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have hcl := cl_pc (n := n) (M := M) (ι := Fin 4) hn3 out (u := 0) (v := 1) (by decide) e
  have ht1 := one_le_tt n w
  have a4 := wa_ex hn16 hnM out w h
  set t := tt n w with ht
  have t0 : 0 < t := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = t + l := ⟨_, rfl⟩
  rw [← hμ]
  have hμ1 : 1 ≤ μ := by linarith
  have hμ0 : 0 < μ := by linarith
  set k0 : ℝ := (s 2).rest / M with hk0
  set r0 : ℝ := (s 1).rest / M with hr0
  set κ := 1 / ((k0 - z / M) ^ 2 + μ ^ 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set W := (r0 - z / M) ^ 2 with hW
  have hW0 : 0 ≤ W := sq_nonneg _
  have hd0 := DD_nonneg A s
  set E4 := Real.exp (1 / 4 * DD A s) with hE4
  have hE1 : 1 ≤ E4 := Real.one_le_exp (by positivity)
  have hx4 := ex_le_quarter hd0
  have hG : G0 A (s ∘ g23) ≤ 1026 * l * E4 := by
    have h2 := DD_sub A s g23
    simp only [Fintype.card_fin] at h2
    have h3 := (ex_mono h2).trans (ex_add_four _)
    have h4 := one_add_le_ex hd0
    have h5 : 8 * l * (1 + DD A s) ≤ 8 * l * (128 * E4) := by gcongr; linarith
    have h6 : 2 * E4 ≤ 2 * (l * E4) := by nlinarith
    unfold G0; linarith
  have hWl : W ≤ 32768 * l ^ 2 * E4 := by
    have h4 := sq_le_ex hd0
    have h5 : W ≤ (16 * l * (1 + DD A s)) ^ 2 := by
      rw [hW, ← sq_abs]; gcongr
    calc W ≤ 256 * l ^ 2 * (1 + DD A s) ^ 2 := by linarith
      _ ≤ 256 * l ^ 2 * (128 * E4) := by gcongr; linarith
      _ = _ := by ring
  have h1 := EE_le (by omega : 2 ≤ n) zero_le_one hcl (F := farF4 μ z)
    (H := fun A s' => κ * (fun A s' => (fun A s' => 156 *
      (fun _ s' => u4 n s' * wa (M := M) k0 s') A s' + 4212 *
        (fun _ s' => u4 n s' * (((s' 1).rest : ℝ) / M - r0) ^ 2) A s') A s' +
      (fun A s' => 4212 * W * (fun _ s' => u4 n s') A s' + (fun A s' =>
        36864 / μ ^ 2 * (fun A s' => wa (M := M) k0 s' * ex (DD A s')) A s' +
          55296 * (fun A s' => ex (DD A s')) A s') A s') A s') A s')
    (fun A s' h' => by
      refine (cav_far4 hnM hμ1 z k0 h'.ok).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hκ0
      have h2 : wv (M := M) (z / M) s' ≤ 2 * (((s' 1).rest : ℝ) / M - r0) ^ 2 +
          2 * (r0 - z / M) ^ 2 := by
        unfold wv; nlinarith [sq_nonneg (((s' 1).rest : ℝ) / M - r0 - (r0 - z / M))]
      have h3 := mul_le_mul_of_nonneg_left h2 (u4_nonneg (n := n) s')
      have e1 : 18432 * (2 * (wa (M := M) k0 s' * ex (DD A s')) / μ ^ 2 + 3 * ex (DD A s')) =
        36864 / μ ^ 2 * (wa (M := M) k0 s' * ex (DD A s')) + 55296 * ex (DD A s') := by ring
      rw [e1, hW]
      beta_reduce
      linarith) w A s h
  rw [TT_iter_mul, TT_iter_add, TT_iter_add, TT_iter_add, TT_iter_add, TT_iter_mul, TT_iter_mul,
    TT_iter_mul, TT_iter_mul, TT_iter_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hκ0)
  beta_reduce
  have a1 : (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' => u4 n s' * wa (M := M) k0 s') A s ≤
      Ch * t * (1026 * l * E4) := by
    have b1 := TT_iter_other hn3 out (u := (0 : Fin 4)) (v := 1) e g23_ne w
      (fun s' => uu n s' * way (M := M) 1 k0 s') h.ok h.wf
    have b2 := way_uu hn hnM out 1 (h.ok.comp g23) (fun a => h.wf _) hs w
    refine le_trans (le_of_eq b1) (b2.trans ?_)
    gcongr
  have a2 : (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' => u4 n s' * (((s' 1).rest : ℝ) / M - r0) ^ 2) A s ≤
      C * t * (1026 * l * E4) := (hS n M hNn hnM out e A s h hs w).trans (by gcongr)
  have a3 : (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' => u4 n s') A s ≤ 1 := by
    have := TT_iter_class (κ0 := 1) (κ1 := 1) (by omega : 2 ≤ n) zero_le_one zero_le_one hcl w
      (B := fun _ s' => u4 n s') (B' := fun _ _ => 1) (fun _ s' _ => u4_le s') A s h
    rwa [TT_iter_const] at this
  have a5 : (itr (fun o => TT 1 1 true o 0 1 e) out w fun A' s' => ex (DD A' s')) A s ≤ E4 + Kq 4 := by
    have h4 := TT_iter_exp (θ := 1 / 8) hn3 (tr := true) out (0 : Fin 4) 1 e (by norm_num)
      (by norm_num) w h.ok h.wf
    simp only [Fintype.card_fin] at h4
    refine le_trans h4 ?_
    have k1 := one_sub_inv' n
    have k2 := pow_le_one₀ k1.1 k1.2 (n := w)
    have k3 := ex_pos (DD A s)
    change (1 - 1 / (n : ℝ)) ^ w * ex (DD A s) + Kq 4 ≤ _
    nlinarith
  rw [← hc1] at a4
  clear_value W κ E4 t c1
  generalize (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' => u4 n s' * wa (M := M) k0 s') A s = x1 at a1 ⊢
  generalize (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' =>
    u4 n s' * (((s' 1).rest : ℝ) / M - r0) ^ 2) A s = x2 at a2 ⊢
  generalize (itr (fun o => TT 1 1 true o 0 1 e) out w fun _ s' => u4 n s') A s = x3 at a3 ⊢
  generalize (itr (fun o => TT 1 1 true o 0 1 e) out w fun A' s' =>
      wa (M := M) k0 s' * ex (DD A' s')) A s = x4 at a4 ⊢
  generalize (itr (fun o => TT 1 1 true o 0 1 e) out w fun A' s' => ex (DD A' s')) A s = x5 at a5 ⊢
  exact farL_alg hCh (by linarith) hc1' (by linarith) ht1 hl hμ hE1 a1 a2 a3 hW0 hWl a4 a5

/-- The mean contribution of the keys nearby, when the gap is at most of the order `l`. -/
lemma E_nearL (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ) {l : ℝ} (hl : 1 ≤ l)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) (hgp : gp M s ≤ 8 * l * (1 + DD A s)) :
    E out w (nearF (tt n w + l)) A s ≤
      256 * (129 * Cv16 + 1 + Kr 3) * (2 * l * Real.exp (1 / 16 * DD A s)) := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have ht1 := one_le_tt n w
  have hCv := Cv16_pos
  have hKr := Kr_ge 3
  have b1 := e16_uu hn hnM out w h hw hs
  set t := tt n w with ht
  have t0 : 0 < t := by linarith
  have h1 := E_le_T_iter hn2 out w (F := nearF (t + l))
    (H := fun A s' => 256 * (t + l) * (fun A s' => uu n s' * e16 (DD A s')) A s')
    (fun A s h _ => cav_near hnM (by linarith) h) A s h hw
  rw [T_iter_mul] at h1
  refine h1.trans ?_
  beta_reduce
  have hd0 := DD_nonneg A s
  change _ ≤ 256 * (129 * Cv16 + 1 + Kr 3) * (2 * l * e16 (DD A s))
  have hE := one_le_e16 hd0
  have hE' := one_add_le_e16 hd0
  have b2 : (itr T out w fun A s' => uu n s' * e16 (DD A s')) A s ≤ e16 (DD A s) + Kr 3 := by
    have c1 := T_iter_mono hn2 out w (B := fun A s' => uu n s' * e16 (DD A s'))
      (B' := fun A s' => e16 (DD A s')) (fun A s _ _ => by
        have := uu_le (n := n) s
        have := e16_pos (DD A s)
        nlinarith) A s h hw
    have c2 := T_iter_exp hn2 out (θ := 1 / 16) (by norm_num) (by norm_num) w h hw
    rw [Fintype.card_fin] at c2
    exact c1.trans c2
  have hGe : Ge A s ≤ 129 * l * e16 (DD A s) := by
    have : 8 * l * (1 + DD A s) ≤ 8 * l * (16 * e16 (DD A s)) := by gcongr
    unfold Ge; nlinarith
  set E := e16 (DD A s)
  set x := (itr T out w fun A s' => uu n s' * e16 (DD A s')) A s
  have b3 : t * x ≤ 129 * Cv16 * (l * E) := by
    have : t * x ≤ Cv16 * Ge A s := by
      calc t * x ≤ t * (Cv16 * Ge A s / t) := by gcongr
        _ = _ := by field_simp
    refine this.trans ?_
    calc _ ≤ Cv16 * (129 * l * E) := by gcongr
      _ = _ := by ring
  have b4 : l * x ≤ (1 + Kr 3) * (l * E) := by
    have : x ≤ (1 + Kr 3) * E := by nlinarith
    calc _ ≤ l * ((1 + Kr 3) * E) := by gcongr
      _ = _ := by ring
  have p1 : 0 ≤ Cv16 * (l * E) := by positivity
  have p2 : 0 ≤ (1 + Kr 3) * (l * E) := by positivity
  nlinarith

end Coin
