import conjectures.hibbard_deletion_coin.Reveal

/-! What one cell contributes, averaged over everything. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The first key at or after `z`. -/
def first (c : Fin n → Fin M) (z : ℤ) : ℤ := z - 1 + dist c (z - 1) (sg true) (n * M) 1

/-- The contribution of the cell `z` to all keys. -/
noncomputable def cell (out : ℤ → Bool) (w : ℕ) (z : ℤ) (c : Fin n → Fin M)
    (x : Unit → Walker) : ℝ :=
  ∑ a, ((Q out)^[w] (farF (tt n w) z)) c (trip out c a (x ()))

noncomputable def C1 : ℝ := C2 * (1025 * (1 + Kr 1) + 4 * Cw)

lemma Cw_nonneg : 0 ≤ Cw := by
  have h1 := K3_ge (r := 1) (κ := 2) (by norm_num)
  have h2 := Cs_nonneg
  have h3 := Kr_ge 1
  unfold Cw; positivity

lemma C1_pos : 0 < C1 := by
  have h1 := C2_pos
  have h2 := Cw_nonneg
  have h3 := Kr_ge 1
  unfold C1; positivity

lemma D_univ_zero (S : Finset (Fin n)) : D S (fun _ => (univ : Finset (Fin M))) = 0 := by
  unfold D
  refine sum_eq_zero fun i _ => ?_
  have hM := M_pos' (M := M)
  unfold cj; rw [card_univ, Fintype.card_fin, div_self hM.ne', sub_self]

lemma cell_alg {C K W t e e4 x δ d q : ℝ} (hC : 0 ≤ C) (hK : 1 ≤ K) (hW : 0 ≤ W) (ht : 1 ≤ t)
    (hx : 1 ≤ x) (he4 : x * x = e4) (he : e4 ≤ e) (hd : 0 ≤ d) (h1 : (1 + d) ^ 2 ≤ 128 * x)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 + 2 * d) (hq : q ≤ t ^ 2) :
    C * ((e + K) + 2 / t ^ 2 * (W * (q + e4)) + 2 * δ ^ 2 / t ^ 2 * (x + K)) ≤
      C * (1025 * (1 + K) + 4 * W) * e := by
  have t2 : 1 ≤ t ^ 2 := by nlinarith
  have t0 : 0 < t ^ 2 := by linarith
  have he1 : 1 ≤ e4 := by nlinarith
  have h2 : δ ^ 2 ≤ 512 * x := by nlinarith
  have a1 : 2 / t ^ 2 * (W * (q + e4)) ≤ 4 * W * e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ t0]
    have : q + e4 ≤ 2 * (t ^ 2 * e) := by nlinarith
    calc 2 * (W * (q + e4)) ≤ 2 * (W * (2 * (t ^ 2 * e))) := by gcongr
      _ = _ := by ring
  have a2 : 2 * δ ^ 2 / t ^ 2 * (x + K) ≤ 1024 * (1 + K) * e := by
    calc _ ≤ 2 * δ ^ 2 / 1 * (x + K) := by gcongr
      _ ≤ 2 * (512 * x) / 1 * ((1 + K) * x) := by
          gcongr
          nlinarith
      _ = 1024 * (1 + K) * e4 := by rw [← he4]; ring
      _ ≤ _ := by gcongr
  have a3 : e + K ≤ (1 + K) * e := by nlinarith
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  nlinarith

theorem E_cell (hn : 4 * L0 + 4 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (w m : ℕ) (hm : m ≤ w + n)
    (z : ℤ) :
    cav (fun _ => univ) (fun c : Fin n → Fin M =>
      ((Q out)^[m] (cell out w z)) c (fun _ => mk out (first c z))) ≤ 2 * C1 := by
  have hn16 : 16 ≤ n := by unfold L0 at hn; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM := M_pos' (M := M)
  have hA : ∀ i : Fin n, ((fun _ => univ : Fin n → Finset (Fin M)) i).Nonempty :=
    fun _ => univ_nonempty
  have hC2 := C2_pos
  set t := tt n w with ht
  have t1 : 1 ≤ t := one_le_tt n w
  have t0 : 0 < t := by linarith
  have hmt : (m : ℝ) / n ≤ t ^ 2 := by
    rw [ht, tt_sq, div_add_one hnp.ne']
    gcongr
    exact_mod_cast hm
  unfold first
  rw [cav_hop (z - 1) true (fun _ => univ) (fun c y => ((Q out)^[m] (cell out w z)) c
    (fun _ => mk out (z - 1 + y)))]
  have h1 : hopE (z - 1) true (fun _ : Fin n => (univ : Finset (Fin M))) (fun A' y => cav A' (fun c : Fin n → Fin M =>
      ((Q out)^[m] (cell out w z)) c (fun _ => mk out (z - 1 + y)))) ≤
      hopE (z - 1) true (fun _ : Fin n => (univ : Finset (Fin M))) (fun A' y => C1 *
        Real.exp (1 / 2 * D (insert (slot n (z - 1 + sg true * y)) ∅) A')) := by
    refine begin_mono (by omega) hA fun A' y hl => ?_
    set s : Unit → Walker := fun _ => mk out (z - 1 + y) with hs
    have e0 : z - 1 + sg true * (y : ℤ) = z - 1 + y := by simp [sg]
    have hland := hl.land
    rw [e0] at hland ⊢
    have hok : Ok A' s := ⟨hl.ne, fun _ => hland⟩
    have hwf : Wf s := fun _ => mk_wf _ _
    have hDD : DD A' s = D (insert (slot n (z - 1 + y)) ∅) A' := by
      unfold DD; rw [slots_unit]; rfl
    set d := DD A' s with hd
    have hd0 : 0 ≤ d := DD_nonneg _ _
    set r0 : ℝ := ((s ()).rest : ℝ) / M with hr0
    set δ : ℝ := r0 - z / M with hδ
    have hδe : δ = ((y : ℝ) - 1) / M := by
      rw [hδ, hr0, hs]
      change (((z - 1 + y : ℤ)) : ℝ) / M - z / M = _
      push_cast; ring
    have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hl.one
    have hδ0 : 0 ≤ δ := by rw [hδe]; exact div_nonneg (by linarith) hM.le
    have hδ1 : δ ≤ 1 + 2 * d := by
      have h3 := dist_le_of hl.one hl.lt hl.swept hnM (S := slots n s) (by
        rw [slots_unit, card_singleton]; omega)
      calc δ ≤ y / M := by rw [hδe]; gcongr; linarith
        _ ≤ _ := h3
    have h2 := E_le_T_iter (by omega) out m (F := cell out w z)
      (H := fun A s => C2 * (Real.exp (1 / 2 * DD A s) +
        (((s ()).rest : ℝ) / M - z / M) ^ 2 * ex (DD A s) / t ^ 2))
      (fun A s hs hw => by
        have := phase2_far hn hnM out w z hs.ne (hs.occ ()) (hw ())
        unfold DD; rw [slots_unit]; exact this) A' s hok hwf
    refine h2.trans ?_
    have h3 : ((T out)^[m] fun A s => C2 * (Real.exp (1 / 2 * DD A s) +
        (((s ()).rest : ℝ) / M - z / M) ^ 2 * ex (DD A s) / t ^ 2)) A' s ≤
        ((T out)^[m] fun A s => C2 * ((fun A s => (fun A s => Real.exp (1 / 2 * DD A s)) A s +
          (fun A s => 2 / t ^ 2 * wS r0 A s) A s) A s +
          (fun A s => 2 * δ ^ 2 / t ^ 2 * Real.exp (1 / 8 * DD A s)) A s)) A' s := by
      refine T_iter_mono (by omega) out m (fun A s _ _ => ?_) A' s hok hwf
      have h4 : (((s ()).rest : ℝ) / M - z / M) ^ 2 ≤
          2 * (((s ()).rest : ℝ) / M - r0) ^ 2 + 2 * δ ^ 2 := by
        have e : ((s ()).rest : ℝ) / M - z / M = (((s ()).rest : ℝ) / M - r0) + δ := by
          rw [hδ]; ring
        rw [e]; nlinarith [sq_nonneg (((s ()).rest : ℝ) / M - r0 - δ)]
      have h5 := ex_pos (DD A s)
      calc _ ≤ C2 * (Real.exp (1 / 2 * DD A s) +
            (2 * (((s ()).rest : ℝ) / M - r0) ^ 2 + 2 * δ ^ 2) * ex (DD A s) / t ^ 2) := by gcongr
        _ = _ := by unfold wS ex; ring
    refine h3.trans ?_
    rw [T_iter_mul, T_iter_add, T_iter_add, T_iter_mul, T_iter_mul]
    have g1 := T_iter_exp (by omega : 2 ≤ n) out (θ := 1 / 2) (by norm_num) le_rfl m hok hwf
    have g2 := weighted hn16 hnM out m hok hwf
    have g3 := T_iter_exp (by omega : 2 ≤ n) out (θ := 1 / 8) (by norm_num) (by norm_num) m hok hwf
    rw [Fintype.card_unit] at g1 g3
    calc _ ≤ C2 * ((Real.exp (1 / 2 * d) + Kr 1) + 2 / t ^ 2 * (Cw * (m / n +
          Real.exp (1 / 4 * d))) + 2 * δ ^ 2 / t ^ 2 * (ex d + Kr 1)) := by
          beta_reduce
          gcongr
          exact g3
      _ ≤ C1 * Real.exp (1 / 2 * d) := by
          refine cell_alg hC2.le (Kr_ge 1) Cw_nonneg t1 (one_le_ex hd0) ?_ ?_ hd0 (sq_le_ex hd0)
            hδ0 hδ1 hmt
          · unfold ex; rw [← Real.exp_add]; congr 1; ring
          · gcongr; norm_num
      _ = _ := by rw [hDD]
  refine h1.trans ?_
  rw [hopE_mul]
  have h5 := hopE_exp (θ := 1 / 2) (by norm_num) le_rfl (z - 1) true ∅
    (fun _ : Fin n => (univ : Finset (Fin M)))
  rw [D_univ_zero] at h5
  simp only [mul_zero, Real.exp_zero, mul_one] at h5
  have := C1_pos
  calc _ ≤ C1 * 2 := by gcongr
    _ = _ := by ring

end Coin
