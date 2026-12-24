import conjectures.hibbard_deletion_coin.Reveal4
import conjectures.hibbard_deletion_coin.Cell

/-! What one cell contributes for the textbook rule, averaged over everything. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The pair that starts at the first key at or after `z` and at the next key on the side `e`. -/
def pair (out : ℤ → Bool) (e : Bool) (c : Fin n → Fin M) (z : ℤ) : Fin 2 → Walker :=
  ![mk out (first c z), mk out (first c z + sg e * dist c (first c z) (sg e) (n * M) 1)]

/-- The contribution of the cell `z` to all keys. -/
noncomputable def cell4 (out : Way) (e : Bool) (w : ℕ) (z : ℤ) (c : Fin n → Fin M)
    (s : Fin 2 → Walker) : ℝ :=
  ∑ a, (itr (fun o => QQ 1 1 true o 0 1 e) out w (farF4 (tt n w) z)) c (quad out c a s)

lemma pair_pc {e : Bool} (out : Way) {A A' : Fin n → Finset (Fin M)} {p : ℤ} {y : ℕ}
    (h0 : A (slot n p) = {lev n M p}) (h : Leaf p e A A' y) :
    PC 0 1 e A' ![mk out p, mk out (p + sg e * y)] := by
  have e1 : sg e * sg e = 1 := by cases e <;> simp [sg]
  have e2 : sg e * (p + sg e * y - p) = y := by linear_combination (y : ℤ) * e1
  refine ⟨⟨h.ne, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact sub_singleton (h.sub _) h0 (h.ne _)
    · exact h.land
  · intro i
    fin_cases i <;> exact mk_wf _ _
  · change 0 < sg e * (p + sg e * y - p)
    rw [e2]; have := h.one; omega
  · change sg e * (p + sg e * y - p) ≤ n * M
    rw [e2]; exact_mod_cast h.lt.le

lemma slots_pair (e : Bool) (out : Way) (p : ℤ) (y : ℕ) :
    slots n ![mk out p, mk out (p + sg e * y)] =
      insert (slot n (p + sg e * y)) (insert (slot n p) ∅) := by
  ext j
  rw [mem_slots]
  simp only [Fin.exists_fin_succ, IsEmpty.exists_iff]
  simp [mk, eq_comm]
  tauto

lemma cell4_alg {C C' K t d q r : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C') (hK : 0 ≤ K) (ht : 1 ≤ t)
    (hd : 0 ≤ d) (hr : r ≤ 2048 * ex d) (hq : q ≤ t ^ 2) :
    C * ((Real.exp (1 / 2 * d) + K) + 1 / t ^ 2 * (C' * (r * ex d + (q + Real.exp (1 / 4 * d))))) ≤
      C * (1 + K + 2050 * C') * Real.exp (1 / 2 * d) := by
  have t2 : 1 ≤ t ^ 2 := by nlinarith
  have t0 : 0 < t ^ 2 := by linarith
  have e1 : ex d * ex d = Real.exp (1 / 4 * d) := by unfold ex; rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (1 / 4 * d) ≤ Real.exp (1 / 2 * d) := by gcongr; norm_num
  have e3 : 1 ≤ Real.exp (1 / 4 * d) := Real.one_le_exp (by positivity)
  set E := Real.exp (1 / 2 * d)
  have h1 : r * ex d ≤ 2048 * Real.exp (1 / 4 * d) := by
    rw [← e1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (ex_pos d).le
  have h2 : r * ex d + (q + Real.exp (1 / 4 * d)) ≤ t ^ 2 * (2050 * E) := by
    have : 1 * E ≤ t ^ 2 * E := by gcongr
    nlinarith
  have h3 : 1 / t ^ 2 * (C' * (r * ex d + (q + Real.exp (1 / 4 * d)))) ≤ C' * (2050 * E) := by
    calc _ ≤ 1 / t ^ 2 * (C' * (t ^ 2 * (2050 * E))) := by gcongr
      _ = _ := by field_simp
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  nlinarith

set_option maxHeartbeats 1000000 in
theorem E_cell4 : ∃ N : ℕ, ∃ C : ℝ, N0 ≤ N ∧ 1 ≤ C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M], N ≤ n → n ≤ M → ∀ (out o : Way) (e : Bool) (w m : ℕ),
      m ≤ w + n → ∀ z : ℤ, cav (fun _ => univ) (fun c : Fin n → Fin M =>
        (itr (fun o => QQ 1 1 true o 0 1 e) out m (cell4 o e w z)) c (pair out e c z)) ≤ C := by
  obtain ⟨N1, C1, hN1, hC1, hP⟩ := phase2_far4
  obtain ⟨N2, C2, hN2, hC2, hS⟩ := stay_weighted
  have hK := Kq_ge 2
  refine ⟨max N1 N2, 4 * (C1 * (1 + Kq 2 + 2050 * C2)), hN1.trans (le_max_left _ _), by
    nlinarith, ?_⟩
  intro n M _ _ hNn hnM out o e w m hm z
  have hn1 : N1 ≤ n := (le_max_left _ _).trans hNn
  have hn2 : N2 ≤ n := (le_max_right _ _).trans hNn
  have hn := hN1.trans hn1
  have hn16 : 16 ≤ n := by have := N0_ge'; omega
  have hn3 : 3 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM := M_pos' (M := M)
  have hA : ∀ i : Fin n, ((fun _ => univ : Fin n → Finset (Fin M)) i).Nonempty :=
    fun _ => univ_nonempty
  set t := tt n w with ht
  have t1 : 1 ≤ t := one_le_tt n w
  have t0 : 0 < t := by linarith
  have hmt : (m : ℝ) / n ≤ t ^ 2 := by
    rw [ht, tt_sq, div_add_one hnp.ne']
    gcongr
    exact_mod_cast hm
  set C3 := C1 * (1 + Kq 2 + 2050 * C2) with hC3
  have hC30 : 0 ≤ C3 := by rw [hC3]; have : 0 ≤ 1 + Kq 2 + 2050 * C2 := by linarith
                           exact mul_nonneg (by linarith) this
  unfold pair first
  rw [cav_hop (z - 1) true (fun _ => univ) (fun c y =>
    (itr (fun o => QQ 1 1 true o 0 1 e) out m (cell4 o e w z)) c ![mk out (z - 1 + y),
      mk out (z - 1 + y + sg e * dist c (z - 1 + y) (sg e) (n * M) 1)])]
  have h1 : hopE (z - 1) true (fun _ : Fin n => (univ : Finset (Fin M))) (fun A' y => cav A'
      (fun c : Fin n → Fin M => (itr (fun o => QQ 1 1 true o 0 1 e) out m (cell4 o e w z)) c
        ![mk out (z - 1 + y), mk out (z - 1 + y + sg e * dist c (z - 1 + y) (sg e) (n * M) 1)])) ≤
      hopE (z - 1) true (fun _ : Fin n => (univ : Finset (Fin M))) (fun A' y => C3 * 2 *
        Real.exp (1 / 2 * D (insert (slot n (z - 1 + sg true * y)) ∅) A')) := by
    refine begin_mono (by omega) hA fun A1 y hl => ?_
    have e0 : z - 1 + sg true * (y : ℤ) = z - 1 + y := by simp [sg]
    have hland := hl.land
    rw [e0] at hland ⊢
    set p := z - 1 + (y : ℤ) with hp
    rw [cav_hop p e A1 (fun c y' => (itr (fun o => QQ 1 1 true o 0 1 e) out m (cell4 o e w z)) c
      ![mk out p, mk out (p + sg e * y')])]
    have h2 : hopE p e A1 (fun A' y' => cav A' fun c =>
        (itr (fun o => QQ 1 1 true o 0 1 e) out m (cell4 o e w z)) c ![mk out p, mk out (p + sg e * y')]) ≤
        hopE p e A1 (fun A' y' => C3 *
          Real.exp (1 / 2 * D (insert (slot n (p + sg e * y')) (insert (slot n p) ∅)) A')) := by
      refine hopE_mono (by omega) hl.ne hland fun A2 y' hl' => ?_
      have hpc := pair_pc out hland hl'
      set s : Fin 2 → Walker := ![mk out p, mk out (p + sg e * y')] with hs
      have hDD : DD A2 s = D (insert (slot n (p + sg e * y')) (insert (slot n p) ∅)) A2 := by
        unfold DD; rw [hs, slots_pair]
      rw [← hDD]
      set d := DD A2 s with hd
      have hd0 : 0 ≤ d := DD_nonneg _ _
      have hcard : 2 * (slots n s).card ≤ n := by
        have := card_slots_le (n := n) s
        rw [Fintype.card_fin] at this
        omega
      have b1 : (y : ℝ) / M ≤ 1 + 2 * d := dist_le_of hl.one hl.lt
        (fun x x1 x2 hx => hl.swept x x1 x2 (hl'.sub _ hx)) hnM hcard
      have b2 : (y' : ℝ) / M ≤ 1 + 2 * d := hl'.dist_le hnM hcard
      have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hl.one
      have b3 : (((s 1).rest : ℝ) / M - z / M) ^ 2 ≤ 2048 * ex d := by
        have e1 : ((s 1).rest : ℝ) / M - z / M = (y - 1) / M + (sg e : ℝ) * (y' / M) := by
          change (((z - 1 + y + sg e * y' : ℤ)) : ℝ) / M - z / M = _
          push_cast; ring
        have b4 : (0 : ℝ) ≤ (y - 1) / M := div_nonneg (by linarith) hM.le
        have b5 : ((y : ℝ) - 1) / M ≤ 1 + 2 * d := le_trans (by gcongr; linarith) b1
        have b6 : (0 : ℝ) ≤ (y' : ℝ) / M := by positivity
        have b7 := sq_le_ex hd0
        have b8 := sg_sq e
        rw [e1]
        have b9 : ((y - 1) / M + (sg e : ℝ) * (y' / M)) ^ 2 ≤ 2 * ((y - 1) / M) ^ 2 +
            2 * (y' / M : ℝ) ^ 2 := by
          have : ((sg e : ℝ) * (y' / M)) ^ 2 = (y' / M : ℝ) ^ 2 := by rw [mul_pow, b8, one_mul]
          nlinarith [sq_nonneg ((y - 1) / M - (sg e : ℝ) * (y' / M) : ℝ)]
        have b10 : ((y - 1) / M : ℝ) ^ 2 ≤ (2 * (1 + d)) ^ 2 := by gcongr; linarith
        have b11 : (y' / M : ℝ) ^ 2 ≤ (2 * (1 + d)) ^ 2 := by gcongr; linarith
        nlinarith
      have hcl := cl_pc (n := n) (M := M) (ι := Fin 2) hn3 out (u := 0) (v := 1) (by decide) e
      have h3 := EE_le (by omega : 2 ≤ n) zero_le_one hcl (F := cell4 o e w z)
        (H := fun A s => C1 * (fun A s => (fun A s => Real.exp (1 / 2 * DD A s)) A s +
          (fun A s => 1 / t ^ 2 * wG 1 (z / M : ℝ) A s) A s) A s)
        (fun A s h => by
          refine (hP n M hn1 hnM o e w z A s h).trans (le_of_eq ?_)
          rw [← ht]
          unfold wG fx ex
          ring) m A2 s hpc
      rw [TT_iter_mul, TT_iter_add, TT_iter_mul] at h3
      have g1 := TT_iter_exp (θ := 1 / 2) hn3 (tr := true) out (0 : Fin 2) 1 e (by norm_num) le_rfl m
        hpc.ok hpc.wf
      have g2 := hS n M hn2 hnM out e m (z / M) A2 s hpc
      rw [Fintype.card_fin] at g1
      have g1' : (itr (fun o => TT 1 1 true o 0 1 e) out m fun A s => Real.exp (1 / 2 * DD A s)) A2 s ≤
          Real.exp (1 / 2 * d) + Kq 2 := by
        refine g1.trans ?_
        have k1 := one_sub_inv' n
        have k2 := pow_le_one₀ k1.1 k1.2 (n := m)
        have k3 := Real.exp_pos (1 / 2 * d)
        nlinarith
      have h4 := cell4_alg (C := C1) (C' := C2) (K := Kq 2) hC1 hC2 (by linarith) t1 hd0 b3 hmt
      refine h3.trans (le_trans ?_ h4)
      refine mul_le_mul_of_nonneg_left (add_le_add g1' ?_) (by linarith)
      exact mul_le_mul_of_nonneg_left g2 (by positivity)
    refine h2.trans ?_
    rw [hopE_mul]
    have h5 := hopE_exp (θ := 1 / 2) (by norm_num) le_rfl p e (insert (slot n p) ∅) A1
    calc _ ≤ C3 * (2 * Real.exp (1 / 2 * D (insert (slot n p) ∅) A1)) := by gcongr
      _ = _ := by ring
  refine h1.trans ?_
  rw [hopE_mul]
  have h5 := hopE_exp (θ := 1 / 2) (by norm_num) le_rfl (z - 1) true ∅
    (fun _ : Fin n => (univ : Finset (Fin M)))
  rw [D_univ_zero] at h5
  simp only [mul_zero, Real.exp_zero, mul_one] at h5
  calc _ ≤ C3 * 2 * 2 := by gcongr
    _ = _ := by ring

end Coin
