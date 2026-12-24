import conjectures.meir_moser_squares.SoundGrid4

/-!
**The checker is right, part 11**: the cells of a grid as ends.
-/

namespace MeirMoser.Check

open Finset

variable {T : Tab} {N : ℕ} {S₀ : Multiset (ℝ × ℝ)} {C : ℕ → ℝ} {r : ℕ}

theorem inv_dec {a b d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ d) : 1 / b - 1 / (b + d) ≤ 1 / a - 1 / (a + d) := by
  have hb := ha.trans_le hab
  rw [div_sub_div _ _ hb.ne' (by positivity), div_sub_div _ _ ha.ne' (by positivity)]
  have e1 : 1 * (b + d) - b * 1 = d := by ring
  have e2 : 1 * (a + d) - a * 1 = d := by ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_left hd (by positivity) (mul_le_mul hab (by linarith) (by positivity) hb.le)

theorem mv_fams {W H W' H' : ℕ → ℝ} (h : ∀ t, Mv {(W t, H t)} ∅ {(W' t, H' t)}) : ∀ k, Mv (fams k W H) ∅ (fams k W' H') := by
  intro k
  induction k generalizing W H W' H' with
  | zero => exact Mv.refl _
  | succ k ih => rw [fams_succ, fams_succ]; simpa using (h 0).par (ih fun t => h (t + 1)) (by simp)

theorem mv_sum {F G : ℕ → Multiset (ℝ × ℝ)} (h : ∀ j, Mv (F j) ∅ (G j)) : ∀ n, Mv (∑ j ∈ range n, F j) ∅ (∑ j ∈ range n, G j) := by
  intro n
  induction n with
  | zero => exact Mv.refl _
  | succ n ih => rw [sum_range_succ, sum_range_succ]; simpa using ih.par (h n) (by simp)

theorem fst_sum (F : ℕ → Multiset (ℝ × ℝ)) : ∀ n, ((∑ j ∈ range n, F j).map Prod.fst).sum = ∑ j ∈ range n, ((F j).map Prod.fst).sum := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, sum_range_succ, Multiset.map_add, Multiset.sum_add, ih]

theorem fams_fst (k : ℕ) (W H : ℕ → ℝ) : ((fams k W H).map Prod.fst).sum = ∑ t ∈ range k, W t := by
  unfold fams; rw [Multiset.map_map]; rfl

variable {l : Bl}

theorem cell_w0 (ok : BlOk r l) (i j : ℕ) : 0 ≤ (cellF r l i j).1 := sub_nonneg.2 (rsF_anti ok i (j + 1))
theorem cell_h0 (ok : BlOk r l) (i j : ℕ) : 0 ≤ (cellF r l i j).2 :=
  sub_nonneg.2 (hsum_anti ((show 1 ≤ col r l 0 from col_pos ok).trans (col_mono ok (Nat.zero_le j))) (by have := col_grow ok j; omega) (i + 1))

theorem col_real (ok : BlOk r l) (j : ℕ) : (0 : ℝ) < col r l 0 ∧ (col r l 0 : ℝ) ≤ col r l j :=
  ⟨by exact_mod_cast col_pos ok, by exact_mod_cast col_mono ok (Nat.zero_le j)⟩

/-- The cells are narrow. -/
theorem cell_narrow (ok : BlOk r l) (i j : ℕ) : (cellF r l i j).1 ≤ ncol l / ((col r l 0 : ℝ) * col r l 0) := by
  show rsF r l i (j + 1) - rsF r l (i + 1) (j + 1) ≤ _
  unfold rsF
  rw [← sum_sub_distrib]
  have h : ∀ v ∈ Ico (j + 1) (ncol l), 1 / ((col r l v + i : ℕ) : ℝ) - 1 / ((col r l v + (i + 1) : ℕ) : ℝ) ≤ 1 / ((col r l 0 : ℝ) * col r l 0) := fun v _ => by
    obtain ⟨h0, h1⟩ := col_real ok v
    have := inv_dec h0 (h1.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))) zero_le_one
    push_cast
    rw [← add_assoc]
    refine this.trans ?_
    rw [div_sub_div _ _ h0.ne' (by positivity)]
    rw [show 1 * ((col r l 0 : ℝ) + 1) - col r l 0 * 1 = 1 by ring]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (by linarith) h0.le)
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one_div, Nat.card_Ico]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (by positivity)

theorem tri (n : ℕ) (x : ℝ) : ∑ i ∈ range (n - 1), ((i + 1 : ℕ) : ℝ) * x = ((n * (n - 1) : ℕ) : ℝ) * x / 2 := by
  rw [← sum_mul, ← Nat.cast_sum]
  have h : (∑ i ∈ range (n - 1), (i + 1)) * 2 = n * (n - 1) := by
    cases n with
    | zero => rfl
    | succ n =>
      have := sum_range_id_mul_two (n + 1)
      rw [sum_range_succ' (fun i => i)] at this
      simpa using this
  rw [← h]; push_cast; ring

theorem cells_w (ok : BlOk r l) (hr : 1 ≤ r) : ∑ j ∈ range (ncol l - 1), ∑ i ∈ range (r - 1), (cellF r l i j).1 ≤
    ((ncol l * (ncol l - 1) : ℕ) : ℝ) * (1 / (col r l 0 : ℝ) - 1 / ((col r l 0 + r - 1 : ℕ) : ℝ)) / 2 := by
  rw [← tri, ← sum_range_reflect (fun i => ((i + 1 : ℕ) : ℝ) * _)]
  refine sum_le_sum fun j hj => ?_
  have hj := mem_range.1 hj
  have e1 : ∑ i ∈ range (r - 1), (cellF r l i j).1 = rsF r l 0 (j + 1) - rsF r l (r - 1) (j + 1) := sum_range_sub' (fun i => rsF r l i (j + 1)) (r - 1)
  rw [e1]
  unfold rsF
  rw [← sum_sub_distrib]
  have h : ∀ v ∈ Ico (j + 1) (ncol l), 1 / ((col r l v + 0 : ℕ) : ℝ) - 1 / ((col r l v + (r - 1) : ℕ) : ℝ) ≤ 1 / (col r l 0 : ℝ) - 1 / ((col r l 0 + r - 1 : ℕ) : ℝ) := fun v _ => by
    obtain ⟨h0, h1⟩ := col_real ok v
    have := inv_dec h0 h1 (Nat.cast_nonneg (r - 1))
    rw [Nat.add_zero, show col r l 0 + r - 1 = col r l 0 + (r - 1) by omega, Nat.cast_add, Nat.cast_add]
    exact this
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show ncol l - 1 - 1 - j + 1 = ncol l - (j + 1) by omega]

theorem cells_h (ok : BlOk r l) (hl : l ≠ []) : ∑ j ∈ range (ncol l - 1), ∑ i ∈ range (r - 1), (cellF r l i j).2 ≤
    ((r * (r - 1) : ℕ) : ℝ) * (1 / (col r l 0 : ℝ) - 1 / ((fin' r l - r : ℕ) : ℝ)) / 2 := by
  have hc := ncol_pos ok hl
  rw [← tri, sum_comm]
  refine sum_le_sum fun i _ => ?_
  have e1 : ∑ j ∈ range (ncol l - 1), (cellF r l i j).2 = hsum (col r l 0) (i + 1) - hsum (col r l (ncol l - 1)) (i + 1) :=
    sum_range_sub' (fun j => hsum (col r l j) (i + 1)) (ncol l - 1)
  have e2 : fin' r l - r = col r l (ncol l - 1) := by rw [← col_fin ok hc]; omega
  rw [e1, e2]
  unfold hsum
  rw [← sum_sub_distrib]
  obtain ⟨h0, h1⟩ := col_real ok (ncol l - 1)
  have h : ∀ u ∈ range (i + 1), 1 / ((col r l 0 + u : ℕ) : ℝ) - 1 / ((col r l (ncol l - 1) + u : ℕ) : ℝ) ≤ 1 / (col r l 0 : ℝ) - 1 / (col r l (ncol l - 1) : ℝ) := fun u _ => by
    have := inv_dec h0 (le_add_of_nonneg_right (Nat.cast_nonneg u)) (sub_nonneg.2 h1)
    rw [Nat.cast_add, Nat.cast_add]
    rw [show (col r l 0 : ℝ) + u + (col r l (ncol l - 1) - col r l 0) = col r l (ncol l - 1) + u by ring, show (col r l 0 : ℝ) + (col r l (ncol l - 1) - col r l 0) = col r l (ncol l - 1) by ring] at this
    exact this
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul, card_range]

theorem diff_up {a m : ℕ} (ha : 1 ≤ a) : U * (1 / (a : ℝ) - 1 / (m : ℝ)) ≤ ((inv a + 1 - inv m : ℕ) : ℝ) := by
  have h1 := lt_inv ha; have h2 := inv_le m
  have h3 : ((inv a + 1 : ℕ) : ℝ) ≤ ((inv a + 1 - inv m : ℕ) : ℝ) + inv m := by exact_mod_cast (by omega)
  push_cast at h3
  rw [mul_sub]; linarith

theorem cells_sound {K : Mc} {cm a₀ pe c : ℕ} {s : Stk} {t A cur : ℕ} {tp : List ℕ} {V : ℕ} {tr : Tr} {L : Ld} {S : Multiset (ℝ × ℝ)} (hr : 1 ≤ r) (ok : BlOk r l) (hl : l ≠ [])
    (ha : a₀ = col r l 0) (hpe : pe = fin' r l) (hc0 : c = ncol l) (hs : StkR s S) (hL : TrOk tr L) (hi : Inv T S₀ C (S + cellsF r l) t A V L)
    (hc : cells K r cm a₀ pe c (up l) (inv a₀ + 1) s t A cur tp V tr = true) : Reach T S₀ C K := by
  have ha1 : 1 ≤ a₀ := ha ▸ col_pos ok
  unfold cells at hc
  rw [br_eq] at hc
  split_ifs at hc with h0
  · subst hc0
    exact pop_sound (cls_all hr ok hs) hL (by rw [add_comm]; exact hi) hc
  · rw [br_and, ble_iff] at hc
    obtain ⟨hTT, hc⟩ := hc
    simp only [n_add, n_sub, n_mul, n_div, n_succ] at hTT hc
    set En : ℕ → Multiset (ℝ × ℝ) := fun j => fams (r - 1) (fun i => max (cellF r l i j).1 (cellF r l i j).2) (fun i => min (cellF r l i j).1 (cellF r l i j).2) with hEn
    have hmv : Mv (S + cellsF r l) ∅ (S + ∑ j ∈ range (ncol l - 1), En j) := by
      rw [cellsF_eq]
      refine Mv.add_left (mv_sum (fun j => mv_fams (fun i => ?_) _) _)
      rcases le_total (cellF r l i j).1 (cellF r l i j).2 with k | k
      · rw [max_eq_right k, min_eq_left k]; exact mv_swap _ _
      · rw [max_eq_left k, min_eq_right k]; exact Mv.refl _
    refine pop_sound hs hL ((hi.move hmv).ends (fun x hx => ?_) ?_) hc
    · obtain ⟨j, _, hx⟩ := Multiset.mem_sum.1 hx
      rw [hEn] at hx
      unfold fams at hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
      refine ⟨le_min (cell_w0 ok i j) (cell_h0 ok i j), min_le_max, (min_le_left _ _).trans (TT_le ?_ hTT)⟩
      refine le_trans ?_ (lt_div_succ (c * U) (a₀ * a₀) (by positivity)).le
      have := mul_le_mul_of_nonneg_left (cell_narrow ok i j) U_pos.le
      refine this.trans (le_of_eq ?_)
      rw [hc0, ha]; push_cast; ring
    · rw [fst_sum]
      have h1 : ∑ j ∈ range (ncol l - 1), ((En j).map Prod.fst).sum ≤ ∑ j ∈ range (ncol l - 1), ∑ i ∈ range (r - 1), ((cellF r l i j).1 + (cellF r l i j).2) :=
        sum_le_sum fun j _ => by
          rw [hEn, fams_fst]
          exact sum_le_sum fun i _ => max_le (le_add_of_nonneg_right (cell_h0 ok i j)) (le_add_of_nonneg_left (cell_w0 ok i j))
      simp only [sum_add_distrib] at h1
      have h2 := cells_w ok hr
      have h3 := cells_h (r := r) ok hl
      have d1 := diff_up (a := a₀) (m := a₀ + r - 1) ha1
      have d2 := diff_up (a := a₀) (m := pe - r) ha1
      rw [← ha] at h2 h3
      rw [← hpe] at h3
      rw [← hc0] at h1 h2 h3 ⊢
      generalize ∑ j ∈ range (c - 1), ((En j).map Prod.fst).sum = Z0 at *
      generalize ∑ j ∈ range (c - 1), ∑ i ∈ range (r - 1), (cellF r l i j).1 = Z1 at *
      generalize ∑ j ∈ range (c - 1), ∑ i ∈ range (r - 1), (cellF r l i j).2 = Z2 at *
      generalize inv a₀ + 1 - inv (a₀ + r - 1) = Q at *
      generalize inv a₀ + 1 - inv (pe - r) = P at *
      generalize 1 / (a₀ : ℝ) - 1 / ((a₀ + r - 1 : ℕ) : ℝ) = q at *
      generalize 1 / (a₀ : ℝ) - 1 / ((pe - r : ℕ) : ℝ) = p at *
      generalize r * (r - 1) = rr at *
      generalize c * (c - 1) = cc at *
      refine le_trans ?_ (lt_div_succ (rr * P + cc * Q) 2 (by norm_num)).le
      have d1' := mul_le_mul_of_nonneg_left d1 (Nat.cast_nonneg (α := ℝ) cc)
      have d2' := mul_le_mul_of_nonneg_left d2 (Nat.cast_nonneg (α := ℝ) rr)
      have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3)) U_pos.le
      refine this.trans ?_
      rw [Nat.cast_ofNat, le_div_iff₀ (by norm_num)]
      push_cast
      calc (U : ℝ) * (cc * q / 2 + rr * p / 2) * 2 = cc * (U * q) + rr * (U * p) := by ring
        _ ≤ _ := by linarith

end MeirMoser.Check
