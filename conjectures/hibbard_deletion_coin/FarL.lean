import conjectures.hibbard_deletion_coin.Split

/-! The contribution of a cell to the keys that are farther than `l`. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

lemma cav_far_l (hnM : n ≤ M) {l : ℝ} (hl : 1 ≤ l) (t : ℝ) (z : ℤ) (k0 : ℝ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) :
    cav A (fun c => farF l z c s) ≤ 27648 / ((k0 - z / M) ^ 2 + l ^ 2) *
      (uu n s * ((way (M := M) 0 (z / M) s + way (M := M) 1 k0 s + t ^ 2) * e16 (DD A s))) := by
  have hM := M_pos' (M := M)
  have hD := DD_nonneg A s
  have hu := uu_nonneg (n := n) s
  have he := e16_pos (DD A s)
  have w0 := way_nonneg (M := M) 0 (z / M) s
  have w1 := way_nonneg (M := M) 1 k0 s
  have hden : 0 < (k0 - z / M) ^ 2 + l ^ 2 := by positivity
  unfold farF
  rw [cav_const_mul]
  rw [show ∀ a b c : ℝ, a * (b * c) = b * (a * c) by intros; ring]
  refine mul_le_mul_of_nonneg_left ?_ hu
  split_ifs with hc
  swap
  · rw [cav_const h.ne]; positivity
  obtain ⟨h1, h2⟩ := hc
  set v : ℝ := ((s 1).rest : ℝ) with hv
  set y : ℝ := (v - z) / M with hy
  have hy1 : l ≤ y := by rw [hy, le_div_iff₀ hM]; exact h1
  have hy0 : 0 < y := by linarith
  have e1 : v - z = y * M := by rw [hy]; field_simp
  rw [cav_const_mul]
  have h3 := cav_num hnM h.ne (s 1).rest (h := 4 * (v - z)) (by rw [e1]; positivity)
  have h4 := sum_cj_le A s
  simp only [Fintype.card_fin] at h4
  push_cast at h4
  have h5 : cav A (fun c => num c (s 1).rest (4 * (v - z))) ≤ 8 * y + 8 + 2 * DD A s := by
    refine h3.trans ?_
    have : 2 * (4 * (v - z)) / M = 8 * y := by rw [e1]; field_simp; norm_num
    rw [this]; linarith
  have h6 : 3 * M / (v - z) = 3 / y := by rw [e1]; field_simp
  rw [h6]
  have h7 : 3 / y * cav A (fun c => num c (s 1).rest (4 * (v - z))) ≤ 768 * e16 (DD A s) := by
    calc _ ≤ 3 / y * (8 * y + 8 + 2 * DD A s) := by gcongr
      _ = 24 + (24 + 6 * DD A s) / y := by field_simp; ring
      _ ≤ 24 + (24 + 6 * DD A s) := by
        gcongr; exact div_le_self (by positivity) (by linarith)
      _ ≤ _ := by have := one_add_le_e16 hD; linarith
  refine h7.trans ?_
  have h8 : (k0 - z / M) ^ 2 + l ^ 2 ≤ 36 * (way (M := M) 0 (z / M) s + way (M := M) 1 k0 s + t ^ 2) := by
    have e2 : way (M := M) 1 k0 s = (v / M - k0) ^ 2 := rfl
    have e3 : way (M := M) 0 (z / M) s = ((s 0).rest / M - z / M) ^ 2 := rfl
    have h9 : y ^ 2 ≤ 9 * way (M := M) 0 (z / M) s := by
      have h10 : y / 3 ≤ |((s 0).rest : ℝ) / M - z / M| := by
        rw [← sub_div, abs_div, abs_of_pos hM, le_div_iff₀ hM]
        calc y / 3 * M = (v - z) / 3 := by rw [e1]; ring
          _ ≤ _ := h2
      have h11 : (y / 3) ^ 2 ≤ |((s 0).rest : ℝ) / M - z / M| ^ 2 := by gcongr
      rw [sq_abs, ← e3] at h11
      linarith
    have h12 : k0 - z / M = -(v / M - k0) + y := by rw [hy]; ring
    have h13 : (k0 - z / M) ^ 2 ≤ 2 * way (M := M) 1 k0 s + 2 * y ^ 2 := by
      rw [h12, e2]; nlinarith [sq_nonneg (v / M - k0 + y)]
    have h14 : l ^ 2 ≤ y ^ 2 := by gcongr
    have h15 := sq_nonneg t
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 768 * e16 (DD A s))
  linarith

/-- The mean contribution of a cell. -/
lemma E_far_l (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ) {l : ℝ} (hl : 1 ≤ l) (z : ℤ)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (h : Ok A s) (hw : Wf s)
    (hs : (s 1).loc ≤ (s 2).loc) :
    E out w (farF l z) A s ≤
      27648 / (((s 1).rest / M - z / M) ^ 2 + l ^ 2) *
        (Cz16 * (tt n w * G1 A s + way (M := M) 0 (z / M) s * Ge A s / tt n w)) := by
  have hn2 : 2 ≤ n := by have := N0_ge'; omega
  have h1 := E_le_T_iter hn2 out w (F := farF l z)
    (H := fun A s' => 27648 / (((s 1).rest / M - z / M) ^ 2 + l ^ 2) *
      (fun A s' => uu n s' * ((way (M := M) 0 (z / M) s' +
        way (M := M) 1 ((s 1).rest / M) s' + tt n w ^ 2) * e16 (DD A s'))) A s')
    (fun A s h _ => cav_far_l hnM hl (tt n w) z _ h) A s h hw
  rw [T_iter_mul] at h1
  refine h1.trans ?_
  have := tt_pos n w
  exact mul_le_mul_of_nonneg_left (all16 hn hnM out w (z / M) h hw hs) (by positivity)

/-- What a cell contributes, seen from the time when the keys of the window are all there. -/
theorem phase2_far_l (hn : N0 ≤ n) (hnM : n ≤ M) (out : Way) (w : ℕ) {l : ℝ} (hl : 1 ≤ l) (z : ℤ)
    {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty) {x : Walker}
    (hx : A (slot n x.loc) = {lev n M x.loc}) (hw : x.live = true → x.rest = x.loc) :
    cav A (fun c => ∑ a, (itr Q out w (farF l z)) c (trip out c a x)) ≤
      C2 * (2 * (tt n w / l)) * (Real.exp (1 / 2 * D {slot n x.loc} A) +
        ((x.rest : ℝ) / M - z / M) ^ 2 * ex (D {slot n x.loc} A) / tt n w ^ 2) := by
  have hn6 : 6 ≤ n := by have := N0_ge'; omega
  set d := D {slot n x.loc} A with hd
  have hd0 : 0 ≤ d := D_nonneg _ _
  set t := tt n w with ht
  have t1 : 1 ≤ t := one_le_tt n w
  have t0 : 0 < t := by linarith
  have l0 : 0 < l := by linarith
  set W := ((x.rest : ℝ) / M - z / M) ^ 2 with hW
  have hW0 : 0 ≤ W := sq_nonneg _
  have hC := Cz16_pos
  set R := 27648 * (Cz16 * (18 * t * Real.exp (1 / 4 * d) + 66 * W * e16 d / t)) with hR
  have hR0 : 0 ≤ R := by have := e16_pos d; positivity
  rw [cav_sum]
  have h1 : ∀ a, cav A (fun c => (itr Q out w (farF l z)) c (trip out c a x)) ≤
      (∑ u ∈ A a, 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + l ^ 2) * R) / ((A a).card : ℝ) := by
    intro a
    refine trip_avg hA out a (fun _ => x) _ fun u hu => ?_
    set A1 := update A a {u} with hA1
    have hA1ne : ∀ i, (A1 i).Nonempty := by
      intro i
      by_cases hi : i = a
      · subst hi; simp [hA1]
      · simpa [hA1, hi] using hA i
    have hx1 : A1 (slot n x.loc) = {lev n M x.loc} := by
      by_cases hi : slot n x.loc = a
      · rw [hA1, hi, update_self]
        rw [hi] at hx
        rw [hx, mem_singleton] at hu
        rw [hu]
      · rw [hA1, update_of_ne hi]; exact hx
    have h0 : A1 (slot n (pos a u)) = {lev n M (pos a u)} := by
      rw [slot_pos, lev_pos, hA1, update_self]
    set g := 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + l ^ 2) with hg
    have hg0 : 0 ≤ g := by positivity
    set S : Finset (Fin n) := {slot n x.loc, a} with hS
    have hDS : D S A1 ≤ d := by
      rw [hA1, D_update_mem A {u} (by simp [hS])]
      exact D_anti (by simp [hS]) A
    have h2 : hopE (pos a u) true A1 (fun A' y => cav A' fun c =>
        (itr Q out w (farF l z)) c ![x, mk out (pos a u), mk out (pos a u + sg true * y)]) ≤
        hopE (pos a u) true A1 (fun A' y =>
          g * 27648 * Cz16 * (9 * t) *
            Real.exp (1 / 4 * D (insert (slot n (pos a u + sg true * y)) S) A') +
          g * 27648 * Cz16 * (33 * W / t) *
            Real.exp (1 / 16 * D (insert (slot n (pos a u + sg true * y)) S) A')) := by
      refine hopE_mono (by omega) hA1ne h0 fun A' y hlf => ?_
      obtain ⟨k1, k2, k3, k4, k5⟩ := trip_state hn6 hnM out hu hx1 hw hlf
      have h3 := E_far_l hn hnM out w hl z k1 k2 k3
      refine h3.trans ?_
      rw [← ht]
      have k6 := G1_le k4
      have k7 := Ge_le k4
      have e1 : way (M := M) 0 (z / M) ![x, mk out (pos a u), mk out (pos a u + sg true * y)] =
          W := rfl
      rw [e1]
      change 27648 / (((pos a u : ℤ) / M - z / M : ℝ) ^ 2 + l ^ 2) * _ ≤ _
      unfold e16 at k7
      unfold DD at k6 k7
      rw [k5] at k6 k7
      calc _ ≤ 27648 / (((pos a u : ℤ) / M - z / M : ℝ) ^ 2 + l ^ 2) *
            (Cz16 * (t * (9 * Real.exp (1 / 4 *
              D (insert (slot n (pos a u + sg true * y)) S) A')) +
              W * (33 * Real.exp (1 / 16 *
              D (insert (slot n (pos a u + sg true * y)) S) A')) / t)) := by gcongr
        _ = _ := by rw [hg]; ring
    refine h2.trans ?_
    rw [hopE_add, hopE_mul, hopE_mul]
    have h4 := hopE_exp (θ := 1 / 4) (by norm_num) (by norm_num) (pos a u) true S A1
    have h5 := hopE_exp (θ := 1 / 16) (by norm_num) (by norm_num) (pos a u) true S A1
    have h6 : Real.exp (1 / 4 * D S A1) ≤ Real.exp (1 / 4 * d) := by gcongr
    have h7 : Real.exp (1 / 16 * D S A1) ≤ e16 d := by unfold e16; gcongr
    calc _ ≤ g * 27648 * Cz16 * (9 * t) * (2 * Real.exp (1 / 4 * d)) +
          g * 27648 * Cz16 * (33 * W / t) * (2 * e16 d) := by
          gcongr
          · exact h4.trans (by gcongr)
          · exact h5.trans (by gcongr)
      _ = g * R := by rw [hR]; ring
  refine (sum_le_sum fun a _ => h1 a).trans ?_
  have h2 : ∀ a, (∑ u ∈ A a, 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + l ^ 2) * R) /
      ((A a).card : ℝ) = R * ((∑ u ∈ A a, 1 / (((pos a u : ℝ) / M - z / M) ^ 2 + l ^ 2)) /
      ((A a).card : ℝ)) := fun a => by rw [← sum_mul]; ring
  rw [sum_congr rfl fun a _ => h2 a, ← mul_sum]
  have h3 := sum_keys hnM hl z hA
  have h4 : ∑ i, cj A i ≤ d + 1 := by
    have := D_le_add {slot n x.loc} ∅ A
    unfold D at this
    rw [compl_empty, card_singleton] at this
    rw [hd]; unfold D; push_cast at this; linarith
  have h5 : (16 + 2 * ∑ i, cj A i) / l ≤ 18 * (1 + d) / l := by gcongr; linarith
  refine (mul_le_mul_of_nonneg_left (h3.trans h5) hR0).trans ?_
  have h6 : 1 + d ≤ 4 * Real.exp (1 / 4 * d) := by
    have := Real.add_one_le_exp (1 / 4 * d); linarith
  have h7 := one_add_le_e16 hd0
  have h8 : (1 + d) * Real.exp (1 / 4 * d) ≤ 4 * Real.exp (1 / 2 * d) := by
    calc _ ≤ 4 * Real.exp (1 / 4 * d) * Real.exp (1 / 4 * d) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h9 : (1 + d) * e16 d ≤ 16 * ex d := by
    have := e16_pos d
    calc _ ≤ 16 * e16 d * e16 d := by gcongr
      _ = _ := by rw [mul_assoc, e16_sq]
  have e1 : R * (18 * (1 + d) / l) = 18 * 27648 * Cz16 * (t / l) * (18 * ((1 + d) * Real.exp (1 / 4 * d)) +
      66 * (W / t ^ 2) * ((1 + d) * e16 d)) := by rw [hR]; field_simp
  rw [e1]
  have hq : 0 ≤ W / t ^ 2 := by positivity
  calc _ ≤ 18 * 27648 * Cz16 * (t / l) * (18 * (4 * Real.exp (1 / 2 * d)) +
        66 * (W / t ^ 2) * (16 * ex d)) := by gcongr
    _ ≤ 18 * 27648 * Cz16 * (t / l) * (1056 * Real.exp (1 / 2 * d) + 1056 * (W / t ^ 2 * ex d)) := by
        have := Real.exp_pos (1 / 2 * d)
        gcongr ?_ * ?_
        linarith
    _ = _ := by unfold C2; ring

/-- The contribution of the cell `z` to all keys farther than `l`. -/
noncomputable def cellL (out : Way) (w : ℕ) (l : ℝ) (z : ℤ) (c : Fin n → Fin M)
    (x : Unit → Walker) : ℝ :=
  ∑ a, (itr Q out w (farF l z)) c (trip out c a (x ()))

theorem E_cell_l (hn : N0 ≤ n) (hnM : n ≤ M) (out o : Way) (w m : ℕ) (hm : m ≤ w + n) {l : ℝ} (hl1 : 1 ≤ l)
    (z : ℤ) :
    cav (fun _ => univ) (fun c : Fin n → Fin M =>
      (itr Q out m (cellL o w l z)) c (fun _ => mk out (first c z))) ≤ 2 * (C1 * (2 * (tt n w / l))) := by
  have hn16 : 16 ≤ n := by have := N0_ge'; omega
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM := M_pos' (M := M)
  have hA : ∀ i : Fin n, ((fun _ => univ : Fin n → Finset (Fin M)) i).Nonempty :=
    fun _ => univ_nonempty
  have hC2' := C2_pos
  set t := tt n w with ht
  have t1 : 1 ≤ t := one_le_tt n w
  have t0 : 0 < t := by linarith
  have l0 : 0 < l := by linarith
  set D2 := C2 * (2 * (t / l)) with hD2
  have hC2 : 0 < D2 := by positivity
  set D1 := C1 * (2 * (t / l)) with hD1
  have eD : D1 = D2 * (1025 * (1 + Kr 1) + 4 * Cw) := by rw [hD1, hD2]; unfold C1; ring
  have hmt : (m : ℝ) / n ≤ t ^ 2 := by
    rw [ht, tt_sq, div_add_one hnp.ne']
    gcongr
    exact_mod_cast hm
  unfold first
  rw [cav_hop (z - 1) true (fun _ => univ) (fun c y => (itr Q out m (cellL o w l z)) c
    (fun _ => mk out (z - 1 + y)))]
  have h1 : hopE (z - 1) true (fun _ : Fin n => (univ : Finset (Fin M))) (fun A' y => cav A' (fun c : Fin n → Fin M =>
      (itr Q out m (cellL o w l z)) c (fun _ => mk out (z - 1 + y)))) ≤
      hopE (z - 1) true (fun _ : Fin n => (univ : Finset (Fin M))) (fun A' y => D1 *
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
    have h2 := E_le_T_iter (by omega) out m (F := cellL o w l z)
      (H := fun A s => D2 * (Real.exp (1 / 2 * DD A s) +
        (((s ()).rest : ℝ) / M - z / M) ^ 2 * ex (DD A s) / t ^ 2))
      (fun A s hs hw => by
        have := phase2_far_l hn hnM o w hl1 z hs.ne (hs.occ ()) (hw ())
        unfold DD; rw [slots_unit]; exact this) A' s hok hwf
    refine h2.trans ?_
    have h3 : (itr T out m fun A s => D2 * (Real.exp (1 / 2 * DD A s) +
        (((s ()).rest : ℝ) / M - z / M) ^ 2 * ex (DD A s) / t ^ 2)) A' s ≤
        (itr T out m fun A s => D2 * ((fun A s => (fun A s => Real.exp (1 / 2 * DD A s)) A s +
          (fun A s => 2 / t ^ 2 * wS r0 A s) A s) A s +
          (fun A s => 2 * δ ^ 2 / t ^ 2 * Real.exp (1 / 8 * DD A s)) A s)) A' s := by
      refine T_iter_mono (by omega) out m (fun A s _ _ => ?_) A' s hok hwf
      have h4 : (((s ()).rest : ℝ) / M - z / M) ^ 2 ≤
          2 * (((s ()).rest : ℝ) / M - r0) ^ 2 + 2 * δ ^ 2 := by
        have e : ((s ()).rest : ℝ) / M - z / M = (((s ()).rest : ℝ) / M - r0) + δ := by
          rw [hδ]; ring
        rw [e]; nlinarith [sq_nonneg (((s ()).rest : ℝ) / M - r0 - δ)]
      have h5 := ex_pos (DD A s)
      calc _ ≤ D2 * (Real.exp (1 / 2 * DD A s) +
            (2 * (((s ()).rest : ℝ) / M - r0) ^ 2 + 2 * δ ^ 2) * ex (DD A s) / t ^ 2) := by gcongr
        _ = _ := by unfold wS ex; ring
    refine h3.trans ?_
    rw [T_iter_mul, T_iter_add, T_iter_add, T_iter_mul, T_iter_mul]
    have g1 := T_iter_exp (by omega : 2 ≤ n) out (θ := 1 / 2) (by norm_num) le_rfl m hok hwf
    have g2 := weighted hn16 hnM out m hok hwf
    have g3 := T_iter_exp (by omega : 2 ≤ n) out (θ := 1 / 8) (by norm_num) (by norm_num) m hok hwf
    rw [Fintype.card_unit] at g1 g3
    calc _ ≤ D2 * ((Real.exp (1 / 2 * d) + Kr 1) + 2 / t ^ 2 * (Cw * (m / n +
          Real.exp (1 / 4 * d))) + 2 * δ ^ 2 / t ^ 2 * (ex d + Kr 1)) := by
          beta_reduce
          gcongr
          exact g3
      _ ≤ D1 * Real.exp (1 / 2 * d) := by
          rw [eD]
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
  have : 0 < D1 := by positivity
  calc _ ≤ D1 * 2 := by gcongr
    _ = _ := by ring

end Coin
