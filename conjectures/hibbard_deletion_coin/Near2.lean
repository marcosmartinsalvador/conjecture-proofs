import conjectures.hibbard_deletion_coin.Near

/-! Two walkers that are near each other meet soon: the sum over all ages of what they contribute is
of order `n`. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

/-- Ages at which half of the rest is lost after `m` more updates add up to little. -/
lemma absorb (hn : 2 ≤ n) (o : Way) (W m : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (U : (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ) (hU : ∀ A s, U A s = 0 ∨ U A s = 1)
    (h : ∀ t < W, ∀ A s, Tr A s → Al n s → U A s = 1 →
      (itr T (o.at t) m fun A' s' => al n s' * (ZN (o.at (t + m)) (W - t) A' s' + K)) A s ≤
        (ZN (o.at t) (W - t + m) A s + K) / 2)
    {A : Fin n → Finset (Fin M)} {s : Fin 3 → Walker} (hs : Tr A s) :
    SS o W (fun t A s => (ZN (o.at t) (W - t + m) A s + K) * U A s) A s ≤
      2 * m * (ZN o (W + m) A s + K) := by
  set a : ℕ → ℝ := fun t => (itr T o t fun A s => al n s * (ZN (o.at t) (W + m - t) A s + K)) A s with ha
  have hnn : ∀ (o : Way) r A s, Tr A s → 0 ≤ ZN (n := n) (M := M) o r A s + K := fun o r A s h => by
    have := h.ZN_nonneg hn o r; linarith
  have ha0 : ∀ t, 0 ≤ a t := by
    intro t
    have := T_iter_class hn (tr_closed (n := n) (M := M) o) t (B := fun _ _ => 0)
      (B' := fun A s => al n s * (ZN (o.at t) (W + m - t) A s + K))
      (fun A s h => mul_nonneg (al_nonneg s) (hnn _ _ A s h)) A s hs
    rwa [T_iter_const] at this
  -- the rest never grows
  have hrest : ∀ (o : Way) (r k : ℕ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      (itr T o k fun A s => al n s * (ZN (o.at k) r A s + K)) A s ≤
        al n s * (ZN o (r + k) A s + K) := by
    intro o r k A s h
    by_cases h1 : Al n s
    · rw [al_one h1, one_mul, ← T_iter_ZN hn o r k K h.ok]
      refine T_iter_class hn (tr_closed o) k (fun A s h => ?_) A s h
      have h2 := hnn (o.at k) r A s h
      have h3 := al_le (n := n) s
      nlinarith
    · rw [T_dead hn o (fun A s => ZN (o.at k) r A s + K) h.ok h1 k, al_zero h1, zero_mul]
  have hanti : ∀ t ≤ W + m, a t ≤ ZN o (W + m) A s + K := by
    intro t ht
    refine (hrest o (W + m - t) t A s hs).trans ?_
    rw [Nat.sub_add_cancel ht]
    have h2 := hnn o (W + m) A s hs
    have h3 := al_le (n := n) s
    nlinarith
  have hstep : ∀ t < W, (itr T o t fun A s => al n s * ((ZN (o.at t) (W - t + m) A s + K) * U A s)) A s ≤
      2 * (a t - a (t + m)) := by
    intro t ht
    have e1 : a (t + m) = (itr T o t (itr T (o.at t) m fun A' s' =>
        al n s' * (ZN (o.at (t + m)) (W - t) A' s' + K))) A s := by
      rw [ha]
      simp only
      rw [show W + m - (t + m) = W - t by omega, itr_add]
    have e2 : W + m - t = W - t + m := by omega
    have h1 : a (t + m) ≤ (itr T o t fun A s => (fun A s => al n s * (ZN (o.at t) (W - t + m) A s + K)) A s +
        (fun A s => (-(1 / 2)) * (fun A s => al n s * ((ZN (o.at t) (W - t + m) A s + K) * U A s)) A s) A s) A s := by
      rw [e1]
      refine T_iter_class hn (tr_closed o) t (fun A s h' => ?_) A s hs
      simp only
      by_cases h2 : Al n s
      · rcases hU A s with h3 | h3
        · have h4 := hrest (o.at t) (W - t) m A s h'
          rw [← Way.at_add] at h4
          rw [h3]
          linarith
        · have h4 := h t ht A s h' h2 h3
          rw [h3, al_one h2]
          linarith
      · rw [T_dead hn (o.at t) (fun A s => ZN (o.at (t + m)) (W - t) A s + K) h'.ok h2 m, al_zero h2]
        simp
    rw [T_iter_add, T_iter_mul] at h1
    have e3 : a t = (itr T o t fun A s => al n s * (ZN (o.at t) (W - t + m) A s + K)) A s := by
      rw [ha]; simp only; rw [e2]
    rw [e3]
    linarith
  unfold SS
  refine (sum_le_sum fun t ht => hstep t (mem_range.1 ht)).trans ?_
  rw [← mul_sum, sum_sub_distrib]
  have h1 : ∑ t ∈ range (W + m), a t = ∑ t ∈ range W, a t + ∑ t ∈ range m, a (W + t) :=
    sum_range_add a W m
  have h2 : ∑ t ∈ range (m + W), a t = ∑ t ∈ range m, a t + ∑ t ∈ range W, a (m + t) :=
    sum_range_add a m W
  rw [add_comm m W, h1] at h2
  have h3 : ∑ t ∈ range W, a (m + t) = ∑ t ∈ range W, a (t + m) :=
    sum_congr rfl fun t _ => by rw [add_comm]
  have h4 : 0 ≤ ∑ t ∈ range m, a (W + t) := sum_nonneg fun t _ => ha0 _
  have h5 : ∑ t ∈ range m, a t ≤ m * (ZN o (W + m) A s + K) := by
    calc _ ≤ ∑ _t ∈ range m, (ZN o (W + m) A s + K) := by
          refine sum_le_sum fun t ht => hanti t ?_
          have := mem_range.1 ht; omega
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  linarith

open Classical in
/-- One if two neighbours are near each other, and not much is known. -/
noncomputable def Ne (R d : ℝ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : ℝ :=
  if DD A s ≤ d ∧ (((s 1).loc : ℝ) - (s 0).loc ≤ R * M ∨ ((s 2).loc : ℝ) - (s 1).loc ≤ R * M) then 1 else 0

lemma Ne_nonneg (R d : ℝ) (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker) : 0 ≤ Ne R d A s := by
  unfold Ne; split_ifs <;> norm_num

end

set_option maxHeartbeats 1000000 in
/-- **Near neighbours do not count much.** -/
theorem near_sum {R d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M], N0 ≤ n → n ≤ M → ∀ (o : Way) (W : ℕ)
      (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker), Tr A s →
      SS o W (fun _ A s => zz M s * Ne R d A s) A s ≤ C * n * (zz M s + DD A s) := by
  classical
  have hκ : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨C1, hC1, H1⟩ := Nx_way (Fin 3) hκ le_rfl
  have hCm := Cm_pos
  have hKn := Kn_ge (ι := Fin 3)
  have hKr := Kr_ge 3
  obtain ⟨μ, hμ⟩ := exists_nat_ge (8 * (Cm * (R + 4 + d)) + 1)
  have hμ1 : (1 : ℝ) ≤ μ := by
    have : 0 ≤ 8 * (Cm * (R + 4 + d)) := by positivity
    linarith
  set V := 4 * (C1 * μ ^ 2 * (Real.exp (4 * (1 / 16) * d) + Kr 3)) + 1 with hV
  have hV1 : 1 ≤ V := by
    rw [hV]; have : 0 ≤ C1 * μ ^ 2 * (Real.exp (4 * (1 / 16) * d) + Kr 3) := by positivity
    linarith
  set K := V + 1 + (1 + 2 * Kn (Fin 3) * (1 + d)) with hK
  have hKd : 0 ≤ 2 * Kn (Fin 3) * (1 + d) := by positivity
  have hK0 : 0 ≤ K := by linarith
  refine ⟨2 * μ ^ 2 * (1 + 2 * Kn (Fin 3) + (2 * Kn (Fin 3) + K)), by positivity, ?_⟩
  intro n M _ _ hn hnM o W A s hs
  have hn16 : 16 ≤ n := by have := N0_ge'; omega
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM := M_pos' (M := M)
  set m := μ ^ 2 * n with hm
  have hmn : (m : ℝ) / n = μ ^ 2 := by rw [hm]; push_cast; field_simp
  -- one pair
  have hpair : ∀ (i k : Fin 3), i ≠ k → ∀ (t : ℕ), t < W → ∀ (A : Fin n → Finset (Fin M)) (s : Fin 3 → Walker),
      Tr A s → (s i).loc ≤ (s k).loc → ((s k).loc : ℝ) - (s i).loc ≤ R * M → DD A s ≤ d →
      (itr T (o.at t) m fun A' s' => al n s' * (ZN (o.at (t + m)) (W - t) A' s' + K)) A s ≤
        (ZN (o.at t) (W - t + m) A s + K) / 2 := by
    intro i k hik t _ A s h hle hg hD
    rw [Way.at_add]
    set o' := o.at t
    set r := W - t
    set Z := ZN o' (r + m) A s with hZ
    have hZ0 : 0 ≤ Z := h.ZN_nonneg hn2 o' (r + m)
    set χ : (Fin 3 → Walker) → ℝ := fun s => if slot n (s i).loc = slot n (s k).loc then (0 : ℝ) else 1 with hχ
    have hχ0 : ∀ s, 0 ≤ χ s := fun s => by rw [hχ]; simp only; split_ifs <;> norm_num
    have hχ1 : ∀ s, χ s ≤ 1 := fun s => by rw [hχ]; simp only; split_ifs <;> norm_num
    have hal : ∀ s, al n s ≤ χ s := by
      intro s
      by_cases ha : Al n s
      · rw [al_one ha, hχ]; simp only; rw [ite_eq_right (ha.ne i k hik)]
      · rw [al_zero ha]; exact hχ0 s
    set f : Fin 3 → (Fin n → Finset (Fin M)) → (Fin 3 → Walker) → ℝ := fun i A' s' =>
      (Nx (o'.at m) r A' (s' i).loc - Nx o' (r + m) A (s i).loc) ^ 2 with hf
    set p := Z + K + 2 * V with hp
    set l := 1 / (4 * V) with hl
    have hl0 : 0 < l := by positivity
    have h1 : (itr T o' m fun A' s' => al n s' * (ZN (o'.at m) r A' s' + K)) A s ≤
        (itr T o' m fun A' s' => (fun A' s' => p * (fun _ s' => χ s') A' s') A' s' +
          (fun A' s' => l * (fun A' s' => f 2 A' s' + f 0 A' s') A' s') A' s') A s := by
      refine T_iter_class hn2 (tr_closed o') m (fun A' s' h' => ?_) A s h
      simp only
      have h2 := h'.ZN_nonneg hn2 (o'.at m) r
      set Z' := ZN (o'.at m) r A' s' with hZ'
      set y2 := Nx (o'.at m) r A' (s' 2).loc - Nx o' (r + m) A (s 2).loc
      set y0 := Nx (o'.at m) r A' (s' 0).loc - Nx o' (r + m) A (s 0).loc
      have h3 : Z' = Z + (y2 - y0) := by rw [hZ', hZ]; unfold ZN; ring
      have h4 : f 2 A' s' + f 0 A' s' = y2 ^ 2 + y0 ^ 2 := rfl
      rw [h4]
      have h5 : y2 - y0 ≤ 2 * V + l * (y2 ^ 2 + y0 ^ 2) := by
        have h6 : l * (4 * V) = 1 := by rw [hl]; field_simp
        have h7 : 0 ≤ l * ((y2 - 2 * V) ^ 2 + (y0 + 2 * V) ^ 2) := by positivity
        have h8 : l * ((y2 - 2 * V) ^ 2 + (y0 + 2 * V) ^ 2) =
          l * (y2 ^ 2 + y0 ^ 2) - (l * (4 * V)) * (y2 - y0) + (l * (4 * V)) * (2 * V) := by ring
        rw [h8, h6] at h7
        linarith
      have h6 : al n s' * (Z' + K) ≤ χ s' * (Z' + K) := mul_le_mul_of_nonneg_right (hal s') (by linarith)
      have h7 : 0 ≤ l * (y2 ^ 2 + y0 ^ 2) := by positivity
      have h8 := hχ0 s'
      have h9 := hχ1 s'
      have h10 : χ s' * (Z' + K) ≤ χ s' * (p + l * (y2 ^ 2 + y0 ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ h8
        rw [h3, hp]; linarith
      nlinarith
    refine h1.trans ?_
    rw [T_iter_add, T_iter_mul, T_iter_mul, T_iter_add]
    have h2 := meet_pair hn hnM o' m h.ok i k hle
    have h3 : (itr T o' m fun _ s' => χ s') A s ≤ 1 / 8 := by
      refine h2.trans ?_
      have h4 : (((s k).loc : ℝ) - (s i).loc) / M ≤ R := by rwa [div_le_iff₀ hM]
      have h5 : (μ : ℝ) ≤ tt n m := tt_large μ
      have h6 := tt_pos n m
      rw [div_le_iff₀ h6]
      have h7 : Cm * ((((s k).loc : ℝ) - (s i).loc) / M + 4 + DD A s) ≤ Cm * (R + 4 + d) := by gcongr
      linarith
    have h4 : ∀ i, (itr T o' m (f i)) A s ≤ (V - 1) / 4 := by
      intro i
      refine (H1 n M hn16 (by simpa using (by omega : 8 ≤ n)) hnM i m o' r A s h.ok h.wf).trans ?_
      rw [hmn, Fintype.card_fin, hV]
      have : Real.exp (4 * (1 / 16) * DD A s) ≤ Real.exp (4 * (1 / 16) * d) := by gcongr
      calc _ ≤ C1 * μ ^ 2 * (Real.exp (4 * (1 / 16) * d) + Kr 3) := by gcongr
        _ = _ := by ring
    have h5 := h4 2
    have h6 := h4 0
    have hp0 : 0 ≤ p := by positivity
    have h7 := mul_le_mul_of_nonneg_left h3 hp0
    have h8 : l * ((itr T o' m (f 2)) A s + (itr T o' m (f 0)) A s) ≤ 1 / 8 := by
      calc _ ≤ l * (V / 2) := by gcongr; linarith
        _ = _ := by rw [hl]; field_simp; norm_num
    have h9 : p * (1 / 8) + 1 / 8 ≤ (Z + K) / 2 := by rw [hp]; linarith
    linarith
  have h1 := absorb hn2 o W m hK0 (Ne R d) (fun A s => by unfold Ne; split_ifs <;> simp)
    (fun t ht A s h _ hU => by
      unfold Ne at hU
      split_ifs at hU with h2
      · rcases h2.2 with h3 | h3
        · exact hpair 0 1 (by decide) t ht A s h h.l01 h3 h2.1
        · exact hpair 1 2 (by decide) t ht A s h h.l12 h3 h2.1
      · norm_num at hU) hs
  refine (SS_mono hn2 o W (fun t _ A s h _ => ?_) hs).trans (h1.trans ?_)
  · unfold Ne
    split_ifs with h2
    · rw [mul_one, mul_one]
      have h3 := (abs_le.1 (ZN_near hn16 hnM (o.at t) (W - t + m) h.ok)).1
      have h4 : 2 * Kn (Fin 3) * (1 + DD A s) ≤ 2 * Kn (Fin 3) * (1 + d) := by gcongr; exact h2.1
      linarith
    · simp
  · have h3 := (abs_le.1 (ZN_near hn16 hnM o (W + m) hs.ok)).2
    have hz := hs.zz_ge
    have hD := DD_nonneg A s
    have h4 : ZN o (W + m) A s + K ≤ (1 + 2 * Kn (Fin 3) + (2 * Kn (Fin 3) + K)) * (zz M s + DD A s) := by
      have e : (1 + 2 * Kn (Fin 3) + (2 * Kn (Fin 3) + K)) * (zz M s + DD A s) =
        zz M s + (2 * Kn (Fin 3)) * DD A s + (4 * Kn (Fin 3) + K) * zz M s +
          (1 + 2 * Kn (Fin 3) + K) * DD A s := by ring
      rw [e]
      have h5 : (4 * Kn (Fin 3) + K) * 1 ≤ (4 * Kn (Fin 3) + K) * zz M s := by gcongr
      have h6 : 0 ≤ (1 + 2 * Kn (Fin 3) + K) * DD A s := by positivity
      linarith
    have e : (m : ℝ) = μ ^ 2 * n := by rw [hm]; push_cast; ring
    rw [e]
    calc _ ≤ 2 * ((μ : ℝ) ^ 2 * n) * ((1 + 2 * Kn (Fin 3) + (2 * Kn (Fin 3) + K)) * (zz M s + DD A s)) := by
          gcongr
      _ = _ := by ring

end Coin
