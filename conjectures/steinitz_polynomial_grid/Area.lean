import conjectures.steinitz_polynomial_grid.Climb

/-! End of section 7 of `PROOF.md`: weights for which no inner triangle is small. -/

namespace PolyhedraGrid

open Finset Classical

namespace Sphere

variable {V : Type} [Fintype V] {S : Sphere V} {a : Fin 3 → V}

/-- an inner triangle has an inner corner -/
theorem InF.inner (hT : S.T (a 0) (a 1) (a 2)) (hi : ∃ x, Inner a x) {x y z : V} (h : InF S a x y z) :
    Inner a x ∨ Inner a y ∨ Inner a z := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hx⟩ := not_inn hcon.1; obtain ⟨j, hy⟩ := not_inn hcon.2.1; obtain ⟨k, hz⟩ := not_inn hcon.2.2
  subst hx; subst hy; subst hz
  have h1 : i ≠ j := fun e => S.irr h.1 (by rw [e])
  have h2 : j ≠ k := fun e => irr₂ h.1 (by rw [e])
  have h3 : k ≠ i := fun e => irr₃ h.1 (by rw [e])
  have h4 : ¬(j = i + 1 ∧ k = i + 2) := fun ⟨e1, e2⟩ => h.2 ⟨i, rfl, by rw [e1], by rw [e2]⟩
  have h5 : ∀ l, S.T (a l) (a (l + 2)) (a (l + 1)) := by
    obtain ⟨e1, e2⟩ : j = i + 2 ∧ k = i + 1 :=
      (by decide : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → ¬(j = i + 1 ∧ k = i + 2) → j = i + 2 ∧ k = i + 1) i j k h1 h2 h3 h4
    intro l
    rcases (by decide : ∀ i l : Fin 3, l = i ∨ (l = i + 2 ∧ l + 2 = i + 1 ∧ l + 1 = i) ∨ (l = i + 1 ∧ l + 2 = i ∧ l + 1 = i + 2)) i l
      with e | ⟨e3, e4, e5⟩ | ⟨e3, e4, e5⟩
    · rw [e, ← e1, ← e2]; exact h.1
    · rw [e4, e5, e3, ← e1, ← e2]; exact S.cyc h.1
    · rw [e4, e5, e3, ← e1, ← e2]; exact cyc' h.1
  have h6 := S.conn {x | ∃ l, x = a l} ⟨a 0, 0, rfl⟩ (fun x u w hxu hx => by
    obtain ⟨l, rfl⟩ := hx
    refine S.link (a l) {x | ∃ l, x = a l} ⟨a (l + 1), a (l + 2), ⟨_, rfl⟩, outT hT l⟩ (fun u w huw hu => ?_) u w hxu
    obtain ⟨n, rfl⟩ := hu
    have hn : n ≠ l := fun e => S.irr huw (by rw [e])
    rcases (by decide : ∀ n l : Fin 3, n ≠ l → n = l + 1 ∨ n = l + 2) n l hn with rfl | rfl
    · exact ⟨_, S.uniq huw (outT hT l)⟩
    · exact ⟨_, S.uniq huw (h5 l)⟩)
  obtain ⟨x, hx⟩ := hi
  obtain ⟨l, hl⟩ := h6 x
  exact hx l hl

theorem facet_good {ρ : Fin 3 → V → ℝ} {W : Wood S a ρ} {dep : V → ℕ} {cen : V → V} {reg : V → Finset V}
    {N : Fin 3 → V → ℕ} {D : ℕ} (H : Trip W dep cen reg N D) (hT : S.T (a 0) (a 1) (a 2)) (hi : ∃ x, Inner a x)
    {x y z : V} (h : InF S a x y z) : Gd W cen reg N x y z := by
  have key : ∀ x y z, InF S a x y z → dep y ≤ dep x → dep z ≤ dep x → Gd W cen reg N x y z := by
    intro x y z h h1 h2
    have hx : Inner a x := by
      by_contra hx
      rw [H.out x hx] at h1 h2
      have hy : ¬Inner a y := fun hy => by have := H.pos y hy; omega
      have hz : ¬Inner a z := fun hz => by have := H.pos z hz; omega
      rcases h.inner hT hi with h | h | h
      · exact hx h
      · exact hy h
      · exact hz h
    refine ⟨S.irr h.1, irr₂ h.1, (irr₃ h.1).symm, ?_, x, fun _ => H.regm x hx, fun hy => H.adj x y h.1.adj hx hy h1,
      fun hz => H.adj x z h.1.adj₃ hx hz h2⟩
    rintro ⟨v, hv, i, ⟨s, -, hs⟩, ⟨t, -, ht⟩, ⟨u, -, hu⟩⟩
    exact Wood.face_not_on (W := W) (mem_Cn.1 hv).1 (i := i) ⟨s, hs⟩ ⟨t, ht⟩ ⟨u, hu⟩ h.1.adj h.1.adj₂ h.1.adj₃
  rcases le_total (dep x) (dep y) with h1 | h1 <;> rcases le_total (dep y) (dep z) with h2 | h2 <;>
    rcases le_total (dep x) (dep z) with h3 | h3
  · exact (key z x y h.cyc.cyc h3 h2).rot
  · exact (key z x y h.cyc.cyc (h1.trans h2) h2).rot
  · exact (key y z x h.cyc h2 h1).rot.rot
  · exact (key y z x h.cyc h2 h1).rot.rot
  · exact (key z x y h.cyc.cyc h3 h2).rot
  · exact key x y z h h1 h3
  · exact key x y z h h1 (h2.trans h1)
  · exact key x y z h h1 h3

theorem Mass.one_le_cW {ρ : Fin 3 → V → ℝ} {W : Wood S a ρ} {dep : V → ℕ} {cen : V → V} {reg : V → Finset V}
    {N : Fin 3 → V → ℕ} {D : ℕ} {m : V → ℝ} {M0 : ℝ} (K : Mass W cen N m M0) (H : Trip W dep cen reg N D) {x y : V}
    (h : S.Adj x y) : 1 ≤ cW W cen N m x y := by
  have : 0 ≤ ∑ v ∈ Cn a cen, ∑ i, ∑ t ∈ range (N i v), wt W cen N m i v t *
      ((if x = W.pt i v t ∧ y = W.pt i v (t + 1) then 1 else 0) + if y = W.pt i v t ∧ x = W.pt i v (t + 1) then 1 else 0) :=
    sum_nonneg fun v hv => sum_nonneg fun i _ => sum_nonneg fun t ht =>
      mul_nonneg (K.wt_nonneg H hv ht) (by split_ifs <;> norm_num)
  unfold cW; rw [if_pos h]; linarith

/-- Section 7: weights between 1 and `n ^ 70` for which every inner triangle has area at least `n ^ (-1026)`. -/
theorem exists_weights (hT : S.T (a 0) (a 1) (a 2)) (hi : ∃ x, Inner a x) (h2 : 2 ≤ Fintype.card V) :
    ∃ c : V → V → ℝ, S.Wt c ∧ (∀ x y, S.Adj x y → 1 ≤ c x y) ∧ (∀ x y, c x y ≤ (Fintype.card V : ℝ) ^ 70) ∧
      ∀ x y z, InF S a x y z → 1 / (Fintype.card V : ℝ) ^ 1026 ≤ Ar (B c (base a)) y x z := by
  obtain ⟨ρ, W⟩ := exists_wood a hT
  obtain ⟨dep, cen, reg, N, H⟩ := W.exists_trip
  obtain ⟨m, K⟩ := H.exists_mass
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn2 : (2 : ℝ) ≤ n := by rw [hn]; exact_mod_cast h2
  set l := Nat.log 2 (Fintype.card V) with hl
  have h2l : (2 : ℝ) ^ l ≤ n := by
    rw [hn, hl]; exact_mod_cast Nat.pow_log_le_self 2 (show Fintype.card V ≠ 0 by omega)
  have h2p : ∀ k : ℕ, (2 : ℝ) ^ k ≤ n ^ k := fun k => pow_le_pow_left₀ (by norm_num) hn2 k
  set M0 : ℝ := 7 * n * 3 ^ (4 * l + 4 + 1) with hM0
  have hM : M0 ≤ n ^ 22 := by
    have e1 : (3 : ℝ) ^ (4 * l + 4 + 1) ≤ n ^ 8 * n ^ 10 := by
      calc (3 : ℝ) ^ (4 * l + 4 + 1) ≤ 4 ^ (4 * l + 4 + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = (2 ^ l) ^ 8 * 2 ^ 10 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ n ^ 8 * n ^ 10 := by gcongr
    have e2 : 7 * n ≤ n ^ 4 := by nlinarith [h2p 3, show (0 : ℝ) < n by linarith]
    calc M0 ≤ n ^ 4 * (n ^ 8 * n ^ 10) := by rw [hM0]; gcongr
      _ = n ^ 22 := by ring
  have hM1 : 1 ≤ M0 := by
    obtain ⟨x, _⟩ := hi; exact (K.one_le H x).1.trans (K.le_M0 H x)
  refine ⟨cW W cen N m, K.cW_wt H, fun x y h => K.one_le_cW H h, fun x y => ?_, fun x y z h => ?_⟩
  · refine (K.cW_le H x y).trans ?_
    have e1 : M0 ^ 3 ≤ n ^ 66 := by
      calc M0 ^ 3 ≤ (n ^ 22) ^ 3 := by gcongr
        _ = n ^ 66 := by ring
    have e2 : (1 : ℝ) ≤ n ^ 67 := one_le_pow₀ (by linarith)
    have e3 : 6 * n * M0 ^ 3 ≤ 6 * n ^ 67 := by
      calc 6 * n * M0 ^ 3 ≤ 6 * n * n ^ 66 := by gcongr
        _ = _ := by ring
    have e4 : n ^ 70 = n ^ 67 * n ^ 3 := by ring
    have e5 : (8 : ℝ) ≤ n ^ 3 := by have := h2p 3; norm_num at this; exact this
    have e6 : n ^ 67 * 8 ≤ n ^ 67 * n ^ 3 := mul_le_mul_of_nonneg_left e5 (by positivity)
    rw [e4]; linarith
  · have hc := K.cW_wt H
    have hcl : ∀ x y z, InF S a x y z → ∃ k L, Chain S (cW W cen N m) (base a) k L ∧
        (k1 ^ 3) ^ (4 * l + 4) * (ww a m M0 y * ww a m M0 x * ww a m M0 z) ≤ k * M0 ^ 3 ∧ Three L y x z := by
      intro x y z h
      obtain ⟨k, L, e1, e2, -, e3⟩ := climb H K hT (4 * l + 4) y x z (facet_good H hT hi h).swap (H.le y) (H.le x) (H.le z)
      exact ⟨k, L, e1, e2, e3⟩
    obtain ⟨k, L, e1, e2, e3⟩ := hcl x y z h
    refine le_trans ?_ (area_bound hT hc (fun x y z h => by
      obtain ⟨k, L, e1, -, e3⟩ := hcl x y z h; exact ⟨k, L, e1, e3⟩) h e1 e3)
    have w1 := (ww_bounds H K y).1; have w2 := (ww_bounds H K x).1; have w3 := (ww_bounds H K z).1
    have hk := k1_pos
    have hww : 1 ≤ ww a m M0 y * ww a m M0 x * ww a m M0 z := by
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w1 w2) w3; exact this
    have e4 : (k1 ^ 3) ^ (4 * l + 4) ≤ k * M0 ^ 3 := by
      refine le_trans ?_ e2
      exact le_mul_of_one_le_right (by positivity) hww
    have e5 : 1 / n ^ 960 ≤ (k1 ^ 3) ^ (4 * l + 4) := by
      have h1 : 1 / (2 : ℝ) ^ 40 ≤ k1 := by
        have h3 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        have h4 : Real.exp 20 ≤ 4 ^ 20 := by
          have : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le h3 20
        unfold k1; rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) (h4.trans (by norm_num))
      calc 1 / n ^ 960 = 1 / (n ^ 480 * n ^ 480) := by rw [← pow_add]
        _ ≤ 1 / ((2 ^ l) ^ 480 * 2 ^ 480) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) h2l 480) (h2p 480) (by positivity) (by positivity)
        _ = ((1 / (2 : ℝ) ^ 40) ^ 3) ^ (4 * l + 4) := by
            rw [one_div_pow, one_div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 2; ring
        _ ≤ (k1 ^ 3) ^ (4 * l + 4) := by gcongr
    have hk0 := e1.nonneg hc
    have e6 : k * M0 ^ 3 ≤ k * n ^ 66 := by
      refine mul_le_mul_of_nonneg_left ?_ hk0
      calc M0 ^ 3 ≤ (n ^ 22) ^ 3 := by gcongr
        _ = n ^ 66 := by ring
    have hnp : 0 < n := by linarith
    have e7 : 1 / n ^ 1026 = 1 / n ^ 960 / n ^ 66 := by rw [div_div, ← pow_add]
    rw [e7, div_le_iff₀ (by positivity)]
    linarith

end Sphere

end PolyhedraGrid
