import conjectures.planar_layout_area.Wjump

/-! Bags with many wires. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {L ζ U Γ lam M c5 c CL ε L0 η : ℝ}

omit [Fintype N] in
/-- the parts of a broken train are light, but for the rectangle -/
theorem brk_light {Q : Trn} (oQ : Q.Ok P L ζ) {g V z : ℝ} (l0 : 0 < lam) (g0 : 0 ≤ g) {t : ℕ} (t1 : Q.i ≤ t) (t2 : t < Q.j)
    (t3 : ∑ s ∈ Finset.Ico Q.i t, (lam ^ 2 * (P.n (Q.S s).cells + Q.e s) + Γ ^ 2 * g * xs P (Itm.t Q).cells (Q.S s).cells) ≤ 1 / 2 * ∑ s ∈ Finset.Ico Q.i Q.j, (lam ^ 2 * (P.n (Q.S s).cells + Q.e s) + Γ ^ 2 * g * xs P (Itm.t Q).cells (Q.S s).cells))
    (t4 : ∑ s ∈ Finset.Ico (t + 1) Q.j, (lam ^ 2 * (P.n (Q.S s).cells + Q.e s) + Γ ^ 2 * g * xs P (Itm.t Q).cells (Q.S s).cells) ≤ 1 / 2 * ∑ s ∈ Finset.Ico Q.i Q.j, (lam ^ 2 * (P.n (Q.S s).cells + Q.e s) + Γ ^ 2 * g * xs P (Itm.t Q).cells (Q.S s).cells))
    (hQ : lam ^ 2 * Q.sz P + Γ ^ 2 * g * (P.X (Itm.t Q).cells + 1) ≤ V) (hz : Γ ^ 2 * g * (z + 1) ≤ 1 / 6000 * V) (d2 : ∀ K ∈ Q.brk t, (P.X K.cells : ℝ) ≤ xs P (Itm.t Q).cells K.cells + z) (V0 : 0 ≤ V) :
    ∀ K ∈ Q.brk t, K ≠ .r (Q.S t) → lam ^ 2 * K.sz P + Γ ^ 2 * g * (P.X K.cells + 1) ≤ 6 / 10 * V := by
  have G2 : 0 ≤ Γ ^ 2 * g := by positivity
  have key : ∀ a b, Q.i ≤ a → b ≤ Q.j → ∑ s ∈ Finset.Ico a b, (lam ^ 2 * (P.n (Q.S s).cells + Q.e s) + Γ ^ 2 * g * xs P (Itm.t Q).cells (Q.S s).cells) = lam ^ 2 * ∑ s ∈ Finset.Ico a b, (P.n (Q.S s).cells + Q.e s) + Γ ^ 2 * g * xs P (Itm.t Q).cells (Q.cl a b) := by
    intro a b h1 h2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    have := xs_sum (P := P) (Itm.t Q).cells (Finset.Ico a b) (fun s => (Q.S s).cells) fun s hs s' hs' hne => by
      have := Finset.mem_Ico.1 hs; have := Finset.mem_Ico.1 hs'
      exact oQ.dj s s' (by omega) (by omega) (by omega) (by omega) hne
    exact_mod_cast this
  have hT := key Q.i Q.j le_rfl le_rfl
  have hT' : ∑ s ∈ Finset.Ico Q.i Q.j, (lam ^ 2 * (P.n (Q.S s).cells + Q.e s) + Γ ^ 2 * g * xs P (Itm.t Q).cells (Q.S s).cells) = lam ^ 2 * Q.sz P + Γ ^ 2 * g * P.X (Itm.t Q).cells := hT
  rw [hT'] at t3 t4
  rw [key _ _ le_rfl t2.le] at t3
  rw [key (t + 1) _ (by omega) le_rfl] at t4
  have fin : ∀ (K : Itm) (y : ℝ), (P.X K.cells : ℝ) ≤ y + z → lam ^ 2 * K.sz P + Γ ^ 2 * g * y ≤ 1 / 2 * (lam ^ 2 * Q.sz P + Γ ^ 2 * g * P.X (Itm.t Q).cells) → lam ^ 2 * K.sz P + Γ ^ 2 * g * (P.X K.cells + 1) ≤ 6 / 10 * V := by
    intro K y h1 h2
    have h3 : Γ ^ 2 * g * (P.X K.cells + 1) ≤ Γ ^ 2 * g * (y + (z + 1)) := mul_le_mul_of_nonneg_left (by linarith) G2
    linarith
  intro K hK hne
  have x0 := d2 K hK
  rcases Trn.brk_mem.1 hK with ⟨k, rfl⟩ | h | ⟨k, rfl⟩
  · exact fin _ _ x0 t3
  · exact absurd h hne
  · exact fin _ _ x0 t4

/-- the numbers of a broken train with many wires -/
theorem breakW_num (hL : 1 ≤ L) {n x g e z ζ : ℝ} (Γ0 : 0 < Γ) (n0 : 0 < n) (x0 : 0 < x) (hx : x ≤ n) (ex : e ≤ x) (ζ0 : 0 ≤ ζ) (hW : lam * √n ≤ L0 * (Γ * g)) (k : 12000 * ζ * L0 * Γ * √L ≤ lam) (hL0 : 1 ≤ L0) (h : (z + 3) * √x ≤ ζ * (√L * e + x / √L)) : z + 3 ≤ 1 / 6000 * g := by
  have q0 : 0 < √x := Real.sqrt_pos.2 x0
  have q2 : √x * √x = x := Real.mul_self_sqrt x0.le
  have r1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have a0 : √L * e + x / √L ≤ 2 * √L * x := by
    have b1 : √L * e ≤ √L * x := by gcongr
    have b2 : x / √L ≤ x := div_le_self x0.le r1
    have b3 : x ≤ √L * x := le_mul_of_one_le_left x0.le r1
    linarith
  have a1 : (z + 3) * √x ≤ 2 * ζ * √L * √x * √x := by
    calc _ ≤ ζ * (2 * √L * x) := h.trans (by gcongr)
      _ = _ := by rw [mul_assoc _ (√x), q2]; ring
  have a2 := le_of_mul_le_mul_right a1 q0
  have a3 : √x ≤ √n := Real.sqrt_le_sqrt hx
  have a4 : 2 * ζ * √L * √x ≤ 2 * ζ * √L * √n := by gcongr
  have a5 : 12000 * ζ * √L * √n * (L0 * Γ) ≤ g * (L0 * Γ) := by
    calc _ = 12000 * ζ * L0 * Γ * √L * √n := by ring
      _ ≤ lam * √n := by gcongr
      _ ≤ _ := hW
      _ = _ := by ring
  have a6 := le_of_mul_le_mul_right a5 (by positivity)
  linarith

/-- a large reserve pays at once -/
theorem breakW_pay {ν ν' γ γ' π' π : ℝ} (ν0 : 0 ≤ ν) (ν'0 : 0 ≤ ν') (γ0 : 0 ≤ γ) (γ'0 : 0 ≤ γ') (h1 : ν' ^ 2 ≤ ν ^ 2 - 1 / 1000 * (ν ^ 2 + γ ^ 2)) (h2 : γ' ≤ 6001 / 6000 * γ) (h3 : π' ≤ 1 / 2000 * ν' ^ 2) (h4 : 0 ≤ π) :
    (ν' + γ') ^ 2 + π' ≤ (ν + γ) ^ 2 + π := by
  have a1 : ν' ≤ ν := abs_le_of_sq_le_sq' (by linarith [sq_nonneg ν, sq_nonneg γ]) ν0 |>.2
  have a2 : ν' * γ' ≤ ν * (6001 / 6000 * γ) := by gcongr
  have a3 : γ' ^ 2 ≤ (6001 / 6000 * γ) ^ 2 := by gcongr
  have a4 : 2 * (ν * γ) ≤ ν ^ 2 + γ ^ 2 := by linarith [sq_nonneg (ν - γ)]
  linarith [sq_nonneg ν, sq_nonneg γ]

/-- **Bags with many wires.** -/
theorem wire (hC : 1 ≤ C0) {B : Finset Itm} (hB : Bag P L ζ U B) (hc : 0 < c) (hc' : c ≤ 1 / 100) (hL : 1 ≤ L) (hΓ : 25000 / c ^ 2 ≤ Γ) (l0 : 0 < lam) (hM : 0 ≤ M) (hCL : 0 ≤ CL)
    (hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L) (hPU : ∀ Z : Finset Cell, 2 * P.n Z ≤ U) (hLU : 2 * L ≤ U) (hK : M * (2 + 2 * CL) * √L ≤ ε * lam) (e0 : 0 ≤ ε) (hL0 : 10 ≤ L0) (hε : ε * L0 ≤ 1 / 200) (η0 : 0 < η) (hη : 1260 * η * L0 ≤ 1 / 1000) (hζ : ζ = 1053 * C0 / η)
    (k1 : 2 * 10 ^ 13 * C0 * L0 * Γ * √L ≤ lam) (k2 : 12000 * ζ * L0 * Γ * √L ≤ lam) (hN : 60000 * L ≤ bN P B) (hW : lam * √(bN P B) ≤ L0 * (Γ * bG P B))
    (IH : ∀ B', Bag P L ζ U B' → ms B' < ms B → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B')) :
    Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ lam M c5 L B) := by
  have Γ0 : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  have r1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have n0 : 0 < bN P B := by linarith
  have g0 := bG_nonneg (P := P) B
  have ζ0 : 0 ≤ ζ := by rw [hζ]; positivity
  have hg : 12400 * C0 ≤ bG P B := by
    have q1 : 1 ≤ √(bN P B) := Real.one_le_sqrt.2 (by linarith)
    have a1 : 2 * 10 ^ 13 * C0 * (L0 * Γ) ≤ bG P B * (L0 * Γ) := by
      calc _ = 2 * 10 ^ 13 * C0 * L0 * Γ * 1 := by ring
        _ ≤ 2 * 10 ^ 13 * C0 * L0 * Γ * √L := by gcongr
        _ ≤ lam := k1
        _ ≤ lam * √(bN P B) := le_mul_of_one_le_right l0.le q1
        _ ≤ _ := hW
        _ = _ := by ring
    have := le_of_mul_le_mul_right a1 (by positivity)
    linarith
  have ne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    simp [bN] at n0
  have V1 : 0 ≤ lam ^ 2 * bN P B := by positivity
  have V2 : 0 ≤ (Γ * bG P B) ^ 2 := sq_nonneg _
  by_cases hh : ∀ K ∈ B, lam ^ 2 * K.sz P + Γ ^ 2 * bG P B * (P.X K.cells + 1) ≤ 7 / 10 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2)
  · exact wfin (κ := 0) hB hB ne le_rfl rfl hc hc' hL hΓ l0 hM hCL hU hK e0 (by linarith) hε le_rfl (by norm_num) hW (by linarith) (by linarith) le_rfl (by linarith) hh IH
  push_neg at hh
  obtain ⟨I, hI, hI'⟩ := hh
  -- the others are light
  have sum : ∑ K ∈ B, (lam ^ 2 * K.sz P + Γ ^ 2 * bG P B * (P.X K.cells + 1)) = lam ^ 2 * bN P B + (Γ * bG P B) ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change lam ^ 2 * bN P B + Γ ^ 2 * bG P B * bG P B = _
    ring
  have pos : ∀ K ∈ B, 0 ≤ lam ^ 2 * K.sz P + Γ ^ 2 * bG P B * (P.X K.cells + 1) := fun K _ => by have := K.sz_nonneg (P := P); positivity
  have oth : ∀ K ∈ B, K ≠ I → lam ^ 2 * K.sz P + Γ ^ 2 * bG P B * (P.X K.cells + 1) ≤ 3 / 10 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2) := by
    intro K hK hne
    have e2 := Finset.sum_le_sum_of_subset_of_nonneg (s := ({K, I} : Finset Itm)) (t := B) (f := fun K => lam ^ 2 * K.sz P + Γ ^ 2 * bG P B * (P.X K.cells + 1))
      (by intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx; exacts [hK, by rw [Finset.mem_singleton.1 hx]; exact hI]) fun K hK _ => pos K hK
    rw [Finset.sum_pair hne, sum] at e2
    linarith
  rcases I with R | Q
  · exact jumpW hC hB hB le_rfl rfl hc hc' hL hΓ l0 hM hCL hU hPU hLU hK e0 (by linarith) hε η0 hη hζ k1 hN hg hW le_rfl (by linarith) le_rfl (by linarith) hI (fun K hK hne => (oth K hK hne).trans (by linarith)) (le_trans (by linarith) hI'.le) IH
  -- a heavy train is broken
  obtain ⟨oQ, uQ⟩ := hB.ok _ hI
  change Q.Ok P L ζ at oQ
  change Q.sz P ≤ U at uQ
  obtain ⟨t, t1, t2, t3, t4⟩ := median (f := fun s => lam ^ 2 * (P.n (Q.S s).cells + Q.e s) + Γ ^ 2 * bG P B * xs P (Itm.t Q).cells (Q.S s).cells) (fun s => by have := P.n_nonneg (Q.S s).cells; have := Q.e0 s; positivity) oQ.ij
  obtain ⟨z, z0, z1, z2⟩ := oQ.br t t1 t2
  have z1 := z1 Q.i Q.j le_rfl t1 t2 le_rfl
  have z2 := z2 _ (le_max_right _ _) le_rfl
  have ex : Q.e t ≤ Q.sz P := by
    have := Finset.single_le_sum (f := fun s => P.n (Q.S s).cells + Q.e s) (s := Finset.Ico Q.i Q.j) (fun s _ => add_nonneg (P.n_nonneg _) (Q.e0 s)) (Finset.mem_Ico.2 ⟨t1, t2⟩)
    have n0 := P.n_nonneg (Q.S t).cells
    unfold Trn.sz
    linarith
  have qn : Q.sz P ≤ bN P B := sz_le hI
  have zg := breakW_num hL Γ0 n0 (lt_of_lt_of_le (by linarith) (le_max_right (Q.sz P) L)) (max_le qn (by linarith)) (ex.trans (le_max_left _ _)) ζ0 hW k2 (by linarith) z2
  obtain ⟨b1, b2, b3, b4⟩ := Trn.brk_ok oQ uQ t1 t2
  obtain ⟨g1, -⟩ := Trn.brk_num (c5 := c5) hL oQ t1 t2 z1
  obtain ⟨d1, d2⟩ := new_X b1 b2 (Itm.ne (hB.ok _ hI)) g1
  obtain ⟨c1, -, c3, c4, c6, c7, -⟩ := hB.repl hI b1 b2 b3 c5
  rw [b4] at c6
  change _ = bN P B - Q.sz P + (Q.sz P - Q.e t) at c6
  have f0 := Q.e0 t
  have Qv : lam ^ 2 * Q.sz P + Γ ^ 2 * bG P B * (P.X (Itm.t Q).cells + 1) ≤ lam ^ 2 * bN P B + (Γ * bG P B) ^ 2 := by
    rw [← sum]; exact Finset.single_le_sum (f := fun K : Itm => lam ^ 2 * K.sz P + Γ ^ 2 * bG P B * (P.X K.cells + 1)) pos hI
  have zV : Γ ^ 2 * bG P B * (z + 2 + 1) ≤ 1 / 6000 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2) := by
    calc _ ≤ Γ ^ 2 * bG P B * (1 / 6000 * bG P B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 6000 * (Γ * bG P B) ^ 2 := by ring
      _ ≤ _ := by linarith
  have li := brk_light oQ l0 g0 t1 t2 t3 t4 Qv zV d2 (by linarith)
  obtain ⟨B1, hB1⟩ : ∃ B1, B1 = B.erase (.t Q) ∪ Q.brk t := ⟨_, rfl⟩
  have G1 : bG P B ≤ bG P B1 := by rw [hB1, c7]; linarith
  have G2 : bG P B1 ≤ 6001 / 6000 * bG P B := by rw [hB1, c7]; linarith
  have N1 : bN P B1 = bN P B - Q.e t := by rw [hB1, c6]; ring
  have li1 : ∀ K ∈ B1, K ≠ .r (Q.S t) → lam ^ 2 * K.sz P + Γ ^ 2 * bG P B * (P.X K.cells + 1) ≤ 6 / 10 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2) := by
    intro K hK hne
    rw [hB1] at hK
    rcases Finset.mem_union.1 hK with hK | hK
    · exact (oth K (Finset.mem_of_mem_erase hK) (Finset.ne_of_mem_erase hK)).trans (by linarith)
    · exact li K hK hne
  have mR : Itm.r (Q.S t) ∈ B1 := by rw [hB1]; exact Finset.mem_union_right _ (Trn.brk_mem.2 (Or.inr (Or.inl rfl)))
  rw [← hB1] at c1 c3 c4
  have e2 : lam ^ 2 * bN P B1 = lam ^ 2 * bN P B - lam ^ 2 * Q.e t := by rw [N1]; ring
  rcases le_or_gt (lam ^ 2 * Q.e t) (1 / 1000 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2)) with he | he
  · by_cases hR : lam ^ 2 * P.n (Q.S t).cells + Γ ^ 2 * bG P B * (P.X (Q.S t).cells + 1) ≤ 6 / 10 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2)
    · refine wfin (κ := 0) hB c1 ⟨_, mR⟩ c4.le c3 hc hc' hL hΓ l0 hM hCL hU hK e0 (by linarith) hε le_rfl (by norm_num) hW (by linarith) (by linarith) G1 (by linarith) (fun K hK => ?_) IH
      by_cases hne : K = .r (Q.S t)
      · subst hne; exact hR.trans (by linarith)
      · exact (li1 K hK hne).trans (by linarith)
    · exact jumpW hC hB c1 c4.le c3 hc hc' hL hΓ l0 hM hCL hU hPU hLU hK e0 (by linarith) hε η0 hη hζ k1 hN hg hW (by linarith) (by linarith) G1 (by linarith) mR li1 (not_le.1 hR).le IH
  · have f := IH B1 c1 c4
    rw [c3] at f
    refine f.up ?_
    have n1 := bN_nonneg (P := P) B1
    have ε1 : ε ≤ 1 / 2000 := by
      have : ε * 10 ≤ ε * L0 := by gcongr
      linarith
    have en : ∀ x, 0 ≤ x → lam ^ 2 * x = (lam * √x) ^ 2 := fun x hx => by rw [mul_pow, Real.sq_sqrt hx]
    have sm := lamP_small (P := P) (c5 := c5) hL hU hCL l0.le hM hK c1
    rw [en _ n0.le, en _ n1] at e2
    rw [en _ n0.le] at he
    rw [en _ n1] at sm
    have G3 : Γ * bG P B1 ≤ 6001 / 6000 * (Γ * bG P B) := by
      calc Γ * bG P B1 ≤ Γ * (6001 / 6000 * bG P B) := by gcongr
        _ = _ := by ring
    unfold need
    refine breakW_pay (by positivity) (by positivity) (by positivity) (mul_nonneg Γ0.le (bG_nonneg _)) (by linarith) G3 (sm.trans (by gcongr)) ?_
    have := bP_nonneg (P := P) (c5 := c5) hL hB
    positivity

end PlanarLayout
