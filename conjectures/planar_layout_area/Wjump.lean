import conjectures.planar_layout_area.Wfin

/-! Many wires: a jump in a heavy rectangle. -/

noncomputable section

namespace PlanarLayout

open Classical
open Jp (jtr)

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {L ζ U Γ lam M c5 c CL ε L0 η : ℝ}

omit [Fintype N] in
/-- a rectangle that is not very small, with half of the weight -/
theorem spotW (hC : 1 ≤ C0) {R : Rct} (oR : R.Ok) {n g V : ℝ} (l0 : 0 < lam) (Γ0 : 0 < Γ) (hn : 60000 ≤ n) (hg : 12400 * C0 ≤ g) (eV : V = lam ^ 2 * n + (Γ * g) ^ 2) (hR : 6 / 10 * V ≤ lam ^ 2 * P.n R.cells + Γ ^ 2 * g * (P.X R.cells + 1)) :
    ∃ Z : Rct, Z.Ok ∧ Z.cells ⊆ R.cells ∧ 300 ≤ Z.ar ∧ (lam ^ 2 * P.n R.cells + Γ ^ 2 * g * P.X R.cells) / 2 ≤ lam ^ 2 * P.n Z.cells + Γ ^ 2 * g * xs P R.cells Z.cells ∧
      ∀ S : Rct, S.Ok → S.cells ⊆ R.cells → S.cells.card < Z.cells.card → lam ^ 2 * P.n S.cells + Γ ^ 2 * g * xs P R.cells S.cells < (lam ^ 2 * P.n R.cells + Γ ^ 2 * g * P.X R.cells) / 2 := by
  have g0 : 0 < g := by linarith
  have e : ∀ Z : Finset Cell, ∑ x ∈ Z, (lam ^ 2 * P.m x + Γ ^ 2 * g * xb P R x) = lam ^ 2 * P.n Z + Γ ^ 2 * g * xs P R.cells Z := by
    intro Z
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, xs_xb]; push_cast; rfl
  have n0 := P.n_nonneg R.cells
  obtain ⟨Z, z1, z2, z3, z4⟩ := spot (μ := fun x => lam ^ 2 * P.m x + Γ ^ 2 * g * xb P R x) oR (t := lam ^ 2 * P.n R.cells + Γ ^ 2 * g * P.X R.cells) (by rw [e, xs_self]) (by positivity)
  rw [e] at z3
  refine ⟨Z, z1, z2, ?_, z3, fun S s1 s2 s3 => by have := z4 S s1 s2 s3; rwa [e] at this⟩
  by_contra hh
  have hh := not_le.1 hh
  have k1 : Z.lg ≤ 30 := by
    have := (Rct.lg_ar z1).1
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    linarith
  have k2 := X_small (P := P) (by linarith) ⟨z1.hx, z1.hy⟩ k1
  have k3 : P.n Z.cells ≤ 600 := by
    have b1 : P.n Z.cells ≤ 2 * Z.ar := by
      rw [← Rct.card_cells z1]
      refine (Finset.sum_le_card_nsmul _ _ 2 fun x _ => P.m_le x).trans (le_of_eq ?_)
      rw [nsmul_eq_mul]; ring
    linarith
  have k4 : (xs P R.cells Z.cells : ℝ) ≤ P.X Z.cells := by exact_mod_cast xs_le z2
  have k5 : lam ^ 2 * P.n Z.cells ≤ lam ^ 2 * (1 / 100 * n) := by gcongr; linarith
  have k6 : Γ ^ 2 * g * xs P R.cells Z.cells ≤ Γ ^ 2 * g * (1 / 100 * g) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k7 : Γ ^ 2 * g * 1 ≤ Γ ^ 2 * g * (1 / 100 * g) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k8 : Γ ^ 2 * g * (1 / 100 * g) = 1 / 100 * (Γ * g) ^ 2 := by ring
  have k9 : 0 < lam ^ 2 * n := mul_pos (by positivity) (by linarith)
  have k10 : 0 < (Γ * g) ^ 2 := by positivity
  linarith

/-- the numbers of a jump with many wires -/
theorem jumpW_num (hC : 1 ≤ C0) (hL : 1 ≤ L) {n m g Y w : ℝ} (Γ0 : 0 < Γ) (l0 : 0 < lam) (n0 : 0 < n) (hm : m ≤ 2 * n) (m0 : 0 < m) (hW : lam * √n ≤ L0 * (Γ * g)) (k : 2 * 10 ^ 13 * C0 * L0 * Γ * √L ≤ lam) (hL0 : 1 ≤ L0)
    (h : (Y + 1) * √m ≤ 10 ^ 9 * C0 * w) (w1 : w ≤ 3 * √L * m) : Y + 1 ≤ 1 / 3000 * g := by
  have q0 : 0 < √m := Real.sqrt_pos.2 m0
  have q2 : √m * √m = m := Real.mul_self_sqrt m0.le
  have r0 : 0 < √L := Real.sqrt_pos.2 (by linarith)
  have a1 : (Y + 1) * √m ≤ 3 * 10 ^ 9 * C0 * √L * √m * √m := by
    calc _ ≤ 10 ^ 9 * C0 * w := h
      _ ≤ 10 ^ 9 * C0 * (3 * √L * m) := by gcongr
      _ = _ := by rw [mul_assoc _ (√m), q2]; ring
  have a2 := le_of_mul_le_mul_right a1 q0
  have a3 : √m ≤ 2 * √n := Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt n0.le]; linarith⟩
  have a4 : 3 * 10 ^ 9 * C0 * √L * √m ≤ 6 * 10 ^ 9 * C0 * √L * √n := by
    calc _ ≤ 3 * 10 ^ 9 * C0 * √L * (2 * √n) := by gcongr
      _ = _ := by ring
  have a5 : 2 * 10 ^ 13 * C0 * √L * √n * (L0 * Γ) ≤ g * (L0 * Γ) := by
    calc _ = 2 * 10 ^ 13 * C0 * L0 * Γ * √L * √n := by ring
      _ ≤ lam * √n := by gcongr
      _ ≤ _ := hW
      _ = _ := by ring
  have a6 := le_of_mul_le_mul_right a5 (by positivity)
  have : 0 ≤ C0 * √L * √n := by positivity
  linarith

omit [Fintype N] in
/-- the items of a jump are light -/
theorem Jp.light {R Z : Rct} {p : Cell} {k : ℕ} {T S : ℕ → Rct} {F : Finset Rct} (J : Jp P R Z p k T S F) {g V m : ℝ} (l0 : 0 < lam) (g0 : 0 ≤ g)
    (z4 : (lam ^ 2 * P.n R.cells + Γ ^ 2 * g * P.X R.cells) / 2 ≤ lam ^ 2 * P.n Z.cells + Γ ^ 2 * g * xs P R.cells Z.cells)
    (z5 : ∀ S : Rct, S.Ok → S.cells ⊆ R.cells → S.cells.card < Z.cells.card → lam ^ 2 * P.n S.cells + Γ ^ 2 * g * xs P R.cells S.cells < (lam ^ 2 * P.n R.cells + Γ ^ 2 * g * P.X R.cells) / 2)
    (tR : lam ^ 2 * P.n R.cells + Γ ^ 2 * g * P.X R.cells ≤ 1001 / 1000 * V) (tW : Γ ^ 2 * g * (jW P k T S + 1) ≤ 1 / 3000 * V)
    (s1 : (jtr P R k T S L η m).sz P = ∑ t ∈ Finset.Ico 0 k, P.n (S t).cells + ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η m).e t) (e3 : lam ^ 2 * ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η m).e t ≤ 1 / 1000 * V)
    (d2 : ∀ K ∈ jit P R k T S F L η m, (P.X K.cells : ℝ) ≤ xs P (Itm.r R).cells K.cells + jW P k T S) :
    ∀ K ∈ jit P R k T S F L η m, lam ^ 2 * K.sz P + Γ ^ 2 * g * (P.X K.cells + 1) ≤ 6 / 10 * V := by
  have e1 : ∑ t ∈ Finset.Ico 0 k, P.n (S t).cells + P.n (T k).cells = P.n R.cells := J.sum P.m
  obtain ⟨e, he⟩ : ∃ e, e = ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η m).e t := ⟨_, rfl⟩
  rw [← he] at s1 e3
  have G2 : 0 ≤ Γ ^ 2 * g := by positivity
  have V0 : 0 ≤ V := by
    have := P.n_nonneg R.cells
    have : 0 ≤ lam ^ 2 * P.n R.cells + Γ ^ 2 * g * P.X R.cells := by positivity
    linarith
  intro K hK
  have x0 := d2 K hK
  change (P.X K.cells : ℝ) ≤ xs P R.cells K.cells + _ at x0
  have x1 : Γ ^ 2 * g * (P.X K.cells + 1) ≤ Γ ^ 2 * g * xs P R.cells K.cells + 1 / 3000 * V := by
    calc _ ≤ Γ ^ 2 * g * (xs P R.cells K.cells + (jW P k T S + 1)) := mul_le_mul_of_nonneg_left (by linarith) G2
      _ = Γ ^ 2 * g * xs P R.cells K.cells + Γ ^ 2 * g * (jW P k T S + 1) := by ring
      _ ≤ _ := by gcongr
  rcases jit_mem.1 hK with ⟨hk, rfl⟩ | ⟨Q, hQ, rfl⟩
  · have ZT := (J.H.ok k le_rfl).2.2
    have y1 : P.n Z.cells ≤ P.n (T k).cells := P.n_mono ZT
    have y2 : (xs P R.cells Z.cells : ℝ) ≤ xs P R.cells (T k).cells := by
      rw [xs_xb, xs_xb]; exact_mod_cast Finset.sum_le_sum_of_subset ZT
    have y3 : (xs P R.cells (cl S 0 k) : ℝ) + xs P R.cells (T k).cells = P.X R.cells := by
      rw [xs_xb, xs_xb, ← xs_self, xs_xb, ← J.un, Finset.sum_union (J.H.cl_dj le_rfl)]; push_cast; rfl
    have y4 : lam ^ 2 * P.n Z.cells + Γ ^ 2 * g * xs P R.cells Z.cells ≤ lam ^ 2 * P.n (T k).cells + Γ ^ 2 * g * xs P R.cells (T k).cells := by gcongr
    change lam ^ 2 * (jtr P R k T S L η m).sz P + _ ≤ _
    change _ ≤ Γ ^ 2 * g * (xs P R.cells (cl S 0 k) : ℝ) + _ at x1
    have y5 : (jtr P R k T S L η m).sz P = P.n R.cells - P.n (T k).cells + e := by rw [s1]; linarith
    have y6 : (xs P R.cells (cl S 0 k) : ℝ) = P.X R.cells - xs P R.cells (T k).cells := by linarith
    rw [y5]; rw [y6] at x1
    linarith
  · have y1 := z5 Q (J.f2 Q hQ).1 (J.Fsub hQ).2 (J.f2 Q hQ).2
    change lam ^ 2 * P.n Q.cells + _ ≤ _
    change _ ≤ Γ ^ 2 * g * (xs P R.cells Q.cells : ℝ) + _ at x1
    linarith

/-- **Many wires, one rectangle may be heavy.** `B` is the old bag and `B1` a finer one. -/
theorem jumpW (hC : 1 ≤ C0) {B B1 : Finset Itm} (hB : Bag P L ζ U B) (hB1 : Bag P L ζ U B1) (hms : ms B1 ≤ ms B) (b3 : bnd P B1 = bnd P B) (hc : 0 < c) (hc' : c ≤ 1 / 100) (hL : 1 ≤ L) (hΓ : 25000 / c ^ 2 ≤ Γ) (l0 : 0 < lam) (hM : 0 ≤ M) (hCL : 0 ≤ CL)
    (hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L) (hPU : ∀ Z : Finset Cell, 2 * P.n Z ≤ U) (hLU : 2 * L ≤ U) (hK : M * (2 + 2 * CL) * √L ≤ ε * lam) (e0 : 0 ≤ ε) (hL0 : 1 ≤ L0) (hε : ε * L0 ≤ 1 / 200) (η0 : 0 < η) (hη : 1260 * η * L0 ≤ 1 / 1000) (hζ : ζ = 1053 * C0 / η)
    (k1 : 2 * 10 ^ 13 * C0 * L0 * Γ * √L ≤ lam) (hN : 60000 * L ≤ bN P B) (hg : 12400 * C0 ≤ bG P B) (hW : lam * √(bN P B) ≤ L0 * (Γ * bG P B))
    (N1 : bN P B1 ≤ bN P B) (N2 : lam ^ 2 * bN P B ≤ lam ^ 2 * bN P B1 + 1 / 1000 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2)) (g1 : bG P B ≤ bG P B1) (g2 : bG P B1 ≤ 2001 / 2000 * bG P B)
    {R : Rct} (hR : Itm.r R ∈ B1) (hv : ∀ K ∈ B1, K ≠ .r R → lam ^ 2 * K.sz P + Γ ^ 2 * bG P B * (P.X K.cells + 1) ≤ 6 / 10 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2))
    (hh : 6 / 10 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2) ≤ lam ^ 2 * P.n R.cells + Γ ^ 2 * bG P B * (P.X R.cells + 1))
    (IH : ∀ B', Bag P L ζ U B' → ms B' < ms B → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B')) :
    Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ lam M c5 L B) := by
  have Γ0 : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  obtain ⟨oR, uR⟩ := hB1.ok _ hR
  change R.Ok at oR; change P.n R.cells ≤ U at uR
  obtain ⟨n, hn⟩ : ∃ n, n = bN P B := ⟨_, rfl⟩
  obtain ⟨g, hg'⟩ : ∃ g, g = bG P B := ⟨_, rfl⟩
  rw [← hn] at hN hW N1 N2 hv hh; rw [← hg'] at hg hW N2 g1 g2 hv hh
  obtain ⟨V, hV⟩ : ∃ V, V = lam ^ 2 * n + (Γ * g) ^ 2 := ⟨_, rfl⟩
  rw [← hV] at N2 hv hh
  have n0 : 0 < n := by linarith
  have g0 : 0 < g := by linarith
  have η1 : 1260 * η ≤ 1 / 1000 := le_trans (le_mul_of_one_le_right (by positivity) hL0) hη
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := spotW (P := P) hC oR l0 Γ0 (by linarith) hg hV hh
  obtain ⟨p, k, T, S, F, J⟩ := jp_ex (P := P) hC oR z1 z2 z3
  have nR : P.n R.cells ≤ bN P B1 := sz_le hR
  have xR : (P.X (Itm.r R).cells : ℝ) + 1 ≤ bG P B1 := Xb_le hR
  rw [show (Itm.r R).cells = R.cells from rfl] at xR
  have nR0 := P.n_nonneg R.cells
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * max (P.n R.cells) L := ⟨_, rfl⟩
  have m1 : 2 * P.n R.cells ≤ m := by rw [hm]; gcongr; exact le_max_left _ _
  have m2 : 2 * L ≤ m := by rw [hm]; gcongr; exact le_max_right _ _
  have m3 : m ≤ 2 * n := by rw [hm]; gcongr; exact max_le (nR.trans N1) (by linarith)
  have m4 : m ≤ U := by
    rw [hm]
    rcases max_choice (P.n R.cells) L with h | h <;> rw [h]
    · exact hPU _
    · exact hLU
  obtain ⟨s1, s2⟩ := J.sz_tr η0.le hL (nm := m) (by linarith)
  obtain ⟨s3, -⟩ := J.e_sum (η := η) (nm := m) η0.le hL (by linarith)
  have e1 : ∑ t ∈ Finset.Ico 0 k, P.n (S t).cells + P.n (T k).cells = P.n R.cells := J.sum P.m
  have nT := P.n_nonneg (T k).cells
  have s4 : 630 * η * m ≤ 1 / 2 * m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have s5 : (jtr P R k T S L η m).sz P ≤ m := by rw [s1]; linarith
  obtain ⟨a1, a2, a3⟩ := J.items (U := U) z2 hC η0 (by linarith) hL (nm := m) (by linarith) s5 (s5.trans m4) uR hζ
  obtain ⟨b1, b2, -⟩ := J.nums (L := L) (η := η) (nm := m) c5
  obtain ⟨-, w1⟩ := J.cost_le hL (nm := m) (by linarith)
  have Y1 := jumpW_num hC hL Γ0 l0 n0 m3 (by linarith) hW k1 hL0 (J.wires_num hC hL (nm := m) (by linarith)) w1
  change jW P k T S + 1 ≤ _ at Y1
  obtain ⟨d1, d2⟩ := new_X a1 a2 ⟨_, Rct.ne_cells ⟨oR.hx, oR.hy⟩⟩ b2
  obtain ⟨c1, -, c3, c4, c6, c7, -⟩ := hB1.repl hR a1 a2 a3 c5
  change bN P _ = bN P B1 - P.n R.cells + _ at c6
  change bG P _ = bG P B1 - ((P.X R.cells : ℝ) + 1) + _ at c7
  change (P.X R.cells : ℝ) + 1 ≤ _ at d1
  rw [b1] at c6
  obtain ⟨e, he⟩ : ∃ e, e = ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η m).e t := ⟨_, rfl⟩
  rw [← he] at s1 s2 s3 c6
  have e2 : e ≤ 1260 * η * n := s2.trans (by have := mul_le_mul_of_nonneg_left m3 (show 0 ≤ 630 * η by positivity); linarith)
  have e3 : lam ^ 2 * e ≤ 1 / 1000 * (lam ^ 2 * n) := by
    have : e ≤ 1 / 1000 * n := e2.trans (by gcongr)
    calc lam ^ 2 * e ≤ lam ^ 2 * (1 / 1000 * n) := by gcongr
      _ = _ := by ring
  have G2 : 0 < Γ ^ 2 * g := by positivity
  have V1 : 0 ≤ lam ^ 2 * n := by positivity
  have V2 : 0 ≤ (Γ * g) ^ 2 := sq_nonneg _
  -- the rectangle is at most the bag
  have tR : lam ^ 2 * P.n R.cells + Γ ^ 2 * g * P.X R.cells ≤ 1001 / 1000 * V := by
    have x1 : lam ^ 2 * P.n R.cells ≤ lam ^ 2 * n := by gcongr; linarith
    have x2 : Γ ^ 2 * g * P.X R.cells ≤ Γ ^ 2 * g * (2001 / 2000 * g) := by gcongr; linarith
    have x3 : Γ ^ 2 * g * (2001 / 2000 * g) = 2001 / 2000 * (Γ * g) ^ 2 := by ring
    rw [hV]; linarith
  have tW : Γ ^ 2 * g * (jW P k T S + 1) ≤ 1 / 3000 * V := by
    calc _ ≤ Γ ^ 2 * g * (1 / 3000 * g) := by gcongr
      _ = 1 / 3000 * (Γ * g) ^ 2 := by ring
      _ ≤ _ := by rw [hV]; gcongr; linarith
  -- the new items are light
  have light := J.light (η := η) (m := m) (g := g) (V := V) l0 g0.le z4 z5 tR tW (by rw [s1, he]) (by rw [← he, hV]; linarith) d2
  have V0 : 0 ≤ V := by rw [hV]; linarith
  have ne : (B1.erase (.r R) ∪ jit P R k T S F L η m).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    rw [h] at c6 c7
    have : bG P (∅ : Finset Itm) = 0 := by simp [bG]
    linarith
  refine wfin (B' := B1.erase (.r R) ∪ jit P R k T S F L η m) (κ := 1260 * η) hB c1 ne (c4.le.trans hms) (c3.trans b3) hc hc' hL hΓ l0 hM hCL hU hK e0 hL0 hε (by positivity) hη (by rw [← hn, ← hg']; exact hW) (by rw [← hn, c6]; linarith) ?_ (by rw [← hg', c7]; linarith) (by rw [← hg', c7]; linarith) (fun K hK => ?_) IH
  · rw [← hn, ← hg', ← hV, c6]
    have : 0 ≤ lam ^ 2 * e := by positivity
    linarith
  · rw [← hn, ← hg', ← hV]
    rcases Finset.mem_union.1 hK with hK | hK
    · have := hv K (Finset.mem_of_mem_erase hK) (Finset.ne_of_mem_erase hK)
      linarith
    · have := light K hK
      linarith

end PlanarLayout
