import conjectures.planar_layout_area.Bag

/-! A bag without a heavy rectangle is split in two. -/

noncomputable section

namespace PlanarLayout

open Classical

/-- weights without a heavy one can be split evenly -/
theorem even {ι : Type*} (B : Finset ι) {μ : ι → ℝ} (h0 : ∀ i ∈ B, 0 ≤ μ i) {t : ℝ} (ht : 0 < t) (h1 : ∑ i ∈ B, μ i = t) (h2 : ∀ i ∈ B, μ i ≤ 3 / 4 * t) : ∃ B1 ⊆ B, t / 4 ≤ ∑ i ∈ B1, μ i ∧ ∑ i ∈ B1, μ i ≤ 3 / 4 * t := by
  obtain ⟨B1, h3, h4⟩ := (B.powerset.filter fun B' => ∑ i ∈ B', μ i ≤ 3 / 4 * t).exists_max_image (fun B' => ∑ i ∈ B', μ i) ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp; linarith⟩⟩
  obtain ⟨h5, h6⟩ := Finset.mem_filter.1 h3
  have h5 := Finset.mem_powerset.1 h5
  refine ⟨B1, h5, ?_, h6⟩
  by_contra hh
  have hh := not_le.1 hh
  have ex : ∃ i ∈ B, i ∉ B1 ∧ 0 < μ i := by
    by_contra hn
    push_neg at hn
    have : ∑ i ∈ B1, μ i = ∑ i ∈ B, μ i := Finset.sum_subset h5 fun i hi hi' => le_antisymm (hn i hi hi') (h0 i hi)
    linarith
  obtain ⟨i, hi, hi', hp⟩ := ex
  have h7 : ∑ j ∈ insert i B1, μ j = μ i + ∑ j ∈ B1, μ j := Finset.sum_insert hi'
  rcases le_or_gt (∑ j ∈ insert i B1, μ j) (3 / 4 * t) with h8 | h8
  · have := h4 _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hi h5), h8⟩)
    linarith
  · have := h4 {i} (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hi), by rw [Finset.sum_singleton]; exact h2 i hi⟩)
    simp only [Finset.sum_singleton] at this; linarith

/-- the slack of an even split -/
theorem slack0 {ν ν1 ν2 γ1 γ2 : ℝ} (n0 : 0 ≤ ν) (n1 : 0 ≤ ν1) (n2 : 0 ≤ ν2) (g1 : 0 ≤ γ1) (g2 : 0 ≤ γ2) (hν : ν ^ 2 = ν1 ^ 2 + ν2 ^ 2) (h2 : (ν ^ 2 + (γ1 + γ2) ^ 2) / 5 ≤ ν2 ^ 2 + (γ1 + γ2) * γ2) (h : γ2 ≤ γ1) :
    (ν1 + γ1) ^ 2 + (ν2 + γ2) ^ 2 + 8 / 100 * (γ1 + γ2) * (ν + (γ1 + γ2)) ≤ (ν + (γ1 + γ2)) ^ 2 := by
  have a1 : ν1 ≤ ν := abs_le_of_sq_le_sq' (by nlinarith) n0 |>.2
  have a2 : ν2 ≤ ν := abs_le_of_sq_le_sq' (by nlinarith) n0 |>.2
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = γ1 + γ2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ν - ν1 := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by linarith
  have g0 : 0 ≤ γ := by linarith
  have b1 : ν2 ^ 2 ≤ 2 * ν * d := by
    have : ν2 ^ 2 = (ν + ν1) * d := by rw [hd]; linarith [show (ν + ν1) * (ν - ν1) = ν ^ 2 - ν1 ^ 2 by ring]
    rw [this]; nlinarith
  rw [← hγ] at h2 ⊢
  have key : 8 / 100 * (ν + γ) ≤ d + γ2 := by
    by_contra hh
    have hh := not_le.1 hh
    rcases le_or_gt γ (2 * ν) with h3 | h3
    · have c1 : γ * γ2 ≤ 2 * ν * γ2 := by gcongr
      have c2 : 2 * ν * (d + γ2) ≤ 2 * ν * (8 / 100 * (ν + γ)) := by gcongr
      have c3 : (ν ^ 2 + γ ^ 2) / 5 ≤ 2 * ν * (8 / 100 * (ν + γ)) := by linarith
      have c4 : 0 ≤ (ν - 2 * γ) ^ 2 := sq_nonneg _
      have : γ ^ 2 ≤ 0 := by nlinarith
      have : γ = 0 := by nlinarith
      subst this
      have : ν ^ 2 ≤ 0 := by nlinarith
      have : ν = 0 := by nlinarith
      subst this
      linarith
    · have c1 : 2 * ν * d ≤ γ * d := by gcongr
      have c2 : γ * (d + γ2) ≤ γ * (8 / 100 * (ν + γ)) := by gcongr
      have c3 : (ν ^ 2 + γ ^ 2) / 5 ≤ γ * (8 / 100 * (ν + γ)) := by linarith
      nlinarith
  have e1 : 2 * (ν1 * γ1) = 2 * ν * γ1 - 2 * γ1 * d := by rw [hd]; ring
  have e2 : ν2 * γ2 ≤ ν * γ2 := by gcongr
  have e3 : γ * (d + γ2) ≤ 2 * γ1 * d + 2 * γ1 * γ2 := by rw [hγ]; nlinarith [mul_nonneg d0 (sub_nonneg.2 h), mul_nonneg g2 (sub_nonneg.2 h)]
  have e4 : γ * (8 / 100 * (ν + γ)) ≤ γ * (d + γ2) := by gcongr
  have e5 : (ν + γ) ^ 2 = ν ^ 2 + 2 * ν * γ1 + 2 * ν * γ2 + γ1 ^ 2 + γ2 ^ 2 + 2 * γ1 * γ2 := by rw [hγ]; ring
  rw [e5, hν]
  nlinarith

theorem slack {ν ν1 ν2 γ1 γ2 : ℝ} (n0 : 0 ≤ ν) (n1 : 0 ≤ ν1) (n2 : 0 ≤ ν2) (g1 : 0 ≤ γ1) (g2 : 0 ≤ γ2) (hν : ν ^ 2 = ν1 ^ 2 + ν2 ^ 2) (h1 : (ν ^ 2 + (γ1 + γ2) ^ 2) / 5 ≤ ν1 ^ 2 + (γ1 + γ2) * γ1) (h2 : (ν ^ 2 + (γ1 + γ2) ^ 2) / 5 ≤ ν2 ^ 2 + (γ1 + γ2) * γ2) :
    (ν1 + γ1) ^ 2 + (ν2 + γ2) ^ 2 + 8 / 100 * (γ1 + γ2) * (ν + (γ1 + γ2)) ≤ (ν + (γ1 + γ2)) ^ 2 := by
  rcases le_total γ2 γ1 with h | h
  · exact slack0 n0 n1 n2 g1 g2 hν h2 h
  · have := slack0 n0 n2 n1 g2 g1 (by linarith) (by rw [add_comm γ2 γ1]; exact h1) h
    rw [add_comm γ2 γ1] at this; linarith

/-- the larger part is not too large -/
theorem share {ν ν2 γ γ2 : ℝ} (n2 : 0 ≤ ν2) (g2 : 0 ≤ γ2) (hν : ν2 ≤ ν) (hγ : γ2 ≤ γ) (h : ν2 ^ 2 + γ * γ2 ≤ 3 / 4 * (ν ^ 2 + γ ^ 2)) : (ν2 + γ2) ^ 2 ≤ 88 / 100 * (ν + γ) ^ 2 - 7 / 100 * γ * (ν + γ) := by
  have n0 : 0 ≤ ν := n2.trans hν
  have g0 : 0 ≤ γ := g2.trans hγ
  have key : 2 * ν2 * γ2 ≤ 13 / 100 * ν ^ 2 + 169 / 100 * (ν * γ) + 6 / 100 * γ ^ 2 := by
    rcases le_or_gt γ2 (845 / 1000 * γ) with h1 | h1
    · have : 2 * ν2 * γ2 ≤ 2 * ν * (845 / 1000 * γ) := by gcongr
      nlinarith [sq_nonneg ν, sq_nonneg γ]
    · have h2 : ν2 ^ 2 ≤ (867 / 1000 * ν) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h1.le g0]
      have h3 : ν2 ≤ 867 / 1000 * ν := abs_le_of_sq_le_sq' h2 (by positivity) |>.2
      have : 2 * ν2 * γ2 ≤ 2 * (867 / 1000 * ν) * γ := by gcongr
      nlinarith [sq_nonneg (ν - γ)]
  nlinarith [mul_nonneg g2 (sub_nonneg.2 hγ)]

/-- sizes for the two parts of a split -/
theorem sizes {ν ν1 ν2 γ γ1 γ2 π1 π2 : ℝ} (n0 : 0 ≤ ν) (n1 : 0 ≤ ν1) (n2 : 0 ≤ ν2) (g1 : 0 ≤ γ1) (g2 : 0 ≤ γ2) (p1 : 0 ≤ π1) (p2 : 0 ≤ π2) (hν : ν ^ 2 = ν1 ^ 2 + ν2 ^ 2) (hγ : γ = γ1 + γ2)
    (h1 : (ν ^ 2 + γ ^ 2) / 4 ≤ ν1 ^ 2 + γ * γ1) (h2 : (ν ^ 2 + γ ^ 2) / 4 ≤ ν2 ^ 2 + γ * γ2) (hp : π1 + π2 ≤ (ν + γ) ^ 2 / 100) :
    ∃ A1 A2, (ν1 + γ1) ^ 2 + π1 ≤ A1 ∧ (ν2 + γ2) ^ 2 + π2 ≤ A2 ∧ A1 + A2 + 8 / 100 * γ * (ν + γ) ≤ (ν + γ) ^ 2 + (π1 + π2) ∧ 1 / 9 * (A1 + A2) ≤ A1 ∧ 1 / 9 * (A1 + A2) ≤ A2 ∧ (ν + γ) ^ 2 / 100 ≤ A1 + A2 := by
  have g0 : 0 ≤ γ := by linarith
  have sl := slack n0 n1 n2 g1 g2 hν (by rw [← hγ]; nlinarith [sq_nonneg ν, sq_nonneg γ]) (by rw [← hγ]; nlinarith [sq_nonneg ν, sq_nonneg γ])
  rw [← hγ] at sl
  have half : (ν + γ) ^ 2 / 100 ≤ (ν1 + γ1) ^ 2 + (ν2 + γ2) ^ 2 := by
    have a9 : (ν + γ) ^ 2 ≤ 2 * ν ^ 2 + 2 * γ ^ 2 := by nlinarith [sq_nonneg (ν - γ)]
    have a10 : γ ^ 2 ≤ 2 * γ1 ^ 2 + 2 * γ2 ^ 2 := by rw [hγ]; nlinarith [sq_nonneg (γ1 - γ2)]
    nlinarith [mul_nonneg n1 g1, mul_nonneg n2 g2]
  have e1 : ν1 ≤ ν := abs_le_of_sq_le_sq' (by nlinarith) n0 |>.2
  have e2 : ν2 ≤ ν := abs_le_of_sq_le_sq' (by nlinarith) n0 |>.2
  have mix : γ * γ1 + γ * γ2 = γ ^ 2 := by rw [← mul_add, ← hγ]; ring
  have s1 := share (γ := γ) n1 g1 e1 (by linarith) (by linarith)
  have s2 := share (γ := γ) n2 g2 e2 (by linarith) (by linarith)
  have w0 : 0 ≤ (ν + γ) ^ 2 := sq_nonneg _
  have w1 : γ * (ν + γ) ≤ (ν + γ) ^ 2 := by nlinarith
  have w2 : 0 ≤ γ * (ν + γ) := by positivity
  obtain ⟨a1, ha1⟩ : ∃ a, a = (ν1 + γ1) ^ 2 + π1 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, a = (ν2 + γ2) ^ 2 + π2 := ⟨_, rfl⟩
  have b1 : 0 ≤ a1 := by rw [ha1]; positivity
  have b2 : 0 ≤ a2 := by rw [ha2]; positivity
  rw [← ha1, ← ha2]
  rcases le_or_gt (a2 / 8) a1 with c1 | c1
  · rcases le_or_gt (a1 / 8) a2 with c2 | c2
    · exact ⟨a1, a2, le_rfl, le_rfl, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨a1, a1 / 8, le_rfl, c2.le, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨a2 / 8, a2, c1.le, le_rfl, by linarith, by linarith, by linarith, by linarith⟩

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0}

theorem halve_num {c Γ ν g π A1 A2 : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 100) {S1 S2 : Finset N} (dis : Disjoint S1 S2) (F1 : Fits (.plain G) c 11 11 ∅ S1 A1) (F2 : Fits (.plain G) c 11 11 ∅ S2 A2) (r4 : 1 / 9 * (A1 + A2) ≤ A1) (r5 : 1 / 9 * (A1 + A2) ≤ A2)
    (r6 : (ν + Γ * g) ^ 2 / 100 ≤ A1 + A2) (r3 : A1 + A2 + 8 / 100 * (Γ * g) * (ν + Γ * g) ≤ (ν + Γ * g) ^ 2 + π) (hp : π ≤ (ν + Γ * g) ^ 2 / 100) (cr : ((cut (.plain G) S1).card : ℝ) + (cut (.plain G) S2).card + 1 ≤ g) (g1 : 1 ≤ g) (ν0 : 0 ≤ ν) (hΓ : 25000 / c ^ 2 ≤ Γ) :
    Fits (.plain G) c 11 11 ∅ (S1 ∪ S2) ((ν + Γ * g) ^ 2 + π - 7 / 100 * (Γ * g) * (ν + Γ * g)) := by
  have c20 : 0 < c ^ 2 := by positivity
  have Γ0 : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  have γ0 : 0 < Γ * g := by positivity
  rw [div_le_iff₀ c20] at hΓ
  obtain ⟨w, hw⟩ : ∃ w, w = ν + Γ * g := ⟨_, rfl⟩
  have wg : Γ * g ≤ w := by linarith
  have w0 : 0 < w := by linarith
  rw [← hw] at r6 r3 hp ⊢
  have wir : Wir (.plain G) c S1 S2 A1 A2 g w (1 / 100 * (Γ * g) * w) := by
    refine ⟨dis, cr, w0, r6, ?_, ?_, ?_⟩
    · have : 0 ≤ Γ * g * w := by positivity
      nlinarith
    · have k1 : 20000 * g ≤ c ^ 2 * (Γ * g) := by nlinarith
      have k2 : c ^ 2 * (Γ * g) ≤ c ^ 2 * w := by gcongr
      linarith
    · have k1 : 200 / c * g ≤ 1 / 100 * (Γ * g) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc]
        have : c ^ 2 ≤ 1 / 100 * c := by nlinarith
        have : Γ * c ^ 2 ≤ Γ * (1 / 100 * c) := by gcongr
        nlinarith
      gcongr
  exact (halve hc hc' (t := 11) (t' := 11) (m := 1 / 9) (by simp) F1 F2 r4 r5 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) wir).up (by linarith)

/-- **A bag without a heavy rectangle.** Some slack is left. -/
theorem split_bag {c Γ lam M c5 L ζ U : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 100) {B : Finset Itm} (h : Bag P L ζ U B) (hB : B.Nonempty) (hL : 1 ≤ L) (hΓ : 25000 / c ^ 2 ≤ Γ) (hl : 0 ≤ lam) (hM : 0 ≤ M)
    (hp : lam * M * bP P c5 L B ≤ (lam * √(bN P B) + Γ * bG P B) ^ 2 / 100)
    (IH : ∀ B' ⊆ B, B' ≠ B → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B')) (hh : ∀ S ∈ B, lam ^ 2 * S.sz P + Γ ^ 2 * bG P B * (P.X S.cells + 1) ≤ 3 / 4 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2)) :
    Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ lam M c5 L B - 7 / 100 * (Γ * bG P B) * (lam * √(bN P B) + Γ * bG P B)) := by
  have c20 : 0 < c ^ 2 := by positivity
  have Γ0 : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  have G1 : 1 ≤ bG P B := le_trans (by exact_mod_cast hB.card_pos) (bG_card (P := P) B)
  have N0 := bN_nonneg (P := P) B
  have γ0 : 0 < Γ * bG P B := by positivity
  obtain ⟨B1, h1, h2, h3⟩ := even B (μ := fun S => lam ^ 2 * S.sz P + Γ ^ 2 * bG P B * (P.X S.cells + 1)) (fun S _ => by have := S.sz_nonneg (P := P); positivity) (t := lam ^ 2 * bN P B + (Γ * bG P B) ^ 2) (by positivity)
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; unfold bN bG; ring) hh
  obtain ⟨B2, hB2⟩ : ∃ B2, B2 = B \ B1 := ⟨_, rfl⟩
  have hd : Disjoint B1 B2 := by rw [hB2]; exact Finset.disjoint_sdiff
  have hu : B1 ∪ B2 = B := by rw [hB2]; exact Finset.union_sdiff_of_subset h1
  have eN : bN P B = bN P B1 + bN P B2 := by rw [← hu, bN_union hd]
  have eG : bG P B = bG P B1 + bG P B2 := by rw [← hu, bG_union hd]
  have eP : bP P c5 L B = bP P c5 L B1 + bP P c5 L B2 := by rw [← hu, bP_union hd]
  have m1 : ∑ S ∈ B1, (lam ^ 2 * S.sz P + Γ ^ 2 * bG P B * (P.X S.cells + 1)) = lam ^ 2 * bN P B1 + (Γ * bG P B) * (Γ * bG P B1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; unfold bN bG; ring
  rw [m1] at h2 h3
  have N1 := bN_nonneg (P := P) B1
  have N2 := bN_nonneg (P := P) B2
  have g1 := bG_nonneg (P := P) B1
  have g2 := bG_nonneg (P := P) B2
  have sqν : ∀ x : ℝ, 0 ≤ x → (lam * √x) ^ 2 = lam ^ 2 * x := fun x hx => by rw [mul_pow, Real.sq_sqrt hx]
  have hsub2 : B2 ⊆ B := by rw [hB2]; exact Finset.sdiff_subset
  have p1 := bP_nonneg (P := P) (c5 := c5) hL (h.sub h1)
  have p2 := bP_nonneg (P := P) (c5 := c5) hL (h.sub hsub2)
  obtain ⟨A1, A2, r1, r2, r3, r4, r5, r6⟩ := sizes (ν := lam * √(bN P B)) (ν1 := lam * √(bN P B1)) (ν2 := lam * √(bN P B2)) (γ := Γ * bG P B) (γ1 := Γ * bG P B1) (γ2 := Γ * bG P B2) (π1 := lam * M * bP P c5 L B1) (π2 := lam * M * bP P c5 L B2)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by rw [sqν _ N0, sqν _ N1, sqν _ N2, eN]; ring) (by rw [eG]; ring)
    (by rw [sqν _ N0, sqν _ N1]; linarith) (by rw [sqν _ N0, sqν _ N2]; rw [eN, eG] at h3 ⊢; nlinarith) (by rw [← mul_add, ← eP]; exact hp)
  have ne1 : B1 ≠ B := by
    rintro rfl
    have : lam ^ 2 * bN P B1 + Γ * bG P B1 * (Γ * bG P B1) = lam ^ 2 * bN P B1 + (Γ * bG P B1) ^ 2 := by ring
    rw [this] at h3
    have : 0 < lam ^ 2 * bN P B1 + (Γ * bG P B1) ^ 2 := by positivity
    linarith
  have ne2 : B2 ≠ B := by
    intro e
    have : B1 = ∅ := by
      rw [e] at hd
      exact Finset.subset_empty.1 fun x hx => absurd (h1 hx) (Finset.disjoint_left.1 hd hx)
    rw [this] at h2
    simp only [bN, bG, Finset.sum_empty, mul_zero, add_zero] at h2
    have : 0 < lam ^ 2 * bN P B + (Γ * bG P B) ^ 2 := by positivity
    unfold bN bG at this
    linarith
  have F1 := (IH B1 h1 ne1).up r1
  have F2 := (IH B2 hsub2 ne2).up r2
  have hneed : need P Γ lam M c5 L B = (lam * √(bN P B) + Γ * bG P B) ^ 2 + (lam * M * bP P c5 L B1 + lam * M * bP P c5 L B2) := by unfold need; rw [eP]; ring
  have cr : ((cut (.plain G) (bnd P B1)).card : ℝ) + (cut (.plain G) (bnd P B2)).card + 1 ≤ bG P B := by
    have q1 := cut_bag (P := P) B1
    have q2 := cut_bag (P := P) B2
    have q3 : (1 : ℝ) ≤ B1.card + B2.card := by
      have : B1.card + B2.card = B.card := by rw [← Finset.card_union_of_disjoint hd, hu]
      have := hB.card_pos
      exact_mod_cast (show 1 ≤ B1.card + B2.card by omega)
    rw [eG]; linarith
  have dis : Disjoint (bnd P B1) (bnd P B2) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨S, hS, h4⟩ := Finset.mem_biUnion.1 (mem_nd.1 hu)
    obtain ⟨S', hS', h5⟩ := Finset.mem_biUnion.1 (mem_nd.1 hu')
    by_cases e : S = S'
    · subst e; exact Finset.disjoint_left.1 hd hS hS'
    · exact Finset.disjoint_left.1 (h.dj S (h1 hS) S' (hsub2 hS') e) h4 h5
  have hbn : bnd P B = bnd P B1 ∪ bnd P B2 := by rw [← hu, bnd_union]
  rw [hneed, hbn]
  rw [← mul_add, ← eP] at r3 ⊢
  have ν0 : 0 ≤ lam * √(bN P B) := by positivity
  exact halve_num hc hc' dis F1 F2 r4 r5 r6 r3 hp cr G1 ν0 hΓ

end PlanarLayout
