import conjectures.planar_layout_area.Tld

/-! Nodes of the tiled rectangle; the weight `1 / height` of a tile; how many wires cross a grid segment. -/

noncomputable section

namespace PlanarLayout

open Classical Finset

variable {X : Type*} [Fintype X] {S : Gem X} {h : X → ℤ} {F : Fin 3 → X → ℤ} {bat : X → Prop}

namespace Gem

/-- the columns of a node -/
def nod (F : Fin 3 → X → ℤ) (x : X) (i : ℤ) : Prop := ∃ k, col F k x i

/-- three numbers: each point between them lies in an ascending and in a descending gap -/
theorem gaps {s : ℤ} {f : Fin 3 → ℤ} {i : ℤ} (hs : s = 1 ∨ s = -1) (h0 : f 0 ≠ f 1) (h1 : f 1 ≠ f 2) (h2 : f 0 ≠ f 2) (hi : ∃ k, min (f (k + 1)) (f (k + 2)) ≤ i ∧ i < max (f (k + 1)) (f (k + 2))) :
    ∃ k, s * (f (k + 2) - f (k + 1)) < 0 ∧ min (f (k + 1)) (f (k + 2)) ≤ i ∧ i < max (f (k + 1)) (f (k + 2)) := by
  by_contra hcon
  push_neg at hcon
  have a0 := hcon 0
  have a1 := hcon 1
  have a2 := hcon 2
  obtain ⟨k, hk⟩ := hi
  change s * (f 2 - f 1) < 0 → min (f 1) (f 2) ≤ i → max (f 1) (f 2) ≤ i at a0
  change s * (f 0 - f 2) < 0 → min (f 2) (f 0) ≤ i → max (f 2) (f 0) ≤ i at a1
  change s * (f 1 - f 0) < 0 → min (f 0) (f 1) ≤ i → max (f 0) (f 1) ≤ i at a2
  have hk' : (min (f 1) (f 2) ≤ i ∧ i < max (f 1) (f 2)) ∨ (min (f 2) (f 0) ≤ i ∧ i < max (f 2) (f 0)) ∨ (min (f 0) (f 1) ≤ i ∧ i < max (f 0) (f 1)) := by
    fin_cases k
    exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)]
  rcases hs with rfl | rfl <;> omega

omit [Fintype X] in
theorem Tld.nz (T : S.Tld h F bat) (k : Fin 3) (x : X) : F (k + 1) x ≠ F (k + 2) x := by
  intro e
  by_cases hb : k = 2 ∧ bat x
  · obtain ⟨rfl, hx⟩ := hb
    have := T.rev x hx
    rw [e, sub_self] at this; simp at this
  · have := T.live k x hb
    rw [e, sub_self] at this; simp at this

omit [Fintype X] in
/-- above a node there is a tile, unless the node is the top of a battery -/
theorem Tld.upw (T : S.Tld h F bat) {x : X} {i : ℤ} (hi : nod F x i) : (∃ k, ¬(k = 2 ∧ bat x) ∧ h x < h (S.m k x) ∧ col F k x i) ∨ (bat x ∧ h (S.m 2 x) < h x ∧ col F 2 x i) := by
  obtain ⟨k, k1, k2⟩ := gaps (f := fun j => F j x) (S.s1 x) (T.nz 2 x) (T.nz 0 x) (T.nz 1 x).symm hi
  by_cases hb : k = 2 ∧ bat x
  · obtain ⟨rfl, hx⟩ := hb
    right
    refine ⟨hx, ?_, k2⟩
    have := pos_of_mul_neg_right (T.rev x hx) k1.le
    omega
  · left
    refine ⟨k, hb, ?_, k2⟩
    have := neg_of_mul_pos_right (T.live k x hb) k1.le
    omega

omit [Fintype X] in
/-- below a node there is a tile, unless the node is the bottom of a battery -/
theorem Tld.dnw (T : S.Tld h F bat) {x : X} {i : ℤ} (hi : nod F x i) : (∃ k, ¬(k = 2 ∧ bat x) ∧ h (S.m k x) < h x ∧ col F k x i) ∨ (bat x ∧ h x < h (S.m 2 x) ∧ col F 2 x i) := by
  obtain ⟨k, k1, k2⟩ := gaps (s := - S.sg x) (f := fun j => F j x) (by rcases S.s1 x with h | h <;> rw [h] <;> simp) (T.nz 2 x) (T.nz 0 x) (T.nz 1 x).symm hi
  have k1 : 0 < S.sg x * (F (k + 2) x - F (k + 1) x) := by linarith
  by_cases hb : k = 2 ∧ bat x
  · obtain ⟨rfl, hx⟩ := hb
    right
    refine ⟨hx, ?_, k2⟩
    have := neg_of_mul_neg_right (T.rev x hx) k1.le
    omega
  · left
    refine ⟨k, hb, ?_, k2⟩
    have := pos_of_mul_pos_right (T.live k x hb) k1.le
    omega

/-- **Two nodes of the same height have no column in common.** -/
theorem Tld.node_inj (T : S.Tld h F bat) {x y : X} {i : ℤ} (e : h x = h y) (hx : nod F x i) (hy : nod F y i) : x = y := by
  have key : ∀ {x y : X}, h x = h y → nod F x i → nod F y i → (bat x ∧ h (S.m 2 x) < h x ∧ col F 2 x i) → x = y := by
    intro x y e hx hy hb
    rcases T.dnw hx with ⟨k, k1, k2, k3⟩ | h1
    · rcases T.dnw hy with ⟨l, l1, l2, l3⟩ | h2
      · have t1 : tl S h F (k, x) (i, h x - 1) := ⟨k3, by change min (h x) (h (S.m k x)) ≤ h x - 1 ∧ h x - 1 < max (h x) (h (S.m k x)); omega⟩
        have t2 : tl S h F (l, y) (i, h x - 1) := ⟨l3, by change min (h y) (h (S.m l y)) ≤ h x - 1 ∧ h x - 1 < max (h y) (h (S.m l y)); omega⟩
        obtain ⟨-, h3 | h3⟩ := T.uniq k1 l1 t1 t2
        · exact h3.symm
        · rw [h3] at e; omega
      · rcases T.uq x y i hb.1 h2.1 hb.2.2 h2.2.2 with h3 | h3
        · exact h3.symm
        · rw [h3] at e; omega
    · omega
  rcases T.upw hx with ⟨k, k1, k2, k3⟩ | h1
  · rcases T.upw hy with ⟨l, l1, l2, l3⟩ | h2
    · have t1 : tl S h F (k, x) (i, h x) := ⟨k3, by change min (h x) (h (S.m k x)) ≤ h x ∧ h x < max (h x) (h (S.m k x)); omega⟩
      have t2 : tl S h F (l, y) (i, h x) := ⟨l3, by change min (h y) (h (S.m l y)) ≤ h x ∧ h x < max (h y) (h (S.m l y)); omega⟩
      obtain ⟨-, h3 | h3⟩ := T.uniq k1 l1 t1 t2
      · exact h3.symm
      · rw [h3] at e; omega
    · exact (key e.symm hy hx h2).symm
  · exact key e hx hy h1

/-- the tiles, each once: edges seen from their lower end -/
def ups (S : Gem X) (h : X → ℤ) (bat : X → Prop) : Finset (Fin 3 × X) := Finset.univ.filter fun e => ¬(e.1 = 2 ∧ bat e.2) ∧ h e.2 < h (S.m e.1 e.2)
/-- height of a tile -/
def hh (S : Gem X) (h : X → ℤ) (e : Fin 3 × X) : ℝ := h (S.m e.1 e.2) - h e.2
/-- the weight -/
def wt (S : Gem X) (h : X → ℤ) (F : Fin 3 → X → ℤ) (bat : X → Prop) (z : ℤ × ℤ) : ℝ := ∑ e ∈ ups S h bat, if tl S h F e z then 1 / hh S h e else 0

theorem mem_ups {e : Fin 3 × X} : e ∈ ups S h bat ↔ ¬(e.1 = 2 ∧ bat e.2) ∧ h e.2 < h (S.m e.1 e.2) := by simp [ups]

theorem hh_ge {e : Fin 3 × X} (he : e ∈ ups S h bat) : 1 ≤ hh S h e := by
  have := (mem_ups.1 he).2
  have h1 : (h e.2 : ℝ) + 1 ≤ h (S.m e.1 e.2) := by exact_mod_cast this
  unfold hh; linarith

theorem Tld.ups_uniq (T : S.Tld h F bat) {e e' : Fin 3 × X} {z : ℤ × ℤ} (he : e ∈ ups S h bat) (he' : e' ∈ ups S h bat) (h1 : tl S h F e z) (h2 : tl S h F e' z) : e' = e := by
  obtain ⟨a1, a2⟩ := mem_ups.1 he
  obtain ⟨b1, b2⟩ := mem_ups.1 he'
  obtain ⟨k, x⟩ := e
  obtain ⟨k', x'⟩ := e'
  obtain ⟨hk, hx⟩ := T.uniq a1 b1 h1 h2
  simp only at hk hx a2 b2
  subst hk
  rcases hx with rfl | rfl
  · rfl
  · rw [S.mm] at b2; omega

theorem wt_nonneg (z : ℤ × ℤ) : 0 ≤ wt S h F bat z := Finset.sum_nonneg fun e he => by
  have := hh_ge he
  split_ifs
  · positivity
  · exact le_rfl

theorem Tld.wt_val (T : S.Tld h F bat) (z : ℤ × ℤ) : wt S h F bat z = 0 ∨ ∃ e ∈ ups S h bat, tl S h F e z ∧ wt S h F bat z = 1 / hh S h e := by
  by_cases hz : ∃ e ∈ ups S h bat, tl S h F e z
  · obtain ⟨e, he, h1⟩ := hz
    right
    refine ⟨e, he, h1, ?_⟩
    unfold wt
    rw [Finset.sum_eq_single_of_mem e he, if_pos h1]
    intro e' he' hne
    rw [if_neg fun h2 => hne (T.ups_uniq he he' h1 h2)]
  · left
    push_neg at hz
    exact Finset.sum_eq_zero fun e he => if_neg (hz e he)

theorem Tld.wt_le (T : S.Tld h F bat) (z : ℤ × ℤ) : wt S h F bat z ≤ 1 := by
  rcases T.wt_val z with h1 | ⟨e, he, -, h1⟩
  · rw [h1]; norm_num
  · rw [h1]; have := hh_ge he
    rw [div_le_one (by linarith)]; exact this

/-- tiles against the weight along a set of cells -/
theorem line_ge {V : Finset (Fin 3 × X)} (hV : V ⊆ ups S h bat) (Z : Finset (ℤ × ℤ)) {θ : ℝ} (hθ : ∀ e ∈ V, θ * hh S h e ≤ ((Z.filter fun z => tl S h F e z).card : ℝ)) : θ * V.card ≤ ∑ z ∈ Z, wt S h F bat z := by
  unfold wt
  rw [Finset.sum_comm]
  have h1 : ∀ e, ∑ z ∈ Z, (if tl S h F e z then 1 / hh S h e else 0) = ((Z.filter fun z => tl S h F e z).card : ℝ) * (1 / hh S h e) := by
    intro e
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [h1]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hV fun e he _ => ?_)
  · rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he => ?_
    have := hh_ge (hV he)
    rw [mul_one_div, le_div_iff₀ (by linarith)]
    exact hθ e he
  · have := hh_ge he
    positivity

/-- **The squares of the weight.** -/
theorem Tld.wt_sq (T : S.Tld h F bat) (hr : ∀ k x, ¬(k = 2 ∧ bat x) → |F (k + 2) x - F (k + 1) x| ≤ 2 * |h x - h (S.m k x)|) (Z : Finset (ℤ × ℤ)) : ∑ z ∈ Z, wt S h F bat z ^ 2 ≤ 6 * Fintype.card X := by
  have h1 : ∀ z, wt S h F bat z ^ 2 ≤ ∑ e ∈ ups S h bat, if tl S h F e z then 1 / hh S h e ^ 2 else 0 := by
    intro z
    have p : ∀ e ∈ ups S h bat, 0 ≤ (if tl S h F e z then 1 / hh S h e ^ 2 else 0 : ℝ) := fun e _ => by split_ifs <;> positivity
    rcases T.wt_val z with h1 | ⟨e, he, h2, h1⟩
    · rw [h1, zero_pow two_ne_zero]; exact Finset.sum_nonneg p
    · rw [h1]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum p he)
      rw [if_pos h2, one_div_pow]
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ ups S h bat, ∑ z ∈ Z, (if tl S h F e z then 1 / hh S h e ^ 2 else 0) ≤ 2 := by
    intro e he
    have h3 := hh_ge he
    obtain ⟨a1, a2⟩ := mem_ups.1 he
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ (by positivity)]
    have h4 : (Z.filter fun z => tl S h F e z) ⊆ Finset.Ico (min (F (e.1 + 1) e.2) (F (e.1 + 2) e.2)) (max (F (e.1 + 1) e.2) (F (e.1 + 2) e.2)) ×ˢ Finset.Ico (h e.2) (h (S.m e.1 e.2)) := by
      intro z hz
      obtain ⟨-, ⟨b1, b2⟩, b3, b4⟩ := Finset.mem_filter.1 hz
      rw [min_eq_left a2.le] at b3
      rw [max_eq_right a2.le] at b4
      exact Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨b1, b2⟩, Finset.mem_Ico.2 ⟨b3, b4⟩⟩
    have h5 : ((Z.filter fun z => tl S h F e z).card : ℤ) ≤ 2 * (h (S.m e.1 e.2) - h e.2) * (h (S.m e.1 e.2) - h e.2) := by
      refine (Int.ofNat_le.2 (Finset.card_le_card h4)).trans ?_
      rw [Finset.card_product, Int.card_Ico, Int.card_Ico]
      push_cast
      have r := hr e.1 e.2 a1
      rw [abs_sub_comm (h e.2), abs_of_pos (by omega : 0 < h (S.m e.1 e.2) - h e.2), ← max_sub_min_eq_abs] at r
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      refine mul_le_mul_of_nonneg_right ?_ (by omega)
      exact r
    have h6 : ((Z.filter fun z => tl S h F e z).card : ℝ) ≤ 2 * (h (S.m e.1 e.2) - h e.2) * (h (S.m e.1 e.2) - h e.2) := by exact_mod_cast h5
    unfold hh; linarith
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : (ups S h bat).card ≤ 3 * Fintype.card X := (Finset.card_le_univ _).trans (by rw [Fintype.card_prod, Fintype.card_fin])
  have : ((ups S h bat).card : ℝ) ≤ 3 * Fintype.card X := by exact_mod_cast h3
  linarith

end Gem

end PlanarLayout
