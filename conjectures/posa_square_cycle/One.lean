import conjectures.posa_square_cycle.Ex

/-! The case `u = 1`: a square cycle on `2k` points. The rest is complete, all edges are exact. -/

namespace Posa

open Finset Classical

namespace Sys

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {S : ℕ → Finset V} {N : ℕ → Prop}
  {d : V → ℕ} {c k L : ℕ}

theorem case_one (h : Sys G H S N d c k 1 L) : False := by
  have h0 := h.hc0; have hH := h.hH; have hk := h.hk; have hc := h.hc
  -- another edge
  have ex : ∀ Q : Finset V, #Q ≤ 6 → ∃ a ∈ H, ∃ b ∈ H, G.Adj a b ∧ a ∉ Q ∧ b ∉ Q := by
    intro Q hQ
    obtain ⟨a, ha, na⟩ := exists_mem_notMem_of_card_lt_card (show #Q < #H by omega)
    obtain ⟨b, hb, gb, nb⟩ := h.nbr ha Q hQ
    exact ⟨a, ha, b, hb, gb, na, nb⟩
  have deg : ∀ x ∈ H, k + 1 ≤ d x := fun x hx => by
    have := h.deg x hx; have := card_pos.2 ⟨x, self_non (G := G) hx⟩
    omega
  have one : ∀ x ∈ H, #(nonN G H x) = 1 := by
    intro x hx
    obtain ⟨y, hy, gy, -⟩ := h.nbr hx ∅ (by simp)
    obtain ⟨a, ha, b, hb, gab, na, nb⟩ := ex {x, y} (card_le_two.trans (by omega))
    simp only [mem_insert, mem_singleton, not_or] at na nb
    have := deg x hx; have := deg y hy; have := deg a ha; have := deg b hb
    have := (h.f1 x hx y hy a ha b hb gy gab ⟨Ne.symm na.1, Ne.symm nb.1, Ne.symm na.2, Ne.symm nb.2⟩
      (by omega) (by omega)).1
    have := h.deg x hx; have := card_pos.2 ⟨x, self_non (G := G) hx⟩
    omega
  obtain ⟨x0, hx0, y0, hy0, g0, -, -⟩ := ex ∅ (by simp)
  obtain ⟨x1, hx1, y1, hy1, g1, n1, n2⟩ := ex {x0, y0} (card_le_two.trans (by omega))
  simp only [mem_insert, mem_singleton, not_or] at n1 n2
  have big : ∀ x ∈ H, ∀ y ∈ H, c + 2 ≤ d x + d y := fun x hx y hy => by
    have := deg x hx; have := deg y hy; omega
  have ap : Apart x0 y0 x1 y1 := ⟨Ne.symm n1.1, Ne.symm n2.1, Ne.symm n1.2, Ne.symm n2.2⟩
  obtain ⟨-, -, o, o1, o2⟩ := h.f1 x0 hx0 y0 hy0 x1 hx1 y1 hy1 g0 g1 ap (big _ hx0 _ hy0)
    (big _ hx1 _ hy1)
  have hub : Hub G H S 1 o := by
    intro p hp q hq _
    obtain ⟨a, ha, b, hb, gab, na, nb⟩ := ex ({p, q, x0} ∪ {y0})
      ((card_union_le _ _).trans (by rw [card_singleton]; have := card_le_three (a := p) (b := q) (c := x0); omega))
    simp only [mem_union, mem_insert, mem_singleton, not_or] at na nb
    exact ⟨a, ha, b, hb, gab, (one a ha).le, (one b hb).le,
      h.at_same hx0 hy0 hx1 hy1 ha hb g0 g1 gab ap (one _ hx0).le (one _ hy0).le (one _ hx1).le
        (one _ hy1).le o2 ⟨Ne.symm na.1.2.2, Ne.symm nb.1.2.2, Ne.symm na.2, Ne.symm nb.2⟩
        (big _ hx0 _ hy0) (big _ ha _ hb), na.1.1, na.1.2.1, nb.1.1, nb.1.2.1⟩
  have non1 : ∀ x ∈ H, nonN G H x = {x} := fun x hx => by
    obtain ⟨a, ha⟩ := card_eq_one.1 (one x hx)
    have := self_non (G := G) hx
    rw [ha, mem_singleton] at this
    rw [ha, this]
  set D : V → Finset ℕ := fun x => {t ∈ range c | S t = {x} ∧ S (t + 1) = {x}} with hD
  set E : Finset ℕ := {o % c, (o + 1) % c} with hE
  have cE : #E ≤ 2 := card_le_two
  have p1 : ∀ x ∈ H, pr S c x ⊆ D x ∪ E := by
    intro x hx t ht
    rw [pr, mem_filter] at ht
    by_contra hh
    simp only [hD, hE, mem_union, mem_filter, mem_insert, mem_singleton, not_or] at hh
    have ht' := Nat.mod_eq_of_lt (mem_range.1 ht.1)
    have := h.hub_pair hub (one x hx).le ht.2.1 ht.2.2 (by rw [ht']; exact hh.2.1)
      (by rw [ht']; exact hh.2.2)
    rw [non1 x hx] at this
    exact hh.1 ⟨ht.1, this⟩
  have p2 : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → #(D y) + #(D z) ≤ #(zz S c x) := by
    intro x y z hxy hxz hyz
    rw [← card_union_of_disjoint]
    · refine card_le_card fun t ht => ?_
      simp only [hD, mem_union, mem_filter] at ht
      rw [zz, mem_filter]
      rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h2, h3] <;> simp [h1, hxy, hxz]
    · rw [disjoint_left]
      intro t h1 h2
      simp only [hD, mem_filter] at h1 h2
      exact hyz (singleton_injective (h1.2.1.symm.trans h2.2.1))
  have p3 : ∀ x ∈ H, 2 + #(zz S c x) ≤ #(pr S c x) := fun x hx => by
    have := h.pairs hx
    rw [one x hx] at this
    omega
  have p4 : ∀ x ∈ H, #(pr S c x) ≤ #(D x) + 2 := fun x hx =>
    (card_le_card (p1 x hx)).trans ((card_union_le _ _).trans (by omega))
  have p5 : ∀ z ∈ H, #(D z) = 0 := by
    intro z hz
    obtain ⟨a, ha, b, hb, gab, na, nb⟩ := ex {z} (by simp)
    rw [mem_singleton] at na nb
    have gab := G.ne_of_adj gab
    have := p2 a b z gab na nb
    have := p2 b a z gab.symm nb na
    have := p3 a ha; have := p3 b hb; have := p4 a ha; have := p4 b hb
    omega
  refine h.not_all_at o fun v hv => ?_
  have e0 := card_eq_zero.1 (p5 v hv)
  have e1 := p1 v hv
  rw [e0, empty_union] at e1
  have := p3 v hv
  have e2 := eq_of_subset_of_card_le e1 (by omega)
  have m1 := h.mem_of_pr (o := o) (x := v) (by rw [e2]; simp [hE])
  have m2 := h.mem_of_pr (o := o + 1) (x := v) (by rw [e2]; simp [hE])
  exact ⟨m1.1, m1.2, m2.2⟩

end Sys

end Posa
