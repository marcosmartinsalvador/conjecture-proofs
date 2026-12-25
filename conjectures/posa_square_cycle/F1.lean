import conjectures.posa_square_cycle.F1d

/-!
**Two disjoint heavy edges**: for `k ≥ 10` and `c ≥ 17`, two disjoint edges of `H` with at least
`c + 2` edges each to the cycle have exactly `c + 2`, and their intervals all meet in one place.
-/

namespace Posa

open Finset Classical

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}
  {x y x' y' z z' : V}

theorem top_no (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 17 ≤ c) (p : Top G k u c f H x y x' y') :
    sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 2 ≤ 2 * u := by
  have main : ∀ {x y x' y' : V}, Top G k u c f H x y x' y' → sur G k u c f y ≤ sur G k u c f x →
      sur G k u c f y' ≤ sur G k u c f x' → sur G k u c f x' ≤ sur G k u c f x →
      sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 2 ≤ 2 * u := by
    intro x y x' y' p o1 o2 o3
    by_contra hcon
    by_cases hc' : c ≤ 32
    · exact h.top_small hk hc hc' p o1 o2 o3 (by omega)
    · exact h.top_big (by omega) p o1 o2 (by omega)
  have main2 : ∀ {x y x' y' : V}, Top G k u c f H x y x' y' → sur G k u c f y ≤ sur G k u c f x →
      sur G k u c f y' ≤ sur G k u c f x' →
      sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 2 ≤ 2 * u := by
    intro x y x' y' p o1 o2
    rcases le_total (sur G k u c f x') (sur G k u c f x) with o3 | o3
    · exact main p o1 o2 o3
    · have := main p.symm o2 o1 o3; omega
  have p2 := p.symm.flip.symm
  rcases le_total (sur G k u c f y) (sur G k u c f x) with o1 | o1 <;>
    rcases le_total (sur G k u c f y') (sur G k u c f x') with o2 | o2
  · exact main2 p o1 o2
  · have := main2 p2 o1 o2; omega
  · have := main2 p.flip o1 o2; omega
  · have := main2 p2.flip o1 o2; omega

theorem pair_le (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 17 ≤ c) (p : Pair G k u c f H x y x' y') :
    sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 2 ≤ 2 * u := by
  obtain ⟨a, b, a', b', t⟩ := Top.exists_top p
  have := t.top _ _ _ _ p
  have := h.top_no hk hc t
  omega

/-- both ends of `xy` see place `o + 1`, one end sees the place before, one the place after -/
def Meet (G : SimpleGraph V) (f : ℕ → V) (x y : V) (o : ℕ) : Prop :=
  G.Adj x (f (o + 1)) ∧ G.Adj y (f (o + 1)) ∧ (G.Adj x (f o) ∨ G.Adj y (f o)) ∧
    (G.Adj x (f (o + 2)) ∨ G.Adj y (f (o + 2)))

omit [Fintype V] in
theorem Meet.flip {o : ℕ} (h : Meet G f x y o) : Meet G f y x o :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

omit [Fintype V] in
theorem meet_of {r : ℕ} {a b : ℕ → ℕ} (i : Iv (row G f x) (row G f y) c r a b) {j v : ℕ}
    (h1 : b j = v) (h2 : a (j + 1) = v) : 1 ≤ v ∧ Meet G f x y (v - 1) := by
  have l1 := i.lt j
  have l2 := i.lt (j + 1)
  have hv : 1 ≤ v := by omega
  have ex : ∀ t, row G f x t + row G f y t = 1 → G.Adj x (f t) ∨ G.Adj y (f t) := by
    intro t ht
    by_cases h : row G f x t = 1
    · exact Or.inl (row_one.1 h)
    · exact Or.inr (row_one.1 (by omega))
  refine ⟨hv, ?_⟩
  unfold Meet
  rw [show v - 1 + 1 = v by omega, show v - 1 + 2 = v + 1 by omega]
  refine ⟨row_one.1 (h1 ▸ (i.vb j).1), row_one.1 (h1 ▸ (i.vb j).2), ?_, ?_⟩
  · by_cases h3 : a j = v - 1
    · exact Or.inl (row_one.1 (h3 ▸ (i.va j).1))
    · exact ex _ (i.mid j (v - 1) (by omega) (by omega))
  · by_cases h3 : b (j + 1) = v + 1
    · exact Or.inl (row_one.1 (h3 ▸ (i.vb (j + 1)).1))
    · exact ex _ (i.mid (j + 1) (v + 1) (by omega) (by omega))

theorem pair_place (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 17 ≤ c) (p : Pair G k u c f H x y x' y')
    (o1 : sur G k u c f y ≤ sur G k u c f x) (o2 : sur G k u c f y' ≤ sur G k u c f x') :
    ∃ o, Meet G f x y o ∧ Meet G f x' y' o := by
  have hH := h.cardH
  have hu := h.upos
  have hcu := h.cu
  have gap := h.two_u
  have hs := h.pair_le hk hc p
  have e1 := p.e1
  have e2 := p.e2
  have t : Top G k u c f H x y x' y' := ⟨p, fun a b a' b' q => by have := h.pair_le hk hc q; omega⟩
  have d8 := h.dens8 t (fun v _ _ _ h3 => by omega) (fun v _ _ _ h3 => by omega)
  obtain ⟨z, hz, z', hz', z1, z2, z1', z2', hzz, xz, yz, xz', yz'⟩ := h.exists_zz hk p
  have l1 := t.le_y hz z1 z2 xz.symm yz.symm
  have l2 := t.symm.le_y hz' z1' z2' xz'.symm yz'.symm
  obtain ⟨e, he, he6, hl⟩ := h.zz8 p o1 o2 d8 hz hz' z1 z2 z1' z2' hzz xz yz xz' yz' rfl rfl
    (by omega) (by omega)
  obtain ⟨L, hL, hLc, hl'⟩ : ∃ L, c < 2 * L + 2 ∧ L < c ∧ Linked G f L x y x' y' := by
    by_cases hec : e < c
    · exact ⟨e, by omega, hec, hl⟩
    · exact ⟨c - 1, by omega, by omega, hl.mono (by omega)⟩
  have d1 := h.sur_eq p.hx
  have d2 := h.sur_eq p.hy
  have d3 := h.sur_eq p.hx'
  have d4 := h.sur_eq p.hy'
  obtain ⟨a, b, a', b', i1, i2, tw⟩ := linked_two h.opt hl' hLc (h.out p.hx) (h.out p.hy)
    (h.out p.hx') (h.out p.hy') (r := 2) (r' := 2) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨j, l, g1, g2, g3⟩ := tw.main22 hL
  exact ⟨b l - 1, (meet_of i1 rfl g3).2, (meet_of i2 g1 g2).2⟩

/-- **Lemma on two heavy edges.** -/
theorem two_heavy (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 17 ≤ c) (hx : x ∈ H) (hy : y ∈ H)
    (hx' : x' ∈ H) (hy' : y' ∈ H) (xy : G.Adj x y) (xy' : G.Adj x' y') (hxx : x ≠ x') (hxy : x ≠ y')
    (hyx : y ≠ x') (hyy : y ≠ y') (h1 : c + 2 ≤ deg G c f x + deg G c f y)
    (h2 : c + 2 ≤ deg G c f x' + deg G c f y') :
    deg G c f x + deg G c f y = c + 2 ∧ deg G c f x' + deg G c f y' = c + 2 ∧
      ∃ o, Meet G f x y o ∧ Meet G f x' y' o := by
  have hcu := h.cu
  have d1 := h.sur_eq hx
  have d2 := h.sur_eq hy
  have d3 := h.sur_eq hx'
  have d4 := h.sur_eq hy'
  have p : Pair G k u c f H x y x' y' :=
    ⟨hx, hy, hx', hy', xy, xy', by simp [xy.ne, xy'.ne, hxx, hxy, hyx, hyy], by omega, by omega⟩
  have hs := h.pair_le hk hc p
  have e1 := p.e1
  have e2 := p.e2
  refine ⟨by omega, by omega, ?_⟩
  rcases le_total (sur G k u c f y) (sur G k u c f x) with o1 | o1 <;>
    rcases le_total (sur G k u c f y') (sur G k u c f x') with o2 | o2
  · exact h.pair_place hk hc p o1 o2
  · obtain ⟨o, g1, g2⟩ := h.pair_place hk hc p.symm.flip.symm o1 o2; exact ⟨o, g1, g2.flip⟩
  · obtain ⟨o, g1, g2⟩ := h.pair_place hk hc p.flip o1 o2; exact ⟨o, g1.flip, g2⟩
  · obtain ⟨o, g1, g2⟩ := h.pair_place hk hc p.symm.flip.symm.flip o1 o2; exact ⟨o, g1.flip, g2.flip⟩

end Side

end Posa
