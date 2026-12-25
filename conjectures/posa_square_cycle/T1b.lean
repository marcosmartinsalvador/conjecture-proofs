import conjectures.posa_square_cycle.T1

namespace Posa

open Finset Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k c : ℕ} {f : ℕ → V} {H : Finset V}

omit [Fintype V] in
theorem mu_sum {S : Finset V} {P : ℕ → V} {n : ℕ} (h3 : ∀ i j, i < j → j < n → P i ≠ P j)
    (hS : ∀ v, v ∈ S ↔ ∃ i < n, P i = v) {x : V} (hx : x ∉ S) :
    ∑ i ∈ Ico 0 n, (if G.Adj x (P i) then 0 else 1) = mu G S x := by
  have h1 : S = (range n).image P := by
    ext v; rw [hS]; simp
  have hinj : Set.InjOn P (range n : Finset ℕ) := by
    intro s hs t ht hst
    simp only [coe_range, Set.mem_Iio] at hs ht
    rcases lt_trichotomy s t with h | h | h
    · exact absurd hst (h3 s t h (by omega))
    · exact h
    · exact absurd hst.symm (h3 t s h (by omega))
  have h2 : mu G S x = #{y ∈ S | ¬ G.Adj x y} := by
    rw [mu]; congr 1
    refine filter_congr fun y hy => ?_
    have : y ≠ x := fun h => hx (h ▸ hy)
    tauto
  rw [h2, h1, filter_image, card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _))),
    card_filter, ← range_eq_Ico]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : G.Adj x (P i) <;> simp [h]

/-- **T1.** -/
theorem Ctx.t1 (h : Ctx G k c f H) {x y x' y' : V} {D : Finset V} (hx : x ∈ H) (hy : y ∈ H)
    (hx' : x' ∈ H) (hy' : y' ∈ H) (hD : D ⊆ H) (hxy : G.Adj x y) (hxy' : G.Adj x' y')
    (hcross : ¬ G.Adj x x') (n1 : x ≠ x') (n2 : x ≠ y') (n3 : y ≠ x') (n4 : y ≠ y')
    (d1 : x ∉ D) (d2 : y ∉ D) (d3 : x' ∉ D) (d4 : y' ∉ D)
    (hmiss : ∀ d ∈ D, ¬ G.Adj x d ∨ ¬ G.Adj y d ∨ ¬ G.Adj x' d ∨ ¬ G.Adj y' d)
    (hq : 6 + #D ≤ #H)
    (hcond : ∀ s ∈ H, s ∉ D → 3 * mu G H s + 6 + #D ≤ #H + 3 * mu G ({x, y, x', y'} ∪ D) s) :
    False := by
  set W : Finset V := {x, y, x', y'} with hW
  have hWc : #W = 4 := by
    rw [hW, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using hxy'.ne
    · simpa using ⟨n3, n4⟩
    · simpa using ⟨hxy.ne, n1, n2⟩
  have hWH : W ⊆ H := by
    intro v hv; simp only [hW, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hWD : Disjoint W D := by
    rw [disjoint_left]; intro v hv; simp only [hW, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hRH : W ∪ D ⊆ H := union_subset hWH hD
  have hRc : #(W ∪ D) = 4 + #D := by rw [card_union_of_disjoint hWD, hWc]
  set S := H \ (W ∪ D) with hS
  have hSc : #S + 4 + #D = #H := by
    have := card_sdiff_add_card_eq_card hRH
    rw [← hS] at this
    omega
  have hsplit : ∀ s, mu G H s = mu G S s + mu G (W ∪ D) s := by
    intro s; rw [← mu_union sdiff_disjoint, sdiff_union_of_subset hRH]
  have hS2 : ∀ s ∈ H, s ∉ D → 3 * mu G S s + 2 ≤ #S := by
    intro s hs hsD
    have h1 := hcond s hs hsD
    have h2 := hsplit s
    omega
  have hsm := h.small
  obtain ⟨l, l1, l2, l3⟩ := h.ih S (by omega) (by omega) (fun s hs => by
    rw [hS, mem_sdiff, mem_union] at hs
    exact hS2 s hs.1 (fun h => hs.2 (Or.inr h)))
  have hlen : l.length = #S := by
    rw [← List.toFinset_card_of_nodup l2]; congr 1; ext v; simp [l3]
  obtain ⟨P, p1, p2, p3, p4⟩ := sqP_fun l1 l2 (by intro h0; rw [h0] at hlen; simp at hlen; omega)
  rw [hlen] at p1 p2 p3 p4
  have p5 : ∀ v, v ∈ S ↔ ∃ i < #S, P i = v := fun v => by rw [← l3, p4]
  have hPS : ∀ i < #S, P i ∈ S := fun i hi => (p5 _).2 ⟨i, hi, rfl⟩
  have hWS : ∀ v ∈ W, v ∉ S := by
    intro v hv hv'; rw [hS, mem_sdiff] at hv'; exact hv'.2 (mem_union_left _ hv)
  have hWh : ∀ v ∈ W, 3 * mu G S v + 2 ≤ #S := fun v hv =>
    hS2 v (hWH hv) (disjoint_left.1 hWD hv)
  -- good places
  have good : ∀ p ∈ W, ∀ q ∈ W, ∃ i j, i + 1 < #S ∧ j + 1 < #S ∧ G.Adj p (P i) ∧ G.Adj q (P i) ∧
      G.Adj q (P (i + 1)) ∧ G.Adj p (P (j + 1)) ∧ G.Adj q (P (j + 1)) ∧ G.Adj q (P j) ∧
      i + #S ≤ mu G S p + 2 * mu G S q + j + 2 := by
    intro p hp q hq'
    have e1 := mu_sum (G := G) p3 p5 (hWS p hp)
    have e2 := mu_sum (G := G) p3 p5 (hWS q hq')
    have e3 := hWh p hp
    have e4 := hWh q hq'
    have hsum : ∑ i ∈ Ico 0 #S, ((if G.Adj p (P i) then 0 else 1) + 2 * (if G.Adj q (P i) then 0 else 1))
        = mu G S p + 2 * mu G S q := by rw [sum_add_distrib, ← mul_sum, e1, e2]
    obtain ⟨i, j, _, a2, a3, a4, a5, _, a7, a8, a9, a10, a11⟩ :=
      ends (fun i => if G.Adj p (P i) then 0 else 1) (fun i => if G.Adj q (P i) then 0 else 1)
        #S 0 #S (by omega) (by rw [hsum]; omega)
    rw [hsum] at a11
    simp only [ite_eq_left_iff, one_ne_zero, imp_false, not_not] at a3 a4 a5 a8 a9 a10
    exact ⟨i, j, a2, a7, a3, a4, a5, a8, a9, a10, by omega⟩
  set σ := mu G S x + mu G S y + mu G S x' + mu G S y' with hσ
  have hWo : ∀ v ∈ W, ∀ i < #S, P i ≠ v := fun v hv i hi he => hWS v hv (he ▸ hPS i hi)
  have hWf : ∀ v ∈ W, ∀ t, f t ≠ v := fun v hv => h.out (hWH hv)
  have hPf : ∀ i < #S, ∀ t, f t ≠ P i := fun i hi => h.out (mem_sdiff.1 (hPS i hi)).1
  have mx : x ∈ W := by simp [hW]
  have my : y ∈ W := by simp [hW]
  have mx' : x' ∈ W := by simp [hW]
  have my' : y' ∈ W := by simp [hW]
  have thr : ∀ p q p' q' : V, p ∈ W → q ∈ W → p' ∈ W → q' ∈ W → [p, q, q', p'].Nodup →
      G.Adj p q → G.Adj p' q' → mu G S p + mu G S q + mu G S p' + mu G S q' = σ →
      ∃ Q, Path G f p q q' p' Q ∧ max 6 (#S + 4 - σ) ≤ Q.length := by
    intro p q p' q' m1 m2 m3 m4 hn a1 a2 hs
    obtain ⟨i, j, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := good p m1 q m2
    obtain ⟨i', j', g1', g2', g3', g4', g5', g6', g7', g8', g9'⟩ := good p' m3 q' m4
    have w1 := hWh p m1
    have w2 := hWh q m2
    have w3 := hWh p' m3
    have w4 := hWh q' m4
    have hWl : ∀ v ∈ [p, q, q', p'], v ∈ W := by
      intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    rcases le_total (j + i) (j' + i') with hle | hle
    · obtain ⟨m, hm⟩ : ∃ m, j' = i + m := ⟨j' - i, by omega⟩
      subst hm
      obtain ⟨Q, hQ, hQl⟩ := path_through (f := f) p1 p2 p3 hn (fun v hv => hWo v (hWl v hv))
        (fun v hv => hWf v (hWl v hv)) hPf a1 a2 (i := i) (m := m) (by omega) g3 g4 g5 g6' g7' g8'
      exact ⟨Q, hQ, by omega⟩
    · obtain ⟨m, hm⟩ : ∃ m, j = i' + m := ⟨j - i', by omega⟩
      subst hm
      have hn' : [p', q', q, p].Nodup := by
        have := List.nodup_reverse.2 hn; simpa using this
      have hWl' : ∀ v ∈ [p', q', q, p], v ∈ W := by
        intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨Q, hQ, hQl⟩ := path_through (f := f) p1 p2 p3 hn' (fun v hv => hWo v (hWl' v hv))
        (fun v hv => hWf v (hWl' v hv)) hPf a2 a1 (i := i') (m := m) (by omega) g3' g4' g5' g6 g7 g8
      exact ⟨Q.reverse, hQ.symm, by simp only [List.length_reverse]; omega⟩
  have hl : Linked G f (max 6 (#S + 4 - σ)) x y x' y' := by
    intro p q p' q' h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact thr _ _ _ _ mx my mx' my' (by simp [hxy.ne, hxy'.ne', n1, n2, n3, n4]) hxy hxy' (by omega)
    · exact thr _ _ _ _ mx my my' mx' (by simp [hxy.ne, hxy'.ne, n1, n2, n3, n4]) hxy hxy'.symm
        (by omega)
    · exact thr _ _ _ _ my mx mx' my' (by simp [hxy.ne', hxy'.ne', n1, n2, n3, n4]) hxy.symm hxy'
        (by omega)
    · exact thr _ _ _ _ my mx my' mx' (by simp [hxy.ne', hxy'.ne, n1, n2, n3, n4]) hxy.symm
        hxy'.symm (by omega)
  have hE := h.edges (by omega) (by omega) hx hy hx' hy' hl
  -- the points that are missed
  have hRs : ∀ v, mu G (W ∪ D) v = mu G W v + mu G D v := fun v => mu_union hWD v
  have u1 : 1 ≤ mu G W x := mu_pos mx' n1.symm hcross
  have u2 : 1 ≤ mu G W x' := mu_pos mx n1 (fun h => hcross h.symm)
  have u3 : #D ≤ mu G D x + mu G D y + mu G D x' + mu G D y' := by
    have : D ⊆ ((({d ∈ D | d ≠ x ∧ ¬ G.Adj x d} ∪ {d ∈ D | d ≠ y ∧ ¬ G.Adj y d}) ∪
        {d ∈ D | d ≠ x' ∧ ¬ G.Adj x' d}) ∪ {d ∈ D | d ≠ y' ∧ ¬ G.Adj y' d}) := by
      intro d hd
      have := hmiss d hd
      have e1 : d ≠ x := fun h => d1 (h ▸ hd)
      have e2 : d ≠ y := fun h => d2 (h ▸ hd)
      have e3 : d ≠ x' := fun h => d3 (h ▸ hd)
      have e4 : d ≠ y' := fun h => d4 (h ▸ hd)
      simp only [mem_union, mem_filter]
      tauto
    refine (card_le_card this).trans ?_
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  have s1 := hsplit x
  have s2 := hsplit y
  have s3 := hsplit x'
  have s4 := hsplit y'
  rw [hRs] at s1 s2 s3 s4
  omega

end Posa
