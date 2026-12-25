import conjectures.posa_square_cycle.F1a

/-!
**The rest is not much larger than the cycle**: `#H ≤ c + 1`, that is `2u ≤ k + 3`.
-/

namespace Posa

open Finset Classical

/-- a point that sees three of the four points of a square cycle on four points -/
theorem miss_one {V : Type} {G : SimpleGraph V} {f : ℕ → V} (hC : CycF G 4 f) {x : V}
    (hd : deg G 4 f x = 3) : ∃ i, i < 4 ∧ ∀ t, f t ≠ f i → G.Adj x (f t) := by
  unfold deg at hd
  simp only [sum_range_succ, sum_range_zero, zero_add] at hd
  have key : ∀ i, (∀ j < 4, j ≠ i → G.Adj x (f j)) → ∀ t, f t ≠ f i → G.Adj x (f t) := by
    intro i hi t ht
    rw [← hC.mod t] at ht ⊢
    exact hi _ (Nat.mod_lt _ (by norm_num)) fun h => ht (by rw [h])
  have r0 := row_le (G := G) (f := f) x 0
  have r1 := row_le (G := G) (f := f) x 1
  have r2 := row_le (G := G) (f := f) x 2
  have r3 := row_le (G := G) (f := f) x 3
  have one : ∀ t, row G f x t = 1 → G.Adj x (f t) := fun t h => row_one.1 h
  by_cases h0 : row G f x 0 = 0
  · refine ⟨0, by norm_num, key 0 fun j hj h => one j ?_⟩
    interval_cases j <;> first | omega | exact absurd rfl h
  by_cases h1 : row G f x 1 = 0
  · refine ⟨1, by norm_num, key 1 fun j hj h => one j ?_⟩
    interval_cases j <;> first | omega | exact absurd rfl h
  by_cases h2 : row G f x 2 = 0
  · refine ⟨2, by norm_num, key 2 fun j hj h => one j ?_⟩
    interval_cases j <;> first | omega | exact absurd rfl h
  · refine ⟨3, by norm_num, key 3 fun j hj h => one j ?_⟩
    interval_cases j <;> first | omega | exact absurd rfl h

/-- the four points of the cycle are joined to each other -/
theorem four_all {V : Type} {G : SimpleGraph V} {f : ℕ → V} (hC : CycF G 4 f) (s t : ℕ)
    (h : f s ≠ f t) : G.Adj (f s) (f t) := by
  rw [← hC.mod s, ← hC.mod t] at h ⊢
  have h1 := Nat.mod_lt s (show 0 < 4 by norm_num)
  have h2 := Nat.mod_lt t (show 0 < 4 by norm_num)
  generalize s % 4 = a at *
  generalize t % 4 = b at *
  have a0 := hC.adj1 0
  have a1 := hC.adj1 1
  have a2 := hC.adj1 2
  have a3 := hC.adj1 3
  have b0 := hC.adj2 0
  have b1 := hC.adj2 1
  have p0 := hC.per 0
  simp only [zero_add] at p0
  norm_num at a0 a1 a2 a3 b0 b1
  rw [p0] at a3
  interval_cases a <;> interval_cases b <;>
    first
    | exact absurd rfl h
    | assumption
    | (symm; assumption)

/-- three joined points cannot each see three of the four points -/
theorem no_tight_four {V : Type} {G : SimpleGraph V} {f : ℕ → V} (hO : Opt G 4 f) {x y z : V}
    (hx : ∀ t, f t ≠ x) (hy : ∀ t, f t ≠ y) (hz : ∀ t, f t ≠ z) (xy : G.Adj x y) (xz : G.Adj x z)
    (yz : G.Adj y z) (dx : deg G 4 f x = 3) (dy : deg G 4 f y = 3) (dz : deg G 4 f z = 3) : False := by
  have hC := hO.toCycF
  have all := four_all hC
  have two : ∀ {a b : V}, (∀ t, f t ≠ a) → (∀ t, f t ≠ b) → G.Adj a b → ∀ i, i < 4 →
      (∀ t, f t ≠ f i → G.Adj a (f t)) → (∀ t, f t ≠ f i → G.Adj b (f t)) → False := by
    intro a b ha hb hab i hi h1 h2
    have n1 := hC.inj i (i + 1) (by omega) (by omega)
    have n2 := hC.inj i (i + 2) (by omega) (by omega)
    have n3 := hC.inj i (i + 3) (by omega) (by omega)
    have n4 := hC.inj (i + 1) (i + 2) (by omega) (by omega)
    have n5 := hC.inj (i + 1) (i + 3) (by omega) (by omega)
    have n6 := hC.inj (i + 2) (i + 3) (by omega) (by omega)
    have := hO.longest [a, b, f (i + 1), f (i + 2), f (i + 3)] ⟨by
      simp [hab.ne, n4, n5, n6, (ha _).symm, (hb _).symm], by simp, by
      simp [hab, h1 _ n1.symm, h1 _ n2.symm, h1 _ n3.symm, h2 _ n1.symm, h2 _ n2.symm, h2 _ n3.symm,
        all _ _ n4, all _ _ n5, all _ _ n6, (h1 _ n2.symm).symm, (h1 _ n3.symm).symm,
        (h2 _ n3.symm).symm]⟩
    simp at this
  obtain ⟨i, hi, h1⟩ := miss_one hC dx
  obtain ⟨j, hj, h2⟩ := miss_one hC dy
  obtain ⟨l, hl, h3⟩ := miss_one hC dz
  have hij : f i ≠ f j := fun h => two hx hy xy i hi h1 (by rw [h]; exact h2)
  have hil : f i ≠ f l := fun h => two hx hz xz i hi h1 (by rw [h]; exact h3)
  have hjl : f j ≠ f l := fun h => two hy hz yz j hj h2 (by rw [h]; exact h3)
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, f m ≠ f i ∧ f m ≠ f j ∧ f m ≠ f l := by
    obtain ⟨m, hm, g1, g2, g3⟩ : ∃ m < 4, m ≠ i ∧ m ≠ j ∧ m ≠ l := by
      by_contra hcon
      push Not at hcon
      have e0 := hcon 0 (by norm_num)
      have e1 := hcon 1 (by norm_num)
      have e2 := hcon 2 (by norm_num)
      have e3 := hcon 3 (by norm_num)
      omega
    have inj : ∀ a < 4, ∀ b < 4, a ≠ b → f a ≠ f b := by
      intro a ha b hb hab
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact hC.inj a b h (by omega)
      · exact (hC.inj b a h (by omega)).symm
    exact ⟨m, inj _ hm _ hi g1, inj _ hm _ hj g2, inj _ hm _ hl g3⟩
  have := hO.longest [x, y, z, f i, f j, f l, f m] ⟨by
    simp [xy.ne, xz.ne, yz.ne, hij, hil, hjl, hm1.symm, hm2.symm, hm3.symm, (hx _).symm, (hy _).symm,
      (hz _).symm], by simp, by
    simp [xy, xz, yz, h2 _ hij, h3 _ hil, h3 _ hjl, all _ _ hij, all _ _ hil, all _ _ hjl,
      all _ _ hm2.symm, all _ _ hm3.symm, (h1 _ hil.symm).symm, (h1 _ hm1).symm, (h2 _ hm2).symm]⟩
  simp at this

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}

/-- a dense part of `H` has at most `c` points -/
theorem dense_le (h : Side G k u c f H) {S : Finset V} (hS : S ⊆ H)
    (hd : ∀ s ∈ S, 3 * mu G S s + 3 ≤ #S) : #S ≤ c := by
  have hc := h.opt.three
  have := card_le_card hS
  have := h.card
  by_cases h3 : 3 ≤ #S
  · obtain ⟨g, hg, -, -⟩ := ring_on S (h.span _ h3 (by omega)) hd (by omega)
    have := h.opt.longest _ (hg.toList 0)
    simpa using this
  · omega

theorem two_u (h : Side G k u c f H) : 2 * u ≤ k + 3 := by
  by_contra hcon
  have hH := h.cardH
  have hcu := h.cu
  have hc3 := h.opt.three
  obtain ⟨x, hx, tx⟩ : ∃ x ∈ H, 3 * mu G H x + 2 = #H := by
    by_contra hno
    push Not at hno
    have := h.dense_le (S := H) subset_rfl fun s hs => by
      have := h.mu_le hs; have := hno s hs; omega
    omega
  have tight : ∀ y ∈ H, 3 * mu G H y + 2 = #H → 3 * deg G c f y = 2 * c + 1 := by
    intro y hy ty
    have := h.deg_ge hy; have := h.opt.bound (h.out hy); omega
  -- two points such that every other tight point misses one of them
  obtain ⟨a, ha, b, hb, hab, hD⟩ : ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ ∀ v ∈ H, v ≠ a → v ≠ b →
      3 * mu G H v + 2 = #H → ¬ G.Adj v a ∨ ¬ G.Adj v b := by
    by_cases hadj : ∃ a ∈ H, ∃ b ∈ H, G.Adj a b ∧ 3 * mu G H a + 2 = #H ∧ 3 * mu G H b + 2 = #H
    · obtain ⟨a, ha, b, hb, hab, ta, tb⟩ := hadj
      refine ⟨a, ha, b, hb, hab.ne, fun v hv _ _ tv => ?_⟩
      by_contra hn
      push Not at hn
      have d1 := tight a ha ta
      have d2 := tight b hb tb
      have d3 := tight v hv tv
      by_cases hc7 : 7 ≤ c
      · have := h.opt.tri15 hc7 (h.out ha) (h.out hb) (h.out hv) hab hn.1.symm hn.2.symm
        omega
      · obtain rfl : c = 4 := by omega
        exact no_tight_four h.opt (h.out ha) (h.out hb) (h.out hv) hab hn.1.symm hn.2.symm (by omega)
          (by omega) (by omega)
    · push Not at hadj
      obtain ⟨b, hb⟩ := card_pos.1 (show 0 < #(H.erase x) by rw [card_erase_of_mem hx]; omega)
      obtain ⟨hbx, hb⟩ := mem_erase.1 hb
      exact ⟨x, hx, b, hb, hbx.symm, fun v hv _ _ tv => Or.inl fun hvx => hadj v hv x hx hvx tv tx⟩
  have hsub : ({a, b} : Finset V) ⊆ H := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hSc : #(H \ {a, b}) + 2 = #H := by
    have := card_sdiff_add_card_eq_card hsub
    rwa [card_pair hab] at this
  have := h.dense_le (S := H \ {a, b}) sdiff_subset fun s hs => by
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hs
    obtain ⟨hs, hsa, hsb⟩ := hs
    have h1 := h.mu_le hs
    have h2 := mu_union (G := G) (S := H \ {a, b}) (T := {a, b}) sdiff_disjoint s
    rw [sdiff_union_of_subset hsub] at h2
    by_cases ts : 3 * mu G H s + 2 = #H
    · have h3 : 1 ≤ mu G {a, b} s := by
        rcases hD s hs hsa hsb ts with h3 | h3
        · exact mu_pos (by simp) (Ne.symm hsa) h3
        · exact mu_pos (by simp) (Ne.symm hsb) h3
      omega
    · omega
  omega

end Side

end Posa
