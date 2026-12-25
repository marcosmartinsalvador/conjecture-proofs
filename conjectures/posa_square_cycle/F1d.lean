import conjectures.posa_square_cycle.F1c

/-!
Two disjoint heavy edges of `H`: the finite part joined to the graph, and the lemma itself.
-/

namespace Posa

open Finset Classical

namespace F1

theorem finA_spec {k u c h T M m1 m2 m3 m4 : ℕ} {xx xy yx yy : Bool}
    (hf : finA k u c h T M m1 m2 m3 m4 xx xy yx yy = true) {b1 b2 b3 b4 X : ℕ}
    (h1 : m1 - two xx xy = b1) (h2 : m2 - two yx yy = b2) (h3 : m3 - two xx yx = b3)
    (h4 : m4 - two xy yy = b4) (hX : m1 + m2 + m3 + m4 = X) :
    inf k u c T m1 m2 m3 m4 xx xy yx yy = true ∨
    va (h - 4) 4 (b1 + b2 + mx b1 b2) (b3 + b4 + mx b3 b4) c u X
      (den 2 (h - 4) T M m1 m2 m3 m4 xx xy yx yy) (den 3 (h - 4) T M m1 m2 m3 m4 xx xy yx yy) = true ∨
    va (h - 6) 6 (mx b1 b2 + 2 * mn m2 (T - (m1 + m2))) (mx b3 b4 + 2 * mn m4 (T - (m3 + m4))) c u X
      (den 2 (h - 6) T M m1 m2 m3 m4 xx xy yx yy) (den 3 (h - 6) T M m1 m2 m3 m4 xx xy yx yy) = true ∨
    va (h - 5) 5 (mx b1 b2 + 2 * mn m2 (T - (m1 + m2))) (b3 + b4 + mx b3 b4) c u X
      (den 2 (h - 5) T M m1 m2 m3 m4 xx xy yx yy) (den 3 (h - 5) T M m1 m2 m3 m4 xx xy yx yy) = true := by
  subst h1 h2 h3 h4 hX
  simpa only [finA, Bool.or_eq_true, or_assoc] using hf

end F1

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}
  {x y x' y' z z' : V}

theorem inf_false (h : Side G k u c f H) (hc : 9 ≤ c) (p : Pair G k u c f H x y x' y')
    (hi : F1.inf k u c ((15 * c + 24 * u) / 8 - 3 * (k + 2)) (sur G k u c f x) (sur G k u c f y)
      (sur G k u c f x') (sur G k u c f y') (decide (G.Adj x x')) (decide (G.Adj x y'))
      (decide (G.Adj y x')) (decide (G.Adj y y')) = true) : False := by
  have b := h.rest_ends p
  simp only [F1.inf, F1.two, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, nb_dec, decide_eq_true_eq] at hi
  rcases hi with (((((((hi | hi) | hi) | hi) | hi) | hi) | hi) | hi) | hi
  · omega
  · omega
  · omega
  · omega
  · have := h.tri_le (by omega) p.hx p.hy p.hx' p.xy hi.1.1 hi.1.2; omega
  · have := h.tri_le (by omega) p.hx p.hy p.hy' p.xy hi.1.1 hi.1.2; omega
  · have := h.tri_le (by omega) p.hx p.hx' p.hy' hi.1.1 hi.1.2 p.xy'; omega
  · have := h.tri_le (by omega) p.hy p.hx' p.hy' hi.1.1 hi.1.2 p.xy'; omega
  · obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := hi
    have := h.four hc p.hx p.hy p.hx' p.hy' p.xy g1 g2 g3 g4 p.xy'
    omega

/-- cycles of 17 to 32 points -/
theorem top_small (h : Side G k u c f H) (hk : 10 ≤ k) (hc : 17 ≤ c) (hc' : c ≤ 32)
    (p : Top G k u c f H x y x' y')
    (o1 : sur G k u c f y ≤ sur G k u c f x) (o2 : sur G k u c f y' ≤ sur G k u c f x')
    (o3 : sur G k u c f x' ≤ sur G k u c f x)
    (hX : 2 * u ≤ sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 1) :
    False := by
  have hH := h.cardH
  have hu := h.upos
  have hcu := h.cu
  have gap := h.two_u
  obtain ⟨z, hz, z', hz', z1, z2, z1', z2', hzz, xz, yz, xz', yz'⟩ := h.exists_zz hk p.toPair
  have t1 := h.tri_le (by omega) p.hx p.hy hz p.xy xz yz
  have t2 := h.tri_le (by omega) p.hx' p.hy' hz' p.xy' xz' yz'
  have l1 := p.le_y hz z1 z2 xz.symm yz.symm
  have l2 := p.symm.le_y hz' z1' z2' xz'.symm yz'.symm
  have hf := F1.fin_ok hk (by omega) hu gap (by omega) (by omega)
    (by have := h.sur_le p.hx; omega) o1 o3 o2
  have hS0 := p.card_rest
  have b := h.rest_ends p.toPair
  have zW : z ∈ H \ {x, y, x', y'} := mem_rest.2 ⟨hz, xz.ne', yz.ne', z1, z2⟩
  have zW' : z' ∈ H \ {x, y, x', y'} := mem_rest.2 ⟨hz', z1', z2', xz'.ne', yz'.ne'⟩
  have hS2 := card_del2 zW zW' hzz (n := #H - 6) (by omega)
  have hS1 := card_del zW (n := #H - 5) (by omega)
  have sub2 : (H \ {x, y, x', y'}) \ {z, z'} ⊆ H \ {x, y, x', y'} := sdiff_subset
  have sub1 : (H \ {x, y, x', y'}) \ {z} ⊆ H \ {x, y, x', y'} := sdiff_subset
  have m7 := h.mu_le_sur hz
  have m8 := h.mu_le_sur hz'
  -- the points of the rest
  have pt : ∀ v ∈ H \ {x, y, x', y'}, sur G k u c f v ≤ (#H - 2) / 3 ∧
      (G.Adj v x → G.Adj v y → sur G k u c f v ≤ sur G k u c f y ∧
        sur G k u c f x + sur G k u c f y + sur G k u c f v ≤ (15 * c + 24 * u) / 8 - 3 * (k + 2)) ∧
      (G.Adj v x' → G.Adj v y' → sur G k u c f v ≤ sur G k u c f y' ∧
        sur G k u c f x' + sur G k u c f y' + sur G k u c f v ≤ (15 * c + 24 * u) / 8 - 3 * (k + 2)) ∧
      mu G (H \ {x, y, x', y'}) v + non G v x + non G v y + non G v x' + non G v y' ≤ sur G k u c f v := by
    intro v hv
    obtain ⟨hvH, v1, v2, v3, v4⟩ := mem_rest.1 hv
    have e1 := mu_four (G := G) p.nd p.sub hvH v1 v2 v3 v4
    have e2 := h.mu_le_sur hvH
    have e3 := h.sur_le hvH
    refine ⟨by omega, fun g1 g2 => ⟨p.le_y hvH v3 v4 g1 g2, ?_⟩, fun g1 g2 =>
      ⟨p.symm.le_y hvH v1 v2 g1 g2, ?_⟩, by omega⟩
    · exact h.tri_le (by omega) p.hx p.hy hvH p.xy g1.symm g2.symm
    · exact h.tri_le (by omega) p.hx' p.hy' hvH p.xy' g1.symm g2.symm
  have D0 : ∀ d q, F1.den0 d q ((15 * c + 24 * u) / 8 - 3 * (k + 2)) ((#H - 2) / 3) (sur G k u c f x)
      (sur G k u c f y) (sur G k u c f x') (sur G k u c f y') = true →
      ∀ v ∈ H \ {x, y, x', y'}, 3 * mu G (H \ {x, y, x', y'}) v + d ≤ q := by
    intro d q hd v hv
    obtain ⟨e1, e2, e3, e4⟩ := pt v hv
    have ad : ∀ a, non G v a = 0 → G.Adj v a := by
      intro a ha; by_contra hn; simp [non, hn] at ha
    exact F1.den0_spec hd e1 (fun g1 g2 => e2 (ad _ g1) (ad _ g2)) (fun g1 g2 => e3 (ad _ g1) (ad _ g2)) e4
  have D1 : ∀ d q, F1.den d q ((15 * c + 24 * u) / 8 - 3 * (k + 2)) ((#H - 2) / 3) (sur G k u c f x)
      (sur G k u c f y) (sur G k u c f x') (sur G k u c f y') (decide (G.Adj x x')) (decide (G.Adj x y'))
      (decide (G.Adj y x')) (decide (G.Adj y y')) = true →
      ∀ v ∈ H \ {x, y, x', y'}, 3 * mu G (H \ {x, y, x', y'}) v + d ≤ q := by
    intro d q hd v hv
    obtain ⟨e1, e2, e3, e4⟩ := pt v hv
    have hvH := (mem_rest.1 hv).1
    refine F1.den_ok (decide (G.Adj v x)) (decide (G.Adj v y)) (decide (G.Adj v x'))
      (decide (G.Adj v y')) hd e1 ?_ ?_ ?_ ?_ ?_ ?_ (by simpa only [nb_dec] using e4) <;>
      simp only [decide_eq_true_eq]
    · exact e2
    · exact e3
    · exact fun g1 g2 g3 => h.tri_le (by omega) p.hx p.hx' hvH g3 g1.symm g2.symm
    · exact fun g1 g2 g3 => h.tri_le (by omega) p.hx p.hy' hvH g3 g1.symm g2.symm
    · exact fun g1 g2 g3 => h.tri_le (by omega) p.hy p.hx' hvH g3 g1.symm g2.symm
    · exact fun g1 g2 g3 => h.tri_le (by omega) p.hy p.hy' hvH g3 g1.symm g2.symm
  have dn : ∀ {S : Finset V} {d q : ℕ}, S ⊆ H \ {x, y, x', y'} →
      (∀ v ∈ H \ {x, y, x', y'}, 3 * mu G (H \ {x, y, x', y'}) v + d ≤ q) →
      ∀ v ∈ S, 3 * mu G S v + d ≤ q := by
    intro S d q hS hd v hv
    have := hd v (hS hv)
    have := mu_mono (G := G) hS v
    omega
  have w1 := F1.le_mn l1 (show sur G k u c f z ≤
    (15 * c + 24 * u) / 8 - 3 * (k + 2) - (sur G k u c f x + sur G k u c f y) by omega)
  have w2 := F1.le_mn l2 (show sur G k u c f z' ≤
    (15 * c + 24 * u) / 8 - 3 * (k + 2) - (sur G k u c f x' + sur G k u c f y') by omega)
  have hf' := F1.fin_spec hf (show 2 * k + 1 - u = c by omega) (show k + u - 1 = #H by omega) rfl rfl rfl
  have m1 := mu_mono (G := G) sub2 x
  have m2 := mu_mono (G := G) sub2 y
  have m3 := mu_mono (G := G) sub2 x'
  have m4 := mu_mono (G := G) sub2 y'
  have m5 := mu_mono (G := G) (sub2.trans sdiff_subset) z
  have m6 := mu_mono (G := G) (sub2.trans sdiff_subset) z'
  rcases hf' with g | g | g | g | g | g | g | g
  · have := p.e1; omega
  · have := p.e2; omega
  · omega
  · omega
  · omega
  · refine h.va_false p.toPair rfl hX hS2 (fun hd => dn sub2 (D0 _ _ hd)) (fun hd => dn sub2 (D0 _ _ hd))
      (fun e hg => h.link_zz p.toPair sub2 hz (by simp) z1 z2 xz yz hz' (by simp) z1' z2' xz' yz' hzz
        ?_ ?_ ?_ ?_ hg) g <;> omega
  · refine h.va_false p.toPair rfl hX (show #(H \ {x, y, x', y'}) = #H - 4 by omega) (D0 _ _) (D0 _ _)
      (fun e hg => h.link_pp p.toPair subset_rfl ?_ ?_ ?_ ?_ hg) g <;> omega
  · have g' := F1.finA_spec (g (decide (G.Adj x x')) (decide (G.Adj x y')) (decide (G.Adj y x'))
      (decide (G.Adj y y'))) rfl rfl rfl rfl rfl
    have r1 : mu G (H \ {x, y, x', y'}) x ≤ sur G k u c f x -
        F1.two (decide (G.Adj x x')) (decide (G.Adj x y')) := by
      simp only [F1.two, nb_dec]; omega
    have r2 : mu G (H \ {x, y, x', y'}) y ≤ sur G k u c f y -
        F1.two (decide (G.Adj y x')) (decide (G.Adj y y')) := by
      simp only [F1.two, nb_dec]; omega
    have r3 : mu G (H \ {x, y, x', y'}) x' ≤ sur G k u c f x' -
        F1.two (decide (G.Adj x x')) (decide (G.Adj y x')) := by
      simp only [F1.two, nb_dec]; omega
    have r4 : mu G (H \ {x, y, x', y'}) y' ≤ sur G k u c f y' -
        F1.two (decide (G.Adj x y')) (decide (G.Adj y y')) := by
      simp only [F1.two, nb_dec]; omega
    generalize sur G k u c f x - F1.two (decide (G.Adj x x')) (decide (G.Adj x y')) = b1 at g' r1
    generalize sur G k u c f y - F1.two (decide (G.Adj y x')) (decide (G.Adj y y')) = b2 at g' r2
    generalize sur G k u c f x' - F1.two (decide (G.Adj x x')) (decide (G.Adj y x')) = b3 at g' r3
    generalize sur G k u c f y' - F1.two (decide (G.Adj x y')) (decide (G.Adj y y')) = b4 at g' r4
    have x1 := F1.mx_l b1 b2
    have x2 := F1.mx_r b1 b2
    have x3 := F1.mx_l b3 b4
    have x4 := F1.mx_r b3 b4
    have n1 := mu_mono (G := G) sub1 x
    have n2 := mu_mono (G := G) sub1 y
    have n3 := mu_mono (G := G) sub1 x'
    have n4 := mu_mono (G := G) sub1 y'
    have n5 := mu_mono (G := G) (sub1.trans sdiff_subset) z
    rcases g' with g | g | g | g
    · exact h.inf_false (by omega) p.toPair g
    · refine h.va_false p.toPair rfl hX (show #(H \ {x, y, x', y'}) = #H - 4 by omega) (D1 _ _) (D1 _ _)
        (fun e hg => h.link_pp p.toPair subset_rfl ?_ ?_ ?_ ?_ hg) g <;> omega
    · refine h.va_false p.toPair rfl hX hS2 (fun hd => dn sub2 (D1 _ _ hd)) (fun hd => dn sub2 (D1 _ _ hd))
        (fun e hg => h.link_zz p.toPair sub2 hz (by simp) z1 z2 xz yz hz' (by simp) z1' z2' xz' yz' hzz
          ?_ ?_ ?_ ?_ hg) g <;> omega
    · refine h.va_false p.toPair rfl hX hS1 (fun hd => dn sub1 (D1 _ _ hd)) (fun hd => dn sub1 (D1 _ _ hd))
        (fun e hg => h.link_zp p.toPair sub1 hz (by simp) z1 z2 xz yz ?_ ?_ ?_ ?_ hg) g <;> omega

end Side

end Posa
