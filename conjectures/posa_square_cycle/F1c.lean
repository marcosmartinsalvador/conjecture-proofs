import conjectures.posa_square_cycle.F1b

/-!
Two disjoint heavy edges of `H` have total surplus at most `2u - 2`, for `k ≥ 10` and `c ≥ 17`.
-/

namespace Posa

open Finset Classical

theorem big1 {k u c h m1 m2 m3 m4 a b e L : ℕ} (cu : c + u = 2 * k + 1) (hh : h + 1 = k + u)
    (gap : 2 * u ≤ k + 3) (hc : 33 ≤ c)
    (t1 : 8 * (3 * (k + 2) + (m1 + m2)) ≤ 15 * c + 24 * u)
    (t2 : 8 * (3 * (k + 2) + (m3 + m4)) ≤ 15 * c + 24 * u)
    (o1 : m2 ≤ m1) (l1 : a ≤ m2) (o2 : m4 ≤ m3) (l2 : b ≤ m4) (hX : 2 * u ≤ m1 + m2 + m3 + m4 + 1)
    (he : 2 * h ≤ 2 * e + (m1 + 2 * a) + (m3 + 2 * b)) (hL : L = e ∨ L + 1 = c)
    (ar : 2 * L + 2 * (m1 + m2 + m3 + m4) + 4 ≤ c + 4 * u ∨
      (m1 + m2 + m3 + m4 + 4 + 2 * L ≤ c + 2 * u ∧ 2 * (m1 + m2 + m3 + m4) + 2 + 2 * L ≤ c + 4 * u) ∨
      (m1 + m2 + m3 + m4 + 3 + 3 * L ≤ c + 2 * u ∧ 2 * (m1 + m2 + m3 + m4) + 3 * L ≤ c + 4 * u + 3)) :
    m2 = m1 ∧ m4 = m3 ∧ m1 + m3 = u + 1 := by
  obtain ⟨X, eX⟩ : ∃ X, X = m1 + m2 + m3 + m4 := ⟨_, rfl⟩
  rw [← eX] at ar hX
  rcases hL with rfl | hL
  · have f : 4 * h ≤ 4 * L + 3 * X := by omega
    rcases ar with ar | ar | ar
    · clear t1 t2 he; omega
    · have e1 : X = 2 * u + 2 := by clear t1 t2 he eX; omega
      have e2 : 3 * u + 3 ≤ (m1 + 2 * a) + (m3 + 2 * b) := by clear t1 t2 eX; omega
      clear t1 t2 he f hc gap ar
      omega
    · have e1 : 4 * k ≤ X + 28 := by clear t1 t2 he eX; omega
      have e2 : 8 * (6 * (k + 2) + X) ≤ 30 * c + 48 * u := by clear he f ar e1; omega
      clear t1 t2 he eX f ar
      omega
  · clear t1 t2 he eX
    omega

theorem big2 {k u c h m1 m2 m3 m4 e L : ℕ} (cu : c + u = 2 * k + 1) (hh : h + 1 = k + u)
    (gap : 2 * u ≤ k + 3) (hc : 33 ≤ c) (e1 : m1 + m2 + m3 + m4 = 2 * (m1 + m3)) (e2 : m1 + m3 = u + 1)
    (he : e = h ∨ e + 3 * m1 + 3 * m3 + 5 = 2 * h) (hL : L = e ∨ L + 1 = c)
    (ar : 2 * L + 2 * (m1 + m2 + m3 + m4) + 4 ≤ c + 4 * u ∨
      (m1 + m2 + m3 + m4 + 4 + 2 * L ≤ c + 2 * u ∧ 2 * (m1 + m2 + m3 + m4) + 2 + 2 * L ≤ c + 4 * u) ∨
      (m1 + m2 + m3 + m4 + 3 + 3 * L ≤ c + 2 * u ∧ 2 * (m1 + m2 + m3 + m4) + 3 * L ≤ c + 4 * u + 3)) :
    False := by
  rw [e1, e2] at ar
  have he' : e = h ∨ e + 3 * (u + 1) + 5 = 2 * h := by omega
  clear e1 e2 he
  rcases ar with ar | ar | ar <;> rcases hL with rfl | hL <;> rcases he' with he | he <;> omega

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}
  {x y x' y' z z' : V}

/-- a check `va` that comes out true is a contradiction -/
theorem va_false (h : Side G k u c f H) (p : Pair G k u c f H x y x' y') {X : ℕ}
    (hX : X = sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y')
    (e3 : 2 * u ≤ X + 1) {S : Finset V} {q n s s' : ℕ} {d2 d3 : Bool} (hq : #S = q)
    (h2 : d2 = true → ∀ v ∈ S, 3 * mu G S v + 2 ≤ q) (h3 : d3 = true → ∀ v ∈ S, 3 * mu G S v + 3 ≤ q)
    (hl : ∀ e, Good G S s s' e → Linked G f (e + n) x y x' y')
    (hv : F1.va q n s s' c u X d2 d3 = true) : False := by
  subst hq
  unfold F1.va F1.arB at hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hv
  have key : ∀ L, 5 ≤ L → L < c → c + 4 * u < 2 * L + 2 * X + 4 →
      (c + 2 * u < X + 4 + 2 * L ∨ c + 4 * u < 2 * X + 2 + 2 * L) →
      (c + 2 * u < X + 3 + 3 * L ∨ c + 4 * u + 3 < 2 * X + 3 * L) → ¬ Linked G f L x y x' y' := by
    intro L l1 l2 l3 l4 l5 hl
    rcases h.linked_ar p.hx p.hy p.hx' p.hy' hX p.e1 p.e2 e3 hl l1 l2 with g | g | g <;> omega
  rcases hv with ⟨⟨⟨g1, g2⟩, ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩⟩, g3⟩ | ⟨⟨⟨⟨g1, g2⟩, g3⟩, ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩⟩, g4⟩
  · exact key _ l1 l2 l3 l4 l5
      ((hl ((2 * #S + 1 - (s + s')) / 2) (Or.inr ⟨h2 g3, g1, g2, by omega⟩)).mono (F1.mn_r _ _))
  · have m1 := F1.mn_l (#S) (2 * #S - (s + s' + 1))
    have m2 := F1.mn_r (#S) (2 * #S - (s + s' + 1))
    exact key _ l1 l2 l3 l4 l5
      ((hl (F1.mn (#S) (2 * #S - (s + s' + 1))) (Or.inl ⟨h3 g4, g1, g2, g3, m1, by omega⟩)).mono
        (F1.mn_r _ _))

/-- common neighbours at both ends -/
theorem exists_zz (h : Side G k u c f H) (hk : 10 ≤ k) (p : Pair G k u c f H x y x' y') :
    ∃ z ∈ H, ∃ z' ∈ H, z ≠ x' ∧ z ≠ y' ∧ z' ≠ x ∧ z' ≠ y ∧ z' ≠ z ∧ G.Adj x z ∧ G.Adj y z ∧
      G.Adj x' z' ∧ G.Adj y' z' := by
  have hH := h.cardH
  have hu := h.upos
  have hcu := h.cu
  have gap := h.two_u
  have two : ∀ a b : V, #({a, b} : Finset V) ≤ 2 := fun a b => card_le_two
  have three : ∀ a b c : V, #({a, b, c} : Finset V) ≤ 3 := fun a b c => card_le_three
  have b1 := h.mu_le p.hx
  have b2 := h.mu_le p.hy
  have b3 := h.mu_le p.hx'
  have b4 := h.mu_le p.hy'
  obtain ⟨z, hz, hzD, xz, yz⟩ := common (G := G) (H := H) (x := x) (y := y) (D := {x', y'})
    (by have := two x' y'; omega)
  obtain ⟨z1, hz1, -, xz1, yz1⟩ := common (G := G) (H := H) (x := x') (y := y') (D := {x, y})
    (by have := two x y; omega)
  have t1 := h.tri (by omega) p.hx' p.hy' hz1 p.xy' xz1 yz1
  have c3 := h.mu_le_sur p.hx'
  have c4 := h.mu_le_sur p.hy'
  obtain ⟨z', hz', hzD', xz', yz'⟩ := common (G := G) (H := H) (x := x') (y := y') (D := {x, y, z})
    (by have := three x y z; omega)
  simp only [mem_insert, mem_singleton, not_or] at hzD hzD'
  exact ⟨z, hz, z', hz', hzD.1, hzD.2, hzD'.1, hzD'.2.1, hzD'.2.2, xz, yz, xz', yz'⟩

omit [Fintype V] in
theorem card_del {A : Finset V} {n : ℕ} (hz : z ∈ A) (h : #A = n + 1) : #(A \ {z}) = n := by
  have := card_sdiff_add_card_eq_card (singleton_subset_iff.2 hz)
  rw [card_singleton] at this; omega

omit [Fintype V] in
theorem card_del2 {A : Finset V} {n : ℕ} (hz : z ∈ A) (hz' : z' ∈ A) (hne : z' ≠ z) (h : #A = n + 2) :
    #(A \ {z, z'}) = n := by
  have h1 : ({z, z'} : Finset V) ⊆ A := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption
  have := card_sdiff_add_card_eq_card h1
  rw [card_pair hne.symm] at this; omega

omit [Fintype V] in
theorem mem_rest {v : V} : v ∈ H \ {x, y, x', y'} ↔ v ∈ H ∧ v ≠ x ∧ v ≠ y ∧ v ≠ x' ∧ v ≠ y' := by
  simp [mem_sdiff]

/-- the link with a common neighbour at both ends, in a dense rest -/
theorem zz8 (h : Side G k u c f H) (p : Pair G k u c f H x y x' y')
    (o1 : sur G k u c f y ≤ sur G k u c f x) (o2 : sur G k u c f y' ≤ sur G k u c f x')
    (d8 : ∀ v ∈ H \ {x, y, x', y'}, 3 * mu G (H \ {x, y, x', y'}) v + 8 ≤ #H)
    (hz : z ∈ H) (hz' : z' ∈ H) (z1 : z ≠ x') (z2 : z ≠ y') (z1' : z' ≠ x) (z2' : z' ≠ y)
    (hzz : z' ≠ z) (xz : G.Adj x z) (yz : G.Adj y z) (xz' : G.Adj x' z') (yz' : G.Adj y' z')
    {t t' : ℕ} (et : t = sur G k u c f x + 2 * sur G k u c f z)
    (et' : t' = sur G k u c f x' + 2 * sur G k u c f z') (ht : t + 8 ≤ #H) (ht' : t' + 8 ≤ #H) :
    ∃ e, 2 * #H ≤ 2 * e + t + t' ∧ 6 ≤ e ∧ Linked G f e x y x' y' := by
  have hc := p.card_rest
  have zW : z ∈ H \ {x, y, x', y'} := mem_rest.2 ⟨hz, xz.ne', yz.ne', z1, z2⟩
  have zW' : z' ∈ H \ {x, y, x', y'} := mem_rest.2 ⟨hz', z1', z2', xz'.ne', yz'.ne'⟩
  have hS := card_del2 zW zW' hzz (n := #H - 6) (by omega)
  have hsub : (H \ {x, y, x', y'}) \ {z, z'} ⊆ H \ {x, y, x', y'} := sdiff_subset
  have b := h.rest_ends p
  have m1 := mu_mono (G := G) hsub x
  have m2 := mu_mono (G := G) hsub y
  have m3 := mu_mono (G := G) hsub x'
  have m4 := mu_mono (G := G) hsub y'
  have m5 := mu_mono (G := G) (hsub.trans sdiff_subset) z
  have m6 := mu_mono (G := G) (hsub.trans sdiff_subset) z'
  have m7 := h.mu_le_sur hz
  have m8 := h.mu_le_sur hz'
  refine ⟨(2 * (#H - 6) + 1 - (t + t')) / 2 + 6, by omega, by omega,
    h.link_zz p hsub hz (by simp) z1 z2 xz yz hz' (by simp) z1' z2' xz' yz' hzz (s := t) (s' := t')
      (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨fun v hv => ?_, by omega, by omega, by omega⟩)⟩
  have := d8 v (hsub hv)
  have := mu_mono (G := G) hsub v
  omega

/-- the straight link in a dense rest -/
theorem pp8 (h : Side G k u c f H) (p : Pair G k u c f H x y x' y')
    (o1 : sur G k u c f y = sur G k u c f x) (o2 : sur G k u c f y' = sur G k u c f x')
    (d8 : ∀ v ∈ H \ {x, y, x', y'}, 3 * mu G (H \ {x, y, x', y'}) v + 8 ≤ #H)
    (ht : 3 * sur G k u c f x + 8 ≤ #H) (ht' : 3 * sur G k u c f x' + 8 ≤ #H) :
    ∃ e, (e = #H ∨ e + 3 * sur G k u c f x + 3 * sur G k u c f x' + 5 = 2 * #H) ∧ 6 ≤ e ∧
      Linked G f e x y x' y' := by
  have hc := p.card_rest
  have b := h.rest_ends p
  obtain ⟨e, he, h1, h2⟩ : ∃ e, (e + 4 = #H ∨ e + 4 + 3 * sur G k u c f x + 3 * sur G k u c f x' + 5 = 2 * #H) ∧
      e + 4 ≤ #H ∧ e + 4 + 3 * sur G k u c f x + 3 * sur G k u c f x' + 5 ≤ 2 * #H := by
    by_cases g : 3 * sur G k u c f x + 3 * sur G k u c f x' + 5 ≤ #H
    · exact ⟨#H - 4, by omega, by omega, by omega⟩
    · exact ⟨2 * #H - (3 * sur G k u c f x + 3 * sur G k u c f x' + 9), by omega, by omega, by omega⟩
  refine ⟨e + 4, he, by omega,
    h.link_pp p subset_rfl (s := 3 * sur G k u c f x) (s' := 3 * sur G k u c f x')
      (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨fun v hv => ?_, by omega, by omega, by omega, by omega, by omega⟩)⟩
  have := d8 v hv
  omega

theorem tri_le (h : Side G k u c f H) (hc : 7 ≤ c) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    sur G k u c f x + sur G k u c f y + sur G k u c f z ≤ (15 * c + 24 * u) / 8 - 3 * (k + 2) := by
  have := h.tri hc hx hy hz xy xz yz; omega

/-- the density of the rest -/
theorem dens8 (h : Side G k u c f H) (p : Top G k u c f H x y x' y')
    (d1 : ∀ v ∈ H, G.Adj v x → G.Adj v y → sur G k u c f v ≤ sur G k u c f y →
      3 * sur G k u c f v + 8 ≤ #H)
    (d2 : ∀ v ∈ H, G.Adj v x' → G.Adj v y' → sur G k u c f v ≤ sur G k u c f y' →
      3 * sur G k u c f v + 8 ≤ #H) :
    ∀ v ∈ H \ {x, y, x', y'}, 3 * mu G (H \ {x, y, x', y'}) v + 8 ≤ #H := by
  intro v hv
  obtain ⟨hvH, v1, v2, v3, v4⟩ := mem_rest.1 hv
  have e1 := mu_four (G := G) p.nd p.sub hvH v1 v2 v3 v4
  have e2 := h.mu_le_sur hvH
  have e3 := h.mu_le hvH
  by_cases g1 : G.Adj v x ∧ G.Adj v y
  · have := d1 v hvH g1.1 g1.2 (p.le_y hvH v3 v4 g1.1 g1.2)
    omega
  by_cases g2 : G.Adj v x' ∧ G.Adj v y'
  · have := d2 v hvH g2.1 g2.2 (p.symm.le_y hvH v1 v2 g2.1 g2.2)
    omega
  have f1 : 1 ≤ non G v x + non G v y := by
    unfold non; by_cases a : G.Adj v x <;> by_cases b : G.Adj v y <;> simp_all
  have f2 : 1 ≤ non G v x' + non G v y' := by
    unfold non; by_cases a : G.Adj v x' <;> by_cases b : G.Adj v y' <;> simp_all
  omega

/-- long cycles: by hand -/
theorem top_big (h : Side G k u c f H) (hc : 33 ≤ c) (p : Top G k u c f H x y x' y')
    (o1 : sur G k u c f y ≤ sur G k u c f x) (o2 : sur G k u c f y' ≤ sur G k u c f x')
    (hX : 2 * u ≤ sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 1) :
    False := by
  have hH := h.cardH
  have hu := h.upos
  have hcu := h.cu
  have gap := h.two_u
  have d8 := h.dens8 p
    (fun v hv h1 h2 h3 => by have := h.tri (by omega) p.hx p.hy hv p.xy h1.symm h2.symm; omega)
    (fun v hv h1 h2 h3 => by have := h.tri (by omega) p.hx' p.hy' hv p.xy' h1.symm h2.symm; omega)
  obtain ⟨z, hz, z', hz', z1, z2, z1', z2', hzz, xz, yz, xz', yz'⟩ := h.exists_zz (by omega) p.toPair
  have t1 := h.tri (by omega) p.hx p.hy hz p.xy xz yz
  have t2 := h.tri (by omega) p.hx' p.hy' hz' p.xy' xz' yz'
  have l1 := p.le_y hz z1 z2 xz.symm yz.symm
  have l2 := p.symm.le_y hz' z1' z2' xz'.symm yz'.symm
  obtain ⟨e, he, he6, hl⟩ := h.zz8 p.toPair o1 o2 d8 hz hz' z1 z2 z1' z2' hzz xz yz xz' yz' rfl rfl
    (by omega) (by omega)
  have cut : ∀ e, 6 ≤ e → Linked G f e x y x' y' → ∃ L, (L = e ∨ L + 1 = c) ∧ 5 ≤ L ∧ L < c ∧
      Linked G f L x y x' y' := by
    intro e he hl
    by_cases hec : e < c
    · exact ⟨e, Or.inl rfl, by omega, hec, hl⟩
    · exact ⟨c - 1, Or.inr (by omega), by omega, by omega, hl.mono (by omega)⟩
  obtain ⟨L, hL, hL5, hLc, hl'⟩ := cut e he6 hl
  have ar := h.linked_ar p.hx p.hy p.hx' p.hy' rfl p.e1 p.e2 hX hl' hL5 hLc
  have e1 := p.e1
  have e2 := p.e2
  obtain ⟨q1, q2, q3⟩ := big1 hcu hH gap hc (by omega) (by omega) o1 l1 o2 l2 hX he hL ar
  obtain ⟨e', he', he6', hl2⟩ := h.pp8 p.toPair q1 q2 d8 (by omega) (by omega)
  obtain ⟨L', hL', hL5', hLc', hl2'⟩ := cut e' he6' hl2
  have ar' := h.linked_ar p.hx p.hy p.hx' p.hy' rfl p.e1 p.e2 hX hl2' hL5' hLc'
  exact big2 hcu hH gap hc (by omega) q3 he' hL' ar'

end Side

end Posa
