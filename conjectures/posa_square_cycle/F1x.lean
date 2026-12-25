import conjectures.posa_square_cycle.F1

/-!
**The leftover size**: `k = 11`, `u = 7`, a cycle of 16 points and 17 points outside. The lemma on two
heavy edges holds here too. The finite check of `F1fin` leaves four shapes; two of them go with one
more kind of link, the other two by hand.
-/

namespace Posa

open Finset Classical

namespace F1

/-- the link with a common neighbour at the second edge only -/
def finX (k u c h T M m1 m2 m3 m4 : ℕ) (xx xy yx yy : Bool) : Bool :=
  let b1 := m1 - two xx xy
  let b2 := m2 - two yx yy
  let b3 := m3 - two xx yx
  let b4 := m4 - two xy yy
  va (h - 5) 5 (b1 + b2 + mx b1 b2) (mx b3 b4 + 2 * mn m4 (T - (m3 + m4))) c u (m1 + m2 + m3 + m4)
    (den 2 (h - 5) T M m1 m2 m3 m4 xx xy yx yy) (den 3 (h - 5) T M m1 m2 m3 m4 xx xy yx yy)

def bb : List Bool := [false, true]

theorem fin711 : ((List.range 6).all fun m1 => (List.range (m1 + 1)).all fun m2 =>
    (List.range (m1 + 1)).all fun m3 => (List.range (m3 + 1)).all fun m4 =>
      fin 11 7 m1 m2 m3 m4 || (Nat.beq m1 4 && Nat.beq m2 4 && Nat.beq m3 4 && Nat.beq m4 4) ||
      bb.all fun xx => bb.all fun xy => bb.all fun yx => bb.all fun yy =>
        finA 11 7 16 17 12 5 m1 m2 m3 m4 xx xy yx yy || finX 11 7 16 17 12 5 m1 m2 m3 m4 xx xy yx yy ||
        (Nat.beq m1 5 && Nat.beq m2 3 && Nat.beq m3 4 && Nat.beq m4 3 && xx && xy && yx && yy)) =
      true := by decide +kernel

theorem fin_cases {m1 m2 m3 m4 : ℕ} (h1 : m1 ≤ 5) (h2 : m2 ≤ m1) (h3 : m3 ≤ m1) (h4 : m4 ≤ m3) :
    fin 11 7 m1 m2 m3 m4 = true ∨ (m1 = 4 ∧ m2 = 4 ∧ m3 = 4 ∧ m4 = 4) ∨
      ∀ xx xy yx yy, finA 11 7 16 17 12 5 m1 m2 m3 m4 xx xy yx yy = true ∨
        finX 11 7 16 17 12 5 m1 m2 m3 m4 xx xy yx yy = true ∨ (m1 = 5 ∧ m2 = 3 ∧ m3 = 4 ∧ m4 = 3 ∧
          xx = true ∧ xy = true ∧ yx = true ∧ yy = true) := by
  have h := fin711
  simp only [List.all_eq_true, List.mem_range] at h
  have h := h m1 (by omega) m2 (by omega) m3 (by omega) m4 (by omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, or_assoc, and_assoc, List.all_eq_true] at h
  have e : ∀ b : Bool, b ∈ bb := by intro b; cases b <;> simp [bb]
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr fun xx xy yx yy => h xx (e _) xy (e _) yx (e _) yy (e _))

theorem fin_cases' {k u c h T M m1 m2 m3 m4 : ℕ} (hk : k = 11) (hu : u = 7) (hc : c = 16) (hh : h = 17)
    (hT : T = 12) (hM : M = 5) (h1 : m1 ≤ 5) (h2 : m2 ≤ m1) (h3 : m3 ≤ m1) (h4 : m4 ≤ m3) :
    fin k u m1 m2 m3 m4 = true ∨ (m1 = 4 ∧ m2 = 4 ∧ m3 = 4 ∧ m4 = 4) ∨
      ∀ xx xy yx yy, finA k u c h T M m1 m2 m3 m4 xx xy yx yy = true ∨
        finX k u c h T M m1 m2 m3 m4 xx xy yx yy = true ∨ (m1 = 5 ∧ m2 = 3 ∧ m3 = 4 ∧ m4 = 3 ∧
          xx = true ∧ xy = true ∧ yx = true ∧ yy = true) := by
  subst hk hu hc hh hT hM
  exact fin_cases h1 h2 h3 h4

end F1

theorem good_symm {V : Type} {G : SimpleGraph V} {S : Finset V} {s s' e : ℕ} (h : Good G S s s' e) :
    Good G S s' s e := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h3, h2, by omega, h5, by omega⟩
  · exact Or.inr ⟨h1, h3, h2, by omega⟩

/-- a point of `T` outside `S` that `x` misses -/
theorem mu_less {V : Type} {G : SimpleGraph V} {S T : Finset V} (hS : S ⊆ T) {x a : V} (ha : a ∈ T)
    (haS : a ∉ S) (hax : a ≠ x) (hn : ¬ G.Adj x a) : mu G S x + 1 ≤ mu G T x := by
  unfold mu
  rw [← card_insert_of_notMem (a := a) (s := {y ∈ S | y ≠ x ∧ ¬ G.Adj x y}) (by simp [haS])]
  refine card_le_card ?_
  rw [insert_subset_iff]
  exact ⟨mem_filter.2 ⟨ha, hax, hn⟩, filter_subset_filter _ hS⟩

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}
  {x y x' y' z z' : V}

/-- the shape with 4 misses everywhere -/
theorem no_4444 (h : Side G k u c f H) (hk : k = 11) (hu : u = 7) (hc : c = 16) (p : Top G k u c f H x y x' y')
    (e1 : sur G k u c f x = 4) (e2 : sur G k u c f y = 4) (e3 : sur G k u c f x' = 4)
    (e4 : sur G k u c f y' = 4) : False := by
  have hH := h.cardH
  have nd := p.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := nd
  obtain ⟨a, ha, ta⟩ : ∃ a ∈ H, mu G H a = 5 := by
    by_contra hno
    push Not at hno
    have := h.dense_le (S := H) subset_rfl fun s hs => by
      have := h.mu_le hs; have := hno s hs; omega
    omega
  have sa : 5 ≤ sur G k u c f a := by have := h.mu_le_sur ha; omega
  have ax : a ≠ x := by rintro rfl; omega
  have ay : a ≠ y := by rintro rfl; omega
  have ax' : a ≠ x' := by rintro rfl; omega
  have ay' : a ≠ y' := by rintro rfl; omega
  -- a point with 5 misses is joined to none of the four
  have no : ∀ {x y x' y'}, Top G k u c f H x y x' y' → sur G k u c f x = 4 →
      sur G k u c f y = 4 → sur G k u c f x' = 4 → sur G k u c f y' = 4 →
      ∀ v ∈ H, 5 ≤ sur G k u c f v → ¬ G.Adj x v := by
    intro x y x' y' p e1 e2 e3 e4 v hv sv g
    have nd := p.nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    have vx' : v ≠ x' := by rintro rfl; omega
    have vy' : v ≠ y' := by rintro rfl; omega
    have := p.top x v x' y' ⟨p.hx, hv, p.hx', p.hy', g, p.xy', by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      have := g.ne
      tauto, by omega, p.e2⟩
    omega
  have hS0 := p.card_rest
  have aW : a ∈ H \ {x, y, x', y'} := mem_rest.2 ⟨ha, ax, ay, ax', ay'⟩
  have hS1 := card_del aW (n := 12) (by omega)
  have sub1 : (H \ {x, y, x', y'}) \ {a} ⊆ H \ {x, y, x', y'} := sdiff_subset
  have subH : (H \ {x, y, x', y'}) \ {a} ⊆ H := sub1.trans sdiff_subset
  have aS : a ∉ (H \ {x, y, x', y'}) \ {a} := by simp
  have less : ∀ v ∈ H, a ≠ v → ¬ G.Adj v a →
      mu G ((H \ {x, y, x', y'}) \ {a}) v + 1 ≤ sur G k u c f v := fun v hv h1 h2 =>
    (mu_less subH ha aS h1 h2).trans (h.mu_le_sur hv)
  have m1 := less x p.hx ax (no p e1 e2 e3 e4 a ha sa)
  have m2 := less y p.hy ay (no p.flip e2 e1 e3 e4 a ha sa)
  have m3 := less x' p.hx' ax' (no p.symm e3 e4 e1 e2 a ha sa)
  have m4 := less y' p.hy' ay' (no p.symm.flip e4 e3 e1 e2 a ha sa)
  have hl := h.link_pp p.toPair sub1 (s := 9) (s' := 9) (e := 5) (by omega) (by omega) (by omega)
    (by omega) (Or.inl ⟨fun v hv => ?_, by omega, by omega, by omega, by omega, by omega⟩)
  · rcases h.linked_ar p.hx p.hy p.hx' p.hy' rfl p.e1 p.e2 (by omega) hl (by omega) (by omega) with
      g | g | g <;> omega
  · have hv' := sub1 hv
    obtain ⟨hvH, v1, v2, v3, v4⟩ := mem_rest.1 hv'
    have va : v ≠ a := by simpa using (mem_sdiff.1 hv).2
    rw [hS1]
    suffices mu G ((H \ {x, y, x', y'}) \ {a}) v ≤ 3 by omega
    by_cases s5 : 5 ≤ sur G k u c f v
    · have q := mu_four (G := G) p.nd p.sub hvH v1 v2 v3 v4
      have b1 : non G v x = 1 := ite_eq_right_iff.2 fun g =>
        absurd g.symm (no p e1 e2 e3 e4 v hvH s5)
      have b2 : non G v y = 1 := ite_eq_right_iff.2 fun g =>
        absurd g.symm (no p.flip e2 e1 e3 e4 v hvH s5)
      have b3 : non G v x' = 1 := ite_eq_right_iff.2 fun g =>
        absurd g.symm (no p.symm e3 e4 e1 e2 v hvH s5)
      have := h.mu_le hvH
      have := mu_mono (G := G) sub1 v
      omega
    · by_cases g : G.Adj v a
      · by_contra hcon
        have := h.mu_le_sur hvH
        have := mu_mono (G := G) subH v
        have := p.top a v x y ⟨ha, hvH, p.hx, p.hy, g.symm, p.xy, by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
          tauto, by omega, p.e1⟩
        omega
      · have := less v hvH va.symm g
        omega

/-- a link of six points, when two joined points see all four -/
theorem link_six (h : Side G k u c f H) (p : Pair G k u c f H x y x' y') (hz : z ∈ H)
    (hz' : z' ∈ H) (zz : G.Adj z z') (z1 : G.Adj x z) (z2 : G.Adj y z) (z3 : G.Adj x' z)
    (z4 : G.Adj y' z) (z1' : G.Adj x z') (z2' : G.Adj y z') (z3' : G.Adj x' z') (z4' : G.Adj y' z') :
    Linked G f 6 x y x' y' := by
  have nd := p.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := nd
  have main : ∀ a b a' b' : V, a ∈ H → b ∈ H → a' ∈ H → b' ∈ H → G.Adj a b → G.Adj a' b' → a ≠ a' →
      a ≠ b' → b ≠ a' → b ≠ b' → G.Adj a z → G.Adj b z → G.Adj a' z → G.Adj b' z → G.Adj b z' →
      G.Adj a z' → G.Adj a' z' → G.Adj b' z' → ∃ P, Path G f a b b' a' P ∧ 6 ≤ P.length := by
    intro a b a' b' ha hb ha' hb' g1 g2 q1 q2 q3 q4 r1 r2 r3 r4 r5 r6 r7 r8
    refine ⟨[a, b, z, z', b', a'], ⟨⟨_, rfl⟩, ⟨[a, b, z, z'], rfl⟩, ?_, ?_, ?_⟩, le_rfl⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨g1.ne, r1.ne, r6.ne, q2, q1⟩, ⟨r2.ne, r5.ne, q4, q3⟩, ⟨zz.ne, r4.ne', r3.ne'⟩,
        ⟨r8.ne', r7.ne'⟩, g2.ne'⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.out (by assumption)
    · exact ⟨g1, r1, r2, r5, zz, r4.symm, r8.symm, r7.symm, g2.symm⟩
  rintro a b a' b' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact main _ _ _ _ p.hx p.hy p.hx' p.hy' p.xy p.xy' n2 n3 n4 n5 z1 z2 z3 z4 z2' z1' z3' z4'
  · exact main _ _ _ _ p.hx p.hy p.hy' p.hx' p.xy p.xy'.symm n3 n2 n5 n4 z1 z2 z4 z3 z2' z1' z4' z3'
  · exact main _ _ _ _ p.hy p.hx p.hx' p.hy' p.xy.symm p.xy' n4 n5 n2 n3 z2 z1 z3 z4 z1' z2' z3' z4'
  · exact main _ _ _ _ p.hy p.hx p.hy' p.hx' p.xy.symm p.xy'.symm n5 n4 n3 n2 z2 z1 z4 z3 z1' z2' z4' z3'

/-- the shape 5, 3, 4, 3, all four joined -/
theorem no_5343 (h : Side G k u c f H) (hk : k = 11) (hu : u = 7) (hc : c = 16)
    (p : Pair G k u c f H x y x' y')
    (e1 : sur G k u c f x = 5) (e2 : sur G k u c f y = 3) (e3 : sur G k u c f x' = 4)
    (e4 : sur G k u c f y' = 3)
    (pt : ∀ v ∈ H \ {x, y, x', y'}, mu G (H \ {x, y, x', y'}) v ≤ 3)
    (ptz : ∀ v ∈ H \ {x, y, x', y'}, G.Adj v x → G.Adj v y → sur G k u c f v ≤ 3) : False := by
  have hH := h.cardH
  have hS0 := p.card_rest
  have hX := fun L => h.linked_ar p.hx p.hy p.hx' p.hy' (L := L) (X := 15) (by omega) p.e1 p.e2
    (by omega)
  have b := h.rest_ends p
  by_cases hz : ∃ z ∈ H \ {x, y, x', y'}, G.Adj x z ∧ G.Adj y z ∧
      mu G ((H \ {x, y, x', y'}) \ {z}) z ≤ 2
  · obtain ⟨z, zW, xz, yz, mz⟩ := hz
    obtain ⟨hzH, z1, z2, z3, z4⟩ := mem_rest.1 zW
    have hS1 := card_del zW (n := 12) (by omega)
    have sub1 : (H \ {x, y, x', y'}) \ {z} ⊆ H \ {x, y, x', y'} := sdiff_subset
    have m1 := mu_mono (G := G) sub1 x
    have m2 := mu_mono (G := G) sub1 y
    have m3 := mu_mono (G := G) sub1 x'
    have m4 := mu_mono (G := G) sub1 y'
    have hl := h.link_zp p sub1 hzH (by simp) z3 z4 xz yz (s := 9) (s' := 11) (e := 3) (by omega)
      (by omega) (by omega) (by omega) (Or.inl ⟨fun v hv => ?_, by omega, by omega, by omega,
        by omega, by omega⟩)
    · rcases hX _ hl (by omega) (by omega) with g | g | g <;> omega
    · have := pt v (sub1 hv)
      have := mu_mono (G := G) sub1 v
      omega
  · push Not at hz
    -- every common neighbour of `x` and `y` misses three points of the rest
    have all : ∀ z ∈ H \ {x, y, x', y'}, G.Adj x z → G.Adj y z → G.Adj x' z ∧ G.Adj y' z := by
      intro z zW g1 g2
      have q := hz z zW g1 g2
      obtain ⟨hzH, z1, z2, z3, z4⟩ := mem_rest.1 zW
      have q1 := mu_four (G := G) p.nd p.sub hzH z1 z2 z3 z4
      have q2 := h.mu_le_sur hzH
      have q3 := ptz z zW g1.symm g2.symm
      have q4 := mu_mono (G := G) (sdiff_subset : (H \ {x, y, x', y'}) \ {z} ⊆ H \ {x, y, x', y'}) z
      have ad : ∀ a, non G z a = 0 → G.Adj a z := by
        intro a ha; by_contra hn; simp [non, G.adj_comm z a, hn] at ha
      exact ⟨ad _ (by omega), ad _ (by omega)⟩
    set W := H \ {x, y, x', y'} with hW
    have cQ : #W ≤ #{z ∈ W | G.Adj x z ∧ G.Adj y z} + mu G W x + mu G W y := by
      have : W ⊆ {z ∈ W | G.Adj x z ∧ G.Adj y z} ∪ ({z ∈ W | z ≠ x ∧ ¬ G.Adj x z} ∪
          {z ∈ W | z ≠ y ∧ ¬ G.Adj y z}) := by
        intro v hv
        obtain ⟨-, v1, v2, -, -⟩ := mem_rest.1 hv
        simp only [mem_union, mem_filter]
        by_cases g1 : G.Adj x v <;> by_cases g2 : G.Adj y v <;> tauto
      have q1 := card_le_card this
      have q2 := card_union_le {z ∈ W | G.Adj x z ∧ G.Adj y z} ({z ∈ W | z ≠ x ∧ ¬ G.Adj x z} ∪
          {z ∈ W | z ≠ y ∧ ¬ G.Adj y z})
      have q3 := card_union_le {z ∈ W | z ≠ x ∧ ¬ G.Adj x z} {z ∈ W | z ≠ y ∧ ¬ G.Adj y z}
      unfold mu
      omega
    obtain ⟨z, hzQ⟩ := card_pos.1 (show 0 < #{z ∈ W | G.Adj x z ∧ G.Adj y z} by omega)
    have hzQ' := mem_filter.1 hzQ
    obtain ⟨z', hz', zz⟩ : ∃ z' ∈ {z ∈ W | G.Adj x z ∧ G.Adj y z}, G.Adj z z' := by
      by_contra hno
      push Not at hno
      have : ({z ∈ W | G.Adj x z ∧ G.Adj y z}).erase z ⊆ {v ∈ W | v ≠ z ∧ ¬ G.Adj z v} := by
        intro v hv
        obtain ⟨v1, v2⟩ := mem_erase.1 hv
        exact mem_filter.2 ⟨(mem_filter.1 v2).1, v1, hno v v2⟩
      have q1 := card_le_card this
      have q2 := card_erase_add_one hzQ
      have q3 := pt z hzQ'.1
      unfold mu at q3
      omega
    have hz2 := mem_filter.1 hz'
    have a1 := all z hzQ'.1 hzQ'.2.1 hzQ'.2.2
    have a2 := all z' hz2.1 hz2.2.1 hz2.2.2
    have hl := h.link_six p (mem_rest.1 hzQ'.1).1 (mem_rest.1 hz2.1).1 zz hzQ'.2.1 hzQ'.2.2 a1.1 a1.2
      hz2.2.1 hz2.2.2 a2.1 a2.2
    rcases hX _ hl (by omega) (by omega) with g | g | g <;> omega

theorem dense_sub {V : Type} {G : SimpleGraph V} {S W : Finset V} {d q : ℕ} (hS : S ⊆ W) (hd : ∀ v ∈ W, 3 * mu G W v + d ≤ q) :
    ∀ v ∈ S, 3 * mu G S v + d ≤ q := by
  intro v hv
  have := hd v (hS hv)
  have := mu_mono (G := G) hS v
  omega

/-- the points of the rest -/
theorem pts (h : Side G k u c f H) (hc : 9 ≤ c) (p : Top G k u c f H x y x' y') :
    ∀ v ∈ H \ {x, y, x', y'}, sur G k u c f v ≤ (#H - 2) / 3 ∧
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

theorem rest0 (h : Side G k u c f H) (hc : 9 ≤ c) (p : Top G k u c f H x y x' y') :
    ∀ d q, F1.den0 d q ((15 * c + 24 * u) / 8 - 3 * (k + 2)) ((#H - 2) / 3) (sur G k u c f x)
      (sur G k u c f y) (sur G k u c f x') (sur G k u c f y') = true →
      ∀ v ∈ H \ {x, y, x', y'}, 3 * mu G (H \ {x, y, x', y'}) v + d ≤ q := by
  intro d q hd v hv
  obtain ⟨e1, e2, e3, e4⟩ := h.pts hc p v hv
  have ad : ∀ a, non G v a = 0 → G.Adj v a := by
    intro a ha; by_contra hn; simp [non, hn] at ha
  exact F1.den0_spec hd e1 (fun g1 g2 => e2 (ad _ g1) (ad _ g2)) (fun g1 g2 => e3 (ad _ g1) (ad _ g2)) e4

theorem rest1 (h : Side G k u c f H) (hc : 9 ≤ c) (p : Top G k u c f H x y x' y') :
    ∀ d q, F1.den d q ((15 * c + 24 * u) / 8 - 3 * (k + 2)) ((#H - 2) / 3) (sur G k u c f x)
      (sur G k u c f y) (sur G k u c f x') (sur G k u c f y') (decide (G.Adj x x')) (decide (G.Adj x y'))
      (decide (G.Adj y x')) (decide (G.Adj y y')) = true →
      ∀ v ∈ H \ {x, y, x', y'}, 3 * mu G (H \ {x, y, x', y'}) v + d ≤ q := by
  intro d q hd v hv
  obtain ⟨e1, e2, e3, e4⟩ := h.pts hc p v hv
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

/-- the first two kinds of links -/
theorem top_first (h : Side G k u c f H) (hk : 11 ≤ k) (hc : 9 ≤ c)
    (p : Top G k u c f H x y x' y')
    (o1 : sur G k u c f y ≤ sur G k u c f x) (o2 : sur G k u c f y' ≤ sur G k u c f x')
    (hX : 2 * u ≤ sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 1)
    (g : F1.va (#H - 6) 6 (sur G k u c f x + 2 * F1.mn (sur G k u c f y) (((15 * c + 24 * u) / 8 - 3 * (k + 2)) - (sur G k u c f x + sur G k u c f y)))
      (sur G k u c f x' + 2 * F1.mn (sur G k u c f y') (((15 * c + 24 * u) / 8 - 3 * (k + 2)) - (sur G k u c f x' + sur G k u c f y'))) c u (sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y')
      (F1.den0 2 (#H - 6) ((15 * c + 24 * u) / 8 - 3 * (k + 2)) ((#H - 2) / 3) (sur G k u c f x) (sur G k u c f y) (sur G k u c f x') (sur G k u c f y'))
      (F1.den0 3 (#H - 6) ((15 * c + 24 * u) / 8 - 3 * (k + 2)) ((#H - 2) / 3) (sur G k u c f x) (sur G k u c f y) (sur G k u c f x') (sur G k u c f y')) = true ∨
      F1.va (#H - 4) 4 (2 * sur G k u c f x + sur G k u c f y) (2 * sur G k u c f x' + sur G k u c f y') c u (sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y')
      (F1.den0 2 (#H - 4) ((15 * c + 24 * u) / 8 - 3 * (k + 2)) ((#H - 2) / 3) (sur G k u c f x) (sur G k u c f y) (sur G k u c f x') (sur G k u c f y'))
      (F1.den0 3 (#H - 4) ((15 * c + 24 * u) / 8 - 3 * (k + 2)) ((#H - 2) / 3) (sur G k u c f x) (sur G k u c f y) (sur G k u c f x') (sur G k u c f y')) = true) : False := by
  have hH := h.cardH
  have hu := h.upos
  have hcu := h.cu
  have gap := h.two_u
  obtain ⟨z, hz, z', hz', z1, z2, z1', z2', hzz, xz, yz, xz', yz'⟩ := h.exists_zz (by omega) p.toPair
  have t1 := h.tri_le (by omega) p.hx p.hy hz p.xy xz yz
  have t2 := h.tri_le (by omega) p.hx' p.hy' hz' p.xy' xz' yz'
  have l1 := p.le_y hz z1 z2 xz.symm yz.symm
  have l2 := p.symm.le_y hz' z1' z2' xz'.symm yz'.symm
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
  have w1 := F1.le_mn l1 (show sur G k u c f z ≤
    (15 * c + 24 * u) / 8 - 3 * (k + 2) - (sur G k u c f x + sur G k u c f y) by omega)
  have w2 := F1.le_mn l2 (show sur G k u c f z' ≤
    (15 * c + 24 * u) / 8 - 3 * (k + 2) - (sur G k u c f x' + sur G k u c f y') by omega)
  have m1 := mu_mono (G := G) sub2 x
  have m2 := mu_mono (G := G) sub2 y
  have m3 := mu_mono (G := G) sub2 x'
  have m4 := mu_mono (G := G) sub2 y'
  have m5 := mu_mono (G := G) (sub2.trans sdiff_subset) z
  have m6 := mu_mono (G := G) (sub2.trans sdiff_subset) z'
  rcases g with g | g
  · refine h.va_false p.toPair rfl hX hS2 (fun hd => dense_sub sub2 (h.rest0 hc p _ _ hd))
      (fun hd => dense_sub sub2 (h.rest0 hc p _ _ hd))
      (fun e hg => h.link_zz p.toPair sub2 hz (by simp) z1 z2 xz yz hz' (by simp) z1' z2' xz' yz' hzz
        ?_ ?_ ?_ ?_ hg) g <;> omega
  · refine h.va_false p.toPair rfl hX (show #(H \ {x, y, x', y'}) = #H - 4 by omega) (h.rest0 hc p _ _)
      (h.rest0 hc p _ _) (fun e hg => h.link_pp p.toPair subset_rfl ?_ ?_ ?_ ?_ hg) g <;> omega

/-- the links that depend on which of the four points are joined -/
theorem top_second (h : Side G k u c f H) (hk : 11 ≤ k) (hc : 9 ≤ c)
    (p : Top G k u c f H x y x' y')
    (o1 : sur G k u c f y ≤ sur G k u c f x) (o2 : sur G k u c f y' ≤ sur G k u c f x')
    (hX : 2 * u ≤ sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 1)
    (g : F1.finA k u c (#H) ((15 * c + 24 * u) / 8 - 3 * (k + 2)) ((#H - 2) / 3) (sur G k u c f x) (sur G k u c f y) (sur G k u c f x') (sur G k u c f y')
      (decide (G.Adj x x')) (decide (G.Adj x y'))
      (decide (G.Adj y x')) (decide (G.Adj y y')) = true) : False := by
  have hH := h.cardH
  have hu := h.upos
  have hcu := h.cu
  have gap := h.two_u
  obtain ⟨z, hz, z', hz', z1, z2, z1', z2', hzz, xz, yz, xz', yz'⟩ := h.exists_zz (by omega) p.toPair
  have t1 := h.tri_le (by omega) p.hx p.hy hz p.xy xz yz
  have t2 := h.tri_le (by omega) p.hx' p.hy' hz' p.xy' xz' yz'
  have l1 := p.le_y hz z1 z2 xz.symm yz.symm
  have l2 := p.symm.le_y hz' z1' z2' xz'.symm yz'.symm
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
  have w1 := F1.le_mn l1 (show sur G k u c f z ≤
    (15 * c + 24 * u) / 8 - 3 * (k + 2) - (sur G k u c f x + sur G k u c f y) by omega)
  have w2 := F1.le_mn l2 (show sur G k u c f z' ≤
    (15 * c + 24 * u) / 8 - 3 * (k + 2) - (sur G k u c f x' + sur G k u c f y') by omega)
  have m1 := mu_mono (G := G) sub2 x
  have m2 := mu_mono (G := G) sub2 y
  have m3 := mu_mono (G := G) sub2 x'
  have m4 := mu_mono (G := G) sub2 y'
  have m5 := mu_mono (G := G) (sub2.trans sdiff_subset) z
  have m6 := mu_mono (G := G) (sub2.trans sdiff_subset) z'
  have g' := F1.finA_spec g rfl rfl rfl rfl rfl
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
  · refine h.va_false p.toPair rfl hX (show #(H \ {x, y, x', y'}) = #H - 4 by omega) (h.rest1 hc p _ _) (h.rest1 hc p _ _)
      (fun e hg => h.link_pp p.toPair subset_rfl ?_ ?_ ?_ ?_ hg) g <;> omega
  · refine h.va_false p.toPair rfl hX hS2 (fun hd => dense_sub sub2 (h.rest1 hc p _ _ hd)) (fun hd => dense_sub sub2 (h.rest1 hc p _ _ hd))
      (fun e hg => h.link_zz p.toPair sub2 hz (by simp) z1 z2 xz yz hz' (by simp) z1' z2' xz' yz' hzz
        ?_ ?_ ?_ ?_ hg) g <;> omega
  · refine h.va_false p.toPair rfl hX hS1 (fun hd => dense_sub sub1 (h.rest1 hc p _ _ hd)) (fun hd => dense_sub sub1 (h.rest1 hc p _ _ hd))
      (fun e hg => h.link_zp p.toPair sub1 hz (by simp) z1 z2 xz yz ?_ ?_ ?_ ?_ hg) g <;> omega

/-- the link with a common neighbour at the second edge only -/
theorem top_third (h : Side G k u c f H) (hk : 11 ≤ k) (hc : 9 ≤ c)
    (p : Top G k u c f H x y x' y')
    (o1 : sur G k u c f y ≤ sur G k u c f x) (o2 : sur G k u c f y' ≤ sur G k u c f x')
    (hX : 2 * u ≤ sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 1)
    (g : F1.finX k u c (#H) ((15 * c + 24 * u) / 8 - 3 * (k + 2)) ((#H - 2) / 3) (sur G k u c f x) (sur G k u c f y) (sur G k u c f x') (sur G k u c f y')
      (decide (G.Adj x x')) (decide (G.Adj x y'))
      (decide (G.Adj y x')) (decide (G.Adj y y')) = true) : False := by
  have hH := h.cardH
  have hu := h.upos
  have hcu := h.cu
  have gap := h.two_u
  obtain ⟨z, hz, z', hz', z1, z2, z1', z2', hzz, xz, yz, xz', yz'⟩ := h.exists_zz (by omega) p.toPair
  have t1 := h.tri_le (by omega) p.hx p.hy hz p.xy xz yz
  have t2 := h.tri_le (by omega) p.hx' p.hy' hz' p.xy' xz' yz'
  have l1 := p.le_y hz z1 z2 xz.symm yz.symm
  have l2 := p.symm.le_y hz' z1' z2' xz'.symm yz'.symm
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
  have w1 := F1.le_mn l1 (show sur G k u c f z ≤
    (15 * c + 24 * u) / 8 - 3 * (k + 2) - (sur G k u c f x + sur G k u c f y) by omega)
  have w2 := F1.le_mn l2 (show sur G k u c f z' ≤
    (15 * c + 24 * u) / 8 - 3 * (k + 2) - (sur G k u c f x' + sur G k u c f y') by omega)
  have m1 := mu_mono (G := G) sub2 x
  have m2 := mu_mono (G := G) sub2 y
  have m3 := mu_mono (G := G) sub2 x'
  have m4 := mu_mono (G := G) sub2 y'
  have m5 := mu_mono (G := G) (sub2.trans sdiff_subset) z
  have m6 := mu_mono (G := G) (sub2.trans sdiff_subset) z'
  unfold F1.finX at g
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
  generalize sur G k u c f x - F1.two (decide (G.Adj x x')) (decide (G.Adj x y')) = b1 at g r1
  generalize sur G k u c f y - F1.two (decide (G.Adj y x')) (decide (G.Adj y y')) = b2 at g r2
  generalize sur G k u c f x' - F1.two (decide (G.Adj x x')) (decide (G.Adj y x')) = b3 at g r3
  generalize sur G k u c f y' - F1.two (decide (G.Adj x y')) (decide (G.Adj y y')) = b4 at g r4
  have x1 := F1.mx_l b1 b2
  have x2 := F1.mx_r b1 b2
  have x3 := F1.mx_l b3 b4
  have x4 := F1.mx_r b3 b4
  have hS1' := card_del zW' (n := #H - 5) (by omega)
  have sub1' : (H \ {x, y, x', y'}) \ {z'} ⊆ H \ {x, y, x', y'} := sdiff_subset
  have n1 := mu_mono (G := G) sub1' x
  have n2 := mu_mono (G := G) sub1' y
  have n3 := mu_mono (G := G) sub1' x'
  have n4 := mu_mono (G := G) sub1' y'
  have n5 := mu_mono (G := G) (sub1'.trans sdiff_subset) z'
  refine h.va_false p.toPair rfl hX hS1' (fun hd => dense_sub sub1' (h.rest1 hc p _ _ hd))
    (fun hd => dense_sub sub1' (h.rest1 hc p _ _ hd))
    (fun e hg => (h.link_zp p.toPair.symm (S := (H \ {x, y, x', y'}) \ {z'})
      (by rw [Pair.set_symm (x := x) (y := y) (x' := x') (y' := y')]; exact sub1') hz' (by simp) z1' z2' xz' yz' ?_ ?_ ?_ ?_
      (good_symm hg)).symm) g <;> omega

/-- **The largest pair of disjoint heavy edges**, for 17 points outside a cycle of 16. -/
theorem top_x (h : Side G k u c f H) (hk : k = 11) (hu7 : u = 7) (hc : c = 16)
    (p : Top G k u c f H x y x' y')
    (o1 : sur G k u c f y ≤ sur G k u c f x) (o2 : sur G k u c f y' ≤ sur G k u c f x')
    (o3 : sur G k u c f x' ≤ sur G k u c f x)
    (hX : 2 * u ≤ sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 1) :
    False := by
  have hH := h.cardH
  have eT : (15 * c + 24 * u) / 8 - 3 * (k + 2) = 12 := by omega
  have eM : (#H - 2) / 3 = 5 := by omega
  have eH : #H = 17 := by omega
  rcases F1.fin_cases' hk hu7 hc eH eT eM (by have := h.sur_le p.hx; omega) o1 o3 o2 with
    hf | ⟨q1, q2, q3, q4⟩ | hg
  · have hf' := F1.fin_spec hf (show 2 * k + 1 - u = c by omega) (show k + u - 1 = #H by omega)
      rfl rfl rfl
    rcases hf' with g | g | g | g | g | g | g | g
    · have := p.e1; omega
    · have := p.e2; omega
    · omega
    · have := h.exists_zz (by omega) p.toPair
      obtain ⟨z, hz, z', hz', z1, z2, z1', z2', hzz, xz, yz, xz', yz'⟩ := this
      have := h.tri_le (by omega) p.hx p.hy hz p.xy xz yz
      omega
    · have := h.exists_zz (by omega) p.toPair
      obtain ⟨z, hz, z', hz', z1, z2, z1', z2', hzz, xz, yz, xz', yz'⟩ := this
      have := h.tri_le (by omega) p.hx' p.hy' hz' p.xy' xz' yz'
      omega
    · exact h.top_first (by omega) (by omega) p o1 o2 hX (Or.inl g)
    · exact h.top_first (by omega) (by omega) p o1 o2 hX (Or.inr g)
    · exact h.top_second (by omega) (by omega) p o1 o2 hX (g _ _ _ _)
  · exact h.no_4444 hk hu7 hc p q1 q2 q3 q4
  · rcases hg (decide (G.Adj x x')) (decide (G.Adj x y')) (decide (G.Adj y x')) (decide (G.Adj y y'))
      with g | g | ⟨q1, q2, q3, q4, -⟩
    · exact h.top_second (by omega) (by omega) p o1 o2 hX g
    · exact h.top_third (by omega) (by omega) p o1 o2 hX g
    · refine h.no_5343 hk hu7 hc p.toPair q1 q2 q3 q4 (fun v hv => ?_) fun v hv g1 g2 => ?_
      · obtain ⟨e1, e2, e3, e4⟩ := h.pts (by omega) p v hv
        by_cases a1 : G.Adj v x ∧ G.Adj v y
        · have := e2 a1.1 a1.2; omega
        by_cases a2 : G.Adj v x' ∧ G.Adj v y'
        · have := e3 a2.1 a2.2; omega
        have f1 : 1 ≤ non G v x + non G v y := by
          unfold non; by_cases a : G.Adj v x <;> by_cases b : G.Adj v y <;> simp_all
        have f2 : 1 ≤ non G v x' + non G v y' := by
          unfold non; by_cases a : G.Adj v x' <;> by_cases b : G.Adj v y' <;> simp_all
        omega
      · have := ((h.pts (by omega) p v hv).2.1 g1 g2).1
        omega

theorem top_no' (h : Side G k u c f H) (hk : 11 ≤ k) (p : Top G k u c f H x y x' y') :
    sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 2 ≤ 2 * u := by
  have main : ∀ {x y x' y' : V}, Top G k u c f H x y x' y' → sur G k u c f y ≤ sur G k u c f x →
      sur G k u c f y' ≤ sur G k u c f x' → sur G k u c f x' ≤ sur G k u c f x →
      sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 2 ≤ 2 * u := by
    intro x y x' y' p o1 o2 o3
    by_contra hcon
    by_cases h16 : c ≤ 16
    · have := h.cu
      have := h.two_u
      exact h.top_x (by omega) (by omega) (by omega) p o1 o2 o3 (by omega)
    have hc : 17 ≤ c := by omega
    by_cases hc' : c ≤ 32
    · exact h.top_small (by omega) hc hc' p o1 o2 o3 (by omega)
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

theorem pair_le' (h : Side G k u c f H) (hk : 11 ≤ k) (p : Pair G k u c f H x y x' y') :
    sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y' + 2 ≤ 2 * u := by
  obtain ⟨a, b, a', b', t⟩ := Top.exists_top p
  have := t.top _ _ _ _ p
  have := h.top_no' hk t
  omega

theorem pair_place' (h : Side G k u c f H) (hk : 11 ≤ k) (p : Pair G k u c f H x y x' y')
    (o1 : sur G k u c f y ≤ sur G k u c f x) (o2 : sur G k u c f y' ≤ sur G k u c f x') :
    ∃ o, Meet G f x y o ∧ Meet G f x' y' o := by
  have hH := h.cardH
  have hu := h.upos
  have hcu := h.cu
  have gap := h.two_u
  have hs := h.pair_le' hk p
  have e1 := p.e1
  have e2 := p.e2
  have t : Top G k u c f H x y x' y' := ⟨p, fun a b a' b' q => by have := h.pair_le' hk q; omega⟩
  have d8 := h.dens8 t (fun v _ _ _ h3 => by omega) (fun v _ _ _ h3 => by omega)
  obtain ⟨z, hz, z', hz', z1, z2, z1', z2', hzz, xz, yz, xz', yz'⟩ := h.exists_zz (by omega) p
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

/-- **Lemma on two heavy edges**, for every `k ≥ 11`. -/
theorem two_heavy' (h : Side G k u c f H) (hk : 11 ≤ k) (hx : x ∈ H) (hy : y ∈ H)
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
  have hs := h.pair_le' hk p
  have e1 := p.e1
  have e2 := p.e2
  refine ⟨by omega, by omega, ?_⟩
  rcases le_total (sur G k u c f y) (sur G k u c f x) with o1 | o1 <;>
    rcases le_total (sur G k u c f y') (sur G k u c f x') with o2 | o2
  · exact h.pair_place' hk p o1 o2
  · obtain ⟨o, g1, g2⟩ := h.pair_place' hk p.symm.flip.symm o1 o2; exact ⟨o, g1, g2.flip⟩
  · obtain ⟨o, g1, g2⟩ := h.pair_place' hk p.flip o1 o2; exact ⟨o, g1.flip, g2⟩
  · obtain ⟨o, g1, g2⟩ := h.pair_place' hk p.symm.flip.symm.flip o1 o2; exact ⟨o, g1.flip, g2.flip⟩

end Side

end Posa
