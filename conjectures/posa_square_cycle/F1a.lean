import conjectures.posa_square_cycle.Thru

/-!
Two edges `xy`, `x'y'` of `H`, linked through nearly all other points of `H`: straight, or with a
common neighbour of the two points added at an end.
-/

namespace Posa

open Finset Classical

/-- the surplus `m(x) = d(x) - w` -/
noncomputable def sur {V : Type} (G : SimpleGraph V) (k u c : ℕ) (f : ℕ → V) (x : V) : ℕ :=
  deg G c f x + u - (k + 2)

/-- one point of `x, y, x', y'` that `v` misses counts one -/
noncomputable def non {V : Type} (G : SimpleGraph V) (v x : V) : ℕ := if G.Adj v x then 0 else 1

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}

theorem sur_eq (h : Side G k u c f H) {x : V} (hx : x ∈ H) :
    deg G c f x + u = k + 2 + sur G k u c f x := by
  have := h.deg_ge hx; unfold sur; omega

theorem mu_le_sur (h : Side G k u c f H) {x : V} (hx : x ∈ H) : mu G H x ≤ sur G k u c f x := by
  have := h.deg_ge hx; unfold sur; omega

theorem sur_le (h : Side G k u c f H) {x : V} (hx : x ∈ H) : 3 * sur G k u c f x + 2 ≤ #H := by
  have := h.deg_le hx; have := h.sur_eq hx; omega

/-- triangles -/
theorem tri (h : Side G k u c f H) (hc : 7 ≤ c) {x y z : V} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    8 * (3 * (k + 2) + sur G k u c f x + sur G k u c f y + sur G k u c f z) ≤ 15 * c + 24 * u := by
  have := h.opt.tri15 hc (h.out hx) (h.out hy) (h.out hz) xy xz yz
  have := h.sur_eq hx; have := h.sur_eq hy; have := h.sur_eq hz
  omega

theorem four (h : Side G k u c f H) (hc : 9 ≤ c) {x y z w : V} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (hw : w ∈ H) (xy : G.Adj x y) (xz : G.Adj x z) (xw : G.Adj x w) (yz : G.Adj y z) (yw : G.Adj y w)
    (zw : G.Adj z w) : 16 * (4 * (k + 2) + sur G k u c f x + sur G k u c f y + sur G k u c f z +
      sur G k u c f w) ≤ 39 * c + 64 * u := by
  have := h.opt.four39 hc (h.out hx) (h.out hy) (h.out hz) (h.out hw) xy xz xw yz yw zw
  have := h.sur_eq hx; have := h.sur_eq hy; have := h.sur_eq hz; have := h.sur_eq hw
  omega

/-- what a link of length `L` gives -/
theorem linked_ar (h : Side G k u c f H) {x y x' y' : V} (hx : x ∈ H) (hy : y ∈ H) (hx' : x' ∈ H)
    (hy' : y' ∈ H) {L X : ℕ} (hX : X = sur G k u c f x + sur G k u c f y + sur G k u c f x' +
      sur G k u c f y') (e1 : u ≤ sur G k u c f x + sur G k u c f y + 1)
    (e2 : u ≤ sur G k u c f x' + sur G k u c f y' + 1) (e3 : 2 * u ≤ X + 1)
    (hl : Linked G f L x y x' y') (h5 : 5 ≤ L) (hc : L < c) :
    2 * L + 2 * X + 4 ≤ c + 4 * u ∨ (X + 4 + 2 * L ≤ c + 2 * u ∧ 2 * X + 2 + 2 * L ≤ c + 4 * u) ∨
      (X + 3 + 3 * L ≤ c + 2 * u ∧ 2 * X + 3 * L ≤ c + 4 * u + 3) := by
  have d1 := h.sur_eq hx
  have d2 := h.sur_eq hy
  have d3 := h.sur_eq hx'
  have d4 := h.sur_eq hy'
  have hcu := h.cu
  obtain ⟨r, hr⟩ : ∃ r, deg G c f x + deg G c f y = c + r :=
    ⟨deg G c f x + deg G c f y - c, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r, deg G c f x' + deg G c f y' = c + r :=
    ⟨deg G c f x' + deg G c f y' - c, by omega⟩
  obtain ⟨a, b, a', b', _, _, h2⟩ := linked_two h.opt hl hc (h.out hx) (h.out hy)
    (h.out hx') (h.out hy') (by omega) (by omega) hr hr'
  rcases h2.main (by omega) (by omega) (by omega) (by omega) with h3 | ⟨n, n2, h3, h4⟩
  · left; omega
  · right
    obtain ⟨l, rfl⟩ : ∃ l, L = l + 5 := ⟨L - 5, by omega⟩
    push_cast at h3 h4
    rcases Nat.lt_or_ge n 3 with hn | hn
    · obtain rfl : n = 2 := by omega
      left; push_cast at h3 h4; omega
    · right
      have n3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
      have e4 : (3 : ℤ) * (l + 5 - 1) ≤ n * (l + 5 - 1) :=
        mul_le_mul_of_nonneg_right n3 (by omega)
      have e5 : (3 : ℤ) * (l + 5 - 5) ≤ n * (l + 5 - 5) := mul_le_mul_of_nonneg_right n3 (by omega)
      omega

/-- a shorter link is enough -/
theorem _root_.Posa.Linked.mono {L L' : ℕ} {x y x' y' : V} (hl : Linked G f L x y x' y')
    (h : L' ≤ L) : Linked G f L' x y x' y' := fun p q p' q' h1 h2 => by
  obtain ⟨P, hP, hL⟩ := hl p q p' q' h1 h2; exact ⟨P, hP, by omega⟩

/-- two ends, in both orientations, and a dense set between them -/
theorem linked_ends (h : Side G k u c f H) {S : Finset V} (hS : S ⊆ H) {x y x' y' : V}
    {s s' e n n' : ℕ} {Z Z' : Finset V} (hZ : Disjoint Z Z')
    (h1 : ∀ p q, ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) → ∃ E, End G H S p q s E ∧ E.length = n ∧
      ∀ v ∈ E, v ∈ Z)
    (h2 : ∀ p q, ((p = x' ∧ q = y') ∨ (p = y' ∧ q = x')) → ∃ E, End G H S p q s' E ∧ E.length = n' ∧
      ∀ v ∈ E, v ∈ Z') (hg : Good G S s s' e) : Linked G f (e + n + n') x y x' y' := by
  intro p q p' q' hp hp'
  obtain ⟨E, e1, e2, e3⟩ := h1 p q hp
  obtain ⟨E', e1', e2', e3'⟩ := h2 p' q' hp'
  obtain ⟨P, hP, hL, -⟩ := h.path_ends hS e1 e1'
    (fun v hv hv' => disjoint_left.1 hZ (e3 v hv) (e3' v hv')) hg
  exact ⟨P, hP, by omega⟩

omit [Fintype V] in
/-- the end `xy` itself -/
theorem end_two {S : Finset V} {x y : V} {s : ℕ} (hx : x ∈ H) (hy : y ∈ H) (hxS : x ∉ S) (hyS : y ∉ S)
    (hxy : G.Adj x y) (h1 : mu G S x + 2 * mu G S y ≤ s) (h2 : mu G S y + 2 * mu G S x ≤ s) :
    ∀ p q, ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) → ∃ E, End G H S p q s E ∧ E.length = 2 ∧
      ∀ v ∈ E, v ∈ ({x, y} : Finset V) := by
  rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨[p, q], ⟨⟨[], rfl⟩, ⟨[], p, q, rfl, h1⟩, hxy, by simp [hxy.ne], by simp [*]⟩, rfl, by simp⟩
  · exact ⟨[p, q], ⟨⟨[], rfl⟩, ⟨[], p, q, rfl, h2⟩, hxy.symm, by simp [hxy.ne'], by simp [*]⟩, rfl,
      by simp⟩

omit [Fintype V] in
/-- the end `xy` with a common neighbour `z` -/
theorem end_three {S : Finset V} {x y z : V} {s : ℕ} (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
    (hxS : x ∉ S) (hyS : y ∉ S) (hzS : z ∉ S) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (h1 : mu G S x + 2 * mu G S z ≤ s) (h2 : mu G S y + 2 * mu G S z ≤ s) :
    ∀ p q, ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) → ∃ E, End G H S p q s E ∧ E.length = 3 ∧
      ∀ v ∈ E, v ∈ ({x, y, z} : Finset V) := by
  rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨[p, q, z], ⟨⟨[z], rfl⟩, ⟨[p], q, z, rfl, h2⟩, ⟨hxy, hxz, hyz⟩,
      by simp [hxy.ne, hxz.ne, hyz.ne], by simp [*]⟩, rfl, by simp⟩
  · exact ⟨[p, q, z], ⟨⟨[z], rfl⟩, ⟨[p], q, z, rfl, h1⟩, ⟨hxy.symm, hyz, hxz⟩,
      by simp [hxy.ne', hxz.ne, hyz.ne], by simp [*]⟩, rfl, by simp⟩

omit [Fintype V] in
/-- the misses in `H` split -/
theorem mu_four {x y x' y' v : V} (hn : [x, y, x', y'].Nodup) (hW : {x, y, x', y'} ⊆ H)
    (hv : v ∈ H) (h1 : v ≠ x) (h2 : v ≠ y) (h3 : v ≠ x') (h4 : v ≠ y') :
    mu G (H \ {x, y, x', y'}) v + non G v x + non G v y + non G v x' + non G v y' = mu G H v := by
  have e1 := mu_union (G := G) (S := H \ {x, y, x', y'}) (T := {x, y, x', y'}) sdiff_disjoint v
  rw [sdiff_union_of_subset hW] at e1
  rw [e1]
  have e2 : mu G {x, y, x', y'} v = non G v x + non G v y + non G v x' + non G v y' := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rw [mu, card_filter, sum_insert (by simp; tauto), sum_insert (by simp; tauto),
      sum_insert (by simp; tauto), sum_singleton]
    simp only [non, h1.symm, h2.symm, h3.symm, h4.symm, ne_eq, not_false_eq_true, true_and]
    by_cases g1 : G.Adj v x <;> by_cases g2 : G.Adj v y <;> by_cases g3 : G.Adj v x' <;>
      by_cases g4 : G.Adj v y' <;> simp [g1, g2, g3, g4]
  omega

omit [Fintype V] in
/-- the misses of `x` itself -/
theorem mu_self {x y x' y' : V} (hn : [x, y, x', y'].Nodup) (hW : {x, y, x', y'} ⊆ H)
    (hxy : G.Adj x y) : mu G (H \ {x, y, x', y'}) x + non G x x' + non G x y' = mu G H x := by
  have e1 := mu_union (G := G) (S := H \ {x, y, x', y'}) (T := {x, y, x', y'}) sdiff_disjoint x
  rw [sdiff_union_of_subset hW] at e1
  rw [e1]
  have e2 : mu G {x, y, x', y'} x = non G x x' + non G x y' := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := hn
    rw [mu, card_filter, sum_insert (by simp; tauto), sum_insert (by simp; tauto),
      sum_insert (by simp; tauto), sum_singleton]
    simp only [non, Ne.symm n2, Ne.symm n3, ne_eq, not_true_eq_false, false_and, not_false_eq_true,
      true_and, hxy, and_false, ite_false]
    by_cases g3 : G.Adj x x' <;> by_cases g4 : G.Adj x y' <;> simp [g3, g4]
  omega

end Side

end Posa
