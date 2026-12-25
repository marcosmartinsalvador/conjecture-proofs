import conjectures.posa_square_cycle.F1a
import conjectures.posa_square_cycle.F1fin
import conjectures.posa_square_cycle.Gap

/-!
Two disjoint heavy edges of `H`, first part: common neighbours, the three links, and what a pair with
the largest total surplus says about the other points.
-/

namespace Posa

open Finset Classical

/-- two disjoint edges of `H`, each with surplus at least `u - 1` -/
structure Pair {V : Type} (G : SimpleGraph V) (k u c : ℕ) (f : ℕ → V) (H : Finset V)
    (x y x' y' : V) : Prop where
  hx : x ∈ H
  hy : y ∈ H
  hx' : x' ∈ H
  hy' : y' ∈ H
  xy : G.Adj x y
  xy' : G.Adj x' y'
  nd : [x, y, x', y'].Nodup
  e1 : u ≤ sur G k u c f x + sur G k u c f y + 1
  e2 : u ≤ sur G k u c f x' + sur G k u c f y' + 1

theorem nb_dec {V : Type} (G : SimpleGraph V) (v x : V) : F1.nb (decide (G.Adj v x)) = non G v x := by
  by_cases h : G.Adj v x <;> simp [h, F1.nb, non]

theorem non_comm {V : Type} (G : SimpleGraph V) (v x : V) : non G v x = non G x v := by
  simp only [non, G.adj_comm]

namespace Pair

variable {V : Type} {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V} {x y x' y' : V}

theorem flip (p : Pair G k u c f H x y x' y') : Pair G k u c f H y x x' y' :=
  ⟨p.hy, p.hx, p.hx', p.hy', p.xy.symm, p.xy', by have := p.nd; simp at this ⊢; tauto,
    by have := p.e1; omega, p.e2⟩

theorem symm (p : Pair G k u c f H x y x' y') : Pair G k u c f H x' y' x y :=
  ⟨p.hx', p.hy', p.hx, p.hy, p.xy', p.xy, by
    have := p.nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this ⊢
    obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := this
    exact ⟨⟨n6, Ne.symm n2, Ne.symm n4⟩, ⟨Ne.symm n3, Ne.symm n5⟩, n1, by simp⟩, p.e2, p.e1⟩

theorem sub (p : Pair G k u c f H x y x' y') : {x, y, x', y'} ⊆ H := by
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  exacts [p.hx, p.hy, p.hx', p.hy']

theorem set_symm : ({x', y', x, y} : Finset V) = {x, y, x', y'} := by
  ext v; simp only [mem_insert, mem_singleton]; tauto

theorem set_flip : ({y, x, x', y'} : Finset V) = {x, y, x', y'} := by
  ext v; simp only [mem_insert, mem_singleton]; tauto

theorem card_rest (p : Pair G k u c f H x y x' y') : #(H \ {x, y, x', y'}) + 4 = #H := by
  have h1 := card_sdiff_add_card_eq_card p.sub
  have h2 : #({x, y, x', y'} : Finset V) = 4 := by
    have := List.toFinset_card_of_nodup p.nd
    simpa using this
  omega

end Pair

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}

/-- a common neighbour in `H` outside a small set -/
theorem common {x y : V} {D : Finset V} (hD : #D + mu G H x + mu G H y + 2 < #H) :
    ∃ z ∈ H, z ∉ D ∧ G.Adj x z ∧ G.Adj y z := by
  by_contra hcon
  push Not at hcon
  have : H ⊆ ({x, y} ∪ D) ∪ ({v ∈ H | v ≠ x ∧ ¬ G.Adj x v} ∪ {v ∈ H | v ≠ y ∧ ¬ G.Adj y v}) := by
    intro v hv
    simp only [mem_union, mem_insert, mem_singleton, mem_filter]
    by_cases g1 : v = x
    · tauto
    by_cases g2 : v = y
    · tauto
    by_cases g3 : v ∈ D
    · tauto
    by_cases g4 : G.Adj x v
    · have := hcon v hv g3 g4; tauto
    · tauto
  have h1 := card_le_card this
  have h2 := card_union_le (({x, y} : Finset V) ∪ D)
    ({v ∈ H | v ≠ x ∧ ¬ G.Adj x v} ∪ {v ∈ H | v ≠ y ∧ ¬ G.Adj y v})
  have h3 := card_union_le ({x, y} : Finset V) D
  have h4 := card_union_le ({v ∈ H | v ≠ x ∧ ¬ G.Adj x v} : Finset V) {v ∈ H | v ≠ y ∧ ¬ G.Adj y v}
  have h5 : #({x, y} : Finset V) ≤ 2 := card_le_two
  unfold mu at hD
  omega

variable {x y x' y' z z' : V}

/-- the misses of the four points in the rest -/
theorem rest_ends (h : Side G k u c f H) (p : Pair G k u c f H x y x' y') :
    mu G (H \ {x, y, x', y'}) x + non G x x' + non G x y' ≤ sur G k u c f x ∧
    mu G (H \ {x, y, x', y'}) y + non G y x' + non G y y' ≤ sur G k u c f y ∧
    mu G (H \ {x, y, x', y'}) x' + non G x x' + non G y x' ≤ sur G k u c f x' ∧
    mu G (H \ {x, y, x', y'}) y' + non G x y' + non G y y' ≤ sur G k u c f y' := by
  have a1 := mu_self p.nd p.sub p.xy
  have a2 := mu_self p.flip.nd p.flip.sub p.flip.xy
  have a3 := mu_self p.symm.nd p.symm.sub p.symm.xy
  have a4 := mu_self p.symm.flip.nd p.symm.flip.sub p.symm.flip.xy
  rw [Pair.set_flip] at a2
  rw [Pair.set_symm] at a3
  rw [Pair.set_flip, Pair.set_symm] at a4
  rw [non_comm G x' x, non_comm G x' y] at a3
  rw [non_comm G y' x, non_comm G y' y] at a4
  have b1 := h.mu_le_sur p.hx
  have b2 := h.mu_le_sur p.hy
  have b3 := h.mu_le_sur p.hx'
  have b4 := h.mu_le_sur p.hy'
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem not_rest {A : Finset V} {S : Finset V} (hS : S ⊆ H \ A) {v : V} (hv : v ∈ A) : v ∉ S :=
  fun h => (mem_sdiff.1 (hS h)).2 hv

/-- straight -/
theorem link_pp (h : Side G k u c f H) (p : Pair G k u c f H x y x' y') {S : Finset V}
    (hS : S ⊆ H \ {x, y, x', y'}) {s s' e : ℕ} (h1 : mu G S x + 2 * mu G S y ≤ s)
    (h2 : mu G S y + 2 * mu G S x ≤ s) (h3 : mu G S x' + 2 * mu G S y' ≤ s')
    (h4 : mu G S y' + 2 * mu G S x' ≤ s') (hg : Good G S s s' e) :
    Linked G f (e + 4) x y x' y' := by
  have nd := p.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  refine h.linked_ends (hS.trans sdiff_subset) (Z := {x, y}) (Z' := {x', y'}) ?_
    (end_two p.hx p.hy (not_rest hS (by simp)) (not_rest hS (by simp)) p.xy h1 h2)
    (end_two p.hx' p.hy' (not_rest hS (by simp)) (not_rest hS (by simp)) p.xy' h3 h4) hg
  simp [disjoint_left]; tauto

/-- with a common neighbour `z` of `x`, `y` -/
theorem link_zp (h : Side G k u c f H) (p : Pair G k u c f H x y x' y') {S : Finset V}
    (hS : S ⊆ H \ {x, y, x', y'}) (hz : z ∈ H) (hzS : z ∉ S) (z1 : z ≠ x') (z2 : z ≠ y')
    (xz : G.Adj x z) (yz : G.Adj y z)
    {s s' e : ℕ} (h1 : mu G S x + 2 * mu G S z ≤ s)
    (h2 : mu G S y + 2 * mu G S z ≤ s) (h3 : mu G S x' + 2 * mu G S y' ≤ s')
    (h4 : mu G S y' + 2 * mu G S x' ≤ s') (hg : Good G S s s' e) :
    Linked G f (e + 5) x y x' y' := by
  have nd := p.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  refine h.linked_ends (hS.trans sdiff_subset) (Z := {x, y, z}) (Z' := {x', y'}) (n := 3) (n' := 2) ?_
    (end_three p.hx p.hy hz (not_rest hS (by simp)) (not_rest hS (by simp)) hzS p.xy xz yz h1 h2)
    (end_two p.hx' p.hy' (not_rest hS (by simp)) (not_rest hS (by simp)) p.xy' h3 h4) hg
  simp [disjoint_left]; tauto

/-- with a common neighbour at both ends -/
theorem link_zz (h : Side G k u c f H) (p : Pair G k u c f H x y x' y') {S : Finset V}
    (hS : S ⊆ H \ {x, y, x', y'}) (hz : z ∈ H) (hzS : z ∉ S) (z1 : z ≠ x') (z2 : z ≠ y')
    (xz : G.Adj x z) (yz : G.Adj y z) (hz' : z' ∈ H) (hzS' : z' ∉ S) (z1' : z' ≠ x) (z2' : z' ≠ y)
    (xz' : G.Adj x' z') (yz' : G.Adj y' z') (hzz : z' ≠ z)
    {s s' e : ℕ} (h1 : mu G S x + 2 * mu G S z ≤ s)
    (h2 : mu G S y + 2 * mu G S z ≤ s) (h3 : mu G S x' + 2 * mu G S z' ≤ s')
    (h4 : mu G S y' + 2 * mu G S z' ≤ s') (hg : Good G S s s' e) :
    Linked G f (e + 6) x y x' y' := by
  have nd := p.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  refine h.linked_ends (hS.trans sdiff_subset) (Z := {x, y, z}) (Z' := {x', y', z'}) (n := 3) (n' := 3)
    ?_
    (end_three p.hx p.hy hz (not_rest hS (by simp)) (not_rest hS (by simp)) hzS p.xy xz yz h1 h2)
    (end_three p.hx' p.hy' hz' (not_rest hS (by simp)) (not_rest hS (by simp)) hzS' p.xy' xz' yz' h3 h4)
    hg
  simp [disjoint_left]; tauto

end Side

/-- a pair of disjoint heavy edges with the largest total surplus -/
structure Top {V : Type} (G : SimpleGraph V) (k u c : ℕ) (f : ℕ → V) (H : Finset V)
    (x y x' y' : V) : Prop extends Pair G k u c f H x y x' y' where
  top : ∀ a b a' b', Pair G k u c f H a b a' b' →
    sur G k u c f a + sur G k u c f b + sur G k u c f a' + sur G k u c f b' ≤
    sur G k u c f x + sur G k u c f y + sur G k u c f x' + sur G k u c f y'

namespace Top

variable {V : Type} {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V} {x y x' y' : V}

theorem flip (p : Top G k u c f H x y x' y') : Top G k u c f H y x x' y' :=
  ⟨p.toPair.flip, fun a b a' b' h => by have := p.top a b a' b' h; omega⟩

theorem symm (p : Top G k u c f H x y x' y') : Top G k u c f H x' y' x y :=
  ⟨p.toPair.symm, fun a b a' b' h => by have := p.top a b a' b' h; omega⟩

/-- a common neighbour of `x` and `y` has at most the surplus of `y` -/
theorem le_y (p : Top G k u c f H x y x' y') {v : V} (hv : v ∈ H) (h1 : v ≠ x') (h2 : v ≠ y')
    (h3 : G.Adj v x) (h4 : G.Adj v y) : sur G k u c f v ≤ sur G k u c f y := by
  by_contra hcon
  have := p.top x v x' y' ⟨p.hx, hv, p.hx', p.hy', h3.symm, p.xy', by
    have := p.nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this ⊢
    have := h3.ne
    tauto, by have := p.e1; omega, p.e2⟩
  omega

theorem exists_top [Fintype V] (p : Pair G k u c f H x y x' y') : ∃ a b a' b', Top G k u c f H a b a' b' := by
  obtain ⟨⟨a, b, a', b'⟩, h1, h2⟩ := Finset.exists_max_image
    ({q | Pair G k u c f H q.1 q.2.1 q.2.2.1 q.2.2.2} : Finset (V × V × V × V))
    (fun q => sur G k u c f q.1 + sur G k u c f q.2.1 + sur G k u c f q.2.2.1 + sur G k u c f q.2.2.2)
    ⟨(x, y, x', y'), by simpa using p⟩
  simp only [mem_filter, mem_univ, true_and] at h1 h2
  exact ⟨a, b, a', b', h1, fun a1 b1 a2 b2 h => h2 (a1, b1, a2, b2) h⟩

end Top

end Posa
