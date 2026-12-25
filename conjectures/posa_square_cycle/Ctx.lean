import conjectures.posa_square_cycle.Link

/-!
The setting of Theorem B: an optimal square cycle on `c` points, the set `H` of the other points,
at least one and fewer than `n/3` of them, and square paths through every dense enough subset.
-/

namespace Posa

open Finset Classical

variable {V : Type*}

/-- the number of points of `S`, other than `x`, that are not joined to `x` -/
noncomputable def mu (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
  #{y ∈ S | y ≠ x ∧ ¬ G.Adj x y}

structure Ctx [Fintype V] (G : SimpleGraph V) (k c : ℕ) (f : ℕ → V) (H : Finset V) : Prop where
  opt : Opt G c f
  mem : ∀ v, v ∈ H ↔ ∀ t, f t ≠ v
  card : c + #H = 3 * k
  small : #H + 1 ≤ k
  pos : 1 ≤ #H
  univ : Fintype.card V = 3 * k
  min : ∀ v, 2 * k ≤ #{y | G.Adj v y}
  ih : ∀ S : Finset V, 2 ≤ #S → #S + 1 < 3 * k → (∀ s ∈ S, 3 * mu G S s + 2 ≤ #S) →
    ∃ l : List V, SqP G l ∧ l.Nodup ∧ ∀ v, v ∈ l ↔ v ∈ S

namespace Ctx

variable [Fintype V] {G : SimpleGraph V} {k c : ℕ} {f : ℕ → V} {H : Finset V}

theorem out (h : Ctx G k c f H) {x : V} (hx : x ∈ H) : ∀ t, f t ≠ x := (h.mem x).1 hx

/-- the points of the cycle -/
theorem compl (h : Ctx G k c f H) : Hᶜ = (range c).image f := by
  have h3 := h.opt.three
  ext v
  simp only [mem_compl, h.mem, not_forall, not_not, mem_image, mem_range]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t % c, Nat.mod_lt _ (by omega), by rw [h.opt.toCycF.mod, ht]⟩
  · rintro ⟨t, _, ht⟩; exact ⟨t, ht⟩

theorem inj (h : Ctx G k c f H) : Set.InjOn f (range c : Finset ℕ) := by
  intro s hs t ht hst
  simp only [coe_range, Set.mem_Iio] at hs ht
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd hst (h.opt.inj s t h1 (by omega))
  · exact h1
  · exact absurd hst.symm (h.opt.inj t s h1 (by omega))

theorem deg_eq (h : Ctx G k c f H) (x : V) : deg G c f x = #{y ∈ Hᶜ | G.Adj x y} := by
  rw [h.compl, filter_image, card_image_of_injOn (h.inj.mono (coe_subset.2 (filter_subset _ _)))]
  rw [deg, card_filter]
  exact sum_congr rfl fun t _ => rfl

theorem nbr_split (h : Ctx G k c f H) (x : V) :
    #{y | G.Adj x y} = deg G c f x + #{y ∈ H | G.Adj x y} := by
  rw [h.deg_eq, add_comm, ← card_union_of_disjoint]
  · congr 1; ext y; simp only [mem_filter, mem_union, mem_compl, mem_univ, true_and]; tauto
  · exact disjoint_filter_filter disjoint_compl_right

omit [Fintype V] in
theorem mu_split {S : Finset V} {x : V} (hx : x ∈ S) :
    #{y ∈ S | G.Adj x y} + mu G S x + 1 = #S := by
  have h1 : S = insert x ({y ∈ S | G.Adj x y} ∪ {y ∈ S | y ≠ x ∧ ¬ G.Adj x y}) := by
    ext y; simp only [mem_insert, mem_union, mem_filter]
    by_cases h : y = x
    · subst h; simp [hx]
    · tauto
  conv_rhs => rw [h1]
  rw [card_insert_of_notMem (by simp), card_union_of_disjoint]
  · rfl
  · rw [disjoint_left]; intro y; simp only [mem_filter]; tauto

/-- lower bound for the number of neighbours on the cycle -/
theorem deg_ge (h : Ctx G k c f H) {x : V} (hx : x ∈ H) :
    2 * k + 1 + mu G H x ≤ deg G c f x + #H := by
  have h1 := h.min x
  rw [h.nbr_split] at h1
  have := mu_split (G := G) hx
  omega

theorem mu_le (h : Ctx G k c f H) {x : V} (hx : x ∈ H) : 3 * mu G H x + 2 ≤ #H := by
  have h1 := h.deg_ge hx
  have h2 := h.opt.bound (h.out hx)
  have := h.card
  omega

/-- **The edge lemma.** -/
theorem edges (h : Ctx G k c f H) {x y x' y' : V} {L : ℕ} (hL : 5 ≤ L) (hLH : L ≤ #H)
    (hx : x ∈ H) (hy : y ∈ H) (hx' : x' ∈ H) (hy' : y' ∈ H) (hl : Linked G f L x y x' y') :
    L + mu G H x + mu G H y + mu G H x' + mu G H y' ≤ #H := by
  have d1 := h.deg_ge hx
  have d2 := h.deg_ge hy
  have d3 := h.deg_ge hx'
  have d4 := h.deg_ge hy'
  have hc := h.card
  have hs := h.small
  obtain ⟨r, hr⟩ : ∃ r, deg G c f x + deg G c f y = c + r :=
    ⟨deg G c f x + deg G c f y - c, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r, deg G c f x' + deg G c f y' = c + r :=
    ⟨deg G c f x' + deg G c f y' - c, by omega⟩
  obtain ⟨a, b, a', b', _, _, h2⟩ := linked_two h.opt hl (by omega) (h.out hx) (h.out hy)
    (h.out hx') (h.out hy') (by omega) (by omega) hr hr'
  have := h2.main5 hL (by omega) (by omega)
  omega

end Ctx

end Posa
