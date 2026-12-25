import conjectures.posa_square_cycle.LongAt
import conjectures.posa_square_cycle.T1b
import conjectures.posa_square_cycle.Tri8b
import conjectures.posa_square_cycle.Four8b

/-!
**The setting of the other half.** `G` has `3k` points and least degree at least `2k`, the conjecture
holds for fewer points, and a longest square cycle has only `c = 2k - u + 1` points, `u ≥ 1`. `H` is
the set of the other `k + u - 1` points. A point `x` of `H` has `deg G c f x` neighbours on the cycle.
-/

namespace Posa

open Finset Classical

structure Side {V : Type} [Fintype V] (G : SimpleGraph V) (k u c : ℕ) (f : ℕ → V) (H : Finset V) :
    Prop where
  opt : Opt G c f
  mem : ∀ v, v ∈ H ↔ ∀ t, f t ≠ v
  card : c + #H = 3 * k
  cu : c + u = 2 * k + 1
  upos : 1 ≤ u
  univ : Fintype.card V = 3 * k
  min : ∀ v, 2 * k ≤ #{y | G.Adj v y}
  span : ∀ m, 3 ≤ m → m < 3 * k → Span m

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}

theorem out (h : Side G k u c f H) {x : V} (hx : x ∈ H) : ∀ t, f t ≠ x := (h.mem x).1 hx

theorem cardH (h : Side G k u c f H) : #H + 1 = k + u := by
  have := h.card; have := h.cu; omega

/-- the points of the cycle -/
theorem compl (h : Side G k u c f H) : Hᶜ = (range c).image f := by
  have h3 := h.opt.three
  ext v
  simp only [mem_compl, h.mem, not_forall, not_not, mem_image, mem_range]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t % c, Nat.mod_lt _ (by omega), by rw [h.opt.toCycF.mod, ht]⟩
  · rintro ⟨t, _, ht⟩; exact ⟨t, ht⟩

theorem inj (h : Side G k u c f H) : Set.InjOn f (range c : Finset ℕ) := by
  intro s hs t ht hst
  simp only [coe_range, Set.mem_Iio] at hs ht
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd hst (h.opt.inj s t h1 (by omega))
  · exact h1
  · exact absurd hst.symm (h.opt.inj t s h1 (by omega))

theorem deg_eq (h : Side G k u c f H) (x : V) : deg G c f x = #{y ∈ Hᶜ | G.Adj x y} := by
  rw [h.compl, filter_image, card_image_of_injOn (h.inj.mono (coe_subset.2 (filter_subset _ _)))]
  rw [deg, card_filter]
  exact sum_congr rfl fun t _ => rfl

theorem nbr_split (h : Side G k u c f H) (x : V) :
    #{y | G.Adj x y} = deg G c f x + #{y ∈ H | G.Adj x y} := by
  rw [h.deg_eq, add_comm, ← card_union_of_disjoint]
  · congr 1; ext y; simp only [mem_filter, mem_union, mem_compl, mem_univ, true_and]; tauto
  · exact disjoint_filter_filter disjoint_compl_right

/-- `d(x) ≥ w + mu(x)` with `w = k - u + 2` -/
theorem deg_ge (h : Side G k u c f H) {x : V} (hx : x ∈ H) :
    k + 2 + mu G H x ≤ deg G c f x + u := by
  have h1 := h.min x
  rw [h.nbr_split] at h1
  have := Ctx.mu_split (G := G) hx
  have := h.cardH
  omega

/-- `3 m(x) ≤ h - 2` with `m(x) = d(x) - w` -/
theorem deg_le (h : Side G k u c f H) {x : V} (hx : x ∈ H) :
    3 * (deg G c f x + u) + 2 ≤ 3 * (k + 2) + #H := by
  have h2 := h.opt.bound (h.out hx)
  have := h.card
  have := h.cu
  omega

theorem mu_le (h : Side G k u c f H) {x : V} (hx : x ∈ H) : 3 * mu G H x + 2 ≤ #H := by
  have h1 := h.deg_ge hx
  have h2 := h.deg_le hx
  omega

end Side

/-- What is left: from `Side` for `k ≥ K` and the certificates for `k < K` to the claim. -/
theorem claim_of_side {K : ℕ} (small : ∀ k, 2 ≤ k → k < K → LongAt k)
    (big : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k u c : ℕ) (f : ℕ → V) (H : Finset V),
      K ≤ k → Side G k u c f H → False) : Claim := by
  refine claim_of_long fun k h2 IH V _ G hV hdeg => ?_
  by_cases hk : k < K
  · exact small k h2 hk IH V G hV hdeg
  · by_contra hcon
    push Not at hcon
    obtain ⟨c, f, hO, hc⟩ : ∃ c f, Opt G c f ∧ c ≤ 2 * k := by
      obtain ⟨l, hl⟩ : ∃ l, SqCyc G l := by
        obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
        have h1 := hdeg x
        obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #{y | G.Adj x y} by omega)
        have hy' : G.Adj x y := (mem_filter.1 hy).2
        have h3 := hdeg y
        have h4 := card_union_add_card_inter ({z | G.Adj x z} : Finset V) ({z | G.Adj y z} : Finset V)
        have h5 := card_le_univ (({z | G.Adj x z} : Finset V) ∪ ({z | G.Adj y z} : Finset V))
        rw [hV] at h5
        obtain ⟨z, hz⟩ := card_pos.1 (show 0 < #(({z | G.Adj x z} : Finset V) ∩ ({z | G.Adj y z} : Finset V)) by omega)
        simp only [mem_inter, mem_filter, mem_univ, true_and] at hz
        exact ⟨[x, y, z], ⟨by simp [hy'.ne, hz.1.ne, hz.2.ne], by simp, by
          simp [hy', hz.1, hz.2, hy'.symm, hz.1.symm, hz.2.symm]⟩⟩
      obtain ⟨c, f, hO, -⟩ := exists_opt hl
      exact ⟨c, f, hO, by have := hcon _ (hO.toCycF.toList 0); simpa using this⟩
    have hcard := card_out hO.toCycF
    rw [hV] at hcard
    exact big V G k (2 * k + 1 - c) c f _ (by omega)
      ⟨hO, fun v => by simp, hcard, by omega, by omega, hV, hdeg, IH⟩

end Posa
