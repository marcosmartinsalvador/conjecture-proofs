import conjectures.product_dimension.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-! The order of points and pairs: a realizer in which every non-relation is reversed many times,
and the lower bound `|V| ≤ 2 ^ (2 ^ d)` for its dimension. -/

namespace ProductDimension

/-- The one- and two-element subsets of `V`, ordered by inclusion. -/
abbrev PointsPairs (V : Type) : Type := {s : Finset V // s.card = 1 ∨ s.card = 2}

section upper

variable {ι : Type} {l : ℕ}

/-- The word `v`, with the letter at place `j` turned over when `c j i` holds. -/
def twist (c : Fin l → ι → Bool) (i : ι) (v : Fin l → Bool) : Lex (Fin l → Bool) :=
  toLex (fun j => xor (v j) (c j i))

theorem exists_first {x y : Fin l → Bool} (h : x ≠ y) :
    ∃ j, (∀ k < j, x k = y k) ∧ x j ≠ y j := by
  classical
  have hne : (Finset.univ.filter (fun j => x j ≠ y j)).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact ⟨j, by simpa using hj⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ id hne
  refine ⟨j, fun k hk => ?_, by simpa using hj⟩
  by_contra hkk
  exact absurd (hmin k (by simpa using hkk)) (not_le.2 hk)

theorem twist_lt {c : Fin l → ι → Bool} {i : ι} {x y : Fin l → Bool} {j : Fin l}
    (h1 : ∀ k < j, x k = y k) (h2 : x j ≠ y j) (h3 : c j i = !(x j)) :
    twist c i y < twist c i x := by
  refine ⟨j, fun k hk => ?_, ?_⟩
  · simp [twist, h1 k hk]
  · show xor (y j) (c j i) < xor (x j) (c j i)
    rw [h3]
    revert h2
    cases x j <;> cases y j <;> simp

/-- The maps `s ↦ max` of the twisted words. -/
noncomputable def height (c : Fin l → ι → Bool) (i : ι) (s : PointsPairs (Fin l → Bool)) :
    WithBot (Lex (Fin l → Bool)) :=
  s.1.sup (fun v => (twist c i v : WithBot (Lex (Fin l → Bool))))

theorem height_mono (c : Fin l → ι → Bool) (i : ι) : Monotone (height c i) := by
  intro s s' h
  exact Finset.sup_mono h

/-- If any two of the sets `c j` show each pattern outside every small `X`, then every
non-relation is reversed outside every small `X`. -/
theorem height_rev [DecidableEq ι] {c : Fin l → ι → Bool} {k : ℕ}
    (hc : ∀ j j' a b, (j = j' → a = b) → ∀ X : Finset ι, X.card < k →
      ∃ i, i ∉ X ∧ c j i = a ∧ c j' i = b)
    (s s' : PointsPairs (Fin l → Bool)) (h : ¬ s ≤ s') (X : Finset ι) (hX : X.card < k) :
    ∃ i, i ∉ X ∧ height c i s' < height c i s := by
  classical
  have h' : ¬ s.1 ⊆ s'.1 := h
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.1 h'
  -- `s'` is contained in `{y, z}`
  obtain ⟨y, z, hyz⟩ : ∃ y z, s'.1 = {y, z} := by
    rcases s'.2 with h1 | h1
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
      exact ⟨y, y, by simp [hy]⟩
    · obtain ⟨y, z, -, hy⟩ := Finset.card_eq_two.1 h1
      exact ⟨y, z, hy⟩
  rw [hyz] at hx'
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
  obtain ⟨j, hj1, hj2⟩ := exists_first hx'.1
  obtain ⟨j', hj1', hj2'⟩ := exists_first hx'.2
  obtain ⟨i, hiX, hi, hi'⟩ := hc j j' (!(x j)) (!(x j')) (fun h => by rw [h]) X hX
  refine ⟨i, hiX, ?_⟩
  have hle : (twist c i x : WithBot (Lex (Fin l → Bool))) ≤ height c i s :=
    Finset.le_sup (f := fun v => (twist c i v : WithBot (Lex (Fin l → Bool)))) hx
  refine lt_of_lt_of_le ?_ hle
  rw [height, hyz, Finset.sup_insert, Finset.sup_singleton, sup_lt_iff]
  exact ⟨WithBot.coe_lt_coe.2 (twist_lt hj1 hj2 hi), WithBot.coe_lt_coe.2 (twist_lt hj1' hj2' hi')⟩

end upper

/-- If `d` linear orders realise the points and pairs of `V`, then `|V| ≤ 2 ^ (2 ^ d)`. -/
theorem lower_P {V : Type} [Fintype V] {d : ℕ} (h : Realizes d (PointsPairs V)) :
    Fintype.card V ≤ 2 ^ (2 ^ d) := by
  classical
  obtain ⟨L, hL⟩ := h
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let pt : V → PointsPairs V := fun a => ⟨{a}, Or.inl (Finset.card_singleton a)⟩
  -- the orders in which `x` is above `y`
  let D : V → V → Finset (Fin d) := fun x y => Finset.univ.filter (fun i => ¬ (L i).le (pt x) (pt y))
  let F : V → Finset (Finset (Fin d)) := fun y => (Finset.univ.filter (fun x => x < y)).image (D y)
  have key : ∀ x y z : V, x ≠ y → z ≠ y → x ≠ z → D z y ≠ D y x := by
    intro x y z hxy hzy hxz hD
    let e : PointsPairs V := ⟨{x, z}, Or.inr (Finset.card_pair hxz)⟩
    have hnot : ¬ pt y ≤ e := by
      intro h1
      have h2 : y ∈ ({x, z} : Finset V) := Finset.singleton_subset_iff.1 h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact hxy h2.symm
      · exact hzy h2.symm
    rw [hL, not_forall] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hx : pt x ≤ e := Finset.singleton_subset_iff.2 (Finset.mem_insert_self x {z})
    have hz : pt z ≤ e := Finset.singleton_subset_iff.2
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
    have h1 : i ∈ D y x := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hi ?_⟩
      exact (L i).le_trans _ _ _ h ((hL _ _).1 hx i)
    rw [← hD] at h1
    refine (Finset.mem_filter.1 h1).2 ?_
    have h2 : ¬ (L i).le (pt y) (pt z) := fun h => hi ((L i).le_trans _ _ _ h ((hL _ _).1 hz i))
    exact ((L i).le_total _ _).resolve_right h2
  have hlt : ∀ y z : V, y < z → F y ≠ F z := by
    intro y z hyz hF
    have h1 : D z y ∈ F z := Finset.mem_image.2 ⟨y, by simpa using hyz, rfl⟩
    rw [← hF] at h1
    obtain ⟨x, hx, hxD⟩ := Finset.mem_image.1 h1
    have hxy : x < y := by simpa using hx
    exact key x y z hxy.ne hyz.ne' (hxy.trans hyz).ne hxD.symm
  have hinj : Function.Injective F := by
    intro y z hF
    rcases lt_trichotomy y z with h1 | h1 | h1
    · exact absurd hF (hlt y z h1)
    · exact h1
    · exact absurd hF.symm (hlt z y h1)
  have := Fintype.card_le_of_injective F hinj
  simpa using this

end ProductDimension
