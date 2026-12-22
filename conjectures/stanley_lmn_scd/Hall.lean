import Mathlib

/-!
# One step by Hall's theorem

`hall_step`: chains are `α ≃ α'` (lower end, upper end). Below there are `β` new elements to be
attached to lower ends (relation `r y x`), above `β'` new elements to be attached to upper ends.
-/

namespace StanleyLmn

open Finset

variable {α α' β β' : Type*} [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
  [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β']

/-- upper neighbours of a set of new elements -/
def nb (r : β → α → Prop) [∀ y x, Decidable (r y x)] (A : Finset β) : Finset α :=
  univ.filter fun x => ∃ y ∈ A, r y x

/-- lower neighbours of a set of old elements -/
def nbd (r : β → α → Prop) [∀ y x, Decidable (r y x)] (F : Finset α) : Finset β :=
  univ.filter fun y => ∃ x ∈ F, r y x

/-- One step: every new element below gets a chain, every new element above gets a chain, and the
two sets of chains used are the same. -/
theorem hall_step (r : β → α → Prop) (r' : β' → α' → Prop)
    [∀ y x, Decidable (r y x)] [∀ y x, Decidable (r' y x)]
    (π : α ≃ α') (hc : Fintype.card β = Fintype.card β')
    (h : ∀ (A : Finset β) (F : Finset α'),
      #A + #F ≤ #(nb r A ∪ F.map π.symm.toEmbedding) + #(nbd r' F)) :
    ∃ (f : β → α) (g : β' → α') (π' : β ≃ β'), Function.Injective f ∧ Function.Injective g ∧
      (∀ y, r y (f y)) ∧ (∀ y, r' y (g y)) ∧ ∀ y, π (f y) = g (π' y) := by
  classical
  let t : β ⊕ α' → Finset (α ⊕ β') := fun u => match u with
    | Sum.inl y => (univ.filter fun x => r y x).map Function.Embedding.inl
    | Sum.inr x => insert (Sum.inl (π.symm x))
        ((univ.filter fun y' => r' y' x).map Function.Embedding.inr)
  have ht : ∀ s : Finset (β ⊕ α'), #s ≤ #(s.biUnion t) := by
    intro s
    have h1 := h s.toLeft s.toRight
    have h2 : #s = #s.toLeft + #s.toRight := (card_toLeft_add_card_toRight).symm
    have h3 : (nb r s.toLeft ∪ s.toRight.map π.symm.toEmbedding).disjSum (nbd r' s.toRight)
        ⊆ s.biUnion t := by
      intro z hz
      rw [mem_biUnion]
      rcases z with x | y
      · rw [inl_mem_disjSum, mem_union] at hz
        rcases hz with hz | hz
        · simp only [nb, mem_filter, mem_univ, true_and, mem_toLeft] at hz
          obtain ⟨y, hy, hr⟩ := hz
          exact ⟨Sum.inl y, hy, by simp [t, hr]⟩
        · simp only [mem_map, mem_toRight] at hz
          obtain ⟨x', hx', rfl⟩ := hz
          exact ⟨Sum.inr x', hx', by simp [t]⟩
      · rw [inr_mem_disjSum] at hz
        simp only [nbd, mem_filter, mem_univ, true_and, mem_toRight] at hz
        obtain ⟨x, hx, hr⟩ := hz
        exact ⟨Sum.inr x, hx, by simp [t, hr]⟩
    have h4 := card_le_card h3
    rw [card_disjSum] at h4
    omega
  obtain ⟨F, hF, hFt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp ht
  have hcard : Fintype.card (β ⊕ α') = Fintype.card (α ⊕ β') := by
    simp only [Fintype.card_sum, hc, Fintype.card_congr π]; omega
  have hbij : Function.Bijective F := (Fintype.bijective_iff_injective_and_card F).2 ⟨hF, hcard⟩
  have hf : ∀ y : β, ∃ x, r y x ∧ F (Sum.inl y) = Sum.inl x := by
    intro y
    have := hFt (Sum.inl y)
    simp only [t, mem_map, mem_filter, mem_univ, true_and] at this
    obtain ⟨x, hx, he⟩ := this
    exact ⟨x, hx, he.symm⟩
  choose f hfr hfF using hf
  have hg : ∀ y : β', ∃ x, r' y x ∧ F (Sum.inr x) = Sum.inr y := by
    intro y
    obtain ⟨u, hu⟩ := hbij.2 (Sum.inr y)
    rcases u with z | x
    · rw [hfF z] at hu; cases hu
    · have := hFt (Sum.inr x)
      rw [hu] at this
      simp only [t, mem_insert, mem_map, mem_filter, mem_univ, true_and] at this
      rcases this with h0 | ⟨y', hy', he⟩
      · cases h0
      · refine ⟨x, ?_, hu⟩
        have : y' = y := Sum.inr.inj he
        exact this ▸ hy'
  choose g hgr hgF using hg
  have hfinj : Function.Injective f := by
    intro y y' he
    have : F (Sum.inl y) = F (Sum.inl y') := by rw [hfF, hfF, he]
    exact Sum.inl.inj (hF this)
  have hginj : Function.Injective g := by
    intro y y' he
    have : (Sum.inr y : α ⊕ β') = Sum.inr y' := by rw [← hgF, ← hgF, he]
    exact Sum.inr.inj this
  have hp : ∀ y : β, ∃ y', π (f y) = g y' := by
    intro y
    have h5 := hFt (Sum.inr (π (f y)))
    simp only [t, mem_insert, mem_map, mem_filter, mem_univ, true_and] at h5
    rcases h5 with h0 | ⟨y', hy', he⟩
    · exfalso
      rw [Equiv.symm_apply_apply, ← hfF y] at h0
      cases hF h0
    · refine ⟨y', ?_⟩
      have : F (Sum.inr (π (f y))) = F (Sum.inr (g y')) := by
        rw [hgF, ← he]; rfl
      exact Sum.inr.inj (hF this)
  choose p hp using hp
  have hpinj : Function.Injective p := by
    intro y y' he
    have : π (f y) = π (f y') := by rw [hp, hp, he]
    exact hfinj (π.injective this)
  have hpbij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card p).2 ⟨hpinj, hc⟩
  exact ⟨f, g, Equiv.ofBijective p hpbij, hfinj, hginj, hfr, hgr, hp⟩

/-- The step property in the form in which it is proved: `def(F) ≤ s(A)` whenever
`|F| ≤ |N⁺(A)|`. -/
theorem hall_step_of_sp (r : β → α → Prop) (r' : β' → α' → Prop)
    [∀ y x, Decidable (r y x)] [∀ y x, Decidable (r' y x)]
    (π : α ≃ α') (hc : Fintype.card β = Fintype.card β')
    (h : ∀ (A : Finset β) (F : Finset α'), #F ≤ #(nb r A) → #A + #F ≤ #(nb r A) + #(nbd r' F)) :
    ∃ (f : β → α) (g : β' → α') (π' : β ≃ β'), Function.Injective f ∧ Function.Injective g ∧
      (∀ y, r y (f y)) ∧ (∀ y, r' y (g y)) ∧ ∀ y, π (f y) = g (π' y) := by
  classical
  refine hall_step r r' π hc fun A F => ?_
  rcases le_total #F #(nb r A) with hF | hF
  · have h1 := h A F hF
    have h2 : #(nb r A) ≤ #(nb r A ∪ F.map π.symm.toEmbedding) := card_le_card subset_union_left
    omega
  · obtain ⟨F0, hF0, hF0c⟩ := exists_subset_card_eq hF
    have h1 := h A F0 hF0c.le
    have h2 : #F ≤ #(nb r A ∪ F.map π.symm.toEmbedding) := by
      calc #F = #(F.map π.symm.toEmbedding) := (card_map _).symm
        _ ≤ _ := card_le_card subset_union_right
    have h3 : #(nbd r' F0) ≤ #(nbd r' F) := by
      apply card_le_card
      intro y hy
      simp only [nbd, mem_filter, mem_univ, true_and] at hy ⊢
      obtain ⟨x, hx, hr⟩ := hy
      exact ⟨x, hF0 hx, hr⟩
    omega

end StanleyLmn
