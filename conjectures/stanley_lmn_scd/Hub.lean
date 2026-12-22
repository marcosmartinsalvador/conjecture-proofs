import conjectures.stanley_lmn_scd.Hall

/-!
# One step by Hall's theorem with a flexible set

`U` is the set of chains with fixed ends, the chains outside `U` are flexible: their lower and upper
ends may be matched up freely afterwards. `h0` flexible lower ends and `h0` flexible upper ends stay
unused.
-/

namespace StanleyLmn

open Finset

variable {α α' β β' : Type*} [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
  [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β']

omit [DecidableEq α'] [DecidableEq β] in
/-- Raw form. -/
theorem hub_step_raw (r : β → α → Prop) (r' : β' → α' → Prop)
    [∀ y x, Decidable (r y x)] [∀ y x, Decidable (r' y x)]
    (ρ : α ≃ α') (hc : Fintype.card β = Fintype.card β') (U : Finset α) (h0 : ℕ)
    (h1 : ∀ (A : Finset β) (F : Finset α'),
      #A + #F ≤ #(nb r A ∪ (F.map ρ.symm.toEmbedding ∩ U)) + #(nbd r' F)
        + (if F.map ρ.symm.toEmbedding ⊆ U then 0 else h0))
    (h2 : ∀ (A : Finset β) (F : Finset α'),
      #A + #F + h0 ≤ #((nb r A ∪ (F.map ρ.symm.toEmbedding ∩ U)) ∪ Uᶜ) + #(nbd r' F)
        + (if F.map ρ.symm.toEmbedding ⊆ U then 0 else h0)) :
    ∃ (f : β → α) (g : β' → α'), Function.Injective f ∧ Function.Injective g ∧
      (∀ y, r y (f y)) ∧ (∀ y, r' y (g y)) ∧
      (∀ x ∈ U, x ∈ Set.range f ↔ ρ x ∈ Set.range g) ∧
      #(Uᶜ.filter fun x => x ∉ Set.range f) = h0 := by
  classical
  let t : (β ⊕ α') ⊕ Fin h0 → Finset ((α ⊕ β') ⊕ Fin h0) := fun u => match u with
    | Sum.inl (Sum.inl y) => (nb r {y}).map (Function.Embedding.inl.trans Function.Embedding.inl)
    | Sum.inl (Sum.inr x) =>
        (nbd r' {x}).map (Function.Embedding.inr.trans Function.Embedding.inl) ∪
          (if ρ.symm x ∈ U then {Sum.inl (Sum.inl (ρ.symm x))}
            else univ.map Function.Embedding.inr)
    | Sum.inr _ => Uᶜ.map (Function.Embedding.inl.trans Function.Embedding.inl)
  have ht : ∀ s : Finset ((β ⊕ α') ⊕ Fin h0), #s ≤ #(s.biUnion t) := by
    intro s
    set A := s.toLeft.toLeft with hA
    set F := s.toLeft.toRight with hF
    have hs : #s = #A + #F + #s.toRight := by
      rw [← card_toLeft_add_card_toRight (u := s), ← card_toLeft_add_card_toRight (u := s.toLeft)]
    have hJ : #s.toRight ≤ h0 := by
      simpa using card_le_univ s.toRight
    have hmA : ∀ y, y ∈ A ↔ Sum.inl (Sum.inl y) ∈ s := fun y => by simp [hA]
    have hmF : ∀ x, x ∈ F ↔ Sum.inl (Sum.inr x) ∈ s := fun x => by simp [hF]
    -- the part coming from `A` and `F`
    set W : Finset α := nb r A ∪ (F.map ρ.symm.toEmbedding ∩ U) with hW
    have hWsub : ∀ x ∈ W, Sum.inl (Sum.inl x) ∈ s.biUnion t := by
      intro x hx
      rw [hW, mem_union, mem_inter] at hx
      rw [mem_biUnion]
      rcases hx with hx | ⟨hx, hxU⟩
      · simp only [nb, mem_filter, mem_univ, true_and] at hx
        obtain ⟨y, hy, hr⟩ := hx
        exact ⟨_, (hmA y).1 hy, by simp [t, nb, hr]⟩
      · simp only [mem_map] at hx
        obtain ⟨x', hx', rfl⟩ := hx
        refine ⟨_, (hmF x').1 hx', ?_⟩
        have : ρ.symm x' ∈ U := hxU
        simp [t, this]
    have hDsub : ∀ y ∈ nbd r' F, Sum.inl (Sum.inr y) ∈ s.biUnion t := by
      intro y hy
      simp only [nbd, mem_filter, mem_univ, true_and] at hy
      obtain ⟨x, hx, hr⟩ := hy
      rw [mem_biUnion]
      exact ⟨_, (hmF x).1 hx, by simp [t, nbd, hr]⟩
    have hHsub : ¬ F.map ρ.symm.toEmbedding ⊆ U → ∀ j : Fin h0, Sum.inr j ∈ s.biUnion t := by
      intro hn j
      rw [not_subset] at hn
      obtain ⟨x, hx, hxU⟩ := hn
      simp only [mem_map] at hx
      obtain ⟨x', hx', rfl⟩ := hx
      rw [mem_biUnion]
      refine ⟨_, (hmF x').1 hx', ?_⟩
      have : ρ.symm x' ∉ U := hxU
      simp [t, this]
    let H : Finset (Fin h0) := if F.map ρ.symm.toEmbedding ⊆ U then ∅ else univ
    have hHc : #H = if F.map ρ.symm.toEmbedding ⊆ U then 0 else h0 := by
      by_cases hc : F.map ρ.symm.toEmbedding ⊆ U <;> simp [H, hc]
    have hHs : ∀ j ∈ H, Sum.inr j ∈ s.biUnion t := by
      intro j hj
      by_cases hc : F.map ρ.symm.toEmbedding ⊆ U
      · simp [H, hc] at hj
      · exact hHsub hc j
    by_cases hJ0 : s.toRight = ∅
    · have h3 : (W.disjSum (nbd r' F)).disjSum H ⊆ s.biUnion t := by
        intro z hz
        rcases z with (x | y) | j
        · rw [inl_mem_disjSum, inl_mem_disjSum] at hz; exact hWsub x hz
        · rw [inl_mem_disjSum, inr_mem_disjSum] at hz; exact hDsub y hz
        · rw [inr_mem_disjSum] at hz; exact hHs j hz
      have h4 := card_le_card h3
      rw [card_disjSum, card_disjSum, hHc] at h4
      have h5 := h1 A F
      rw [← hW] at h5
      rw [hJ0, card_empty] at hs
      omega
    · obtain ⟨j0, hj0⟩ := nonempty_iff_ne_empty.2 hJ0
      have hj0' : Sum.inr j0 ∈ s := by simpa using hj0
      have h3 : ((W ∪ Uᶜ).disjSum (nbd r' F)).disjSum H ⊆ s.biUnion t := by
        intro z hz
        rcases z with (x | y) | j
        · rw [inl_mem_disjSum, inl_mem_disjSum, mem_union] at hz
          rcases hz with hz | hz
          · exact hWsub x hz
          · rw [mem_biUnion]
            rw [mem_compl] at hz
            exact ⟨_, hj0', by simp [t, hz]⟩
        · rw [inl_mem_disjSum, inr_mem_disjSum] at hz; exact hDsub y hz
        · rw [inr_mem_disjSum] at hz; exact hHs j hz
      have h4 := card_le_card h3
      rw [card_disjSum, card_disjSum, hHc] at h4
      have h5 := h2 A F
      rw [← hW] at h5
      omega
  obtain ⟨Φ, hΦ, hΦt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp ht
  have hcard : Fintype.card ((β ⊕ α') ⊕ Fin h0) = Fintype.card ((α ⊕ β') ⊕ Fin h0) := by
    simp only [Fintype.card_sum, hc, Fintype.card_congr ρ]; omega
  have hbij : Function.Bijective Φ := (Fintype.bijective_iff_injective_and_card Φ).2 ⟨hΦ, hcard⟩
  have hf : ∀ y : β, ∃ x, r y x ∧ Φ (Sum.inl (Sum.inl y)) = Sum.inl (Sum.inl x) := by
    intro y
    have := hΦt (Sum.inl (Sum.inl y))
    simp only [t, nb, mem_map, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left] at this
    obtain ⟨x, hx, he⟩ := this
    exact ⟨x, hx, he.symm⟩
  choose f hfr hfF using hf
  have hg : ∀ y : β', ∃ x, r' y x ∧ Φ (Sum.inl (Sum.inr x)) = Sum.inl (Sum.inr y) := by
    intro y
    obtain ⟨u, hu⟩ := hbij.2 (Sum.inl (Sum.inr y))
    rcases u with (z | x) | j
    · rw [hfF z] at hu; simp at hu
    · have := hΦt (Sum.inl (Sum.inr x))
      rw [hu] at this
      refine ⟨x, ?_, hu⟩
      by_cases hx : ρ.symm x ∈ U
      · simpa [t, nbd, hx] using this
      · simpa [t, nbd, hx] using this
    · have := hΦt (Sum.inr j)
      rw [hu] at this
      simp [t] at this
  choose g hgr hgF using hg
  have hfinj : Function.Injective f := by
    intro y y' he
    have : Φ (Sum.inl (Sum.inl y)) = Φ (Sum.inl (Sum.inl y')) := by rw [hfF, hfF, he]
    simpa using hΦ this
  have hginj : Function.Injective g := by
    intro y y' he
    have : (Sum.inl (Sum.inr y) : (α ⊕ β') ⊕ Fin h0) = Sum.inl (Sum.inr y') := by
      rw [← hgF, ← hgF, he]
    simpa using this
  refine ⟨f, g, hfinj, hginj, hfr, hgr, ?_, ?_⟩
  swap
  · have hk : ∀ j : Fin h0, ∃ x, x ∉ U ∧ Φ (Sum.inr j) = Sum.inl (Sum.inl x) := by
      intro j
      have := hΦt (Sum.inr j)
      simp only [t, mem_map, mem_compl] at this
      obtain ⟨x, hx, he⟩ := this
      exact ⟨x, hx, he.symm⟩
    choose k hkU hkF using hk
    have hkinj : Function.Injective k := by
      intro j j' he
      have : Φ (Sum.inr j) = Φ (Sum.inr j') := by rw [hkF, hkF, he]
      simpa using hΦ this
    have : (Uᶜ.filter fun x => x ∉ Set.range f) = univ.map ⟨k, hkinj⟩ := by
      ext x
      simp only [mem_filter, mem_compl, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hxU, hxf⟩
        obtain ⟨u, hu⟩ := hbij.2 (Sum.inl (Sum.inl x))
        rcases u with (z | x') | j
        · rw [hfF z] at hu
          simp only [Sum.inl.injEq] at hu
          exact absurd ⟨z, hu⟩ hxf
        · exfalso
          have h6 := hΦt (Sum.inl (Sum.inr x'))
          rw [hu] at h6
          by_cases hx2 : ρ.symm x' ∈ U
          · simp [t, nbd, hx2] at h6
            subst h6
            exact hxU hx2
          · simp [t, nbd, hx2] at h6
        · refine ⟨j, ?_⟩
          rw [hkF j] at hu
          simpa using hu
      · rintro ⟨j, rfl⟩
        refine ⟨hkU j, ?_⟩
        rintro ⟨y, hy⟩
        have : Φ (Sum.inl (Sum.inl y)) = Φ (Sum.inr j) := by rw [hfF, hkF, hy]
        have := hΦ this
        simp at this
    rw [this, card_map, card_univ, Fintype.card_fin]
  intro x hxU
  have h5 := hΦt (Sum.inl (Sum.inr (ρ x)))
  have hx' : ρ.symm (ρ x) ∈ U := by simpa using hxU
  simp only [t, hx', ite_true, mem_union, mem_singleton] at h5
  constructor
  · rintro ⟨y, rfl⟩
    rcases h5 with h5 | h5
    · simp only [mem_map, nbd, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left] at h5
      obtain ⟨y', hy', he⟩ := h5
      refine ⟨y', ?_⟩
      have : Φ (Sum.inl (Sum.inr (ρ (f y)))) = Φ (Sum.inl (Sum.inr (g y'))) := by
        rw [hgF, ← he]; rfl
      have := hΦ this
      simp only [Sum.inl.injEq, Sum.inr.injEq] at this
      exact this.symm
    · exfalso
      rw [Equiv.symm_apply_apply, ← hfF y] at h5
      have := hΦ h5
      simp at this
  · rintro ⟨y', hy'⟩
    -- the right vertex `x` is hit; not by `ρ x`, not by a hub vertex
    obtain ⟨u, hu⟩ := hbij.2 (Sum.inl (Sum.inl x))
    rcases u with (z | x') | j
    · rw [hfF z] at hu
      simp only [Sum.inl.injEq] at hu
      exact ⟨z, hu⟩
    · exfalso
      have h6 := hΦt (Sum.inl (Sum.inr x'))
      rw [hu] at h6
      by_cases hx2 : ρ.symm x' ∈ U
      · simp [t, nbd, hx2] at h6
        subst h6
        rw [Equiv.apply_symm_apply] at hy'
        rw [← hy', hgF] at hu
        simp at hu
      · simp [t, nbd, hx2] at h6
    · exfalso
      have h6 := hΦt (Sum.inr j)
      rw [hu] at h6
      simp [t] at h6
      exact h6 hxU

section flexible

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The three conditions (G1), (G2), (G3) of the blueprint are enough. `κ` chains of `U` end here. -/
theorem hub_step (r : β → α → Prop) [∀ y x, Decidable (r y x)] (ρ : Equiv.Perm α)
    (U : Finset α) (κ h0 : ℕ) (hc : Fintype.card α = Fintype.card β + κ + h0)
    (G1 : ∀ B W : Finset α, B ⊆ U → W ⊆ U → Disjoint B W →
      #B + #W ≤ κ + #(nbd r B) + #(nbd r (W.map ρ.toEmbedding)))
    (G2 : ∀ A A' : Finset β, κ + #A + #A' ≤ #(nb r A) + #(nb r A')
      + #(U \ (nb r A ∪ (nb r A').map ρ.symm.toEmbedding)))
    (G3 : ∀ (A : Finset β) (F : Finset α), #F ≤ #(nb r A) → #A + #F ≤ #(nb r A) + #(nbd r F)) :
    ∃ (f g : β → α), Function.Injective f ∧ Function.Injective g ∧
      (∀ y, r y (f y)) ∧ (∀ y, r y (g y)) ∧
      (∀ x ∈ U, x ∈ Set.range f ↔ ρ x ∈ Set.range g) ∧
      #(Uᶜ.filter fun x => x ∉ Set.range f) = h0 ∧
      #(univ.filter fun y => f y ∈ U) + κ = #U := by
  classical
  have hsp : ∀ (A : Finset β) (F : Finset α),
      #A + #F ≤ #(nb r A ∪ F.map ρ.symm.toEmbedding) + #(nbd r F) := by
    intro A F
    rcases le_total #F #(nb r A) with hF | hF
    · have h1 := G3 A F hF
      have h2 : #(nb r A) ≤ #(nb r A ∪ F.map ρ.symm.toEmbedding) := card_le_card subset_union_left
      omega
    · obtain ⟨F0, hF0, hF0c⟩ := exists_subset_card_eq hF
      have h1 := G3 A F0 hF0c.le
      have h2 : #F ≤ #(nb r A ∪ F.map ρ.symm.toEmbedding) := by
        calc #F = #(F.map ρ.symm.toEmbedding) := (card_map _).symm
          _ ≤ _ := card_le_card subset_union_right
      have h3 : #(nbd r F0) ≤ #(nbd r F) := by
        apply card_le_card
        intro y hy
        simp only [nbd, mem_filter, mem_univ, true_and] at hy ⊢
        obtain ⟨x, hx, hr⟩ := hy
        exact ⟨x, hF0 hx, hr⟩
      omega
  have h1 : ∀ (A : Finset β) (F : Finset α),
      #A + #F ≤ #(nb r A ∪ (F.map ρ.symm.toEmbedding ∩ U)) + #(nbd r F)
        + (if F.map ρ.symm.toEmbedding ⊆ U then 0 else h0) := by
    intro A F
    by_cases hU : F.map ρ.symm.toEmbedding ⊆ U
    · rw [inter_eq_left.2 hU]
      have := hsp A F
      omega
    · rw [ite_eq_right hU]
      set E := F.map ρ.symm.toEmbedding with hE
      have h2 := G2 A (nbd r F)ᶜ
      set A' := (nbd r F)ᶜ with hA'
      have h3 : #A' + #(nbd r F) = Fintype.card β := by
        rw [hA', card_compl]; have := card_le_univ (nbd r F); omega
      have h4 : Disjoint (nb r A') F := by
        rw [disjoint_left]
        intro x hx hxF
        simp only [nb, mem_filter, mem_univ, true_and] at hx
        obtain ⟨y, hy, hr⟩ := hx
        rw [hA', mem_compl] at hy
        exact hy (by simp only [nbd, mem_filter, mem_univ, true_and]; exact ⟨x, hxF, hr⟩)
      set P := (nb r A').map ρ.symm.toEmbedding with hP
      have h5 : Disjoint P E := by rw [hP, hE, disjoint_map]; exact h4
      have h6 : U \ (nb r A ∪ P) ⊆ ((E ∩ U) \ nb r A) ∪ (P ∪ E)ᶜ := by
        intro x hx
        simp only [mem_sdiff, mem_union, mem_inter, mem_compl] at hx ⊢
        tauto
      have h7 := (card_le_card h6).trans (card_union_le _ _)
      have h8 : #(P ∪ E)ᶜ + #P + #E = Fintype.card α := by
        rw [card_compl, card_union_of_disjoint h5]
        have := card_le_univ (P ∪ E)
        rw [card_union_of_disjoint h5] at this
        omega
      have h9 : #(nb r A ∪ (E ∩ U)) = #(nb r A) + #((E ∩ U) \ nb r A) := by
        rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
      have h10 : #P = #(nb r A') := card_map _
      have h11 : #E = #F := card_map _
      omega
  have h2 : ∀ (A : Finset β) (F : Finset α),
      #A + #F + h0 ≤ #((nb r A ∪ (F.map ρ.symm.toEmbedding ∩ U)) ∪ Uᶜ) + #(nbd r F)
        + (if F.map ρ.symm.toEmbedding ⊆ U then 0 else h0) := by
    intro A F
    by_cases hU : F.map ρ.symm.toEmbedding ⊆ U
    · rw [inter_eq_left.2 hU, ite_eq_left hU]
      set E := F.map ρ.symm.toEmbedding with hE
      set B := ((nb r A ∪ E) ∪ Uᶜ)ᶜ with hB
      have hBU : B ⊆ U := by
        intro x hx
        simp only [hB, mem_compl, mem_union, not_or, not_not] at hx
        exact hx.2
      have hBE : Disjoint B E := by
        rw [disjoint_left]
        intro x hx hxE
        simp only [hB, mem_compl, mem_union, not_or, not_not] at hx
        exact hx.1.2 hxE
      have h3 := G1 B E hBU hU hBE
      have h4 : E.map ρ.toEmbedding = F := by
        rw [hE, map_map]
        convert map_refl
        ext x; simp
      rw [h4] at h3
      have h5 : Disjoint (nbd r B) A := by
        rw [disjoint_left]
        intro y hy hyA
        simp only [nbd, mem_filter, mem_univ, true_and] at hy
        obtain ⟨x, hx, hr⟩ := hy
        simp only [hB, mem_compl, mem_union, not_or, not_not] at hx
        exact hx.1.1 (by simp only [nb, mem_filter, mem_univ, true_and]; exact ⟨y, hyA, hr⟩)
      have h6 : #(nbd r B) + #A ≤ Fintype.card β := by
        rw [← card_union_of_disjoint h5]; exact card_le_univ _
      have h7 : #B + #((nb r A ∪ E) ∪ Uᶜ) = Fintype.card α := by
        rw [hB, card_compl]
        have := card_le_univ ((nb r A ∪ E) ∪ Uᶜ)
        omega
      have h11 : #E = #F := card_map _
      omega
    · rw [ite_eq_right hU]
      have h3 := hsp A F
      have h4 : #(nb r A ∪ F.map ρ.symm.toEmbedding) ≤
          #((nb r A ∪ (F.map ρ.symm.toEmbedding ∩ U)) ∪ Uᶜ) := by
        apply card_le_card
        intro x hx
        simp only [mem_union, mem_inter, mem_compl] at hx ⊢
        tauto
      omega
  obtain ⟨f, g, hf, hg, hfr, hgr, hiff, hh⟩ := hub_step_raw r r ρ rfl U h0 h1 h2
  refine ⟨f, g, hf, hg, hfr, hgr, hiff, hh, ?_⟩
  -- count
  have h3 : #(univ.filter fun y => f y ∈ U) + #(univ.filter fun y => f y ∉ U) = Fintype.card β := by
    rw [card_filter_add_card_filter_not]; rfl
  have h4 : #(univ.filter fun y => f y ∉ U) + #(Uᶜ.filter fun x => x ∉ Set.range f) = #Uᶜ := by
    rw [← card_filter_add_card_filter_not (s := Uᶜ) (fun x => x ∈ Set.range f)]
    congr 1
    rw [← card_map ⟨f, hf⟩]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_compl,
      Set.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y, rfl⟩
    · rintro ⟨hx, y, rfl⟩; exact ⟨y, hx, rfl⟩
  have h5 : #U + #Uᶜ = Fintype.card α := card_add_card_compl U
  omega

/-- After a hub step the flexible part is flexible again, with all permutations. -/
theorem flex_lift (f g : β → α) (hf : Function.Injective f) (hg : Function.Injective g)
    (ρ : Equiv.Perm α) (U : Finset α)
    (hiff : ∀ x ∈ U, x ∈ Set.range f ↔ ρ x ∈ Set.range g)
    (h2 : 2 ≤ #(Uᶜ.filter fun x => x ∉ Set.range f)) :
    ∃ ρ' : Equiv.Perm β, (∀ y, f y ∈ U → g (ρ' y) = ρ (f y)) ∧
      ∀ π' : Equiv.Perm β, (∀ y, f y ∈ U → π' y = ρ' y) →
        ∃ π : Equiv.Perm α, (∀ x ∈ U, π x = ρ x) ∧ Equiv.Perm.sign π = Equiv.Perm.sign ρ ∧
          ∀ y, π (f y) = g (π' y) := by
  classical
  have h3 : ∀ y, ∃ y', f y ∈ U → g y' = ρ (f y) := by
    intro y
    by_cases hy : f y ∈ U
    · obtain ⟨y', hy'⟩ := (hiff _ hy).1 ⟨y, rfl⟩
      exact ⟨y', fun _ => hy'⟩
    · exact ⟨y, fun h => absurd h hy⟩
  choose q hq using h3
  obtain ⟨ρ1, hρ1⟩ := Finset.exists_equiv_extend_of_card_eq (α := β) (β := β) (t := univ)
    (by simp) (s := univ.filter fun y => f y ∈ U) (f := q) (by simp) (by
      intro y hy y' hy' he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
      apply hf
      apply ρ.injective
      rw [← hq y hy, ← hq y' hy', he])
  let ρ' : Equiv.Perm β := ρ1.trans (Equiv.subtypeUnivEquiv (by simp))
  have hρ' : ∀ y, f y ∈ U → ρ' y = q y := by
    intro y hy
    have := hρ1 y (by simpa using hy)
    simpa [ρ'] using this
  refine ⟨ρ', fun y hy => by rw [hρ' y hy, hq y hy], ?_⟩
  intro π' hπ'
  -- injective map on `U ∪ range f`
  have h4 : ∀ x, ∃ z, (∀ y, f y = x → z = g (π' y)) ∧ (x ∈ U → z = ρ x) := by
    intro x
    by_cases hx : ∃ y, f y = x
    · obtain ⟨y, rfl⟩ := hx
      refine ⟨g (π' y), fun y' hy' => by rw [hf hy'], fun hU => ?_⟩
      rw [hπ' y hU, hρ' y hU, hq y hU]
    · exact ⟨ρ x, fun y hy => absurd ⟨y, hy⟩ hx, fun _ => rfl⟩
  choose p hp1 hp2 using h4
  have hpr : ∀ x ∈ U, ∀ y, ρ x = g (π' y) → x = f y := by
    intro x hx y hxy
    obtain ⟨y1, hy1⟩ := (hiff x hx).2 ⟨π' y, hxy.symm⟩
    subst hy1
    have h5 : g (π' y1) = g (π' y) := by rw [← hxy, hπ' y1 hx, hρ' y1 hx, hq y1 hx]
    rw [π'.injective (hg h5)]
  obtain ⟨π1, hπ1⟩ := Finset.exists_equiv_extend_of_card_eq (α := α) (β := α) (t := univ)
    (by simp) (s := univ.filter fun x => x ∈ U ∨ x ∈ Set.range f) (f := p) (by simp) (by
      intro x hx x' hx' he
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
      rcases hx with hx | ⟨y, rfl⟩
      · rw [hp2 x hx] at he
        rcases hx' with hx' | ⟨y', rfl⟩
        · rw [hp2 x' hx'] at he; exact ρ.injective he
        · rw [hp1 _ y' rfl] at he; exact hpr x hx y' he
      · rw [hp1 _ y rfl] at he
        rcases hx' with hx' | ⟨y', rfl⟩
        · rw [hp2 x' hx'] at he; exact (hpr x' hx' y he.symm).symm
        · rw [hp1 _ y' rfl] at he; rw [π'.injective (hg he)])
  let π0 : Equiv.Perm α := π1.trans (Equiv.subtypeUnivEquiv (by simp))
  have hπ0 : ∀ x, (x ∈ U ∨ x ∈ Set.range f) → π0 x = p x := by
    intro x hx
    have := hπ1 x (by simpa using hx)
    simpa [π0] using this
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.1 (by omega :
    1 < #(Uᶜ.filter fun x => x ∉ Set.range f))
  simp only [mem_filter, mem_compl] at ha hb
  have key : ∀ x, (x ∈ U ∨ x ∈ Set.range f) → Equiv.swap a b x = x := by
    intro x hx
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl; rcases hx with hx | hx; exacts [ha.1 hx, ha.2 hx]
    · rintro rfl; rcases hx with hx | hx; exacts [hb.1 hx, hb.2 hx]
  by_cases hs : Equiv.Perm.sign π0 = Equiv.Perm.sign ρ
  · refine ⟨π0, fun x hx => ?_, hs, fun y => ?_⟩
    · rw [hπ0 x (Or.inl hx), hp2 x hx]
    · rw [hπ0 _ (Or.inr ⟨y, rfl⟩), hp1 _ y rfl]
  · refine ⟨π0 * Equiv.swap a b, fun x hx => ?_, ?_, fun y => ?_⟩
    · rw [Equiv.Perm.mul_apply, key x (Or.inl hx), hπ0 x (Or.inl hx), hp2 x hx]
    · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π0) with h | h <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h' | h' <;> simp_all
    · rw [Equiv.Perm.mul_apply, key _ (Or.inr ⟨y, rfl⟩), hπ0 _ (Or.inr ⟨y, rfl⟩), hp1 _ y rfl]

end flexible

end StanleyLmn
