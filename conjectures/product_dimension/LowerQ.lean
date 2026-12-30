import conjectures.product_dimension.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max

/-! The order of points and `k`-sets has large dimension (Dushnik 1950, short argument). -/

namespace ProductDimension

/-- The points and the `k`-element subsets of `Fin t`, ordered by inclusion. -/
abbrev PointsSets (t k : ℕ) : Type := {s : Finset (Fin t) // s.card = 1 ∨ s.card = k}

theorem lower_Q {t k j d : ℕ} (hj : 0 < j) (hdt : d + j ≤ t) (hk : j - 1 + d / j ≤ k)
    (hkt : k < t) (h : Realizes d (PointsSets t k)) : False := by
  classical
  obtain ⟨L, hL⟩ := h
  have ht : 0 < t := by omega
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let pt : Fin t → PointsSets t k := fun a => ⟨{a}, Or.inl (Finset.card_singleton a)⟩
  have ptinj : Function.Injective pt := by
    intro a b hab
    have := congrArg Subtype.val hab
    simpa [pt] using this
  -- the order `i` on points
  let O : Fin d → LinearOrder (Fin t) := fun i => @LinearOrder.lift' _ _ (L i) pt ptinj
  have hO : ∀ i a b, (O i).le a b ↔ (L i).le (pt a) (pt b) := fun i a b => Iff.rfl
  have maxi : ∀ (i : Fin d) (A : Finset (Fin t)), A.Nonempty → ∃ m ∈ A, ∀ b ∈ A, (O i).le b m := by
    intro i A hA
    let _ := O i
    obtain ⟨m, hm, hmax⟩ := A.exists_max_image id hA
    exact ⟨m, hm, hmax⟩
  choose! top htop using fun i => maxi i Finset.univ Finset.univ_nonempty
  -- a set `A` of `j` points that are never on top
  have hA0 : j ≤ (Finset.univ \ Finset.univ.image top).card := by
    have h1 : (Finset.univ.image top).card ≤ d := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin d))) (f := top)
    have h2 := Finset.le_card_sdiff (Finset.univ.image top) (Finset.univ : Finset (Fin t))
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hA0
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAtop : ∀ a ∈ A, ∀ i, top i ≠ a := by
    intro a ha i hi
    have := (Finset.mem_sdiff.1 (hAsub ha)).2
    exact this (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  choose! tA htA using fun i => maxi i A hAne
  -- some `a` in `A` is the highest of `A` at most `d / j` times
  obtain ⟨a, haA, ha⟩ : ∃ a ∈ A, (Finset.univ.filter (fun i : Fin d => tA i = a)).card ≤ d / j := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have h1 : ∑ a ∈ A, (Finset.univ.filter (fun i : Fin d => tA i = a)).card = d := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := tA) (fun i _ => (htA i).1)]
      simp
    have h2 : A.card * (d / j + 1) ≤ ∑ a ∈ A, (Finset.univ.filter (fun i : Fin d => tA i = a)).card := by
      rw [← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ (fun a ha => hcon a ha)
    rw [h1, hAcard] at h2
    have h3 := Nat.lt_mul_div_succ d hj
    omega
  let S0 : Finset (Fin t) := A.erase a ∪ (Finset.univ.filter (fun i : Fin d => tA i = a)).image top
  have hS0a : a ∉ S0 := by
    simp only [S0, Finset.mem_union, Finset.mem_erase, Finset.mem_image, not_or]
    refine ⟨fun h => h.1 rfl, ?_⟩
    rintro ⟨i, -, hi⟩
    exact hAtop a haA i hi
  have hS0c : S0.card ≤ k := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_erase_of_mem haA, hAcard]
    have := Finset.card_image_le (s := Finset.univ.filter (fun i : Fin d => tA i = a)) (f := top)
    omega
  have hsub : S0 ⊆ Finset.univ.erase a := by
    intro x hx
    exact Finset.mem_erase.2 ⟨fun h => hS0a (h ▸ hx), Finset.mem_univ _⟩
  obtain ⟨S, hS0S, hSsub, hSc⟩ := Finset.exists_subsuperset_card_eq hsub hS0c
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp; omega)
  have haS : a ∉ S := fun h => (Finset.mem_erase.1 (hSsub h)).1 rfl
  let sS : PointsSets t k := ⟨S, Or.inr hSc⟩
  have hnot : ¬ pt a ≤ sS := by
    intro h
    exact haS (Finset.singleton_subset_iff.1 h)
  rw [hL, not_forall] at hnot
  obtain ⟨i, hi⟩ := hnot
  have hSa : (L i).le sS (pt a) := ((L i).le_total _ _).resolve_left hi
  have below : ∀ b ∈ S, (O i).le b a := by
    intro b hb
    have h1 : pt b ≤ sS := Finset.singleton_subset_iff.2 hb
    exact (L i).le_trans _ _ _ ((hL _ _).1 h1 i) hSa
  by_cases hta : tA i = a
  · have hmem : top i ∈ S := hS0S (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hta⟩, rfl⟩))
    exact hAtop a haA i ((O i).le_antisymm _ _ (below _ hmem) ((htop i).2 a (Finset.mem_univ _)))
  · have hmem : tA i ∈ S := hS0S (Finset.mem_union_left _
      (Finset.mem_erase.2 ⟨hta, (htA i).1⟩))
    exact hta ((O i).le_antisymm _ _ (below _ hmem) ((htA i).2 a haA))

end ProductDimension
