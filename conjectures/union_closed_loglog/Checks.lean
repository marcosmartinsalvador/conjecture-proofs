import conjectures.union_closed_loglog.Proof
import Mathlib.Order.Irreducible

/-! What `Claim` says in other words. None of this is used in the proof. -/

namespace UCL.Checks
open Finset

/-- `F.vcDim ≤ d` means that no set of more than `d` elements is cut out by the members of `F` in all possible ways. -/
theorem vcDim_le_iff {α : Type} [DecidableEq α] (F : Finset (Finset α)) (d : ℕ) :
    F.vcDim ≤ d ↔ ∀ S : Finset α, (∀ T ⊆ S, ∃ A ∈ F, S ∩ A = T) → S.card ≤ d := by
  unfold Finset.vcDim
  rw [Finset.sup_le_iff]
  constructor
  · exact fun h S hS => h S (mem_shatterer.2 fun T hT => hS T hT)
  · exact fun h S hS => h S fun T hT => mem_shatterer.1 hS hT

/-- In particular, for each fixed `d` all large enough union-closed families of VC dimension at most `d` are settled:
the claim of `union_closed_bounded_vc`. -/
theorem fixed_d (d : ℕ) : ∃ N₀ : ℕ, ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → F.vcDim ≤ d → N₀ ≤ F.card →
      ∃ x : α, F.card < 2 * (F.filter (fun A => x ∈ A)).card := by
  obtain ⟨K, h⟩ := result
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp (Real.exp (K * ((d + 1) * Real.log (d + 2)))))
  exact ⟨N₀, fun α _ F hU hd hN => h d α F hU hd (hN₀.trans (by exact_mod_cast hN))⟩

/-- The hypotheses can be met for every `K` and every `d ≥ 1`: the `m` initial segments `{0, ..., i - 1}`, `i < m`, form a union-closed
family of `m` members with VC dimension at most 1. -/
theorem hypotheses_met (m : ℕ) : ∃ F : Finset (Finset ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧ F.vcDim ≤ 1 ∧ F.card = m := by
  refine ⟨(range m).image range, ?_, ?_, ?_⟩
  · intro A hA B hB
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hA
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hB
    refine mem_image.2 ⟨max i j, mem_range.2 (max_lt (mem_range.1 hi) (mem_range.1 hj)), ?_⟩
    ext x; simp
  · rw [vcDim_le_iff]
    intro S hS
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hlt
    wlog h : a < b generalizing a b
    · exact this b hb a ha hab.symm (lt_of_le_of_ne (not_lt.1 h) hab.symm)
    obtain ⟨A, hA, e⟩ := hS {b} (singleton_subset_iff.2 hb)
    obtain ⟨i, -, rfl⟩ := mem_image.1 hA
    have h1 : b ∈ S ∩ range i := e ▸ mem_singleton_self b
    have h2 : a ∈ S ∩ range i := mem_inter.2 ⟨ha, mem_range.2 (h.trans (mem_range.1 (mem_inter.1 h1).2))⟩
    rw [e, mem_singleton] at h2
    exact hab h2
  · rw [card_image_of_injective _ fun i j h => by simpa using congrArg card h, card_range]

/-- It is enough that no `d + 1` elements can be picked out one at a time: a set `S` such that each `s ∈ S` is the
only element of `S` in some member. (In the graph of elements and members: no induced matching with `d + 1` edges.) -/
theorem no_large_matching : ∃ K : ℝ, ∀ (d : ℕ) (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ ∃ S : Finset α, S.card = d + 1 ∧ ∀ s ∈ S, ∃ A ∈ F, S ∩ A = {s}) →
    Real.exp (Real.exp (K * ((d + 1) * Real.log (d + 2)))) ≤ F.card →
      ∃ x : α, F.card < 2 * (F.filter (fun A => x ∈ A)).card := by
  obtain ⟨K, h⟩ := result
  refine ⟨K, fun d α _ F hU hS hN => h d α F hU ?_ hN⟩
  rw [vcDim_le_iff]
  intro S hsh
  by_contra hlt
  push Not at hlt
  obtain ⟨S', hS', hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  refine hS ⟨S', hc, fun s hs => ?_⟩
  obtain ⟨A, hA, e⟩ := hsh {s} (singleton_subset_iff.2 (hS' hs))
  refine ⟨A, hA, ?_⟩
  rw [← inter_eq_left.2 hS', inter_assoc, e]
  exact inter_eq_right.2 (singleton_subset_iff.2 hs)

/-- The same for lattices. If among any `d + 1` elements one lies below the join of the others (breadth at most `d`),
and the lattice is large enough, then some join-irreducible element lies below fewer than half of the elements. -/
theorem lattices : ∃ K : ℝ, ∀ (d : ℕ) (L : Type) [Lattice L] [OrderBot L] [Fintype L],
    (∀ S : Finset L, S.card = d + 1 → ∃ s ∈ S, ∃ T ⊆ S, s ∉ T ∧ s ≤ T.sup id) →
    Real.exp (Real.exp (K * ((d + 1) * Real.log (d + 2)))) ≤ Fintype.card L →
      ∃ j : L, SupIrred j ∧ 2 * Nat.card {y : L // j ≤ y} < Fintype.card L := by
  classical
  obtain ⟨K, h⟩ := result
  refine ⟨K, fun d L _ _ _ hb hN => ?_⟩
  let f : L → Finset L := fun y => univ.filter fun j => SupIrred j ∧ ¬ j ≤ y
  have hmem : ∀ j y, j ∈ f y ↔ SupIrred j ∧ ¬ j ≤ y := fun j y => by simp [f]
  have hle : ∀ y z, f z ⊆ f y → y ≤ z := by
    intro y z hyz
    obtain ⟨s, hs, hs'⟩ := exists_supIrred_decomposition y
    rw [← hs]
    refine Finset.sup_le fun j hj => ?_
    by_contra hjz
    exact ((hmem j y).1 (hyz ((hmem j z).2 ⟨hs' hj, hjz⟩))).2 (hs ▸ le_sup (f := id) hj)
  have hinj : Function.Injective f := fun y z e => le_antisymm (hle y z e.symm.subset) (hle z y e.subset)
  set F := univ.image f with hF
  have hcard : F.card = Fintype.card L := by rw [hF, card_image_of_injective _ hinj, card_univ]
  have hU : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F := by
    intro A hA B hB
    obtain ⟨y, -, rfl⟩ := mem_image.1 hA
    obtain ⟨z, -, rfl⟩ := mem_image.1 hB
    refine mem_image.2 ⟨y ⊓ z, mem_univ _, ?_⟩
    ext j
    rw [mem_union, hmem, hmem, hmem, le_inf_iff]
    tauto
  have hvc : F.vcDim ≤ d := by
    rw [vcDim_le_iff]
    intro S hsh
    by_contra hlt
    push Not at hlt
    obtain ⟨S', hS', hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    obtain ⟨s, hs, T, hT, hsT, hsup⟩ := hb S' hc
    obtain ⟨A, hA, e⟩ := hsh {s} (singleton_subset_iff.2 (hS' hs))
    obtain ⟨y, -, rfl⟩ := mem_image.1 hA
    have hsy : s ∈ f y := (mem_inter.1 (e.symm ▸ mem_singleton_self s : s ∈ S ∩ f y)).2
    obtain ⟨A0, hA0, e0⟩ := hsh S (Subset.refl S)
    obtain ⟨y0, -, rfl⟩ := mem_image.1 hA0
    refine ((hmem s y).1 hsy).2 (hsup.trans (Finset.sup_le fun t ht => ?_))
    have htS := hS' (hT ht)
    have hirr : SupIrred t := ((hmem t y0).1 (inter_eq_left.1 e0 htS)).1
    by_contra hty
    have : t ∈ S ∩ f y := mem_inter.2 ⟨htS, (hmem t y).2 ⟨hirr, hty⟩⟩
    rw [e, mem_singleton] at this
    exact hsT (this ▸ ht)
  obtain ⟨j, hj⟩ := h d L F hU hvc (hcard ▸ hN)
  have e1 : (F.filter fun A => j ∈ A).card = (univ.filter fun y => j ∈ f y).card := by
    rw [hF, filter_image, card_image_of_injective _ hinj]
  rw [e1, hcard] at hj
  have hirr : SupIrred j := by
    by_contra hn
    have : (univ.filter fun y => j ∈ f y) = ∅ := by
      rw [filter_eq_empty_iff]; intro y _ hy; exact hn ((hmem j y).1 hy).1
    rw [this] at hj; simp at hj
  refine ⟨j, hirr, ?_⟩
  have e2 : (univ.filter fun y => j ∈ f y) = univ.filter fun y => ¬ j ≤ y := by
    ext y; simp [f, hirr]
  have e3 := card_filter_add_card_filter_not (s := (univ : Finset L)) (fun y => j ≤ y)
  rw [card_univ] at e3
  rw [e2] at hj
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  omega

end UCL.Checks

#print axioms result
#print axioms UCL.Checks.fixed_d
#print axioms UCL.Checks.hypotheses_met
#print axioms UCL.Checks.no_large_matching
#print axioms UCL.Checks.lattices
