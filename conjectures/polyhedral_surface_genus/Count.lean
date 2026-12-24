import conjectures.polyhedral_surface_genus.Statement
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Edges against triangles, and the upper bound -/

namespace PolyhedralSurface

variable {α : Type*} [DecidableEq α] {F : Set (Finset α)}

/-- Every triangle has three edges and every edge lies in two triangles. -/
theorem three_mul_triangles (h : IsClosedSurface F)
    (hd : ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F) :
    3 * {s ∈ F | s.card = 3}.ncard = 2 * {s ∈ F | s.card = 2}.ncard := by
  classical
  have fin : ∀ k : ℕ, {s ∈ F | s.card = k}.Finite := fun k => h.finite.subset fun s hs => hs.1
  rw [Set.ncard_eq_toFinset_card _ (fin 3), Set.ncard_eq_toFinset_card _ (fin 2)]
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (fin 2).toFinset) (t := (fin 3).toFinset) (r := fun e t => e ⊆ t)
  have a : ∀ e ∈ (fin 2).toFinset,
      (((fin 3).toFinset).bipartiteAbove (fun e t => e ⊆ t) e).card = 2 := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    rw [← h.two_triangles e he.1 he.2, ← Set.ncard_coe_finset]
    congr 1
    ext t
    simp [Finset.bipartiteAbove, and_assoc]
  have b : ∀ t ∈ (fin 3).toFinset,
      (((fin 2).toFinset).bipartiteBelow (fun e t => e ⊆ t) t).card = 3 := by
    intro t ht
    rw [Set.Finite.mem_toFinset] at ht
    have : ((fin 2).toFinset).bipartiteBelow (fun e t => e ⊆ t) t = t.powersetCard 2 := by
      ext e
      simp only [Finset.bipartiteBelow, Finset.mem_filter, Set.Finite.mem_toFinset,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hd t ht.1 e h1 (Finset.card_pos.1 (by omega)), h2⟩, h1⟩
    rw [this, Finset.card_powersetCard, ht.2]
    rfl
  rw [Finset.sum_congr rfl a, Finset.sum_congr rfl b] at key
  simp only [Finset.sum_const, smul_eq_mul] at key
  omega

/-- The genus is at most `(n - 3)(n - 4)/12`. -/
theorem genus_le {n g : ℕ} (h : HasGenus F n g) (hd : ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F) :
    12 * (g : ℤ) ≤ (n - 3) * (n - 4) := by
  classical
  obtain ⟨hs, hn, he⟩ := h
  have fin : ∀ k : ℕ, {s ∈ F | s.card = k}.Finite := fun k => hs.finite.subset fun s hs => hs.1
  have h3 := three_mul_triangles hs hd
  have h2 : {s ∈ F | s.card = 2}.ncard ≤ n.choose 2 := by
    let V := (fin 1).toFinset.biUnion id
    have hV : V.card ≤ n := by
      refine (Finset.card_biUnion_le).trans ?_
      rw [← hn, Set.ncard_eq_toFinset_card _ (fin 1), Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun s hs => ?_
      rw [Set.Finite.mem_toFinset] at hs
      exact hs.2.le
    rw [Set.ncard_eq_toFinset_card _ (fin 2)]
    refine le_trans ?_ (Nat.choose_le_choose 2 hV)
    rw [← Finset.card_powersetCard]
    refine Finset.card_le_card fun e he => ?_
    rw [Set.Finite.mem_toFinset] at he
    refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, he.2⟩
    refine Finset.mem_biUnion.2 ⟨{x}, ?_, by simp⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨hd e he.1 {x} (by simpa using hx) (by simp), by simp⟩
  have h2' : 2 * ({s ∈ F | s.card = 2}.ncard : ℤ) ≤ n * (n - 1) := by
    rw [Nat.choose_two_right] at h2
    have h4 := Nat.div_mul_le_self (n * (n - 1)) 2
    have h5 : 2 * {s ∈ F | s.card = 2}.ncard ≤ n * (n - 1) := by omega
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp at h5 ⊢
      omega
    · have := (Int.ofNat_le.2 h5)
      push_cast [Nat.cast_sub h0] at this
      exact this
  unfold eulerChar at he
  rw [hn] at he
  have h3' : 3 * ({s ∈ F | s.card = 3}.ncard : ℤ) = 2 * {s ∈ F | s.card = 2}.ncard := by
    exact_mod_cast h3
  nlinarith

end PolyhedralSurface
