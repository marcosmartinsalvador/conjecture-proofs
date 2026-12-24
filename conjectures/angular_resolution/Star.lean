import conjectures.angular_resolution.Triples

/-!
How many stars (a centre with `t` triples at it) contain one point.
-/

open Finset

namespace AngRes

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {T : V → V → V → Prop} {D E : ℕ}

theorem Triples.count_star (h : Triples T D E) (t : ℕ) (u : V) (S : Finset (V × Finset (V × V)))
    (hS : ∀ i ∈ S, (#i.2 = t ∧ ∀ p ∈ i.2, T i.1 p.1 p.2) ∧
      u ∈ insert i.1 (i.2.image Prod.fst ∪ i.2.image Prod.snd)) :
    #S ≤ D.choose t + 2 * (D * D.choose (t - 1)) := by
  classical
  let Nb : V → Finset (V × V) := fun v => {p | T v p.1 p.2}
  have hNb : ∀ v, #(Nb v) ≤ D := fun v => h.deg v _ (by simp [Nb])
  have hsub : S ⊆ ((powersetCard t (Nb u)).image fun s => (u, s)) ∪
      (((Nb u).biUnion fun p => (powersetCard (t - 1) (Nb p.1)).image
        fun s => (p.1, insert (u, p.2) s)) ∪
      ((Nb u).biUnion fun p => (powersetCard (t - 1) (Nb p.1)).image
        fun s => (p.1, insert (p.2, u) s))) := by
    rintro ⟨v, s⟩ hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hS _ hi
    dsimp only at h1 h2 h3
    have hs : s ⊆ Nb v := fun p hp => by simp [Nb, h2 p hp]
    rw [mem_insert, mem_union, mem_image, mem_image] at h3
    rcases h3 with rfl | ⟨⟨a, b⟩, hp, rfl⟩ | ⟨⟨a, b⟩, hp, rfl⟩
    · refine mem_union_left _ (mem_image.2 ⟨s, mem_powersetCard.2 ⟨hs, h1⟩, rfl⟩)
    · refine mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨(v, b), ?_, ?_⟩))
      · simpa [Nb] using h.swap (h2 _ hp)
      · refine mem_image.2 ⟨s.erase (a, b), mem_powersetCard.2 ⟨(erase_subset _ _).trans hs, ?_⟩, ?_⟩
        · rw [card_erase_of_mem hp, h1]
        · dsimp only; rw [insert_erase hp]
    · refine mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨(v, a), ?_, ?_⟩))
      · simpa [Nb] using h.cab (h2 _ hp)
      · refine mem_image.2 ⟨s.erase (a, b), mem_powersetCard.2 ⟨(erase_subset _ _).trans hs, ?_⟩, ?_⟩
        · rw [card_erase_of_mem hp, h1]
        · dsimp only; rw [insert_erase hp]
  have hc : ∀ v r, #(powersetCard r (Nb v)) ≤ D.choose r := fun v r => by
    rw [card_powersetCard]; exact Nat.choose_le_choose r (hNb v)
  have hb : ∀ g : V × V → Finset (V × V) → V × Finset (V × V),
      #((Nb u).biUnion fun p => (powersetCard (t - 1) (Nb p.1)).image (g p)) ≤
        D * D.choose (t - 1) := by
    intro g
    refine (card_biUnion_le_card_mul _ _ (D.choose (t - 1)) ?_).trans
      (Nat.mul_le_mul_right _ (hNb u))
    exact fun p _ => card_image_le.trans (hc _ _)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add (card_image_le.trans (hc _ _)) ((card_union_le _ _).trans ?_)
  rw [two_mul]
  exact Nat.add_le_add (hb _) (hb _)

end AngRes
