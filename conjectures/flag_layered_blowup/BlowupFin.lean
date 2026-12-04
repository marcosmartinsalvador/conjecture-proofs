import Mathlib
import conjectures.flag_layered_blowup.Statement
import conjectures.flag_layered_blowup.Transport
import conjectures.flag_layered_blowup.BlowDefs
import conjectures.flag_layered_blowup.BlowBasic
import conjectures.flag_layered_blowup.BlowInterval
import conjectures.flag_layered_blowup.BlowFlag

namespace FlagBlow

open Finset

/-- Theorem 1 on the big vertex type: the blow-up is flag and 1-layered with
`s (t - 1) + q (s - 1) + 1` layers. (Assembly of `blow_nonempty`, `blow_card`,
`blow_disj`, `blow_interval`, `blow_flag`.) -/
theorem blow_good {q n t s : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {L : Fin t → Set (Finset (Fin n))} (hL : IsOneLayered q L) :
    IsOneLayered (q + 1) (Blow q s L) ∧ IsFlag (Blow q s L) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, blow_flag L _⟩
  · intro ℓ
    exact blow_nonempty hq ht hs hL ℓ (Nat.lt_succ_iff.mp ℓ.isLt)
  · intro ℓ F hF
    exact blow_card hL (ℓ : ℕ) F hF
  · intro a b F ha hb
    exact Fin.ext (blow_disj hL (a : ℕ) (b : ℕ) F ha hb)
  · intro S hS a b c hab hbc ha hc
    exact blow_interval hq hs hL S hS (a : ℕ) (b : ℕ) (c : ℕ) hab hbc ha hc

/-- Theorem 1 on `Fin (n s + f)`: the vertices used by the blow-up are the copies
(`n s` of them) and the labels of the `f` members; pull back with `comap_good` along an
embedding `Fin (n * s + f) ↪ W n s` onto `(Fin n × Fin s) ⊕ {members}`. -/
theorem blowup : BlowupClaim := by
  intro q n t s hq ht hs L hL
  classical
  have hcard : Nat.card ((Fin n × Fin s) ⊕ ↥(⋃ τ, L τ)) = n * s + (⋃ τ, L τ).ncard := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_fin, Nat.card_coe_set_eq]
  let e : ((Fin n × Fin s) ⊕ ↥(⋃ τ, L τ)) ≃ Fin (n * s + (⋃ τ, L τ).ncard) :=
    (Finite.equivFin _).trans (finCongr hcard)
  let φ : Fin (n * s + (⋃ τ, L τ).ncard) ↪ W n s :=
    e.symm.toEmbedding.trans
      (Function.Embedding.sumMap (Function.Embedding.refl _) (Function.Embedding.subtype _))
  have hφ : ∀ y, φ (e y) =
      Function.Embedding.sumMap (Function.Embedding.refl _) (Function.Embedding.subtype _) y := by
    intro y
    simp [φ]
  have hcov : ∀ ℓ, ∀ F ∈ Blow q s L ℓ, ∀ x ∈ F, x ∈ Set.range φ := by
    rintro ℓ F ⟨τ, E, hE, i, rfl, -⟩ x hx
    simp only [M, Finset.mem_insert, Finset.mem_map] at hx
    rcases hx with rfl | ⟨v, -, rfl⟩
    · refine ⟨e (Sum.inr ⟨E, Set.mem_iUnion.2 ⟨τ, hE⟩⟩), ?_⟩
      rw [hφ]
      rfl
    · refine ⟨e (Sum.inl (v, i v)), ?_⟩
      rw [hφ]
      rfl
  have hg := blow_good hq ht hs hL
  exact ⟨_, (comap_good φ hcov hg.1 hg.2).1, (comap_good φ hcov hg.1 hg.2).2⟩

end FlagBlow
