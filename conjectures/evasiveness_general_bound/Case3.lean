import conjectures.evasiveness_general_bound.TestThm
import conjectures.evasiveness_general_bound.Relab
import conjectures.evasiveness_general_bound.CertCheck
import conjectures.evasiveness_general_bound.Case3Def

/-!
# Case 3: `Case3Bound`

The world of a prime `p ≡ 11 (mod 12)` and `2 ≤ r ≤ p − 3` gives, for a property whose decision
tree is shallower than `6p² − 2p`, a function with all of `Hyps`; the certificate says that there is
none.
-/

namespace Evasive.W

open SimpleGraph Evasive.Fin20

open Classical in
theorem case3_bound : Case3Bound := by
  intro hO p r hp hp12 hr hrp P hmono hinv hstar hcostar t ht
  by_contra hdepth
  push_neg at hdepth
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (r < p) := ⟨by omega⟩
  let E : Pt p r ≃ Fin (4 * p + 1 + r) := Fintype.equivFinOfCardEq card_Pt
  have hstar' : ∀ c, P (starGraph c) := by
    intro c
    have := map_starGraph (⟨0, by omega⟩ : Fin (4 * p + 1 + r)) (Equiv.swap ⟨0, by omega⟩ c)
    rw [Equiv.swap_apply_left] at this
    rw [← this]
    exact (hinv _ _).mpr hstar
  have hcostar' : ∀ c, ¬ P (coStarGraph c) := by
    intro c
    have := map_coStarGraph (⟨0, by omega⟩ : Fin (4 * p + 1 + r)) (Equiv.swap ⟨0, by omega⟩ c)
    rw [Equiv.swap_apply_left] at this
    rw [← this]
    exact fun h => hcostar ((hinv _ _).mp h)
  let F : ℕ → Bool := fun S => decide (Q E P (WG (p := p) (r := r) S))
  have hF : ∀ S, F S = true ↔ Q E P (WG (p := p) (r := r) S) := fun S => decide_eq_true_iff
  have hF' : ∀ S, F S = false ↔ ¬ Q E P (WG (p := p) (r := r) S) := fun S => decide_eq_false_iff_not
  refine no_function F ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg S _
    rw [Bool.eq_iff_iff, hF, hF, ← WG_act hg (fun _ => 1) S]
    exact Q_perm E P hinv _ _
  · intro S T _ h hS
    rw [hF] at hS ⊢
    exact Q_mono E P hmono (WG_mono h) hS
  · intro m hm S _ hS
    rw [hF] at hS ⊢
    have hrel : ∃ π : Pt p r → Pt p r, IsRelab m π := by
      interval_cases m
      · exact ⟨_, relab0⟩
      · exact ⟨_, relab1⟩
      · exact ⟨_, relab2⟩
      · exact ⟨_, relab3⟩
    obtain ⟨π, hπ⟩ := hrel
    exact Q_mono E P hmono (WG_rel_le hm hπ S) ((Q_perm E P hinv _ _).mpr hS)
  · intro S _ hS
    rw [hF]
    obtain ⟨c, hc⟩ := dom_star (p := p) (r := r) (by omega) hS
    refine Q_mono E P hmono hc ?_
    show P _
    rw [starPt_map]
    exact hstar' _
  · intro S _ hS
    rw [hF']
    obtain ⟨c, hc⟩ := iso_coStar (p := p) (r := r) (by omega) hS
    intro h
    have h2 : P ((coStarPt c).map E.toEmbedding) := Q_mono E P hmono hc h
    rw [coStarPt_map] at h2
    exact hcostar' _ h2
  · intro A B g hg hv ho hA hB
    rw [hF'] at hA
    rw [hF] at hB
    have := test_sum hO hp12 E P hmono hinv t ht hdepth A B g hg hv ho hA hB
    refine Eq.trans ?_ this
    congr 1
    apply List.map_congr_left
    intro q _
    exact if_congr (hF q.2) rfl rfl

end Evasive.W
