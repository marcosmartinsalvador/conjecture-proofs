import conjectures.stanley_lmn_scd.RestTwo
import conjectures.stanley_lmn_scd.Hub

/-!
# The flexible part takes over the rest: one step
-/

namespace StanleyLmn

open Finset

/-- all matchings agreeing with `ρ` on `U` and of the same sign are states -/
def FlxS (m n i : ℕ) (U : Finset (Sl n m i)) (ρ : Equiv.Perm (Sl n m i)) : Prop :=
  ∀ π : Equiv.Perm (Sl n m i), (∀ u ∈ U, π u = ρ u) → Equiv.Perm.sign π = Equiv.Perm.sign ρ → St m n i π

/-- all matchings agreeing with `ρ` on `U` are states -/
def FlxF (m n i : ℕ) (U : Finset (Sl n m i)) (ρ : Equiv.Perm (Sl n m i)) : Prop :=
  ∀ π : Equiv.Perm (Sl n m i), (∀ u ∈ U, π u = ρ u) → St m n i π

/-- the two conditions for `κ` chains of the rigid part to end in this step -/
def Gr (v q k u κ : ℕ) : Prop :=
  (∀ B ⊆ srt v q ((k + 1 : ℕ) : ℤ), ∀ W ⊆ srt v q ((k + 1 : ℕ) : ℤ), #B + #W ≤ u →
    #B + #W ≤ κ + #(loS v q ((k + 1 : ℕ) : ℤ) B) + #(loS v q ((k + 1 : ℕ) : ℤ) W)) ∧
  ∀ A ⊆ srt v q (k : ℤ), ∀ A' ⊆ srt v q (k : ℤ), ∀ r : ℕ, u ≤ r + #(upS v q k A) + #(upS v q k A') →
    κ + #A + #A' ≤ #(upS v q k A) + #(upS v q k A') + r

theorem gr_congr {v v' q k u κ : ℕ} (h : k + 1 ≤ v) (h' : k + 1 ≤ v') (H : Gr v q k u κ) : Gr v' q k u κ := by
  constructor
  · intro B hB W hW
    rw [srt_eq h' h] at hB hW
    rw [loS_eq h' h, loS_eq h' h]
    exact H.1 B hB W hW
  · intro A hA A' hA' r
    rw [srt_eq (v := v') (v' := v) (by omega) (by omega)] at hA hA'
    rw [upS_eq (v := v') (v' := v) (by omega) (by omega), upS_eq (v := v') (v' := v) (by omega) (by omega)]
    exact H.2 A hA A' hA' r

theorem grow_step {m n k κ : ℕ} (hi : 2 * (k + 1) ≤ m * n) (hSP : SP n m k) {U : Finset (Sl n m (k + 1))}
    {ρ : Equiv.Perm (Sl n m (k + 1))} (h : FlxS m n (k + 1) U ρ) (hG : Gr n m k #U κ)
    (hD : #(srt n m (k : ℤ)) + κ + 2 ≤ #(srt n m ((k + 1 : ℕ) : ℤ))) :
    ∃ (U' : Finset (Sl n m k)) (ρ' : Equiv.Perm (Sl n m k)), #U' + κ = #U ∧ FlxF m n k U' ρ' := by
  classical
  have c0 : ∀ j : ℕ, Fintype.card (Sl n m j) = #(srt n m (j : ℤ)) := fun j => Fintype.card_coe _
  have eN : ∀ A : Finset (Sl n m k), #(nb (cv (i := k) (j := k + 1)) A) = #(upS n m (k : ℤ) (und A)) := fun A => by
    rw [← und_nb, card_und]
  have eL : ∀ F : Finset (Sl n m (k + 1)), #(nbd (cv (i := k) (j := k + 1)) F) =
      #(loS n m ((k + 1 : ℕ) : ℤ) (und F)) := fun F => by
    rw [← und_nbd, card_und]
  obtain ⟨f, g, hf, hg, hfl, hgl, hiff, h0, hU⟩ := hub_step (cv (n := n) (m := m) (i := k) (j := k + 1)) ρ U κ
    (#(srt n m ((k + 1 : ℕ) : ℤ)) - #(srt n m (k : ℤ)) - κ) (by rw [c0, c0]; omega)
    (by
      intro B W hB hW hBW
      have h1 := hG.1 (und B) (und_sub B) (und (W.map ρ.toEmbedding)) (und_sub _) (by
        rw [card_und, card_und, card_map, ← card_union_of_disjoint hBW]
        exact card_le_card (union_subset hB hW))
      rw [card_und, card_und, card_map] at h1
      rw [eL, eL]; exact h1)
    (by
      intro A A'
      have h1 := hG.2 (und A) (und_sub A) (und A') (und_sub A')
        #(U \ (nb (cv (i := k) (j := k + 1)) A ∪ (nb (cv (i := k) (j := k + 1)) A').map ρ.symm.toEmbedding)) (by
        rw [← eN, ← eN]
        have h2 := card_le_card_sdiff_add_card (t := nb (cv (i := k) (j := k + 1)) A ∪
          (nb (cv (i := k) (j := k + 1)) A').map ρ.symm.toEmbedding) (s := U)
        have h3 := card_union_le (nb (cv (i := k) (j := k + 1)) A)
          ((nb (cv (i := k) (j := k + 1)) A').map ρ.symm.toEmbedding)
        rw [card_map] at h3
        omega)
      rw [card_und, card_und] at h1
      rw [eN, eN]; exact h1)
    (by
      intro A F hF
      have h1 := hSP (und A) (und_sub A) (und F) (und_sub F) (by rw [card_und, ← eN]; exact hF)
      rw [card_und, card_und] at h1
      rw [eN, eL]; exact h1)
  obtain ⟨ρ', hρ1, hρ2⟩ := flex_lift f g hf hg ρ U hiff (by omega)
  refine ⟨univ.filter fun y => f y ∈ U, ρ', hU, fun π' hπ' => ?_⟩
  obtain ⟨π, h1, h2, h3⟩ := hρ2 π' fun y hy => hπ' y (mem_filter.2 ⟨mem_univ _, hy⟩)
  exact st_step hi (h π h1 h2) f g π' hf hfl hgl h3

end StanleyLmn
