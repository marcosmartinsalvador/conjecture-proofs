import conjectures.posa_square_cycle.Five
import conjectures.posa_square_cycle.Heavy

/-!
Putting the cases together: the setting `Ctx` is impossible.
-/

namespace Posa

open Finset Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {c k : ℕ} {f : ℕ → V} {H : Finset V}

/-- **The setting of Theorem B is impossible.** -/
theorem Ctx.false (h : Ctx G k c f H) : False := by
  have hpos := h.pos
  have hmu : ∀ x ∈ H, 3 * mu G H x + 2 ≤ #H := fun x hx => h.mu_le hx
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #H by omega)
  have hx' := hmu x hx
  by_cases h2 : #H = 2
  · exact h.two h2
  by_cases h5 : #H = 5
  · exact h.five h5
  have h3 : 3 ≤ #H := by omega
  have tri : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, G.Adj x y → G.Adj x z → G.Adj y z →
      mu G H x + mu G H y + mu G H z + 4 ≤ #H :=
    fun x hx y hy z hz a b d => h.tri h3 hx hy hz a b d
  by_cases h4 : #H ≤ 4
  · have hK : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y := fun x hx y hy hxy =>
      adj_of_mu (by have := hmu x hx; omega) hy hxy.symm
    by_cases h4' : #H = 4
    · exact h.full h4'.ge hK
    · obtain ⟨y, hy, y1⟩ := exists_other (H := H) (F := {x}) (by rw [card_singleton]; omega)
      obtain ⟨z, hz, z1⟩ := exists_other (H := H) (F := {x, y}) (by
        have := card_le_two (a := x) (b := y); omega)
      simp only [mem_insert, mem_singleton, not_or] at y1 z1
      have := tri x hx y hy z hz (hK x hx y hy (Ne.symm y1)) (hK x hx z hz (Ne.symm z1.1))
        (hK y hy z hz (Ne.symm z1.2))
      omega
  · have h6 : 6 ≤ #H := by omega
    have hT : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, #H ≤ 3 * mu G H x + 5 → #H ≤ 3 * mu G H y + 5 →
        #H ≤ 3 * mu G H z + 5 → G.Adj x y → G.Adj x z → G.Adj y z → False :=
      fun x hx y hy z hz w1 w2 w3 a b d => h.heavy h6 tri hx hy hz w1 w2 w3 a b d
    by_cases hK : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → G.Adj x y
    · exact h.full (by omega) hK
    push Not at hK
    obtain ⟨z, hz, z', hz', hne, hzz⟩ := hK
    by_cases ht : ∃ t ∈ H, 3 * mu G H t + 2 = #H
    · obtain ⟨t, ht, htt⟩ := ht
      exact h.tight h6 hT ht htt
    · push Not at ht
      exact h.light h6 (fun s hs => by have := hmu s hs; have := ht s hs; omega) hT hz hz' hne hzz

end Posa
