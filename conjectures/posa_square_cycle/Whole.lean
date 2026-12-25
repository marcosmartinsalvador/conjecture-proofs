import conjectures.posa_square_cycle.Bridge2
import conjectures.posa_square_cycle.Case2
import conjectures.posa_square_cycle.Quiet
import conjectures.posa_square_cycle.F1x

/-!
**Both halves together**: from `k = 11` on, a longest square cycle on at most `2k` of `3k` points is
impossible, once two far pairs of `H` can always be linked (`lk`).
-/

namespace Posa

open Finset Classical

namespace Side

variable {V : Type} [Fintype V] {G : SimpleGraph V} {k u c : ℕ} {f : ℕ → V} {H : Finset V}

theorem meet_at {x y : V} {o : ℕ} (hx : x ∈ H) (hy : y ∈ H) (h : Meet G f x y o) :
    At (Pl G f H) x y o :=
  ⟨mem_Pl.2 ⟨hx, h.1⟩, mem_Pl.2 ⟨hy, h.2.1⟩, h.2.2.1.imp (fun g => mem_Pl.2 ⟨hx, g⟩)
    (fun g => mem_Pl.2 ⟨hy, g⟩), h.2.2.2.imp (fun g => mem_Pl.2 ⟨hx, g⟩) (fun g => mem_Pl.2 ⟨hy, g⟩)⟩

/-- the second half for every `k ≥ 11` -/
theorem false_of_lk (h : Side G k u c f H) (hk : 11 ≤ k)
    (lk : ∀ x ∈ H, ∀ y ∈ H, ∀ x' ∈ H, ∀ y' ∈ H, G.Adj x y → G.Adj x' y' → Apart x y x' y' →
      #(nonN G H x) ≤ u → #(nonN G H x') ≤ u → ∀ t t', t + 2 ≤ t' → t' ≤ t + 1 + c / 2 →
      InE (Pl G f H) (Fu G c f) x y t → OutE (Pl G f H) (Fu G c f) x' y' t' → False) : False := by
  have s := h.sys (by omega) (L := c / 2) (by omega) (fun x hx y hy x' hx' y' hy' g g' ha h1 h2 => by
    obtain ⟨e1, e2, o, m1, m2⟩ := h.two_heavy' hk hx hy hx' hy' g g' ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 h1 h2
    exact ⟨e1, e2, o, meet_at hx hy m1, meet_at hx' hy' m2⟩) lk
  by_cases hc : 17 ≤ c
  · exact s.false_of hc
  have hcu := h.cu
  have gap := h.two_u
  have hH := h.cardH
  obtain ⟨p, hp, tp⟩ : ∃ p ∈ H, mu G H p = 5 := by
    by_contra hno
    push Not at hno
    have := h.dense_le (S := H) subset_rfl fun s hs => by
      have := h.mu_le hs; have := hno s hs; omega
    omega
  have dp := card_nonN (G := G) hp
  refine s.case_x (by omega) (by omega) hp (by omega) fun x hx y hy xp yp xy dx dy => ?_
  have ex := card_nonN (G := G) hx
  have ey := card_nonN (G := G) hy
  have g1 := s.tops_apart (by omega) hp hx xp.symm (by omega) (by omega)
  have g2 := s.tops_apart (by omega) hp hy yp.symm (by omega) (by omega)
  have g3 := s.tops_apart (by omega) hx hy xy (by omega) (by omega)
  have := h.tri (by omega) hp hx hy g1 g2 g3
  have := h.mu_le_sur hp
  have := h.mu_le_sur hx
  have := h.mu_le_sur hy
  omega

end Side

end Posa
