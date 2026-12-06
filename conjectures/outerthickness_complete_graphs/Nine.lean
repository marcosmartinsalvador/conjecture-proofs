import conjectures.outerthickness_complete_graphs.Statement
import conjectures.outerthickness_complete_graphs.Assemble

/-!
# The case `m = 9 w`: `K_{36 w + 3}` is covered by `9 w + 1` graphs with circular drawings

Copied from the folder `outerthickness_complete_graphs` (blow-up of the all-even pattern of
size 9, Theorem B of its PROOF.md); only the final theorem is renamed `OT.nine`.
-/

namespace OT

/-- the graph on `Fin n` read off an edge relation on positions -/
def mkG (n : ℕ) (φ : ℕ → ℕ) (E : ℕ → ℕ → Prop) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (E (φ x) (φ y) ∨ E (φ y) (φ x))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem mkG_draw {n : ℕ} {φ : ℕ → ℕ} {E : ℕ → ℕ → Prop} (hlt : ∀ a b, E a b → a < b)
    (hnc : NC E) (hinj : ∀ x y, x < n → y < n → φ x = φ y → x = y) :
    Outerthickness.HasCircularDrawing (mkG n φ E) := by
  refine ⟨fun x => φ x.val, ?_, ?_⟩
  · intro x y h
    exact Fin.ext (hinj _ _ x.2 y.2 h)
  · rintro x y u v ⟨-, h1⟩ ⟨-, h2⟩ ⟨l1, l2, l3⟩
    dsimp only at l1 l2 l3
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact hnc _ _ _ _ h1 h2 l1 l2 l3
      · have := hlt _ _ h2; omega
    · have := hlt _ _ h1; omega

theorem draw_part {w j : ℕ} (hw : 1 ≤ w) :
    Outerthickness.HasCircularDrawing (mkG (36 * w + 3) (phi w j) (Ep w j)) := by
  by_cases hj : j < 9 * w
  · have e1 : phi w j = phiH w j := by funext v; unfold phi; rw [if_pos hj]
    have e2 : Ep w j = EH w j := by funext a b; unfold Ep; rw [if_pos hj]
    rw [e1, e2]
    exact mkG_draw (fun a b h => EH_lt hw hj h) (nc_EH hw hj)
      (fun x y hx hy h => phiH_inj hw hj hx hy h)
  · have e1 : phi w j = phiS w := by funext v; unfold phi; rw [if_neg hj]
    have e2 : Ep w j = ES w := by funext a b; unfold Ep; rw [if_neg hj]
    rw [e1, e2]
    exact mkG_draw (fun a b h => h.1) (nc_S w) (fun x y hx hy h => phiS_inj hw hx hy h)

theorem nine (w : ℕ) (hw : 1 ≤ w) : Outerthickness.CoveredByCircular (36 * w + 3) (9 * w + 1) := by
  refine ⟨fun j => mkG (36 * w + 3) (phi w j.val) (Ep w j.val),
    fun j => draw_part hw, ?_⟩
  intro x y hxy
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  obtain ⟨j, hj, h⟩ := cover hw x.2 y.2 hne
  exact ⟨⟨j, hj⟩, hxy, h⟩

end OT
