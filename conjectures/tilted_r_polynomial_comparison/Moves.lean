import conjectures.tilted_r_polynomial_comparison.Marked

/-!
# Moves between reflection orderings, and marked paths of a block

Part of the proof of `MarkedInv n` for every `n` (`MarkedInvProof.lean`, `markedInv_holds`):
the type-A case of the theorem of Brenti, Fomin and Postnikov read coefficient by coefficient.

Route. Two reflection orderings are joined by a chain of elementary moves (`Move`): the
exchange of two neighbours with no common index, and the reversal of three neighbours
`e_i - e_j, e_i - e_k, e_j - e_k` (`Connect.lean`). The first move does not change `mwalk` at
all (`Comm.lean`). For the second, the marked paths of the block of three roots are matched
explicitly (`BraidLocal.lean`) and the matching is carried to the whole list (`Block.lean`).
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- Two roots with no common index: their reflections commute. -/
def Disjoint2 (β γ : PosRoot n) : Prop :=
  β.1.1 ≠ γ.1.1 ∧ β.1.1 ≠ γ.1.2 ∧ β.1.2 ≠ γ.1.1 ∧ β.1.2 ≠ γ.1.2

/-- One elementary move between lists of roots: two neighbours with no common index are
exchanged, or three neighbours `e_i - e_j, e_i - e_k, e_j - e_k` (`i < j < k`) are reversed
(in either direction). -/
def Move (L L' : List (PosRoot n)) : Prop :=
  (∃ (A B : List (PosRoot n)) (β γ : PosRoot n), Disjoint2 β γ ∧
      L = A ++ β :: γ :: B ∧ L' = A ++ γ :: β :: B) ∨
  (∃ (A B : List (PosRoot n)) (i j k : Fin n) (hij : i < j) (hjk : j < k),
      (L = A ++ root i j hij :: root i k (hij.trans hjk) :: root j k hjk :: B ∧
        L' = A ++ root j k hjk :: root i k (hij.trans hjk) :: root i j hij :: B) ∨
      (L = A ++ root j k hjk :: root i k (hij.trans hjk) :: root i j hij :: B ∧
        L' = A ++ root i j hij :: root i k (hij.trans hjk) :: root j k hjk :: B))

/-- The marked paths of a block `M` of roots, started at the permutation `q`: label set `p.1`
inside `M`, marks `p.2` equal to `0` off the label set, end point `y`, weight `δ`, all marks
allowed, `s` edges. (`markedPaths` for the list `M`, with the extra condition that the label
set lies in `M`.) -/
def locPaths (M : List (PosRoot n)) (q y : Perm n) (δ : Fin n → ℤ) (s : ℕ) :
    Set (Finset (PosRoot n) × (PosRoot n → ℕ)) :=
  {p | p.1 ⊆ M.toFinset ∧ (∀ β, β ∉ p.1 → p.2 β = 0) ∧ (mwalk M p.1 p.2 q).1 = y ∧
    (mwalk M p.1 p.2 q).2.1 = δ ∧ (mwalk M p.1 p.2 q).2.2 ∧ p.1.card = s}

end TiltedCore
