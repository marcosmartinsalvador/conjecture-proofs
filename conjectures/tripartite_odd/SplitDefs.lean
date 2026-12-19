import conjectures.tripartite_odd.Matching

/-!
Definitions for the splitting lemma (PROOF.md, section 1), for an arbitrary finite set `G`
of groups and a family `c : ι → Fin L → G` of group cycles of length `L`.
An occurrence is a pair `(k, i)`: position `i` of cycle `k`.
-/

namespace TripartiteOdd

variable {G ι : Type} {L : ℕ} [NeZero L]

/-- The next position on the same cycle. -/
def nx (o : ι × Fin L) : ι × Fin L := (o.1, o.2 + 1)

/-- The previous position on the same cycle. -/
def pv (o : ι × Fin L) : ι × Fin L := (o.1, o.2 - 1)

/-- The label of an occurrence: its group together with the index `idx` of the vertex of
that group it has been given. -/
def lab (c : ι → Fin L → G) (idx : ι × Fin L → ℕ) (o : ι × Fin L) : G × ℕ := (c o.1 o.2, idx o)

/-- The number of sides (positions `o`, joining `o` and `nx o`) whose two ends carry the
labels `x` and `y`. -/
def Ecount [Fintype ι] [DecidableEq G] (c : ι → Fin L → G) (idx : ι × Fin L → ℕ)
    (x y : G × ℕ) : ℕ :=
  (Finset.univ.filter fun o : ι × Fin L =>
    (lab c idx o = x ∧ lab c idx (nx o) = y) ∨ (lab c idx o = y ∧ lab c idx (nx o) = x)).card

end TripartiteOdd
