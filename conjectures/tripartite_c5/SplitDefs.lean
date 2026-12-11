import conjectures.tripartite_c5.Defs

/-!
Definitions for the splitting lemma (PROOF.md, section 2), for an arbitrary finite set `G`
of groups and a family `c : ι → Fin 5 → G` of group cycles.
An occurrence is a pair `(k, i)`: position `i` of cycle `k`.
-/

namespace TripartiteC5

variable {G ι : Type}

/-- The next position on the same cycle. -/
def nx (o : ι × Fin 5) : ι × Fin 5 := (o.1, o.2 + 1)

/-- The previous position on the same cycle. -/
def pv (o : ι × Fin 5) : ι × Fin 5 := (o.1, o.2 - 1)

/-- The label of an occurrence: its group together with the index `idx` of the vertex of
that group it has been given. -/
def lab (c : ι → Fin 5 → G) (idx : ι × Fin 5 → ℕ) (o : ι × Fin 5) : G × ℕ := (c o.1 o.2, idx o)

/-- The number of sides (positions `o`, joining `o` and `nx o`) whose two ends carry the
labels `x` and `y`. -/
def Ecount [Fintype ι] [DecidableEq G] (c : ι → Fin 5 → G) (idx : ι × Fin 5 → ℕ)
    (x y : G × ℕ) : ℕ :=
  (Finset.univ.filter fun o : ι × Fin 5 =>
    (lab c idx o = x ∧ lab c idx (nx o) = y) ∨ (lab c idx o = y ∧ lab c idx (nx o) = x)).card

end TripartiteC5
