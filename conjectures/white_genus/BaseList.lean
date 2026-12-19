import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Base lists (PROOF.md, section 6: `n = 1`, `m ≡ 3 (mod 4)`, `l = m + 1`)

A *base list* on `ZMod M` is one cyclic list `P` of all the residues (`P i` is the residue at
position `i`, `pos` the inverse map) with no marks, such that

* the steps `P (i + 1) - P i` are paired by an involution `μ` of the positions into pairs of
  opposite steps (`μ_step`; a step equal to `M / 2` is its own opposite, and `μ` then pairs
  the two positions that carry it);
* the map `i ↦ μ i + 1` is one single cycle on the positions (`reach`: every position reaches
  the position `0`);
* every nonzero residue `b` is a step of the reversed list (`step`), so that in some translate
  of the list `b` is immediately followed by `0`.

The translates of a base list form a good row system with `M` rows and `M` symbols
(`TransData M 0`), in which every nonzero residue is immediately followed by `0` in some
row; `diagonals`, with the residue `0` as the single vertex of the third part, then gives a
rotation system of `K_{M,M-1,1}` whose faces are all triangles and quadrangles (`C2Base.lean`).
-/

namespace WhiteGenus

/-- A base list on `ZMod M` (see the head of this file). -/
structure BaseList (M : ℕ) where
  P : ZMod M → ZMod M
  pos : ZMod M → ZMod M
  μ : ZMod M → ZMod M
  P_pos : ∀ b, P (pos b) = b
  pos_P : ∀ i, pos (P i) = i
  μ_μ : ∀ i, μ (μ i) = i
  μ_step : ∀ i, (P (μ i + 1) - P (μ i)) + (P (i + 1) - P i) = 0
  reach : ∀ i, ∃ k : ℕ, (fun x => μ x + 1)^[k] i = 0
  step : ∀ b : ZMod M, b ≠ 0 → ∃ i, P i - P (i + 1) = b

end WhiteGenus
