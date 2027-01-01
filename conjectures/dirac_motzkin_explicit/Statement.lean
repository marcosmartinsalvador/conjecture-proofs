import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-- The ordinary lines of a set `S` of points in the plane: the lines (one-dimensional affine
subspaces) that contain exactly two points of `S`. -/
def ordinaryLines (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  {L | Module.finrank ℝ L.direction = 1 ∧ (S ∩ L).ncard = 2}

/-- **The Dirac–Motzkin conjecture for every `n ≥ 5000`.** Let `S` be a set of `n ≥ 5000` points
in the plane, not all on one line. Then at least `n / 2` lines contain exactly two points of `S`.
(The conjecture named after Dirac and Motzkin (1951) asks for `⌊n / 2⌋` lines for every `n`; the
form with `n / 2` has two known exceptions, `n = 7` and `n = 13`. Green and Tao (2013) proved
`n / 2` for all `n` above a constant that they did not compute.) -/
def Claim : Prop :=
  ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) → 5000 ≤ S.card →
    S.card ≤ 2 * (ordinaryLines S).ncard
