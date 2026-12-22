import Mathlib

/-!
# On-line chain partitioning is polynomial (Kierstead 1981)

A finite partial order is shown one point at a time. When a point is shown, an on-line algorithm
sees the order on the points shown so far and gives the new point a colour, which it never
changes. Points of one colour must form a chain. Kierstead asked whether the number of colours
needed for orders of width at most `w` is bounded by a polynomial in `w`.
-/

namespace OnlineChains

/-- An on-line algorithm: `A n R` is the colour of point number `n` (counting from `0`), where `R`
is the order relation on the points `0, ..., n`, which are all that has been shown so far. -/
abbrev Algorithm : Type := (n : ℕ) → (Fin (n + 1) → Fin (n + 1) → Prop) → ℕ

/-- The colour that `A` gives to point `i` when the points of the order `P` are shown in the
order `0, 1, 2, ...`. It depends only on the order of the points `0, ..., i`. -/
def colour (A : Algorithm) {n : ℕ} (P : PartialOrder (Fin n)) (i : Fin n) : ℕ :=
  A i fun a b => P.le (Fin.castLE i.isLt a) (Fin.castLE i.isLt b)

end OnlineChains

/-- There are `C` and `d` such that for each `w` one on-line algorithm splits every finite order
of width at most `w` into chains, with at most `C * w ^ d` colours. -/
def Claim : Prop :=
  ∃ C d : ℕ, ∀ w : ℕ, ∃ A : OnlineChains.Algorithm, ∀ (n : ℕ) (P : PartialOrder (Fin n)),
    (∀ s : Finset (Fin n), IsAntichain P.le (s : Set (Fin n)) → s.card ≤ w) →
      (∀ i, OnlineChains.colour A P i < C * w ^ d) ∧
        ∀ i j, OnlineChains.colour A P i = OnlineChains.colour A P j → P.le i j ∨ P.le j i
