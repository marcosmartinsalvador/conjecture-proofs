import Mathlib

/-!
Hoffman's packing problem (D. G. Hoffman, 1978) asks: for `n` positive numbers `s 0, ..., s (n-1)`,
can `n ^ n` boxes with these side lengths be packed in the `n`-dimensional cube of side `s 0 + ... + s (n-1)`?
The claim is the case, for every `n`, in which all sides but one are equal and the remaining one is at least as long.
-/

/-- `n ^ n` boxes, each with the `n` side lengths `s` in some order (`σ m` is the order used by box number `m`)
and sides parallel to the axes, lie in the cube `[0, ∑ s i] ^ n` and have pairwise disjoint interiors.
`p m` is the corner of box `m` with the smallest coordinates. -/
def HoffmanPacking (n : ℕ) (s : Fin n → ℝ) : Prop :=
  ∃ (p : Fin (n ^ n) → Fin n → ℝ) (σ : Fin (n ^ n) → Equiv.Perm (Fin n)),
    (∀ m k, 0 ≤ p m k ∧ p m k + s (σ m k) ≤ ∑ i, s i) ∧
    ∀ m m', m ≠ m' →
      Disjoint (Set.univ.pi fun k => Set.Ioo (p m k) (p m k + s (σ m k)))
        (Set.univ.pi fun k => Set.Ioo (p m' k) (p m' k + s (σ m' k)))

/-- If all sides but side `j` are equal to `a > 0` and side `j` is at least `a`, the packing exists. -/
def Claim : Prop :=
  ∀ (n : ℕ) (s : Fin n → ℝ) (a : ℝ) (j : Fin n),
    0 < a → (∀ i, i ≠ j → s i = a) → a ≤ s j → HoffmanPacking n s
