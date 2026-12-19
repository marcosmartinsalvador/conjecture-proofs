import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Function.Iterate

namespace WhiteGenus

/-- The vertices of the complete tripartite graph `K_{l,m,n}`: three parts with `l`, `m` and
`n` vertices. -/
abbrev V (l m n : ℕ) : Type := Fin l ⊕ Fin m ⊕ Fin n

/-- The part (0, 1 or 2) that a vertex lies in. Two vertices are joined by an edge of
`K_{l,m,n}` exactly when they lie in different parts. -/
def part {l m n : ℕ} : V l m n → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- A rotation system of `K_{l,m,n}`: a cyclic order of the neighbours around every vertex.
`rot v u` is the neighbour that follows `u` in the cyclic order around `v`. The neighbours
of `v` are the vertices outside the part of `v`; `nbr` says that `rot v` sends neighbours to
neighbours, and `cyc` that they form one single cycle of it. (The values of `rot v` on
vertices that are not neighbours of `v` play no role.) -/
structure Rot (l m n : ℕ) where
  rot : V l m n → V l m n → V l m n
  nbr : ∀ v u, part u ≠ part v → part (rot v u) ≠ part v
  cyc : ∀ v u w, part u ≠ part v → part w ≠ part v → ∃ i : ℕ, (rot v)^[i] u = w

/-- The darts of `K_{l,m,n}`: the ordered pairs of adjacent vertices (each edge gives two). -/
abbrev Dart (l m n : ℕ) : Type := {d : V l m n × V l m n // part d.1 ≠ part d.2}

/-- Face tracing: after the dart from `u` to `v` comes the dart from `v` to the neighbour
that follows `u` around `v`. -/
def Rot.next {l m n : ℕ} (R : Rot l m n) (d : Dart l m n) : Dart l m n :=
  ⟨(d.1.2, R.rot d.1.2 d.1.1), fun h => R.nbr d.1.2 d.1.1 d.2 h.symm⟩

open Classical in
/-- The number of faces of the embedding given by a rotation system: the number of orbits of
face tracing on the darts. -/
noncomputable def Rot.faces {l m n : ℕ} (R : Rot l m n) : ℕ :=
  (Finset.univ.image (fun d : Dart l m n =>
    Finset.univ.filter (fun e : Dart l m n => ∃ i : ℕ, R.next^[i] d = e))).card

/-- White's value `⌈(l - 2)(m + n - 2) / 4⌉` (for `l ≥ 2`; the subtraction of natural numbers
makes it `0` for `l ≤ 2`, which is the right value for `l ≥ m ≥ n ≥ 1`). -/
def W (l m n : ℕ) : ℕ := ((l - 2) * (m + n - 2) + 3) / 4

end WhiteGenus

/-- White's conjecture on the orientable genus of the complete tripartite graph `K_{l,m,n}`,
`l ≥ m ≥ n ≥ 1`: the genus is `W = ⌈(l - 2)(m + n - 2) / 4⌉`.

An embedding in an orientable surface is given by a rotation system `R`; it has
`V = l + m + n` vertices, `E = lm + ln + mn` edges and `R.faces` faces, and its genus `g` is
given by Euler's formula `V - E + F = 2 - 2g`, that is, `V + F + 2g = E + 2`.

1. Lower bound, for all `l ≥ m ≥ n ≥ 1`: every rotation system has genus at least `W`.
2. Upper bound when the smallest part `n` is odd, with one family of exceptions: some
   rotation system has genus exactly `W`. The exceptions, not stated here, are `n = 1` with
   `m` even, `m ≥ 4` and `l ≡ 2 (mod 4)`.

Together: for `l ≥ m ≥ n ≥ 1` with `n` odd, outside the exceptions, the genus of `K_{l,m,n}`
is `W`. This is one part of the conjecture; the upper bound for an even `n`, and for the
exceptions, is not stated here. -/
def Claim : Prop :=
  (∀ l m n : ℕ, 1 ≤ n → n ≤ m → m ≤ l → ∀ R : WhiteGenus.Rot l m n,
    (l + m + n) + R.faces + 2 * WhiteGenus.W l m n ≤ (l * m + l * n + m * n) + 2) ∧
  (∀ l m n : ℕ, 1 ≤ n → n ≤ m → m ≤ l → n % 2 = 1 →
    ¬ (n = 1 ∧ m % 2 = 0 ∧ 4 ≤ m ∧ l % 4 = 2) →
    ∃ R : WhiteGenus.Rot l m n,
      (l + m + n) + R.faces + 2 * WhiteGenus.W l m n = (l * m + l * n + m * n) + 2)
