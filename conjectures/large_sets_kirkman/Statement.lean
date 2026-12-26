import Mathlib

/-!
Sylvester's problem of the fifteen schoolgirls for every number of girls (Sylvester 1850; large sets of Kirkman triple systems).

`v` girls walk out every day in groups of three. A *Kirkman timetable* is a set of days, each day a partition of the girls into
groups of three, such that any two girls walk in the same group on exactly one day. Sylvester asked for `v - 2` Kirkman
timetables such that any three girls walk together, as a group, in exactly one of them (a large set LKTS(v)). The condition
`v % 6 = 3` is necessary.
-/

/-- A Kirkman timetable for `v` girls: every day is a partition of the girls into groups of three, and any two girls are in the
same group exactly once, counting all days. -/
def IsKirkman (v : ℕ) (K : Set (Set (Finset (Fin v)))) : Prop :=
  (∀ D ∈ K, (∀ t ∈ D, t.card = 3) ∧ ∀ x, ∃! t, t ∈ D ∧ x ∈ t) ∧
  ∀ x y, x ≠ y → ∃! p : Set (Finset (Fin v)) × Finset (Fin v), p.1 ∈ K ∧ p.2 ∈ p.1 ∧ x ∈ p.2 ∧ y ∈ p.2

/-- A large set: Kirkman timetables such that every three girls form a group in exactly one of them. -/
def IsLargeSet (v : ℕ) (S : Set (Set (Set (Finset (Fin v))))) : Prop :=
  (∀ K ∈ S, IsKirkman v K) ∧ ∀ t : Finset (Fin v), t.card = 3 → ∃! K, K ∈ S ∧ ∃ D ∈ K, t ∈ D

/-- A large set exists for every `v` with `v % 6 = 3`, except possibly for at most 14326 values, all of them at most 5103495. -/
def Claim : Prop :=
  ∃ X : Finset ℕ, X.card ≤ 14326 ∧ (∀ v ∈ X, v ≤ 5103495) ∧ ∀ v, v % 6 = 3 → v ∉ X → ∃ S, IsLargeSet v S
