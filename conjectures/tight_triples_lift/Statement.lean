import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Ring.Parity

/-- A row is a cyclic permutation of the n points. Each unordered triple
has a unique occurrence, specified by a row and a start position in that row. -/
def Tight (n : Nat) [NeZero n] : Prop :=
  ∃ m : Nat, ∃ cycles : Fin m → Fin n → Fin n,
    (∀ i, Function.Bijective (cycles i)) ∧
    ∀ T : Finset (Fin n), T.card = 3 →
      ∃! q : Fin m × Fin n,
        T = {cycles q.1 q.2, cycles q.1 (q.2 + 1), cycles q.1 (q.2 + 2)}

/-- Tight Hamilton decompositions of the triples (Bailey–Stevens for triples):
* doubling: order `m ≥ 5` gives order `2m`;
* sevenfold: odd order `t ≥ 5` gives order `7t`;
* hence every order `n ≥ 5` not divisible by 3 of the form `2^a 7^b r` with `r ≤ 61`. -/
def Claim : Prop :=
  (∀ m : Nat, ∀ h : 5 ≤ m, @Tight m ⟨by omega⟩ → @Tight (2 * m) ⟨by omega⟩) ∧
  (∀ t : Nat, ∀ h : 5 ≤ t, Odd t → @Tight t ⟨by omega⟩ → @Tight (7 * t) ⟨by omega⟩) ∧
  (∀ n : Nat, ∀ h : 5 ≤ n, ¬ 3 ∣ n → (∃ a b r : Nat, n = 2 ^ a * 7 ^ b * r ∧ r ≤ 61) →
    @Tight n ⟨by omega⟩)
