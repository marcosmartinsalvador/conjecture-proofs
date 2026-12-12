import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-- A row is a cyclic permutation of the n points. Each unordered triple
has a unique occurrence, specified by a row and a start position in that row. -/
def Tight (n : Nat) [NeZero n] : Prop :=
  ∃ m : Nat, ∃ cycles : Fin m → Fin n → Fin n,
    (∀ i, Function.Bijective (cycles i)) ∧
    ∀ T : Finset (Fin n), T.card = 3 →
      ∃! q : Fin m × Fin n,
        T = {cycles q.1 q.2, cycles q.1 (q.2 + 1), cycles q.1 (q.2 + 2)}

/-- Bailey–Stevens for triples through order 64. -/
def Claim : Prop :=
  ∀ n : Nat, ∀ h : 5 ≤ n, n ≤ 64 → ¬ 3 ∣ n →
    @Tight n ⟨by omega⟩
