import conjectures.posa_square_cycle.Sizes
import conjectures.posa_square_cycle.Thirty

/-!
**Pósa's conjecture (1962), for every `n`.** Half B (`Long.lean`): for `n = 3k` a square cycle on more
than `2k` points is enough. Half A: `Sizes.lean` for `k ≤ 9`, `Thirty.lean` for `k = 10`, `Lk.lean` for
`k ≥ 11`.
-/

theorem result : Claim :=
  Posa.claim_of_side (K := 11)
    (fun k h2 hk => by
      rcases Nat.lt_or_ge k 10 with h | h
      · exact Posa.longAt_small h2 (by omega)
      · obtain rfl : k = 10 := by omega
        exact Posa.longAt_ten)
    (fun _ _ _ _ _ _ _ _ hk h => h.false_big hk)
