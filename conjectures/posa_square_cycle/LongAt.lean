import conjectures.posa_square_cycle.Reduce

/-!
What a small size has to give. Apart from `Sizes.lean`, so that the main argument does not wait for
the certificates.
-/

namespace Posa

open Finset Classical

/-- there is a long square cycle for `n = 3k`, given the conjecture for smaller `n` -/
def LongAt (k : ℕ) : Prop := (∀ m, 3 ≤ m → m < 3 * k → Span m) → ∀ (V : Type) [Fintype V]
  (G : SimpleGraph V), Fintype.card V = 3 * k → (∀ v, 2 * k ≤ #{y | G.Adj v y}) →
    ∃ l, SqCyc G l ∧ 2 * k < l.length

theorem longAt_of {k : ℕ} (hk : 2 ≤ k) (hb : Cert.NoRound k 1 3)
    (ha : Cert.NoRound k 1 3 → Cert.NoRound k 2 3) : LongAt k :=
  fun IH V _ G hV hdeg =>
    small_of_noRound (s1 := 2) (s2 := 1) hk (by omega) (by omega) (ha hb) hb IH V G hV hdeg

end Posa
