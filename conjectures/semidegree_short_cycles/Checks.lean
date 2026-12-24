import conjectures.semidegree_short_cycles.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! A check of the definitions: the bound `4 r` cannot be raised. On `4 r + 1` points in a ring, with arcs from each point
to the next `r` points, all degrees are at least `r` and there is no directed cycle of length at most `4`. -/

namespace KN

/-- Arcs from each point of the ring to the next `r` points. -/
def ring (r : ℕ) : Digraph (ZMod (4 * r + 1)) where
  Adj a b := ∃ i : ℕ, 1 ≤ i ∧ i ≤ r ∧ b = a + i

theorem ring_cast {r i k : ℕ} (hi : i ≤ r) (hk : k ≤ r) (h : (i : ZMod (4 * r + 1)) = k) :
    i = k := by
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1

theorem ring_out (r : ℕ) (v : ZMod (4 * r + 1)) : r ≤ Nat.card {w // (ring r).Adj v w} := by
  have h : Function.Injective (fun i : Fin r =>
      (⟨v + ((i + 1 : ℕ) : ZMod (4 * r + 1)), i + 1, by omega, i.2, rfl⟩ :
        {w // (ring r).Adj v w})) := by
    intro a b hab
    have h1 := add_left_cancel (Subtype.ext_iff.1 hab)
    have := ring_cast (r := r) a.2 b.2 h1
    exact Fin.ext (by omega)
  simpa using Nat.card_le_card_of_injective _ h

theorem ring_in (r : ℕ) (v : ZMod (4 * r + 1)) : r ≤ Nat.card {u // (ring r).Adj u v} := by
  have h : Function.Injective (fun i : Fin r =>
      (⟨v - ((i + 1 : ℕ) : ZMod (4 * r + 1)), i + 1, by omega, i.2, by ring⟩ :
        {u // (ring r).Adj u v})) := by
    intro a b hab
    have h1 := sub_right_injective (Subtype.ext_iff.1 hab)
    have := ring_cast (r := r) a.2 b.2 h1
    exact Fin.ext (by omega)
  simpa using Nat.card_le_card_of_injective _ h

theorem ring_no_cycle (r k : ℕ) (h1 : 1 ≤ k) (h4 : k ≤ 4) : ¬ HasCycle (ring r) k := by
  rintro ⟨c, -, hc⟩
  have : NeZero k := ⟨by omega⟩
  choose s hs1 hs2 hs3 using hc
  have hsum : ∑ i, c (i + 1) = ∑ i, c i := Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) c
  have h0 : ((∑ i, s i : ℕ) : ZMod (4 * r + 1)) = 0 := by
    have : ∑ i, c (i + 1) = ∑ i, c i + ∑ i, (s i : ZMod (4 * r + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hs3 i
    rw [hsum] at this
    push_cast
    exact (left_eq_add.1 this)
  have hdvd := (ZMod.natCast_eq_zero_iff _ _).1 h0
  have hlow : k ≤ ∑ i, s i := by
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (ZMod k)) s 1 fun i _ => hs1 i
    simpa [ZMod.card] using this
  have hupp : ∑ i, s i ≤ k * r := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (ZMod k)) s r fun i _ => hs2 i
    simpa [ZMod.card] using this
  have := Nat.le_of_dvd (by omega) hdvd
  have h5 : k * r ≤ 4 * r := Nat.mul_le_mul_right r h4
  omega

/-- `4 r` is best possible in `SemidegreeQuarter`: with one more point it fails, for every `r`. -/
theorem sharp (r : ℕ) : ∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : Digraph V),
    Nat.card V = 4 * r + 1 ∧ (∀ v, r ≤ Nat.card {w // G.Adj v w}) ∧
    (∀ v, r ≤ Nat.card {u // G.Adj u v}) ∧ ∀ k, 1 ≤ k → k ≤ 4 → ¬ HasCycle G k :=
  ⟨ZMod (4 * r + 1), inferInstance, inferInstance, ring r, Nat.card_zmod _, ring_out r, ring_in r,
    fun k h1 h4 => ring_no_cycle r k h1 h4⟩

end KN
