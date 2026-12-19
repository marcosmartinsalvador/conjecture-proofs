import conjectures.tripartite_odd.Boundary2a
import conjectures.tripartite_odd.Boundary2b

/-!
# The other end of the boundary: the sizes `r, r, k r` (PROOF.md, section 9)
-/

namespace TripartiteOdd

theorem boundary_equal (k r : ℕ) (hk : 4 ≤ k) (hr : 0 < r) (hpar : k % 2 = 0 → r % 2 = 0)
    (h3 : k + 1 ≤ 2 * r) :
    HasCycleDecomposition (2 * k + 1) r r (k * r) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact boundary_equal_even k r hk h hr (hpar h) h3
  · exact boundary_equal_odd k r hk h hr h3

end TripartiteOdd
