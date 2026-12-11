import conjectures.tripartite_c5.Statement
import conjectures.tripartite_c5.Small
import conjectures.tripartite_c5.Arith

/-!
# Proof of `Claim`: the Mahmoodian–Mirzakhani conjecture

Assembly of PROOF.md: the two explicit families (section 3), the tables built from test (5)
(sections 4-7), and the finite list of direct tables for the remaining small triples.
-/

namespace TripartiteC5

/-- A table on the groups whose edge counts are the products of the group sizes gives a
decomposition. -/
theorem of_table {r s t : ℕ} (σ : Grp → Grp → Bool) (L : Table)
    (hv : ∀ x ∈ L, Valid σ x.1)
    (hc : ∀ g h, gpart g ≠ gpart h → (count L g h : ℤ) = wtZ r s t g * wtZ r s t h) :
    HasC5Decomposition r s t := by
  obtain ⟨h1, h2, h3⟩ := wtN_sum r s t
  refine splitting_list σ (wtN r s t) L hv ?_ h1 h2 h3
  intro g h hgh
  have e := hc g h hgh
  have eg : (wtN r s t g : ℤ) = wtZ r s t g := Int.toNat_of_nonneg (wtZ_nonneg r s t g)
  have eh : (wtN r s t h : ℤ) = wtZ r s t h := Int.toNat_of_nonneg (wtZ_nonneg r s t h)
  rw [← eg, ← eh] at e
  exact_mod_cast e

end TripartiteC5

open TripartiteC5 in
theorem result : Claim := by
  intro r s t hr0 hrs hst hp1 hp2 h5 hz
  -- Family 1: `s = 3r`, and then `t = 3r`.
  by_cases h3 : s = 3 * r
  · subst h3
    have ht : t = 3 * r := by
      have : t * (4 * r) ≤ 3 * r * (4 * r) := by nlinarith
      have := Nat.le_of_mul_le_mul_right this (by omega)
      omega
    subst ht
    exact family1 r
  -- Family 2: `r = s` and `t = 2r`, with `r` even.
  by_cases h2 : r = s ∧ t = 2 * r
  · obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
    have := family2 m
    rwa [show 4 * m = 2 * (2 * m) by ring] at this
  by_cases hc : Cond5 r s t
  · obtain ⟨p, L, hv, hcount⟩ := table_of_cond5 hr0 hrs hst hp1 hp2 h5 hz hc
    exact of_table (sig p) L hv hcount
  · have hr : r < 100 := by
      by_contra hr
      exact hc (cond5_of_large hrs hst hp1 hp2 h5 hz (by omega) h3)
    obtain ⟨⟨p, L⟩, hD⟩ :=
      hasD_spec (small_direct hr0 hr hrs hst hp1 hp2 h5 hz h3 h2 hc)
    obtain ⟨hv, hcount⟩ := fact_D hD
    exact of_table (sig p) L hv hcount
