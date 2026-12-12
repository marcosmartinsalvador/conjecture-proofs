import conjectures.tripartite_c7.Statement
import conjectures.tripartite_c7.Necessary
import conjectures.tripartite_c7.Families
import conjectures.tripartite_c7.SplitList
import conjectures.tripartite_c7.Assembly
import conjectures.tripartite_c7.Scan

/-! The seven-cycle theorem. The matching, splitting and
encoding arguments are adapted from the length-five proof. -/

namespace TripartiteC7
/-- A table on the groups whose edge counts are the products of the group sizes gives a
decomposition. -/
theorem of_table {r s t : ℕ} (σ : Grp → Grp → Bool) (L : Table)
    (hv : ∀ x ∈ L, Valid σ x.1)
    (hc : ∀ g h, gpart g ≠ gpart h → (count L g h : ℤ) = wtZ r s t g * wtZ r s t h) :
    HasC7Decomposition r s t := by
  obtain ⟨h1, h2, h3⟩ := wtN_sum r s t
  refine splitting_list σ (wtN r s t) L hv ?_ h1 h2 h3
  intro g h hgh
  have e := hc g h hgh
  have eg : (wtN r s t g : ℤ) = wtZ r s t g := Int.toNat_of_nonneg (wtZ_nonneg r s t g)
  have eh : (wtN r s t h : ℤ) = wtZ r s t h := Int.toNat_of_nonneg (wtZ_nonneg r s t h)
  rw [← eg, ← eh] at e
  exact_mod_cast e

end TripartiteC7

open TripartiteC7 in
theorem result : Claim := by
  intro r s t hr0 hrs hst
  refine ⟨necessary hr0 hrs hst, ?_⟩
  rintro ⟨ho,hp1,hp2,h7,hb⟩
  by_cases h5 : s = 5 * r
  · subst s
    have ht : t = 5 * r := by
      have : t * (6 * r) ≤ 5 * r * (6 * r) := by nlinarith
      have := Nat.le_of_mul_le_mul_right this (by omega)
      omega
    subst t
    exact family1 r hr0
  by_cases h3 : r = s ∧ t = 3 * r
  · obtain ⟨rfl,rfl⟩ := h3
    exact family2 r (by omega)
  by_cases hc : Cond7 r s t
  · obtain ⟨p,L,hv,he⟩ := table_of_cond7 hst hp1 hp2 h7 hb hc
    exact of_table (sig p) L hv he
  have hr : r < 100 :=
    lt_of_not_ge fun h => hc (cond7_of_large hrs hst hp1 hp2 h7 hb h h5)
  have hd := small_direct_of hasFast small_scan hr0 hr hrs hst hp1 hp2 h7 hb h5 h3 hc
  obtain ⟨⟨p,L⟩,h⟩ := hasD_spec (hasFast_spec hd)
  exact of_table (sig p) L (fact_D h).1 (fact_D h).2
