import conjectures.tripartite_odd.Statement
import conjectures.tripartite_odd.Necessary
import conjectures.tripartite_odd.Common
import conjectures.tripartite_odd.Boundary1
import conjectures.tripartite_odd.Boundary2
import conjectures.tripartite_odd.Large

/-! Odd cycle lengths from nine: necessary conditions, the common-divisor theorem, the two
ends of the boundary and the theorem for large parts (PROOF.md, sections 1 to 9). -/

open TripartiteOdd in
theorem result : Claim :=
  ⟨fun k r s t hk hr hrs hst h => necessary k r s t hk hr hrs hst h,
   fun k m r s t hk hm hr hrs hst dr ds dt hdiv hb =>
     common_divisor k m r s t hk hm hr hrs hst dr ds dt hdiv hb,
   fun k r hk hr => boundary_large k r hk hr,
   fun k r hk hr hpar h3 => boundary_equal k r hk hr hpar h3,
   fun k r s t hk hr hrs hst =>
     ⟨fun h =>
        have hk0 : 0 < k := by omega
        have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
        have hn := necessary k r s t hk hr0 hrs hst h
        ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩,
      fun h => large_parts k r s t ⟨hk, hr, hrs, hst, h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩⟩
