import conjectures.tripartite_odd.Statement
import conjectures.tripartite_odd.Necessary
import conjectures.tripartite_odd.Common
import conjectures.tripartite_odd.Boundary1
import conjectures.tripartite_odd.Boundary2

/-! Odd cycle lengths from nine: necessary conditions, the common-divisor theorem and the
two ends of the boundary (PROOF.md, sections 1, 8 and 9). -/

open TripartiteOdd in
theorem result : Claim :=
  ⟨fun k r s t hk hr hrs hst h => necessary k r s t hk hr hrs hst h,
   fun k m r s t hk hm hr hrs hst dr ds dt hdiv hb =>
     common_divisor k m r s t hk hm hr hrs hst dr ds dt hdiv hb,
   fun k r hk hr => boundary_large k r hk hr,
   fun k r hk hr hpar h3 => boundary_equal k r hk hr hpar h3⟩
