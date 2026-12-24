import conjectures.berge_fulkerson_surfaces.Check

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.all false

namespace BFS

noncomputable section

def amC3_0 (x : Nat) : Nat := x
def amC3 (a x : Nat) : Nat := amC3_0 x
/-- The table of the good types: 16, of which the first 16 extend to the patch. -/
def tC3 : Tr := (.lf 0x8120480a02806018120480a02806018120480a02806018120480a02806018120480a02806018120480a02806018120480a02806018120480a02806018120480a02806018120480a02806018120480a02806018120480a02806018120480a02806018120480a02806018120480a02806018120480a0280601)
def cC3 : Prm := ⟨tC3, amC3, 0, 0x70000700007, 0x2202000000000000604000000000010201000000000000207, 0x92⟩

end

end BFS
