import conjectures.oberwolfach_full.Minimum
import conjectures.oberwolfach_full.Ledgers
import conjectures.oberwolfach_full.Leftovers
import conjectures.oberwolfach_full.Assemble
import conjectures.oberwolfach_full.Carriers
import conjectures.oberwolfach_full.Differences
import conjectures.oberwolfach_full.Packing
import conjectures.oberwolfach_full.Placement

theorem components : ComponentClaim := by
  refine ⟨?_, Ober.allocation, Ober.placement, Ober.booking, Ober.route, Ober.splitRoute⟩
  intro sizes S T h hs ht q
  exact Ober.develop rfl h hs ht q

theorem result : Claim := ⟨Ober.average44, Ober.minimum23⟩
