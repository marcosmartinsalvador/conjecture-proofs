import conjectures.large_sets_kirkman.Statement
import conjectures.large_sets_kirkman.Cnt

theorem result : Claim := by
  have h := Kirk.plain_of Kirk.Cnt.all Kirk.Cnt.tot_gaps (by decide)
  rw [show 6 * Kirk.Cnt.E + 3 = 5103495 by unfold Kirk.Cnt.E; norm_num] at h
  exact h
