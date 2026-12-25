import conjectures.posa_square_cycle.LongAt
import conjectures.posa_square_cycle.S06a_top
import conjectures.posa_square_cycle.S06b_top
import conjectures.posa_square_cycle.S09a_top
import conjectures.posa_square_cycle.S09b_top
import conjectures.posa_square_cycle.S12a_top
import conjectures.posa_square_cycle.S12b_top
import conjectures.posa_square_cycle.S15a_top
import conjectures.posa_square_cycle.S15b_top
import conjectures.posa_square_cycle.S18a_top
import conjectures.posa_square_cycle.S18b_top
import conjectures.posa_square_cycle.S21a_top
import conjectures.posa_square_cycle.S21b_top
import conjectures.posa_square_cycle.S24a_top
import conjectures.posa_square_cycle.S24b_top
import conjectures.posa_square_cycle.S27a_top
import conjectures.posa_square_cycle.S27b_top

/-!
**The small sizes.** For `n = 3k`, `2 ≤ k ≤ 9`, a graph with least degree at least `2k` has a square
cycle on more than `2k` points, if the conjecture holds for fewer points. `S06b`, `S09b`, ... are the
certificates for a round with a missing pair two places apart, `S06a`, ... for one place apart.
-/

namespace Posa

open Finset Classical

theorem longAt_small {k : ℕ} (h2 : 2 ≤ k) (h9 : k ≤ 9) : LongAt k := by
  interval_cases k
  · exact longAt_of (by norm_num) Cert.S06b.noRound2 Cert.S06a.noRound2
  · exact longAt_of (by norm_num) Cert.S09b.noRound3 Cert.S09a.noRound3
  · exact longAt_of (by norm_num) Cert.S12b.noRound4 Cert.S12a.noRound4
  · exact longAt_of (by norm_num) Cert.S15b.noRound5 Cert.S15a.noRound5
  · exact longAt_of (by norm_num) Cert.S18b.noRound6 Cert.S18a.noRound6
  · exact longAt_of (by norm_num) Cert.S21b.noRound7 Cert.S21a.noRound7
  · exact longAt_of (by norm_num) Cert.S24b.noRound8 Cert.S24a.noRound8
  · exact longAt_of (by norm_num) Cert.S27b.noRound9 Cert.S27a.noRound9

end Posa
