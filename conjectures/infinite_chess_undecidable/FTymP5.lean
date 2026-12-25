import conjectures.infinite_chess_undecidable.FTymT

/-!
# The floor `T_ym`, part 5 of its table

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Tym

theorem part5 : Fast.allF (Fast.entF C kit Q) t5 = true := by decide +kernel

end Tym

end InfiniteChess.Tab
