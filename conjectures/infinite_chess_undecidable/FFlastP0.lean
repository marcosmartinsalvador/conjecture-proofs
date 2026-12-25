import conjectures.infinite_chess_undecidable.FFlastT

/-!
# The floor `F_last`, part 0 of its table

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Flast

theorem part0 : Fast.allF (Fast.entF C kit Q) t0 = true := by decide +kernel

end Flast

end InfiniteChess.Tab
