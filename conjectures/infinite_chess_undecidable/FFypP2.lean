import conjectures.infinite_chess_undecidable.FFypT

/-!
# The floor `F_yp`, part 2 of its table

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Fyp

theorem part2 : Fast.allF (Fast.entF C kit Q) t2 = true := by decide +kernel

end Fyp

end InfiniteChess.Tab
