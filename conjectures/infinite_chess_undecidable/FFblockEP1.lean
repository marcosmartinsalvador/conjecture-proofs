import conjectures.infinite_chess_undecidable.FFblockET

/-!
# The floor `F_blockE`, part 1 of its table

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace FblockE

theorem part1 : Fast.allF (Fast.entF C kit Q) t1 = true := by decide +kernel

end FblockE

end InfiniteChess.Tab
