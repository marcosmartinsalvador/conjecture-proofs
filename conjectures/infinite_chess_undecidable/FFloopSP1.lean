import conjectures.infinite_chess_undecidable.FFloopST

/-!
# The floor `F_loopS`, part 1 of its table

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace FloopS

theorem part1 : Fast.allF (Fast.entF C kit Q) t1 = true := by decide +kernel

end FloopS

end InfiniteChess.Tab
