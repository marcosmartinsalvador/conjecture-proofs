import conjectures.infinite_chess_undecidable.FTloopST
import conjectures.infinite_chess_undecidable.FTloopSV
import conjectures.infinite_chess_undecidable.FTloopSP0
import conjectures.infinite_chess_undecidable.FTloopSW0
import conjectures.infinite_chess_undecidable.FTloopSW1
import conjectures.infinite_chess_undecidable.FTloopSW2

/-!
# The floor `T_loopS`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace TloopS

theorem tab_ok : tab.All fun e => entOk C kit e = true := (Fast.entF_all Q_ok part0)

end TloopS

end InfiniteChess.Tab
