import conjectures.infinite_chess_undecidable.FTloopET
import conjectures.infinite_chess_undecidable.FTloopEV
import conjectures.infinite_chess_undecidable.FTloopEP0
import conjectures.infinite_chess_undecidable.FTloopEP1
import conjectures.infinite_chess_undecidable.FTloopEW0
import conjectures.infinite_chess_undecidable.FTloopEW1
import conjectures.infinite_chess_undecidable.FTloopEW2

/-!
# The floor `T_loopE`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace TloopE

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩

end TloopE

end InfiniteChess.Tab
