import conjectures.infinite_chess_undecidable.FFloopST
import conjectures.infinite_chess_undecidable.FFloopSV
import conjectures.infinite_chess_undecidable.FFloopSP0
import conjectures.infinite_chess_undecidable.FFloopSP1
import conjectures.infinite_chess_undecidable.FFloopSW0
import conjectures.infinite_chess_undecidable.FFloopSW1
import conjectures.infinite_chess_undecidable.FFloopSW2
import conjectures.infinite_chess_undecidable.FFloopSW3

/-!
# The floor `F_loopS`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace FloopS

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩

end FloopS

end InfiniteChess.Tab
