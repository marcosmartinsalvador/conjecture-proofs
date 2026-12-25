import conjectures.infinite_chess_undecidable.FFloopET
import conjectures.infinite_chess_undecidable.FFloopEV
import conjectures.infinite_chess_undecidable.FFloopEP0
import conjectures.infinite_chess_undecidable.FFloopEP1
import conjectures.infinite_chess_undecidable.FFloopEW0
import conjectures.infinite_chess_undecidable.FFloopEW1
import conjectures.infinite_chess_undecidable.FFloopEW2
import conjectures.infinite_chess_undecidable.FFloopEW3

/-!
# The floor `F_loopE`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace FloopE

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩

end FloopE

end InfiniteChess.Tab
