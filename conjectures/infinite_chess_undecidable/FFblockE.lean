import conjectures.infinite_chess_undecidable.FFblockET
import conjectures.infinite_chess_undecidable.FFblockEV
import conjectures.infinite_chess_undecidable.FFblockEP0
import conjectures.infinite_chess_undecidable.FFblockEP1
import conjectures.infinite_chess_undecidable.FFblockEW0
import conjectures.infinite_chess_undecidable.FFblockEW1
import conjectures.infinite_chess_undecidable.FFblockEW2

/-!
# The floor `F_blockE`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace FblockE

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩

end FblockE

end InfiniteChess.Tab
