import conjectures.infinite_chess_undecidable.FFblockST
import conjectures.infinite_chess_undecidable.FFblockSV
import conjectures.infinite_chess_undecidable.FFblockSP0
import conjectures.infinite_chess_undecidable.FFblockSP1
import conjectures.infinite_chess_undecidable.FFblockSW0
import conjectures.infinite_chess_undecidable.FFblockSW1
import conjectures.infinite_chess_undecidable.FFblockSW2

/-!
# The floor `F_blockS`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace FblockS

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩

end FblockS

end InfiniteChess.Tab
