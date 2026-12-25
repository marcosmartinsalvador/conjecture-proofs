import conjectures.infinite_chess_undecidable.FTyzT
import conjectures.infinite_chess_undecidable.FTyzV
import conjectures.infinite_chess_undecidable.FTyzP0
import conjectures.infinite_chess_undecidable.FTyzP1
import conjectures.infinite_chess_undecidable.FTyzP2
import conjectures.infinite_chess_undecidable.FTyzP3
import conjectures.infinite_chess_undecidable.FTyzW0
import conjectures.infinite_chess_undecidable.FTyzW1
import conjectures.infinite_chess_undecidable.FTyzW2

/-!
# The floor `T_yz`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Tyz

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part2), (Fast.entF_all Q_ok part3)⟩⟩

end Tyz

end InfiniteChess.Tab
