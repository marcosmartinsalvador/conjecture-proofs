import conjectures.infinite_chess_undecidable.FTxpT
import conjectures.infinite_chess_undecidable.FTxpV
import conjectures.infinite_chess_undecidable.FTxpP0
import conjectures.infinite_chess_undecidable.FTxpP1
import conjectures.infinite_chess_undecidable.FTxpP2
import conjectures.infinite_chess_undecidable.FTxpP3
import conjectures.infinite_chess_undecidable.FTxpW0
import conjectures.infinite_chess_undecidable.FTxpW1
import conjectures.infinite_chess_undecidable.FTxpW2

/-!
# The floor `T_xp`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Txp

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part2), (Fast.entF_all Q_ok part3)⟩⟩

end Txp

end InfiniteChess.Tab
