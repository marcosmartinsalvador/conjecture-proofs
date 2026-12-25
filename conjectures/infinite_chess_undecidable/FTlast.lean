import conjectures.infinite_chess_undecidable.FTlastT
import conjectures.infinite_chess_undecidable.FTlastV
import conjectures.infinite_chess_undecidable.FTlastP0
import conjectures.infinite_chess_undecidable.FTlastW0

/-!
# The floor `T_last`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Tlast

theorem tab_ok : tab.All fun e => entOk C kit e = true := (Fast.entF_all Q_ok part0)

end Tlast

end InfiniteChess.Tab
