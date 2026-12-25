import conjectures.infinite_chess_undecidable.FFlastT
import conjectures.infinite_chess_undecidable.FFlastV
import conjectures.infinite_chess_undecidable.FFlastP0
import conjectures.infinite_chess_undecidable.FFlastW0

/-!
# The floor `F_last`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Flast

theorem tab_ok : tab.All fun e => entOk C kit e = true := (Fast.entF_all Q_ok part0)

end Flast

end InfiniteChess.Tab
