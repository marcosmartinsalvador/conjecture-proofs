import conjectures.infinite_chess_undecidable.FFmateT
import conjectures.infinite_chess_undecidable.FFmateV
import conjectures.infinite_chess_undecidable.FFmateP0
import conjectures.infinite_chess_undecidable.FFmateW0
import conjectures.infinite_chess_undecidable.FFmateW1
import conjectures.infinite_chess_undecidable.FFmateW2
import conjectures.infinite_chess_undecidable.FFmateW3

/-!
# The floor `F_mate`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Fmate

theorem tab_ok : tab.All fun e => entOk C kit e = true := (Fast.entF_all Q_ok part0)

end Fmate

end InfiniteChess.Tab
