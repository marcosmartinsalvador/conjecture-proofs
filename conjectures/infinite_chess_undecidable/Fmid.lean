import conjectures.infinite_chess_undecidable.FmidT
import conjectures.infinite_chess_undecidable.FmidV
import conjectures.infinite_chess_undecidable.FmidP0
import conjectures.infinite_chess_undecidable.FmidP1
import conjectures.infinite_chess_undecidable.FmidW0
import conjectures.infinite_chess_undecidable.FmidW1
import conjectures.infinite_chess_undecidable.FmidW2
import conjectures.infinite_chess_undecidable.FmidW3

/-!
# The floor `mid`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace mid

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩

end mid

end InfiniteChess.Tab
