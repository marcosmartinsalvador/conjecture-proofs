import conjectures.infinite_chess_undecidable.FFxzT
import conjectures.infinite_chess_undecidable.FFxzV
import conjectures.infinite_chess_undecidable.FFxzP0
import conjectures.infinite_chess_undecidable.FFxzP1
import conjectures.infinite_chess_undecidable.FFxzP2
import conjectures.infinite_chess_undecidable.FFxzP3
import conjectures.infinite_chess_undecidable.FFxzW0
import conjectures.infinite_chess_undecidable.FFxzW1
import conjectures.infinite_chess_undecidable.FFxzW2
import conjectures.infinite_chess_undecidable.FFxzW3

/-!
# The floor `F_xz`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Fxz

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part2), (Fast.entF_all Q_ok part3)⟩⟩

end Fxz

end InfiniteChess.Tab
