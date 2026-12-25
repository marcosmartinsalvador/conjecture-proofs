import conjectures.infinite_chess_undecidable.FFxmT
import conjectures.infinite_chess_undecidable.FFxmV
import conjectures.infinite_chess_undecidable.FFxmP0
import conjectures.infinite_chess_undecidable.FFxmP1
import conjectures.infinite_chess_undecidable.FFxmP2
import conjectures.infinite_chess_undecidable.FFxmP3
import conjectures.infinite_chess_undecidable.FFxmP4
import conjectures.infinite_chess_undecidable.FFxmP5
import conjectures.infinite_chess_undecidable.FFxmP6
import conjectures.infinite_chess_undecidable.FFxmP7
import conjectures.infinite_chess_undecidable.FFxmW0
import conjectures.infinite_chess_undecidable.FFxmW1
import conjectures.infinite_chess_undecidable.FFxmW2
import conjectures.infinite_chess_undecidable.FFxmW3

/-!
# The floor `F_xm`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Fxm

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part2), (Fast.entF_all Q_ok part3)⟩⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part4), (Fast.entF_all Q_ok part5)⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part6), (Fast.entF_all Q_ok part7)⟩⟩⟩

end Fxm

end InfiniteChess.Tab
