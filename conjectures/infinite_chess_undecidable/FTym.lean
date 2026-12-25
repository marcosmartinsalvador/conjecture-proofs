import conjectures.infinite_chess_undecidable.FTymT
import conjectures.infinite_chess_undecidable.FTymV
import conjectures.infinite_chess_undecidable.FTymP0
import conjectures.infinite_chess_undecidable.FTymP1
import conjectures.infinite_chess_undecidable.FTymP2
import conjectures.infinite_chess_undecidable.FTymP3
import conjectures.infinite_chess_undecidable.FTymP4
import conjectures.infinite_chess_undecidable.FTymP5
import conjectures.infinite_chess_undecidable.FTymP6
import conjectures.infinite_chess_undecidable.FTymP7
import conjectures.infinite_chess_undecidable.FTymW0
import conjectures.infinite_chess_undecidable.FTymW1
import conjectures.infinite_chess_undecidable.FTymW2

/-!
# The floor `T_ym`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Tym

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part2), (Fast.entF_all Q_ok part3)⟩⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part4), (Fast.entF_all Q_ok part5)⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part6), (Fast.entF_all Q_ok part7)⟩⟩⟩

end Tym

end InfiniteChess.Tab
