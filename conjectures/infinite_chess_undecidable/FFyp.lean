import conjectures.infinite_chess_undecidable.FFypT
import conjectures.infinite_chess_undecidable.FFypV
import conjectures.infinite_chess_undecidable.FFypP0
import conjectures.infinite_chess_undecidable.FFypP1
import conjectures.infinite_chess_undecidable.FFypP2
import conjectures.infinite_chess_undecidable.FFypP3
import conjectures.infinite_chess_undecidable.FFypP4
import conjectures.infinite_chess_undecidable.FFypP5
import conjectures.infinite_chess_undecidable.FFypP6
import conjectures.infinite_chess_undecidable.FFypP7
import conjectures.infinite_chess_undecidable.FFypW0
import conjectures.infinite_chess_undecidable.FFypW1
import conjectures.infinite_chess_undecidable.FFypW2
import conjectures.infinite_chess_undecidable.FFypW3

/-!
# The floor `F_yp`

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Fyp

theorem tab_ok : tab.All fun e => entOk C kit e = true := ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part0), (Fast.entF_all Q_ok part1)⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part2), (Fast.entF_all Q_ok part3)⟩⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part4), (Fast.entF_all Q_ok part5)⟩, ⟨Fast.entF_sound Q_ok (by decide +kernel), (Fast.entF_all Q_ok part6), (Fast.entF_all Q_ok part7)⟩⟩⟩

end Fyp

end InfiniteChess.Tab
