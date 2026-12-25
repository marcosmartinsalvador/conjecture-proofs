import conjectures.infinite_chess_undecidable.FFmateT

/-!
# The floor `F_mate`, White's way 3

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Fmate

theorem way3 : wayOk g E 186 kit.zr rows sights (pos (.at false 0 .s)) [
    (.kn 15 [(689, 754, 751), (716, 781, 719), (754, 689, 686), (781, 716, 654), (557, 620, 623), (594, 657, 591), (620, 557, 560), (657, 594, 528), (433, 498, 495), (460, 525, 463), (498, 433, 430), (525, 460, 398), (301, 364, 367), (338, 401, 335), (364, 301, 304), (401, 338, 272), (177, 242, 239), (204, 269, 207), (242, 177, 174), (269, 204, 142)], ⟨(104, 96), [], .home, .home⟩),
    (.kn 16 [(687, 750, 753), (724, 787, 721), (750, 687, 690), (787, 724, 658), (563, 628, 625), (590, 655, 593), (628, 563, 560), (655, 590, 528), (431, 494, 497), (468, 531, 465), (494, 431, 434), (531, 468, 402)], ⟨(106, 84), [], .home, .home⟩)] none (⟨(106, 84), [], .home, .home⟩) = true := by decide +kernel

end Fmate

end InfiniteChess.Tab
