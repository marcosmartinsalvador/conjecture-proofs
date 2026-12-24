import conjectures.meir_moser_squares.Table
import conjectures.meir_moser_squares.Tab

/-! Written by `chk.cpp`: the entries of the table are in order. -/

namespace MeirMoser.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem sg0 : Seg tb0 0 16384 2000 203676 := Seg.of (by decide +kernel) (by norm_num)
theorem sg1 : Seg tb1 16384 32768 203676 459864 := Seg.of (by decide +kernel) (by norm_num)
theorem sg2 : Seg tb2 32768 49152 459864 726652 := Seg.of (by decide +kernel) (by norm_num)
theorem sg3 : Seg tb3 49152 65536 726652 1009156 := Seg.of (by decide +kernel) (by norm_num)
theorem sg4 : Seg tb4 65536 81920 1009156 1315789 := Seg.of (by decide +kernel) (by norm_num)
theorem sg5 : Seg tb5 81920 98304 1315789 1639382 := Seg.of (by decide +kernel) (by norm_num)
theorem sg6 : Seg tb6 98304 114688 1639382 2039120 := Seg.of (by decide +kernel) (by norm_num)
theorem sg7 : Seg tb7 114688 131072 2039120 2450913 := Seg.of (by decide +kernel) (by norm_num)
theorem sg8 : Seg tb8 131072 147456 2450913 2923681 := Seg.of (by decide +kernel) (by norm_num)
theorem sg9 : Seg tb9 147456 163840 2923681 3464301 := Seg.of (by decide +kernel) (by norm_num)
theorem sg10 : Seg tb10 163840 180224 3464301 4011846 := Seg.of (by decide +kernel) (by norm_num)
theorem sg11 : Seg tb11 180224 196608 4011846 4595464 := Seg.of (by decide +kernel) (by norm_num)
theorem sg12 : Seg tb12 196608 212992 4595464 5230865 := Seg.of (by decide +kernel) (by norm_num)
theorem sg13 : Seg tb13 212992 229376 5230865 5882639 := Seg.of (by decide +kernel) (by norm_num)
theorem sg14 : Seg tb14 229376 245760 5882639 6557544 := Seg.of (by decide +kernel) (by norm_num)
theorem sg15 : Seg tb15 245760 262144 6557544 7287769 := Seg.of (by decide +kernel) (by norm_num)
theorem sg16 : Seg tb16 262144 278528 7287769 7996459 := Seg.of (by decide +kernel) (by norm_num)
theorem sg17 : Seg tb17 278528 294912 7996459 8756322 := Seg.of (by decide +kernel) (by norm_num)
theorem sg18 : Seg tb18 294912 311296 8756322 9569869 := Seg.of (by decide +kernel) (by norm_num)
theorem sg19 : Seg tb19 311296 327680 9569869 10599428 := Seg.of (by decide +kernel) (by norm_num)
theorem sg20 : Seg tb20 327680 344064 10599428 11789551 := Seg.of (by decide +kernel) (by norm_num)
end MeirMoser.Check
