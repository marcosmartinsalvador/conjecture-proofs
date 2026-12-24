import conjectures.meir_moser_squares.Table
import conjectures.meir_moser_squares.Tab

/-! Written by `chk.cpp`: the entries of the table are in order. -/

namespace MeirMoser.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem sg21 : Seg tb21 344064 360448 11789551 13020363 := Seg.of (by decide +kernel) (by norm_num)
theorem sg22 : Seg tb22 360448 376832 13020363 14488580 := Seg.of (by decide +kernel) (by norm_num)
theorem sg23 : Seg tb23 376832 393216 14488580 16052894 := Seg.of (by decide +kernel) (by norm_num)
theorem sg24 : Seg tb24 393216 409600 16052894 17921796 := Seg.of (by decide +kernel) (by norm_num)
theorem sg25 : Seg tb25 409600 425984 17921796 19799976 := Seg.of (by decide +kernel) (by norm_num)
theorem sg26 : Seg tb26 425984 442368 19799976 22115617 := Seg.of (by decide +kernel) (by norm_num)
theorem sg27 : Seg tb27 442368 458752 22115617 24665045 := Seg.of (by decide +kernel) (by norm_num)
theorem sg28 : Seg tb28 458752 475136 24665045 27337428 := Seg.of (by decide +kernel) (by norm_num)
theorem sg29 : Seg tb29 475136 491520 27337428 30280999 := Seg.of (by decide +kernel) (by norm_num)
theorem sg30 : Seg tb30 491520 507904 30280999 33354326 := Seg.of (by decide +kernel) (by norm_num)
theorem sg31 : Seg tb31 507904 524288 33354326 36647937 := Seg.of (by decide +kernel) (by norm_num)
theorem sg32 : Seg tb32 524288 540672 36647937 40248458 := Seg.of (by decide +kernel) (by norm_num)
theorem sg33 : Seg tb33 540672 557056 40248458 44150336 := Seg.of (by decide +kernel) (by norm_num)
theorem sg34 : Seg tb34 557056 573440 44150336 48216098 := Seg.of (by decide +kernel) (by norm_num)
theorem sg35 : Seg tb35 573440 589824 48216098 52583090 := Seg.of (by decide +kernel) (by norm_num)
theorem sg36 : Seg tb36 589824 606208 52583090 57210466 := Seg.of (by decide +kernel) (by norm_num)
theorem sg37 : Seg tb37 606208 622592 57210466 61900656 := Seg.of (by decide +kernel) (by norm_num)
theorem sg38 : Seg tb38 622592 638976 61900656 66628543 := Seg.of (by decide +kernel) (by norm_num)
theorem sg39 : Seg tb39 638976 655360 66628543 71595447 := Seg.of (by decide +kernel) (by norm_num)
theorem sg40 : Seg tb40 655360 671744 71595447 77016959 := Seg.of (by decide +kernel) (by norm_num)
theorem sg41 : Seg tb41 671744 688128 77016959 82541132 := Seg.of (by decide +kernel) (by norm_num)
theorem sg42 : Seg tb42 688128 704512 82541132 88161224 := Seg.of (by decide +kernel) (by norm_num)
end MeirMoser.Check
