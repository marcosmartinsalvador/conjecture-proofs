import conjectures.meir_moser_squares.Table
import conjectures.meir_moser_squares.Tab

/-! Written by `chk.cpp`: the entries of the table are in order. -/

namespace MeirMoser.Check
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem sg65 : Seg tb65 1064960 1081344 518164902 565271305 := Seg.of (by decide +kernel) (by norm_num)
theorem sg66 : Seg tb66 1081344 1097728 565271305 611114612 := Seg.of (by decide +kernel) (by norm_num)
theorem sg67 : Seg tb67 1097728 1114112 611114612 662758649 := Seg.of (by decide +kernel) (by norm_num)
theorem sg68 : Seg tb68 1114112 1130496 662758649 719396222 := Seg.of (by decide +kernel) (by norm_num)
theorem sg69 : Seg tb69 1130496 1146880 719396222 780178150 := Seg.of (by decide +kernel) (by norm_num)
theorem sg70 : Seg tb70 1146880 1163264 780178150 848133695 := Seg.of (by decide +kernel) (by norm_num)
theorem sg71 : Seg tb71 1163264 1179648 848133695 919197530 := Seg.of (by decide +kernel) (by norm_num)
theorem sg72 : Seg tb72 1179648 1196032 919197530 995372465 := Seg.of (by decide +kernel) (by norm_num)
theorem sg73 : Seg tb73 1196032 1212416 995372465 1079873733 := Seg.of (by decide +kernel) (by norm_num)
theorem sg74 : Seg tb74 1212416 1228800 1079873733 1175445667 := Seg.of (by decide +kernel) (by norm_num)
theorem sg75 : Seg tb75 1228800 1245184 1175445667 1284894144 := Seg.of (by decide +kernel) (by norm_num)
theorem sg76 : Seg tb76 1245184 1261568 1284894144 1412152419 := Seg.of (by decide +kernel) (by norm_num)
theorem sg77 : Seg tb77 1261568 1277952 1412152419 1555308249 := Seg.of (by decide +kernel) (by norm_num)
theorem sg78 : Seg tb78 1277952 1294336 1555308249 1717567132 := Seg.of (by decide +kernel) (by norm_num)
theorem sg79 : Seg tb79 1294336 1310720 1717567132 1905597827 := Seg.of (by decide +kernel) (by norm_num)
theorem sg80 : Seg tb80 1310720 1327104 1905597827 2119865069 := Seg.of (by decide +kernel) (by norm_num)
theorem sg81 : Seg tb81 1327104 1343488 2119865069 2366485864 := Seg.of (by decide +kernel) (by norm_num)
theorem sg82 : Seg tb82 1343488 1359872 2366485864 2644611424 := Seg.of (by decide +kernel) (by norm_num)
theorem sg83 : Seg tb83 1359872 1376256 2644611424 2959824383 := Seg.of (by decide +kernel) (by norm_num)
theorem sg84 : Seg tb84 1376256 1392640 2959824383 3341719593 := Seg.of (by decide +kernel) (by norm_num)
theorem sg85 : Seg tb85 1392640 1409024 3341719593 3912307396 := Seg.of (by decide +kernel) (by norm_num)
theorem sg86 : Seg tb86 1409024 1425325 3912307396 8589934592 := Seg.of (by decide +kernel) (by norm_num)
end MeirMoser.Check
