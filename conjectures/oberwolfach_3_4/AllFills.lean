import conjectures.oberwolfach_3_4.Fills0
import conjectures.oberwolfach_3_4.Fills1
import conjectures.oberwolfach_3_4.Fills2
import conjectures.oberwolfach_3_4.Fills3

namespace Ober

theorem all_kinds (h : ℕ) (lo : 1 ≤ h) (hi : h ≤ 24) : Kinds h := by
  interval_cases h
  exacts [kinds1, kinds2, kinds3, kinds4, kinds5, kinds6, kinds7, kinds8, kinds9, kinds10,
    kinds11, kinds12, kinds13, kinds14, kinds15, kinds16, kinds17, kinds18, kinds19, kinds20,
    kinds21, kinds22, kinds23, kinds24]

end Ober
