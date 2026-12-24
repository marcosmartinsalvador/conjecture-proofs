import conjectures.oberwolfach_3_4.Plans0
import conjectures.oberwolfach_3_4.Plans1
import conjectures.oberwolfach_3_4.Plans2
import conjectures.oberwolfach_3_4.Plans3
import conjectures.oberwolfach_3_4.Plans4
import conjectures.oberwolfach_3_4.Plans5
import conjectures.oberwolfach_3_4.Plans6

-- Written by lean_plans.py.
namespace Ober

theorem plan3 : OP (tables 1 0) :=
  entry_sound (n:=3) (e:=0x80403) rfl (by decide +kernel)

theorem plan4 : OP (tables 0 1) :=
  entry_sound (n:=4) (e:=0xc040803) rfl (by decide +kernel)

theorem plan12 : OP (tables 0 3) :=
  entry_sound (n:=12) (e:=0x1c040c1008182024142c0029) rfl (by decide +kernel)

theorem all_plans (n : ℕ) (lo : 7 ≤ n) (hi : n ≤ 192) (h : n ≠ 12) : Solved n := by
  by_cases h0 : n ≤ 141
  · exact plans0 n (by omega) h0 h
  by_cases h1 : n ≤ 157
  · exact plans1 n (by omega) h1 h
  by_cases h2 : n ≤ 165
  · exact plans2 n (by omega) h2 h
  by_cases h3 : n ≤ 173
  · exact plans3 n (by omega) h3 h
  by_cases h4 : n ≤ 181
  · exact plans4 n (by omega) h4 h
  by_cases h5 : n ≤ 189
  · exact plans5 n (by omega) h5 h
  exact plans6 n (by omega) hi h

end Ober
