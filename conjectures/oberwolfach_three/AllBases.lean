import conjectures.oberwolfach_three.Bases101
import conjectures.oberwolfach_three.Bases105
import conjectures.oberwolfach_three.Bases109
import conjectures.oberwolfach_three.Bases113
import conjectures.oberwolfach_three.Bases117
import conjectures.oberwolfach_three.Bases121
import conjectures.oberwolfach_three.Bases125
import conjectures.oberwolfach_three.Bases129

namespace Ober
theorem allBases : ∀ a b c, Base a b c → Region a b c := by
  have h100 := noBases
  have h101 := nextTri h100 tri101
  have h102 := nextTri h101 tri102
  have h103 := nextTri h102 tri103
  have h104 := nextTri h103 tri104
  have h105 := nextTri h104 tri105
  have h106 := nextTri h105 tri106
  have h107 := nextTri h106 tri107
  have h108 := nextTri h107 tri108
  have h109 := nextTri h108 tri109
  have h110 := nextTri h109 tri110
  have h111 := nextTri h110 tri111
  have h112 := nextTri h111 tri112
  have h113 := nextTri h112 tri113
  have h114 := nextTri h113 tri114
  have h115 := nextTri h114 tri115
  have h116 := nextTri h115 tri116
  have h117 := nextTri h116 tri117
  have h118 := nextTri h117 tri118
  have h119 := nextTri h118 tri119
  have h120 := nextTri h119 tri120
  have h121 := nextTri h120 tri121
  have h122 := nextTri h121 tri122
  have h123 := nextTri h122 tri123
  have h124 := nextTri h123 tri124
  have h125 := nextTri h124 tri125
  have h126 := nextTri h125 tri126
  have h127 := nextTri h126 tri127
  have h128 := nextTri h127 tri128
  have h129 := nextTri h128 tri129
  have h130 := nextTri h129 tri130
  have h131 := nextTri h130 tri131
  have h132 := nextTri h131 tri132
  exact covered h132

end Ober
