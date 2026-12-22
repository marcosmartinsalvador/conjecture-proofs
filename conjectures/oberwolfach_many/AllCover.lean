import conjectures.oberwolfach_many.FarPart0
import conjectures.oberwolfach_many.FarPart1
import conjectures.oberwolfach_many.FarPart2
import conjectures.oberwolfach_many.FarPart3
import conjectures.oberwolfach_many.FarPart4
import conjectures.oberwolfach_many.FarPart5
import conjectures.oberwolfach_many.FarPart6
import conjectures.oberwolfach_many.FarPart7
import conjectures.oberwolfach_many.FarPart8
import conjectures.oberwolfach_many.FarPart9
import conjectures.oberwolfach_many.FarPart10
import conjectures.oberwolfach_many.FarPart11
import conjectures.oberwolfach_many.FarPart12
import conjectures.oberwolfach_many.FarPart13
import conjectures.oberwolfach_many.FarPart14
import conjectures.oberwolfach_many.FarPart15
import conjectures.oberwolfach_many.FarPart16
import conjectures.oberwolfach_many.FarPart17
import conjectures.oberwolfach_many.FarPart18
import conjectures.oberwolfach_many.FarPart19
import conjectures.oberwolfach_many.FarPart20
import conjectures.oberwolfach_many.FarPart21
import conjectures.oberwolfach_many.FarPart22
import conjectures.oberwolfach_many.FarPart23
import conjectures.oberwolfach_many.FarPart24
import conjectures.oberwolfach_many.FarPart25
import conjectures.oberwolfach_many.FarPart26
import conjectures.oberwolfach_many.FarPart27
import conjectures.oberwolfach_many.FarPart28
import conjectures.oberwolfach_many.FarPart29
import conjectures.oberwolfach_many.FarPart30
import conjectures.oberwolfach_many.FarPart31
import conjectures.oberwolfach_many.MiddlePart0
import conjectures.oberwolfach_many.MiddlePart1
import conjectures.oberwolfach_many.MiddlePart2
import conjectures.oberwolfach_many.MiddlePart3
import conjectures.oberwolfach_many.MiddlePart4
import conjectures.oberwolfach_many.MiddlePart5
import conjectures.oberwolfach_many.MiddlePart6
import conjectures.oberwolfach_many.MiddlePart7
import conjectures.oberwolfach_many.MiddlePart8
import conjectures.oberwolfach_many.MiddlePart9
import conjectures.oberwolfach_many.MiddlePart10
import conjectures.oberwolfach_many.MiddlePart11
import conjectures.oberwolfach_many.MiddlePart12
import conjectures.oberwolfach_many.MiddlePart13
import conjectures.oberwolfach_many.MiddlePart14
import conjectures.oberwolfach_many.MiddlePart15
import conjectures.oberwolfach_many.MiddlePart16
import conjectures.oberwolfach_many.MiddlePart17
import conjectures.oberwolfach_many.MiddlePart18
import conjectures.oberwolfach_many.MiddlePart19
import conjectures.oberwolfach_many.MiddlePart20
import conjectures.oberwolfach_many.MiddlePart21
import conjectures.oberwolfach_many.MiddlePart22
import conjectures.oberwolfach_many.MiddlePart23
import conjectures.oberwolfach_many.MiddlePart24
import conjectures.oberwolfach_many.MiddlePart25
import conjectures.oberwolfach_many.MiddlePart26
import conjectures.oberwolfach_many.MiddlePart27
import conjectures.oberwolfach_many.MiddlePart28
import conjectures.oberwolfach_many.MiddlePart29
import conjectures.oberwolfach_many.MiddlePart30
import conjectures.oberwolfach_many.MiddlePart31
import conjectures.oberwolfach_many.NearPart0
import conjectures.oberwolfach_many.NearPart1
import conjectures.oberwolfach_many.NearPart2
import conjectures.oberwolfach_many.NearPart3
import conjectures.oberwolfach_many.NearPart4
import conjectures.oberwolfach_many.NearPart5
import conjectures.oberwolfach_many.NearPart6
import conjectures.oberwolfach_many.NearPart7
import conjectures.oberwolfach_many.NearPart8
import conjectures.oberwolfach_many.NearPart9
import conjectures.oberwolfach_many.NearPart10
import conjectures.oberwolfach_many.NearPart11
import conjectures.oberwolfach_many.NearPart12
import conjectures.oberwolfach_many.NearPart13
import conjectures.oberwolfach_many.NearPart14
import conjectures.oberwolfach_many.NearPart15

namespace Ober.Cone
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem farCovered : Covered far := by
  exact reduce (Run.join (Run.join (Run.join (Run.join (Run.join farBlock0 farBlock1024) (Run.join farBlock2048 farBlock3072)) (Run.join (Run.join farBlock4096 farBlock5120) (Run.join farBlock6144 farBlock7168))) (Run.join (Run.join (Run.join farBlock8192 farBlock9216) (Run.join farBlock10240 farBlock11264)) (Run.join (Run.join farBlock12288 farBlock13312) (Run.join farBlock14336 farBlock15360)))) (Run.join (Run.join (Run.join (Run.join farBlock16384 farBlock17408) (Run.join farBlock18432 farBlock19456)) (Run.join (Run.join farBlock20480 farBlock21504) (Run.join farBlock22528 farBlock23552))) (Run.join (Run.join (Run.join farBlock24576 farBlock25600) (Run.join farBlock26624 farBlock27648)) (Run.join (Run.join farBlock28672 farBlock29696) (Run.join farBlock30720 farBlock31744))))) (by decide) (by decide) (by decide) (by decide)

theorem middleCovered : Covered middle := by
  exact reduce (Run.join (Run.join (Run.join (Run.join (Run.join middleBlock0 middleBlock1024) (Run.join middleBlock2048 middleBlock3072)) (Run.join (Run.join middleBlock4096 middleBlock5120) (Run.join middleBlock6144 middleBlock7168))) (Run.join (Run.join (Run.join middleBlock8192 middleBlock9216) (Run.join middleBlock10240 middleBlock11264)) (Run.join (Run.join middleBlock12288 middleBlock13312) (Run.join middleBlock14336 middleBlock15360)))) (Run.join (Run.join (Run.join (Run.join middleBlock16384 middleBlock17408) (Run.join middleBlock18432 middleBlock19456)) (Run.join (Run.join middleBlock20480 middleBlock21504) (Run.join middleBlock22528 middleBlock23552))) (Run.join (Run.join (Run.join middleBlock24576 middleBlock25600) (Run.join middleBlock26624 middleBlock27648)) (Run.join (Run.join middleBlock28672 middleBlock29696) (Run.join middleBlock30720 middleBlock31744))))) (by decide) (by decide) (by decide) (by decide)

theorem nearCovered : Covered near := by
  exact reduce (Run.join (Run.join (Run.join (Run.join nearBlock0 nearBlock1024) (Run.join nearBlock2048 nearBlock3072)) (Run.join (Run.join nearBlock4096 nearBlock5120) (Run.join nearBlock6144 nearBlock7168))) (Run.join (Run.join (Run.join nearBlock8192 nearBlock9216) (Run.join nearBlock10240 nearBlock11264)) (Run.join (Run.join nearBlock12288 nearBlock13312) (Run.join nearBlock14336 nearBlock15360)))) (by decide) (by decide) (by decide) (by decide)

theorem allOrders : ∀ n, GoodOrder n :=
  sufficient farCovered middleCovered nearCovered

end Ober.Cone
