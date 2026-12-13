import conjectures.oberwolfach_three.Cover
import conjectures.oberwolfach_three.Seeds0
import conjectures.oberwolfach_three.Seeds1
import conjectures.oberwolfach_three.Seeds2
import conjectures.oberwolfach_three.Seeds3

namespace Ober
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem base101_3 : Row 101 3 3 := by
  refine rowCons (realize seed0 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed4 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed6 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed7 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed0 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed8 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed9 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed10 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed11 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed6 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed7 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed0 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed8 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed9 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed10 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed11 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed6 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed7 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed0 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed8 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed9 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed10 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed11 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed6 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed7 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed12 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed8 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed9 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed10 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed11 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed13 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed6 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed7 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed12 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed8 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed9 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed10 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed11 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed13 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed14 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_4 : Row 101 4 4 := by
  refine rowCons (realize seed15 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed16 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed18 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed19 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed20 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed21 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed22 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed23 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed24 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed25 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed19 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed26 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed21 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed22 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed23 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed24 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed25 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed19 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed26 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed21 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed22 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed23 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed24 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed25 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed19 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed26 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed21 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed22 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed23 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed24 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed27 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed25 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed19 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed26 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed21 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed22 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed23 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed24 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed27 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed25 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed19 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_5 : Row 101 5 5 := by
  refine rowCons (realize seed28 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed29 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed31 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed32 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed33 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed34 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed35 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed28 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed29 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed31 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed32 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed33 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed34 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed35 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed28 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed29 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed31 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed32 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed33 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed34 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed35 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed28 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed29 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed31 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed36 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed37 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed34 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed35 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed38 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed29 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed39 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed31 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed36 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed37 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed34 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed35 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed38 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed29 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed39 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed31 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_6 : Row 101 6 6 := by
  refine rowCons (realize seed40 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed41 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed42 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed43 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed44 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed45 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed46 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed47 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed40 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed48 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed42 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed44 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed45 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed46 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed47 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed40 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed48 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed42 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed44 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed45 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed46 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed47 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed40 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed48 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed42 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed44 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed45 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed50 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed47 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed51 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed52 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed42 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed44 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed45 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed50 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed47 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed51 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed52 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_7 : Row 101 7 7 := by
  refine rowCons (realize seed53 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed54 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed55 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed56 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed57 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed58 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed59 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed60 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed53 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed54 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed55 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed56 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed57 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed58 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed59 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed60 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed53 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed54 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed55 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed56 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed57 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed58 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed59 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed60 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed61 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed54 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed62 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed56 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed57 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed58 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed59 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed60 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed61 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed54 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed62 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed56 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed57 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed58 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed59 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed60 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed61 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_8 : Row 101 8 8 := by
  refine rowCons (realize seed63 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed64 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed65 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed66 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed67 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed68 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed69 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed70 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed63 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed64 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed65 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed66 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed71 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed68 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed69 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed70 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed63 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed64 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed65 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed66 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed71 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed68 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed69 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed70 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed72 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed64 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed73 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed74 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed71 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed68 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed69 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed70 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed72 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed64 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed73 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed74 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed75 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed68 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed76 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_9 : Row 101 9 9 := by
  refine rowCons (realize seed77 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed78 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed79 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed80 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed81 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed82 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed83 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed84 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed77 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed85 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed86 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed87 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed81 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed82 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed83 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed84 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed77 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed85 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed86 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed87 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed88 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed82 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed83 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed84 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed89 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed85 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed86 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed87 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed88 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed82 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed83 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed84 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed89 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed85 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed90 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed87 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed88 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed91 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_10 : Row 101 10 10 := by
  refine rowCons (realize seed92 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed93 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed94 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed95 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed96 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed97 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed98 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed99 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed92 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed100 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed94 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed95 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed96 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed97 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed98 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed99 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed92 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed100 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed94 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed101 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed96 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed97 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed102 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed99 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed92 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed100 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed94 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed101 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed96 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed97 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed102 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed99 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed92 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed100 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed94 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed101 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_11 : Row 101 11 11 := by
  refine rowCons (realize seed0 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed103 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed104 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed105 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed106 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed107 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed108 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed0 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed103 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed104 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed105 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed106 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed107 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed108 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed0 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed103 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed104 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed105 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed106 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed107 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed108 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed109 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed103 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed104 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed105 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed106 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed110 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed107 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed108 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed109 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed111 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed112 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_12 : Row 101 12 12 := by
  refine rowCons (realize seed113 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed114 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed115 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed116 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed117 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed118 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed119 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed113 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed114 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed115 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed116 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed117 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed118 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed119 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed113 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed114 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed115 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed116 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed117 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed118 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed119 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed113 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed114 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed120 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed121 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed116 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed117 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed118 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed119 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed122 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_13 : Row 101 13 13 := by
  refine rowCons (realize seed28 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed123 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed124 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed32 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed33 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed125 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed126 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed28 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed123 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed124 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed32 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed33 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed125 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed126 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed28 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed127 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed124 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed128 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed129 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed125 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed130 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed131 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed127 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed132 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed124 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed128 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed129 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed133 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed134 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_14 : Row 101 14 14 := by
  refine rowCons (realize seed40 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed48 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed135 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed136 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed137 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed46 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed138 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed40 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed48 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed135 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed136 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed137 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed46 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed138 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed40 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed48 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed135 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed136 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed137 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed139 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed140 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed51 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed52 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed141 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed136 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed137 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_15 : Row 101 15 15 := by
  refine rowCons (realize seed53 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed142 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed55 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed143 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed144 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed145 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed146 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed147 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed53 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed142 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed55 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed143 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed144 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed145 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed146 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed147 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed148 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed142 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed62 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed143 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed144 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed149 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed146 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed147 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed148 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed142 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed62 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed150 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed144 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_16 : Row 101 16 16 := by
  refine rowCons (realize seed63 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed151 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed65 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed66 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed71 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed152 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed69 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed70 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed63 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed151 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed65 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed66 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed71 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed152 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed69 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed70 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed72 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed151 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed153 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed154 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed71 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed152 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed69 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed70 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed72 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed151 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed153 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_17 : Row 101 17 17 := by
  refine rowCons (realize seed77 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed155 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed86 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed87 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed81 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed82 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed83 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed156 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed77 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed155 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed86 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed87 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed157 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed82 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed83 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed156 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed158 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed155 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed86 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed87 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed159 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed82 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed83 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed160 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed158 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed161 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_18 : Row 101 18 18 := by
  refine rowCons (realize seed162 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed100 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed163 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed95 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed96 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed97 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed98 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed164 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed165 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed100 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed163 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed101 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed96 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed97 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed102 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed164 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed165 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed100 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed163 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed101 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed96 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed97 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed102 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed164 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_19 : Row 101 19 19 := by
  refine rowCons (realize seed0 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed103 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed104 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed105 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed166 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed167 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed108 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed0 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed103 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed104 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed105 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed166 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed167 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed108 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed168 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed103 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed104 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed105 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed166 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed169 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed167 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_20 : Row 101 20 20 := by
  refine rowCons (realize seed113 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed114 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed115 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed170 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed171 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed172 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed173 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed113 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed114 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed115 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed174 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed171 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed172 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed173 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed113 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed114 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed175 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed121 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed174 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_21 : Row 101 21 21 := by
  refine rowCons (realize seed28 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed123 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed176 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed32 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed33 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed125 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed126 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed28 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed127 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed176 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed128 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed129 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed125 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed130 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed131 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed127 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed132 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed177 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_22 : Row 101 22 22 := by
  refine rowCons (realize seed40 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed48 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed135 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed136 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed137 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed46 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed138 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed40 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed48 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed135 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed136 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed137 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed139 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed140 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed51 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed52 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_23 : Row 101 23 23 := by
  refine rowCons (realize seed53 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed142 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed55 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed143 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed178 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed145 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed146 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed147 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed148 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed142 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed62 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed143 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed178 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed149 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed146 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed147 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed148 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_24 : Row 101 24 24 := by
  refine rowCons (realize seed63 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed151 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed65 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed66 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed71 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed152 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed69 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed70 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed72 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed151 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed153 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed154 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed71 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed152 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed69 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_25 : Row 101 25 25 := by
  refine rowCons (realize seed77 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed155 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed86 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed87 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed157 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed82 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed83 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed156 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed158 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed155 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed86 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed87 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed159 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed82 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_26 : Row 101 26 26 := by
  refine rowCons (realize seed165 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed100 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed163 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed101 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed96 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed97 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed102 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed164 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed165 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed100 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed163 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed101 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_27 : Row 101 27 27 := by
  refine rowCons (realize seed0 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed103 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed104 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed105 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed166 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed167 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed108 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed168 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed103 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed104 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_28 : Row 101 28 28 := by
  refine rowCons (realize seed113 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed114 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed121 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed174 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed171 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed172 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed173 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed113 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_29 : Row 101 29 29 := by
  refine rowCons (realize seed28 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed127 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed176 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed128 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed129 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed125 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed130 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_30 : Row 101 30 30 := by
  refine rowCons (realize seed40 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed52 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed179 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed136 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed137 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_31 : Row 101 31 31 := by
  refine rowCons (realize seed148 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed142 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed62 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed143 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed178 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_32 : Row 101 32 32 := by
  refine rowCons (realize seed72 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed151 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed153 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base101_33 : Row 101 33 33 := by
  refine rowCons (realize seed158 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed155 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri101 : Tri 101 3 := by
  refine triCons base101_3 ?_
  refine triCons base101_4 ?_
  refine triCons base101_5 ?_
  refine triCons base101_6 ?_
  refine triCons base101_7 ?_
  refine triCons base101_8 ?_
  refine triCons base101_9 ?_
  refine triCons base101_10 ?_
  refine triCons base101_11 ?_
  refine triCons base101_12 ?_
  refine triCons base101_13 ?_
  refine triCons base101_14 ?_
  refine triCons base101_15 ?_
  refine triCons base101_16 ?_
  refine triCons base101_17 ?_
  refine triCons base101_18 ?_
  refine triCons base101_19 ?_
  refine triCons base101_20 ?_
  refine triCons base101_21 ?_
  refine triCons base101_22 ?_
  refine triCons base101_23 ?_
  refine triCons base101_24 ?_
  refine triCons base101_25 ?_
  refine triCons base101_26 ?_
  refine triCons base101_27 ?_
  refine triCons base101_28 ?_
  refine triCons base101_29 ?_
  refine triCons base101_30 ?_
  refine triCons base101_31 ?_
  refine triCons base101_32 ?_
  refine triCons base101_33 ?_
  exact endTri (by decide)

theorem base102_3 : Row 102 3 3 := by
  refine rowCons (realize seed180 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed182 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed184 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed187 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed180 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed184 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed187 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed180 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed184 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed187 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed180 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed189 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed187 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed190 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed191 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed192 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed189 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed193 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed194 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed187 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed190 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed191 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed195 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed196 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed189 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed193 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed197 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_4 : Row 102 4 4 := by
  refine rowCons (realize seed198 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed202 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed203 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed204 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed205 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed198 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed202 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed203 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed204 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed205 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed198 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed202 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed203 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed204 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed205 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed206 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed202 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed203 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed204 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed205 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed206 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed207 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed208 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed209 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed202 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed203 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed204 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed205 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed206 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed210 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed211 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed209 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed202 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed203 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_5 : Row 102 5 5 := by
  refine rowCons (realize seed212 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed215 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed217 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed218 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed219 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed212 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed215 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed217 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed218 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed219 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed212 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed215 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed217 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed218 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed219 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed212 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed215 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed217 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed218 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed219 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed220 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed221 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed222 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed215 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed223 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed217 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed218 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed224 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed225 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed221 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed222 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed215 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_6 : Row 102 6 6 := by
  refine rowCons (realize seed226 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed228 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed229 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed231 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed232 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed233 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed226 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed228 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed229 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed231 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed232 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed233 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed226 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed228 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed229 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed231 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed232 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed233 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed226 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed228 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed229 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed231 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed234 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed233 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed235 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed236 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed237 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed229 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed238 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed231 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed239 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed240 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed241 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed242 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed243 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_7 : Row 102 7 7 := by
  refine rowCons (realize seed244 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed246 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed247 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed248 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed249 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed250 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed251 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed252 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed246 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed247 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed248 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed249 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed250 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed251 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed252 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed246 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed247 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed248 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed249 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed250 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed251 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed252 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed246 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed247 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed248 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed249 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed253 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed254 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed252 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed255 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed246 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed247 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed248 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed249 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed253 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed254 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed256 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_8 : Row 102 8 8 := by
  refine rowCons (realize seed257 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed258 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed259 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed260 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed261 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed262 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed263 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed264 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed257 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed259 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed260 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed261 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed262 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed263 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed264 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed257 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed259 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed260 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed261 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed262 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed263 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed264 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed257 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed259 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed260 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed261 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed262 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed263 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed264 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed266 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed259 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed260 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed261 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed267 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed268 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed269 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_9 : Row 102 9 9 := by
  refine rowCons (realize seed270 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed271 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed272 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed273 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed274 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed275 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed276 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed277 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed270 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed278 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed272 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed273 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed274 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed275 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed276 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed277 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed270 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed278 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed272 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed273 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed274 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed275 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed276 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed277 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed270 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed278 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed279 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed273 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed274 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed275 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed276 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed277 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed270 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed278 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed279 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed273 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed280 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed281 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_10 : Row 102 10 10 := by
  refine rowCons (realize seed282 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed283 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed284 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed285 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed286 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed287 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed288 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed289 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed282 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed283 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed284 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed285 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed286 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed287 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed288 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed289 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed282 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed283 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed284 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed285 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed286 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed287 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed288 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed289 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed290 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed291 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed284 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed285 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed292 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed287 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed293 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed289 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed290 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed291 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed294 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed295 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed296 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_11 : Row 102 11 11 := by
  refine rowCons (realize seed180 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed297 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed298 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed180 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed299 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed298 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed180 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed299 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed298 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed300 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed301 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed192 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed299 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed302 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed194 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed298 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed300 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed303 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed304 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_12 : Row 102 12 12 := by
  refine rowCons (realize seed198 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed305 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed306 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed307 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed308 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed198 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed305 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed306 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed307 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed308 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed309 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed305 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed306 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed307 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed310 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed309 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed207 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed208 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed311 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed305 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed306 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed307 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed310 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed312 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed313 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_13 : Row 102 13 13 := by
  refine rowCons (realize seed220 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed314 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed315 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed316 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed219 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed220 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed314 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed315 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed316 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed219 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed220 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed314 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed315 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed317 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed219 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed220 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed318 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed319 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed320 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed321 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed322 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed317 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed323 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_14 : Row 102 14 14 := by
  refine rowCons (realize seed226 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed237 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed324 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed325 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed232 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed233 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed226 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed237 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed324 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed325 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed232 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed233 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed226 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed237 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed324 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed325 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed234 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed233 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed235 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed236 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed237 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed324 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed238 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed326 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed327 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_15 : Row 102 15 15 := by
  refine rowCons (realize seed252 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed328 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed329 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed330 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed331 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed250 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed251 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed252 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed328 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed329 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed330 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed331 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed250 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed251 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed252 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed328 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed329 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed330 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed331 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed332 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed333 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed252 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed255 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed328 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed329 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed330 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_16 : Row 102 16 16 := by
  refine rowCons (realize seed257 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed334 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed335 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed336 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed262 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed263 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed264 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed257 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed334 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed335 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed336 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed262 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed263 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed264 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed257 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed334 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed335 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed336 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed262 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed263 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed264 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed266 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed334 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed335 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_17 : Row 102 17 17 := by
  refine rowCons (realize seed337 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed338 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed272 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed339 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed274 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed275 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed276 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed277 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed340 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed338 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed272 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed339 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed274 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed275 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed276 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed277 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed340 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed338 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed279 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed339 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed274 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed275 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed276 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed277 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed340 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed338 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_18 : Row 102 18 18 := by
  refine rowCons (realize seed282 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed283 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed284 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed285 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed286 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed287 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed288 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed341 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed282 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed283 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed284 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed285 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed286 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed287 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed288 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed341 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed342 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed343 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed284 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed285 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed292 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed287 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed293 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed341 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed342 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_19 : Row 102 19 19 := by
  refine rowCons (realize seed180 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed299 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed298 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed180 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed299 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed298 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed300 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed301 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed192 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed299 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed302 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed194 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_20 : Row 102 20 20 := by
  refine rowCons (realize seed198 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed305 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed306 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed307 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed308 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed309 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed305 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed306 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed307 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed310 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed309 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed207 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed208 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed311 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed305 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed306 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_21 : Row 102 21 21 := by
  refine rowCons (realize seed220 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed314 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed315 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed316 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed219 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed220 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed314 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed315 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed317 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed219 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed220 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed318 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed319 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed320 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_22 : Row 102 22 22 := by
  refine rowCons (realize seed226 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed237 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed324 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed325 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed232 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed233 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed226 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed237 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed324 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed325 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed234 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed233 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed235 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed236 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed237 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_23 : Row 102 23 23 := by
  refine rowCons (realize seed252 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed328 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed329 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed330 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed331 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed250 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed251 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed252 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed328 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed329 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed330 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed331 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed332 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed333 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed252 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_24 : Row 102 24 24 := by
  refine rowCons (realize seed257 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed334 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed335 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed336 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed262 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed263 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed264 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed257 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed334 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed335 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed336 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed262 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed263 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed264 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_25 : Row 102 25 25 := by
  refine rowCons (realize seed340 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed338 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed272 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed339 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed274 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed275 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed276 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed277 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed340 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed338 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed279 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed339 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed274 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed275 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_26 : Row 102 26 26 := by
  refine rowCons (realize seed282 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed283 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed284 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed285 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed286 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed287 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed288 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed341 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed342 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed343 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed284 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed285 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed292 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_27 : Row 102 27 27 := by
  refine rowCons (realize seed180 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed299 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed298 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed300 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed301 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_28 : Row 102 28 28 := by
  refine rowCons (realize seed309 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed305 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed306 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed307 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed310 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed309 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed207 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_29 : Row 102 29 29 := by
  refine rowCons (realize seed220 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed314 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed315 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed317 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed219 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_30 : Row 102 30 30 := by
  refine rowCons (realize seed226 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed237 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed324 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed325 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed234 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_31 : Row 102 31 31 := by
  refine rowCons (realize seed252 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed328 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed329 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed330 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_32 : Row 102 32 32 := by
  refine rowCons (realize seed257 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed334 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed335 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_33 : Row 102 33 33 := by
  refine rowCons (realize seed340 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed338 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base102_34 : Row 102 34 34 := by
  refine rowCons (realize seed342 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri102 : Tri 102 3 := by
  refine triCons base102_3 ?_
  refine triCons base102_4 ?_
  refine triCons base102_5 ?_
  refine triCons base102_6 ?_
  refine triCons base102_7 ?_
  refine triCons base102_8 ?_
  refine triCons base102_9 ?_
  refine triCons base102_10 ?_
  refine triCons base102_11 ?_
  refine triCons base102_12 ?_
  refine triCons base102_13 ?_
  refine triCons base102_14 ?_
  refine triCons base102_15 ?_
  refine triCons base102_16 ?_
  refine triCons base102_17 ?_
  refine triCons base102_18 ?_
  refine triCons base102_19 ?_
  refine triCons base102_20 ?_
  refine triCons base102_21 ?_
  refine triCons base102_22 ?_
  refine triCons base102_23 ?_
  refine triCons base102_24 ?_
  refine triCons base102_25 ?_
  refine triCons base102_26 ?_
  refine triCons base102_27 ?_
  refine triCons base102_28 ?_
  refine triCons base102_29 ?_
  refine triCons base102_30 ?_
  refine triCons base102_31 ?_
  refine triCons base102_32 ?_
  refine triCons base102_33 ?_
  refine triCons base102_34 ?_
  exact endTri (by decide)

theorem base103_3 : Row 103 3 3 := by
  refine rowCons (realize seed344 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed345 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed347 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed348 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed349 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed351 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed352 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed353 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed347 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed349 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed351 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed352 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed353 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed347 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed349 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed351 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed352 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed353 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed347 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed349 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed351 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed352 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed353 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed355 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed347 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed349 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed356 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed351 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed352 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed353 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed355 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed347 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed357 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed349 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed356 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed351 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_4 : Row 103 4 4 := by
  refine rowCons (realize seed358 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed360 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed361 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed362 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed363 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed364 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed365 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed366 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed367 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed368 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed362 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed363 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed364 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed365 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed366 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed367 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed368 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed362 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed363 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed364 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed365 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed366 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed367 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed368 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed362 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed363 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed364 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed365 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed366 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed369 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed367 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed368 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed362 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed363 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed364 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed365 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed366 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed369 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed367 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed368 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed362 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed363 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_5 : Row 103 5 5 := by
  refine rowCons (realize seed370 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed371 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed375 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed376 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed377 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed378 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed375 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed376 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed377 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed378 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed375 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed376 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed377 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed378 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed375 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed380 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed377 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed378 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed381 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed382 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed383 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed375 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed380 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed377 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed384 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed385 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed381 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed382 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed383 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_6 : Row 103 6 6 := by
  refine rowCons (realize seed386 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed390 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed391 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed392 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed393 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed386 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed390 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed391 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed392 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed393 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed386 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed390 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed391 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed392 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed393 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed386 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed390 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed391 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed392 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed393 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed394 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed395 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed396 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed397 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed390 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed391 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed392 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed398 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed399 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed395 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed396 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_7 : Row 103 7 7 := by
  refine rowCons (realize seed400 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed402 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed403 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed404 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed405 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed406 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed407 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed400 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed402 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed403 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed404 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed405 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed406 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed407 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed400 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed402 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed403 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed404 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed405 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed406 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed407 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed400 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed402 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed403 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed404 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed405 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed408 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed409 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed410 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed411 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed402 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed403 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed404 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed405 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed408 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed409 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed412 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed413 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_8 : Row 103 8 8 := by
  refine rowCons (realize seed414 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed415 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed416 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed417 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed418 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed419 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed420 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed421 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed414 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed415 2 ⟨1,1,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed416 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed417 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed418 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed419 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed420 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed421 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed414 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed415 2 ⟨2,0,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed416 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed417 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed418 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed419 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed420 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed421 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed422 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed415 2 ⟨2,0,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed416 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed417 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed423 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed424 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed420 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed425 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed422 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed415 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed416 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed417 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed423 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed424 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed426 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed425 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_9 : Row 103 9 9 := by
  refine rowCons (realize seed427 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed428 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed429 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed430 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed431 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed432 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed433 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed434 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed435 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed428 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed429 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed430 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed431 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed432 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed433 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed434 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed435 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed428 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed429 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed430 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed431 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed432 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed433 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed434 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed435 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed428 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed436 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed437 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed431 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed432 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed433 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed434 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed435 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed428 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed436 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed437 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed438 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed439 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed440 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_10 : Row 103 10 10 := by
  refine rowCons (realize seed441 2 ⟨0,2,0,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed442 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed443 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed444 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed445 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed446 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed447 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed448 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed441 2 ⟨0,2,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed442 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed443 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed444 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed445 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed446 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed447 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed448 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed441 2 ⟨0,2,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed442 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed443 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed444 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed445 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed446 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed447 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed448 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed449 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed450 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed443 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed444 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed445 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed446 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed447 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed448 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed449 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed450 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed451 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed452 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed453 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_11 : Row 103 11 11 := by
  refine rowCons (realize seed454 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed455 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed456 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed457 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed458 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed454 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed455 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed456 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed457 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed458 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed454 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed455 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed456 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed457 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed458 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed454 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed455 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed459 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed460 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed457 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed461 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed458 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed462 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed463 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed459 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed464 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_12 : Row 103 12 12 := by
  refine rowCons (realize seed465 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed466 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed467 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed468 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed469 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed470 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed471 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed465 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed466 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed467 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed468 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed469 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed470 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed471 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed465 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed466 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed467 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed468 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed469 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed470 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed471 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed465 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed472 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed466 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed467 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed468 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed469 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed473 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed471 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed474 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed472 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_13 : Row 103 13 13 := by
  refine rowCons (realize seed378 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed475 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed376 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed476 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed378 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed477 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed376 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed476 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed378 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed477 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed380 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed476 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed378 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed478 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed479 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed480 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed477 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed380 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed476 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed481 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_14 : Row 103 14 14 := by
  refine rowCons (realize seed386 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed482 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed483 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed484 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed393 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed386 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed482 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed485 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed486 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed393 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed386 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed482 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed485 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed486 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed393 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed394 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed487 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed488 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed489 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed482 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed485 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed486 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_15 : Row 103 15 15 := by
  refine rowCons (realize seed400 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed490 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed491 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed492 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed493 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed406 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed407 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed400 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed490 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed491 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed492 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed493 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed406 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed407 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed400 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed490 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed491 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed492 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed493 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed494 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed495 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed410 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed411 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed490 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed491 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed496 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed493 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_16 : Row 103 16 16 := by
  refine rowCons (realize seed414 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed497 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed498 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed499 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed418 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed419 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed420 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed421 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed414 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed497 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed498 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed499 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed418 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed419 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed420 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed421 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed500 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed497 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed498 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed499 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed423 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed424 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed420 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed425 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed500 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed497 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed498 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed499 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_17 : Row 103 17 17 := by
  refine rowCons (realize seed501 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed502 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed429 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed430 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed431 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed432 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed433 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed434 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed501 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed502 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed429 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed430 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed431 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed432 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed433 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed434 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed501 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed502 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed503 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed437 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed431 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed432 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed433 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed434 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed501 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed502 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed503 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_18 : Row 103 18 18 := by
  refine rowCons (realize seed441 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed442 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed443 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed444 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed445 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed446 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed447 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed448 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed441 2 ⟨1,1,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed442 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed443 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed444 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed445 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed446 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed447 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed448 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed449 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed450 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed443 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed444 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed445 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed446 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed447 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed448 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed449 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_19 : Row 103 19 19 := by
  refine rowCons (realize seed454 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed455 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed456 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed457 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed458 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed454 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed455 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed456 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed457 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed458 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed454 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed455 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed459 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed460 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed457 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed461 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed458 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_20 : Row 103 20 20 := by
  refine rowCons (realize seed465 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed466 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed467 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed468 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed469 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed470 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed504 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed465 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed466 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed467 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed468 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed469 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed470 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed504 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed465 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed472 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed466 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed467 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed468 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed469 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_21 : Row 103 21 21 := by
  refine rowCons (realize seed378 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed477 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed376 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed476 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed378 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed477 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed380 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed476 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed378 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed478 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed479 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed480 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_22 : Row 103 22 22 := by
  refine rowCons (realize seed386 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed482 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed485 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed486 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed393 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed386 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed482 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed485 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed486 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed393 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed394 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed487 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed488 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_23 : Row 103 23 23 := by
  refine rowCons (realize seed400 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed490 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed491 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed492 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed493 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed406 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed407 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed400 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed490 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed491 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed492 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed493 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed494 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed495 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed410 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed411 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_24 : Row 103 24 24 := by
  refine rowCons (realize seed414 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed497 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed498 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed499 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed418 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed419 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed420 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed421 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed500 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed497 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed498 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed499 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed423 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed424 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed420 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed425 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_25 : Row 103 25 25 := by
  refine rowCons (realize seed501 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed502 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed429 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed430 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed431 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed432 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed433 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed434 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed501 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed502 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed503 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed437 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed431 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed432 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed433 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_26 : Row 103 26 26 := by
  refine rowCons (realize seed441 2 ⟨2,0,2,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed442 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed443 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed444 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed445 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed446 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed447 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed448 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed449 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed450 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed443 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed444 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed445 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_27 : Row 103 27 27 := by
  refine rowCons (realize seed454 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed455 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed456 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed457 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed458 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed454 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed455 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed459 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed460 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_28 : Row 103 28 28 := by
  refine rowCons (realize seed465 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed466 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed467 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed468 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed469 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed470 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed504 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed465 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed472 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_29 : Row 103 29 29 := by
  refine rowCons (realize seed378 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed477 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed380 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed476 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed378 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_30 : Row 103 30 30 := by
  refine rowCons (realize seed386 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed482 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed485 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed486 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_31 : Row 103 31 31 := by
  refine rowCons (realize seed400 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed490 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed491 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed492 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed493 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_32 : Row 103 32 32 := by
  refine rowCons (realize seed500 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed497 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed498 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed499 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_33 : Row 103 33 33 := by
  refine rowCons (realize seed501 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed502 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed503 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base103_34 : Row 103 34 34 := by
  refine rowCons (realize seed449 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri103 : Tri 103 3 := by
  refine triCons base103_3 ?_
  refine triCons base103_4 ?_
  refine triCons base103_5 ?_
  refine triCons base103_6 ?_
  refine triCons base103_7 ?_
  refine triCons base103_8 ?_
  refine triCons base103_9 ?_
  refine triCons base103_10 ?_
  refine triCons base103_11 ?_
  refine triCons base103_12 ?_
  refine triCons base103_13 ?_
  refine triCons base103_14 ?_
  refine triCons base103_15 ?_
  refine triCons base103_16 ?_
  refine triCons base103_17 ?_
  refine triCons base103_18 ?_
  refine triCons base103_19 ?_
  refine triCons base103_20 ?_
  refine triCons base103_21 ?_
  refine triCons base103_22 ?_
  refine triCons base103_23 ?_
  refine triCons base103_24 ?_
  refine triCons base103_25 ?_
  refine triCons base103_26 ?_
  refine triCons base103_27 ?_
  refine triCons base103_28 ?_
  refine triCons base103_29 ?_
  refine triCons base103_30 ?_
  refine triCons base103_31 ?_
  refine triCons base103_32 ?_
  refine triCons base103_33 ?_
  refine triCons base103_34 ?_
  exact endTri (by decide)

theorem base104_3 : Row 104 3 3 := by
  refine rowCons (realize seed505 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed506 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed507 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed509 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed510 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed511 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed512 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed513 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed506 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed507 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed510 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed511 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed512 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed513 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed506 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed507 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed510 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed511 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed512 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed513 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed506 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed507 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed510 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed511 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed512 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed513 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed515 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed516 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed517 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed510 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed511 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed512 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed513 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed515 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed518 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed517 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed519 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed510 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed511 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed512 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_4 : Row 104 4 4 := by
  refine rowCons (realize seed520 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed521 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed523 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed525 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed526 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed527 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed520 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed521 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed523 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed525 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed526 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed527 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed520 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed521 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed523 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed525 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed526 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed527 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed520 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed521 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed523 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed525 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed526 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed527 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed528 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed529 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed530 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed523 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed531 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed525 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed526 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed527 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed532 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed533 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed530 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed523 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed531 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed525 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed526 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_5 : Row 104 5 5 := by
  refine rowCons (realize seed534 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed537 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed538 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed541 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed534 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed537 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed538 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed541 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed534 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed537 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed538 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed541 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed534 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed537 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed538 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed541 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed542 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed543 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed544 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed537 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed538 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed545 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed546 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed541 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed542 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed543 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed544 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed537 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed538 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_6 : Row 104 6 6 := by
  refine rowCons (realize seed547 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed552 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed553 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed554 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed547 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed552 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed553 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed554 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed547 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed552 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed553 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed554 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed547 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed552 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed555 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed556 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed557 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed558 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed559 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed560 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed561 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed552 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed555 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed556 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed557 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed558 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed559 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed562 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_7 : Row 104 7 7 := by
  refine rowCons (realize seed563 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed567 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed568 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed569 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed570 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed571 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed567 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed568 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed569 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed570 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed571 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed567 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed568 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed569 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed570 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed571 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed572 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed568 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed573 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed574 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed571 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed575 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed576 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed577 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed572 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed578 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed573 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed574 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed571 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed575 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_8 : Row 104 8 8 := by
  refine rowCons (realize seed579 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed583 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed584 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed585 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed586 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed579 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed583 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed584 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed585 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed586 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed579 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed583 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed584 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed585 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed586 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed579 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed587 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed584 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed588 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed586 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed589 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed590 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed591 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed592 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed587 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed593 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed588 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed594 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed589 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_9 : Row 104 9 9 := by
  refine rowCons (realize seed595 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed596 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed597 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed598 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed599 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed600 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed601 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed602 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed595 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed596 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed597 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed598 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed599 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed600 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed601 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed602 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed595 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed596 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed597 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed598 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed599 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed600 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed601 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed602 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed595 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed596 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed603 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed598 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed599 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed600 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed604 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed602 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed605 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed606 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed603 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed598 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed607 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed608 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed604 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_10 : Row 104 10 10 := by
  refine rowCons (realize seed609 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed611 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed612 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed613 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed614 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed615 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed616 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed609 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed611 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed612 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed613 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed614 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed615 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed616 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed609 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed611 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed612 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed613 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed614 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed615 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed616 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed609 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed617 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed612 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed613 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed618 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed619 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed616 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed620 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed621 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed617 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed622 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed623 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed618 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_11 : Row 104 11 11 := by
  refine rowCons (realize seed624 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed625 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed516 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed626 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed627 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed628 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed629 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed625 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed516 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed626 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed627 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed628 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed629 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed625 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed516 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed626 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed627 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed628 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed629 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed630 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed516 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed631 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed626 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed627 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed628 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed629 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed632 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed633 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed634 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_12 : Row 104 12 12 := by
  refine rowCons (realize seed520 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed529 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed635 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed636 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed637 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed638 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed520 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed529 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed635 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed636 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed637 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed638 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed520 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed529 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed635 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed636 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed637 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed638 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed528 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed529 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed639 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed640 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed641 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed636 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed637 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed642 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed643 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed644 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed639 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_13 : Row 104 13 13 := by
  refine rowCons (realize seed645 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed646 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed647 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed648 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed645 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed646 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed647 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed648 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed645 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed646 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed647 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed648 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed645 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed649 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed544 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed646 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed647 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed650 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed651 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed648 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed652 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_14 : Row 104 14 14 := by
  refine rowCons (realize seed547 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed653 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed553 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed554 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed547 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed654 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed553 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed554 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed547 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed654 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed555 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed655 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed656 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed558 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed559 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed560 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed561 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed654 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed555 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed657 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_15 : Row 104 15 15 := by
  refine rowCons (realize seed658 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed659 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed568 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed569 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed570 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed658 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed660 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed568 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed569 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed570 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed658 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed660 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed568 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed661 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed662 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed658 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed663 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed576 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed664 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed660 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed578 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_16 : Row 104 16 16 := by
  refine rowCons (realize seed579 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed583 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed584 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed585 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed586 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed579 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed583 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed584 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed585 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed586 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed579 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed665 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed584 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed588 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed586 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed589 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed590 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed591 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed592 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed665 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_17 : Row 104 17 17 := by
  refine rowCons (realize seed595 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed606 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed597 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed666 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed599 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed600 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed601 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed602 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed595 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed606 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed597 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed666 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed599 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed600 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed601 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed602 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed595 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed606 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed603 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed666 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed599 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed600 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed604 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed602 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed667 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed606 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed603 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_18 : Row 104 18 18 := by
  refine rowCons (realize seed609 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed611 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed612 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed613 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed614 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed615 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed668 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed609 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed611 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed612 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed613 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed614 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed615 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed668 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed609 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed617 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed612 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed613 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed618 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed619 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed668 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed620 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed621 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_19 : Row 104 19 19 := by
  refine rowCons (realize seed629 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed625 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed516 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed626 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed627 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed628 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed629 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed625 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed516 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed626 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed627 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed628 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed629 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed630 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed516 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed631 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed626 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed627 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed628 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_20 : Row 104 20 20 := by
  refine rowCons (realize seed520 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed529 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed635 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed636 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed637 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed638 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed520 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed529 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed635 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed636 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed637 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed638 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed528 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed529 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed639 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed640 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed641 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed636 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed637 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_21 : Row 104 21 21 := by
  refine rowCons (realize seed645 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed646 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed647 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed648 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed645 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed646 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed647 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed648 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed645 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed649 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed544 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed646 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed647 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_22 : Row 104 22 22 := by
  refine rowCons (realize seed547 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed654 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed553 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed554 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed547 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed654 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed555 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed655 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed656 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed558 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed559 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed560 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_23 : Row 104 23 23 := by
  refine rowCons (realize seed658 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed660 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed568 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed569 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed570 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed658 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed660 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed568 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed661 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed662 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed658 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed663 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_24 : Row 104 24 24 := by
  refine rowCons (realize seed579 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed583 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed584 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed585 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed586 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed579 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed665 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed584 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed588 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed586 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed589 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_25 : Row 104 25 25 := by
  refine rowCons (realize seed595 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed606 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed597 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed666 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed599 3 ⟨1,2,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed600 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed601 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed602 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed595 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed606 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed603 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed666 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed599 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed600 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed604 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_26 : Row 104 26 26 := by
  refine rowCons (realize seed609 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed611 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed612 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed613 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed614 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed615 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed668 3 ⟨2,1,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed609 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed617 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed612 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed613 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed618 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_27 : Row 104 27 27 := by
  refine rowCons (realize seed629 3 ⟨3,0,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed625 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed516 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed626 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed627 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed628 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed629 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed630 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed516 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed631 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_28 : Row 104 28 28 := by
  refine rowCons (realize seed520 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed529 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed635 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed636 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed637 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed638 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed528 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed529 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed639 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_29 : Row 104 29 29 := by
  refine rowCons (realize seed645 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed646 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed647 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed648 3 ⟨1,2,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed645 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_30 : Row 104 30 30 := by
  refine rowCons (realize seed547 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed654 3 ⟨2,1,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed555 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed655 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_31 : Row 104 31 31 := by
  refine rowCons (realize seed658 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed660 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed568 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_32 : Row 104 32 32 := by
  refine rowCons (realize seed579 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed665 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_33 : Row 104 33 33 := by
  refine rowCons (realize seed595 3 ⟨3,0,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed606 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed603 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base104_34 : Row 104 34 34 := by
  refine rowCons (realize seed609 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri104 : Tri 104 3 := by
  refine triCons base104_3 ?_
  refine triCons base104_4 ?_
  refine triCons base104_5 ?_
  refine triCons base104_6 ?_
  refine triCons base104_7 ?_
  refine triCons base104_8 ?_
  refine triCons base104_9 ?_
  refine triCons base104_10 ?_
  refine triCons base104_11 ?_
  refine triCons base104_12 ?_
  refine triCons base104_13 ?_
  refine triCons base104_14 ?_
  refine triCons base104_15 ?_
  refine triCons base104_16 ?_
  refine triCons base104_17 ?_
  refine triCons base104_18 ?_
  refine triCons base104_19 ?_
  refine triCons base104_20 ?_
  refine triCons base104_21 ?_
  refine triCons base104_22 ?_
  refine triCons base104_23 ?_
  refine triCons base104_24 ?_
  refine triCons base104_25 ?_
  refine triCons base104_26 ?_
  refine triCons base104_27 ?_
  refine triCons base104_28 ?_
  refine triCons base104_29 ?_
  refine triCons base104_30 ?_
  refine triCons base104_31 ?_
  refine triCons base104_32 ?_
  refine triCons base104_33 ?_
  refine triCons base104_34 ?_
  exact endTri (by decide)

end Ober
