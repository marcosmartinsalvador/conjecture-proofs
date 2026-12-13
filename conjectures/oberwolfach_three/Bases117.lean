import conjectures.oberwolfach_three.Cover
import conjectures.oberwolfach_three.Seeds0
import conjectures.oberwolfach_three.Seeds1
import conjectures.oberwolfach_three.Seeds2
import conjectures.oberwolfach_three.Seeds3

namespace Ober
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem base117_3 : Row 117 3 3 := by
  refine rowCons (realize seed0 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2959 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2960 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2961 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2962 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed6 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed7 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed0 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed8 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed9 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed10 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed11 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed6 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed7 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed0 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_4 : Row 117 4 4 := by
  refine rowCons (realize seed2963 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2964 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2965 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed19 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2966 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed21 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed22 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed23 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed24 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed25 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed19 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed26 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed21 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed22 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_5 : Row 117 5 5 := by
  refine rowCons (realize seed28 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed29 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed31 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed32 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed33 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed34 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed35 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed28 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed29 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed31 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed32 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed33 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed34 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_6 : Row 117 6 6 := by
  refine rowCons (realize seed40 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2967 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed42 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2968 2 ⟨1,1,1,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed44 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed45 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed46 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed47 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed40 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed48 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed42 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed44 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed45 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_7 : Row 117 7 7 := by
  refine rowCons (realize seed53 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed54 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed55 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed56 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed57 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed58 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed59 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed60 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed53 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed54 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed55 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed56 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed57 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_8 : Row 117 8 8 := by
  refine rowCons (realize seed63 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed64 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed65 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed66 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed67 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed68 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed69 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed70 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed63 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed64 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed65 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed66 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_9 : Row 117 9 9 := by
  refine rowCons (realize seed77 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed78 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed79 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed80 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed81 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed82 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed83 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed84 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed77 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed85 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed86 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_10 : Row 117 10 10 := by
  refine rowCons (realize seed92 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed93 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed94 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed95 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed96 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed97 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed98 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed99 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed92 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed100 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_11 : Row 117 11 11 := by
  refine rowCons (realize seed0 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed103 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed104 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed105 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed106 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed5 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed107 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed108 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed0 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_12 : Row 117 12 12 := by
  refine rowCons (realize seed113 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed114 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed17 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed115 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed116 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed117 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed118 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed119 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_13 : Row 117 13 13 := by
  refine rowCons (realize seed28 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed123 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed30 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed124 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed32 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed33 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed125 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_14 : Row 117 14 14 := by
  refine rowCons (realize seed40 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed48 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed135 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed49 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed136 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed137 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_15 : Row 117 15 15 := by
  refine rowCons (realize seed53 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed142 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed55 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed143 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed144 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_16 : Row 117 16 16 := by
  refine rowCons (realize seed63 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed151 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed65 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed66 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_17 : Row 117 17 17 := by
  refine rowCons (realize seed77 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed155 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed86 3 ⟨2,1,3,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_18 : Row 117 18 18 := by
  refine rowCons (realize seed162 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed100 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base117_19 : Row 117 19 19 := by
  refine rowCons (realize seed0 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri117 : Tri 117 3 := by
  refine triCons base117_3 ?_
  refine triCons base117_4 ?_
  refine triCons base117_5 ?_
  refine triCons base117_6 ?_
  refine triCons base117_7 ?_
  refine triCons base117_8 ?_
  refine triCons base117_9 ?_
  refine triCons base117_10 ?_
  refine triCons base117_11 ?_
  refine triCons base117_12 ?_
  refine triCons base117_13 ?_
  refine triCons base117_14 ?_
  refine triCons base117_15 ?_
  refine triCons base117_16 ?_
  refine triCons base117_17 ?_
  refine triCons base117_18 ?_
  refine triCons base117_19 ?_
  exact endTri (by decide)

theorem base118_3 : Row 118 3 3 := by
  refine rowCons (realize seed180 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed182 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed184 3 ⟨0,3,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed187 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed180 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed184 3 ⟨0,3,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed187 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed180 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_4 : Row 118 4 4 := by
  refine rowCons (realize seed198 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed202 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed203 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed204 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed205 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed198 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed202 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed203 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed204 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed205 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_5 : Row 118 5 5 := by
  refine rowCons (realize seed212 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed215 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed217 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed218 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed219 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed212 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed215 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed217 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed218 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_6 : Row 118 6 6 := by
  refine rowCons (realize seed226 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed228 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed229 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed231 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed232 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed233 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed226 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed228 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed229 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed231 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_7 : Row 118 7 7 := by
  refine rowCons (realize seed244 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed246 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed247 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed248 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed249 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed250 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed251 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed252 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed246 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed247 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed248 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_8 : Row 118 8 8 := by
  refine rowCons (realize seed257 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed258 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed259 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed260 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed261 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed262 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed263 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed264 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed257 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed259 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed260 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_9 : Row 118 9 9 := by
  refine rowCons (realize seed270 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed271 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed272 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed273 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed274 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed275 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed276 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed277 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed270 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed278 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed272 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_10 : Row 118 10 10 := by
  refine rowCons (realize seed282 3 ⟨3,0,3,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed283 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed284 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed285 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed286 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed287 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed288 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed289 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed282 3 ⟨3,0,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed283 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_11 : Row 118 11 11 := by
  refine rowCons (realize seed180 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed181 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed188 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed183 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed297 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed185 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed186 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed298 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed180 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_12 : Row 118 12 12 := by
  refine rowCons (realize seed198 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed199 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed200 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed201 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed305 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed306 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed307 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed308 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_13 : Row 118 13 13 := by
  refine rowCons (realize seed220 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed213 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed214 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed314 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed216 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed315 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed316 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_14 : Row 118 14 14 := by
  refine rowCons (realize seed226 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed227 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed237 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed324 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed230 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed325 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_15 : Row 118 15 15 := by
  refine rowCons (realize seed252 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed245 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed328 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed329 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed330 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_16 : Row 118 16 16 := by
  refine rowCons (realize seed257 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed265 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed334 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed335 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_17 : Row 118 17 17 := by
  refine rowCons (realize seed337 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed338 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed272 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_18 : Row 118 18 18 := by
  refine rowCons (realize seed282 3 ⟨2,1,2,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed283 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base118_19 : Row 118 19 19 := by
  refine rowCons (realize seed180 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri118 : Tri 118 3 := by
  refine triCons base118_3 ?_
  refine triCons base118_4 ?_
  refine triCons base118_5 ?_
  refine triCons base118_6 ?_
  refine triCons base118_7 ?_
  refine triCons base118_8 ?_
  refine triCons base118_9 ?_
  refine triCons base118_10 ?_
  refine triCons base118_11 ?_
  refine triCons base118_12 ?_
  refine triCons base118_13 ?_
  refine triCons base118_14 ?_
  refine triCons base118_15 ?_
  refine triCons base118_16 ?_
  refine triCons base118_17 ?_
  refine triCons base118_18 ?_
  refine triCons base118_19 ?_
  exact endTri (by decide)

theorem base119_3 : Row 119 3 3 := by
  refine rowCons (realize seed2969 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2970 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed347 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2971 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed349 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed351 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed352 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed353 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed347 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed349 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed351 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed352 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_4 : Row 119 4 4 := by
  refine rowCons (realize seed2972 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2973 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2974 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed362 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed363 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed364 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed365 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed366 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed367 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed368 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed362 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed363 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed364 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed365 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_5 : Row 119 5 5 := by
  refine rowCons (realize seed2975 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2976 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed375 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed376 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed377 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed378 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed375 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed376 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_6 : Row 119 6 6 := by
  refine rowCons (realize seed386 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed390 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed391 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed392 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed393 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed386 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed390 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed391 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_7 : Row 119 7 7 := by
  refine rowCons (realize seed400 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed402 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed403 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed404 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed405 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed406 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed407 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed400 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed402 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed403 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed404 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_8 : Row 119 8 8 := by
  refine rowCons (realize seed414 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed415 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed416 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed417 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed418 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed419 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed420 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed421 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed414 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed415 3 ⟨1,2,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed416 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed417 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_9 : Row 119 9 9 := by
  refine rowCons (realize seed427 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed428 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed429 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed430 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed431 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed432 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed433 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed434 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed435 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed428 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed429 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_10 : Row 119 10 10 := by
  refine rowCons (realize seed441 3 ⟨0,3,0,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed442 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed443 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed444 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed445 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed446 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed447 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed448 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed441 3 ⟨0,3,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed442 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_11 : Row 119 11 11 := by
  refine rowCons (realize seed454 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed455 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed346 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed456 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed354 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed457 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed350 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed458 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed454 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_12 : Row 119 12 12 := by
  refine rowCons (realize seed465 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed359 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed466 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed467 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed468 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed469 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed470 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed471 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_13 : Row 119 13 13 := by
  refine rowCons (realize seed378 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed379 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed372 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed373 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed374 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed475 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed376 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_14 : Row 119 14 14 := by
  refine rowCons (realize seed386 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed387 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed388 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed389 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed482 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed483 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_15 : Row 119 15 15 := by
  refine rowCons (realize seed400 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed401 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed490 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed491 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed492 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_16 : Row 119 16 16 := by
  refine rowCons (realize seed414 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed497 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed498 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed499 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_17 : Row 119 17 17 := by
  refine rowCons (realize seed501 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed502 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed429 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_18 : Row 119 18 18 := by
  refine rowCons (realize seed441 3 ⟨1,2,1,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed442 4 ⟨2,2,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base119_19 : Row 119 19 19 := by
  refine rowCons (realize seed454 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri119 : Tri 119 3 := by
  refine triCons base119_3 ?_
  refine triCons base119_4 ?_
  refine triCons base119_5 ?_
  refine triCons base119_6 ?_
  refine triCons base119_7 ?_
  refine triCons base119_8 ?_
  refine triCons base119_9 ?_
  refine triCons base119_10 ?_
  refine triCons base119_11 ?_
  refine triCons base119_12 ?_
  refine triCons base119_13 ?_
  refine triCons base119_14 ?_
  refine triCons base119_15 ?_
  refine triCons base119_16 ?_
  refine triCons base119_17 ?_
  refine triCons base119_18 ?_
  refine triCons base119_19 ?_
  exact endTri (by decide)

theorem base120_3 : Row 120 3 3 := by
  refine rowCons (realize seed505 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed506 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed507 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed509 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed510 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed511 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed512 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed513 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed506 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed507 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed510 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed511 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed512 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed513 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_4 : Row 120 4 4 := by
  refine rowCons (realize seed520 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed521 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed523 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed525 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed526 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed527 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed520 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed521 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed523 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed525 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed526 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed527 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_5 : Row 120 5 5 := by
  refine rowCons (realize seed534 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed537 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed538 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed541 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed534 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed537 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed538 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_6 : Row 120 6 6 := by
  refine rowCons (realize seed547 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed552 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed553 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed554 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed547 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed552 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_7 : Row 120 7 7 := by
  refine rowCons (realize seed563 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed567 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed568 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed569 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed570 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed571 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed567 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_8 : Row 120 8 8 := by
  refine rowCons (realize seed579 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed583 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed584 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed585 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed586 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed579 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_9 : Row 120 9 9 := by
  refine rowCons (realize seed595 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed596 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed597 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed598 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed599 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed600 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed601 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed602 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed595 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed596 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed597 4 ⟨2,2,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_10 : Row 120 10 10 := by
  refine rowCons (realize seed609 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed611 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed612 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed613 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed614 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed615 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed616 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed609 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_11 : Row 120 11 11 := by
  refine rowCons (realize seed624 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed625 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed516 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed508 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed514 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed626 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed627 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed628 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed629 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_12 : Row 120 12 12 := by
  refine rowCons (realize seed520 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed529 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed522 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed635 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed524 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed636 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed637 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed638 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_13 : Row 120 13 13 := by
  refine rowCons (realize seed645 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed535 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed536 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed646 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed647 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed539 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed540 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_14 : Row 120 14 14 := by
  refine rowCons (realize seed547 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed548 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed549 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed550 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed551 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed653 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_15 : Row 120 15 15 := by
  refine rowCons (realize seed658 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed564 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed565 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed566 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed659 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_16 : Row 120 16 16 := by
  refine rowCons (realize seed579 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed580 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed581 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed582 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_17 : Row 120 17 17 := by
  refine rowCons (realize seed595 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed606 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed597 4 ⟨2,2,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_18 : Row 120 18 18 := by
  refine rowCons (realize seed609 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed610 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base120_19 : Row 120 19 19 := by
  refine rowCons (realize seed629 4 ⟨2,2,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri120 : Tri 120 3 := by
  refine triCons base120_3 ?_
  refine triCons base120_4 ?_
  refine triCons base120_5 ?_
  refine triCons base120_6 ?_
  refine triCons base120_7 ?_
  refine triCons base120_8 ?_
  refine triCons base120_9 ?_
  refine triCons base120_10 ?_
  refine triCons base120_11 ?_
  refine triCons base120_12 ?_
  refine triCons base120_13 ?_
  refine triCons base120_14 ?_
  refine triCons base120_15 ?_
  refine triCons base120_16 ?_
  refine triCons base120_17 ?_
  refine triCons base120_18 ?_
  refine triCons base120_19 ?_
  exact endTri (by decide)

end Ober
