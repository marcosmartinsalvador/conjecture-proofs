import conjectures.infinite_chess_undecidable.FFlastV0
import conjectures.infinite_chess_undecidable.FFlastT

/-!
# The floor `F_last`, windows and picture

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Flast

theorem views_ok : views.All fun v => Win g E v.x v.y v.ls := ⟨v0_ok, ⟨v1_ok, ⟨v3_ok, ⟨v7_ok, ⟨v15_ok, ⟨v31_ok, ⟨v63_ok, ⟨v127_ok, trivial, trivial⟩, trivial⟩, ⟨v95_ok, trivial, trivial⟩⟩, ⟨v47_ok, ⟨v79_ok, trivial, trivial⟩, ⟨v111_ok, trivial, trivial⟩⟩⟩, ⟨v23_ok, ⟨v39_ok, ⟨v71_ok, ⟨v135_ok, trivial, trivial⟩, trivial⟩, ⟨v103_ok, trivial, trivial⟩⟩, ⟨v55_ok, ⟨v87_ok, trivial, trivial⟩, ⟨v119_ok, trivial, trivial⟩⟩⟩⟩, ⟨v11_ok, ⟨v19_ok, ⟨v35_ok, ⟨v67_ok, ⟨v131_ok, trivial, trivial⟩, trivial⟩, ⟨v99_ok, trivial, trivial⟩⟩, ⟨v51_ok, ⟨v83_ok, trivial, trivial⟩, ⟨v115_ok, trivial, trivial⟩⟩⟩, ⟨v27_ok, ⟨v43_ok, ⟨v75_ok, ⟨v139_ok, trivial, trivial⟩, trivial⟩, ⟨v107_ok, trivial, trivial⟩⟩, ⟨v59_ok, ⟨v91_ok, trivial, trivial⟩, ⟨v123_ok, trivial, trivial⟩⟩⟩⟩⟩, ⟨v5_ok, ⟨v9_ok, ⟨v17_ok, ⟨v33_ok, ⟨v65_ok, ⟨v129_ok, trivial, trivial⟩, trivial⟩, ⟨v97_ok, trivial, trivial⟩⟩, ⟨v49_ok, ⟨v81_ok, trivial, trivial⟩, ⟨v113_ok, trivial, trivial⟩⟩⟩, ⟨v25_ok, ⟨v41_ok, ⟨v73_ok, ⟨v137_ok, trivial, trivial⟩, trivial⟩, ⟨v105_ok, trivial, trivial⟩⟩, ⟨v57_ok, ⟨v89_ok, trivial, trivial⟩, ⟨v121_ok, trivial, trivial⟩⟩⟩⟩, ⟨v13_ok, ⟨v21_ok, ⟨v37_ok, ⟨v69_ok, ⟨v133_ok, trivial, trivial⟩, trivial⟩, ⟨v101_ok, trivial, trivial⟩⟩, ⟨v53_ok, ⟨v85_ok, trivial, trivial⟩, ⟨v117_ok, trivial, trivial⟩⟩⟩, ⟨v29_ok, ⟨v45_ok, ⟨v77_ok, ⟨v141_ok, trivial, trivial⟩, trivial⟩, ⟨v109_ok, trivial, trivial⟩⟩, ⟨v61_ok, ⟨v93_ok, trivial, trivial⟩, ⟨v125_ok, trivial, trivial⟩⟩⟩⟩⟩⟩, ⟨v2_ok, ⟨v4_ok, ⟨v8_ok, ⟨v16_ok, ⟨v32_ok, ⟨v64_ok, ⟨v128_ok, trivial, trivial⟩, trivial⟩, ⟨v96_ok, trivial, trivial⟩⟩, ⟨v48_ok, ⟨v80_ok, trivial, trivial⟩, ⟨v112_ok, trivial, trivial⟩⟩⟩, ⟨v24_ok, ⟨v40_ok, ⟨v72_ok, ⟨v136_ok, trivial, trivial⟩, trivial⟩, ⟨v104_ok, trivial, trivial⟩⟩, ⟨v56_ok, ⟨v88_ok, trivial, trivial⟩, ⟨v120_ok, trivial, trivial⟩⟩⟩⟩, ⟨v12_ok, ⟨v20_ok, ⟨v36_ok, ⟨v68_ok, ⟨v132_ok, trivial, trivial⟩, trivial⟩, ⟨v100_ok, trivial, trivial⟩⟩, ⟨v52_ok, ⟨v84_ok, trivial, trivial⟩, ⟨v116_ok, trivial, trivial⟩⟩⟩, ⟨v28_ok, ⟨v44_ok, ⟨v76_ok, ⟨v140_ok, trivial, trivial⟩, trivial⟩, ⟨v108_ok, trivial, trivial⟩⟩, ⟨v60_ok, ⟨v92_ok, trivial, trivial⟩, ⟨v124_ok, trivial, trivial⟩⟩⟩⟩⟩, ⟨v6_ok, ⟨v10_ok, ⟨v18_ok, ⟨v34_ok, ⟨v66_ok, ⟨v130_ok, trivial, trivial⟩, trivial⟩, ⟨v98_ok, trivial, trivial⟩⟩, ⟨v50_ok, ⟨v82_ok, trivial, trivial⟩, ⟨v114_ok, trivial, trivial⟩⟩⟩, ⟨v26_ok, ⟨v42_ok, ⟨v74_ok, ⟨v138_ok, trivial, trivial⟩, trivial⟩, ⟨v106_ok, trivial, trivial⟩⟩, ⟨v58_ok, ⟨v90_ok, trivial, trivial⟩, ⟨v122_ok, trivial, trivial⟩⟩⟩⟩, ⟨v14_ok, ⟨v22_ok, ⟨v38_ok, ⟨v70_ok, ⟨v134_ok, trivial, trivial⟩, trivial⟩, ⟨v102_ok, trivial, trivial⟩⟩, ⟨v54_ok, ⟨v86_ok, trivial, trivial⟩, ⟨v118_ok, trivial, trivial⟩⟩⟩, ⟨v30_ok, ⟨v46_ok, ⟨v78_ok, ⟨v142_ok, trivial, trivial⟩, trivial⟩, ⟨v110_ok, trivial, trivial⟩⟩, ⟨v62_ok, ⟨v94_ok, trivial, trivial⟩, ⟨v126_ok, trivial, trivial⟩⟩⟩⟩⟩⟩⟩

theorem ins_ok : ∀ p ∈ kit.ins C, ∃ i e, kit.tab.get i = some e ∧ p.le e.p = true := by
  intro p hp
  have h : kit.ins C = [⟨(106, 92), [], .home, .home, .at false 0 .s⟩, ⟨(371, 92), [], .home, .home, .at false 0 .b⟩] := rfl
  rw [h] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨0, e0, rfl, by decide +kernel⟩
  · exact ⟨1, e1, rfl, by decide +kernel⟩
theorem sights_ok : sights.All fun v => Win g E v.x v.y v.ls := ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩, trivial⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩, trivial⟩⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩, trivial⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩, trivial⟩⟩⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩, trivial⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩, trivial⟩⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩, trivial⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩⟩⟩⟩

theorem tame0 : tameP g E rowT rows 32 offs0 = true := by decide +kernel

theorem tame1 : tameP g E rowT rows 80 offs1 = true := by decide +kernel

theorem pic_ok : UOk g E 64 rows kit.zr := picF_spec (T := rowT) (H := offs) (by decide +kernel)
  (tameP_app 48 rfl tame0 (tame1))

theorem E_ok : E = be none ++ ((core ++ be (some false)) ++ ab (some false)) := by decide +kernel

end Flast

end InfiniteChess.Tab
