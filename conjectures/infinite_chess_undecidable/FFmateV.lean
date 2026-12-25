import conjectures.infinite_chess_undecidable.FFmateV0
import conjectures.infinite_chess_undecidable.FFmateT

/-!
# The floor `F_mate`, windows and picture

Written by `code/floor/export.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

namespace Fmate

theorem views_ok : views.All fun v => Win g E v.x v.y v.ls := ⟨v0_ok, ⟨v1_ok, ⟨v3_ok, ⟨v7_ok, ⟨v15_ok, ⟨v31_ok, ⟨v63_ok, trivial, trivial⟩, trivial⟩, ⟨v47_ok, trivial, trivial⟩⟩, ⟨v23_ok, ⟨v39_ok, trivial, trivial⟩, ⟨v55_ok, trivial, trivial⟩⟩⟩, ⟨v11_ok, ⟨v19_ok, ⟨v35_ok, trivial, trivial⟩, ⟨v51_ok, trivial, trivial⟩⟩, ⟨v27_ok, ⟨v43_ok, trivial, trivial⟩, ⟨v59_ok, trivial, trivial⟩⟩⟩⟩, ⟨v5_ok, ⟨v9_ok, ⟨v17_ok, ⟨v33_ok, ⟨v65_ok, trivial, trivial⟩, trivial⟩, ⟨v49_ok, trivial, trivial⟩⟩, ⟨v25_ok, ⟨v41_ok, trivial, trivial⟩, ⟨v57_ok, trivial, trivial⟩⟩⟩, ⟨v13_ok, ⟨v21_ok, ⟨v37_ok, trivial, trivial⟩, ⟨v53_ok, trivial, trivial⟩⟩, ⟨v29_ok, ⟨v45_ok, trivial, trivial⟩, ⟨v61_ok, trivial, trivial⟩⟩⟩⟩⟩, ⟨v2_ok, ⟨v4_ok, ⟨v8_ok, ⟨v16_ok, ⟨v32_ok, ⟨v64_ok, trivial, trivial⟩, trivial⟩, ⟨v48_ok, trivial, trivial⟩⟩, ⟨v24_ok, ⟨v40_ok, trivial, trivial⟩, ⟨v56_ok, trivial, trivial⟩⟩⟩, ⟨v12_ok, ⟨v20_ok, ⟨v36_ok, trivial, trivial⟩, ⟨v52_ok, trivial, trivial⟩⟩, ⟨v28_ok, ⟨v44_ok, trivial, trivial⟩, ⟨v60_ok, trivial, trivial⟩⟩⟩⟩, ⟨v6_ok, ⟨v10_ok, ⟨v18_ok, ⟨v34_ok, trivial, trivial⟩, ⟨v50_ok, trivial, trivial⟩⟩, ⟨v26_ok, ⟨v42_ok, trivial, trivial⟩, ⟨v58_ok, trivial, trivial⟩⟩⟩, ⟨v14_ok, ⟨v22_ok, ⟨v38_ok, trivial, trivial⟩, ⟨v54_ok, trivial, trivial⟩⟩, ⟨v30_ok, ⟨v46_ok, trivial, trivial⟩, ⟨v62_ok, trivial, trivial⟩⟩⟩⟩⟩⟩

theorem ins_ok : ∀ p ∈ kit.ins C, ∃ i e, kit.tab.get i = some e ∧ p.le e.p = true := by
  intro p hp
  have h : kit.ins C = [⟨(343, 32), [], .home, .home, .at false 1 .a⟩, ⟨(439, 32), [], .home, .home, .at false 1 .r⟩, ⟨(106, 116), [], .home, .home, .at false 0 .s⟩, ⟨(371, 116), [], .home, .home, .at false 0 .b⟩] := rfl
  rw [h] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨0, e0, rfl, by decide +kernel⟩
  · exact ⟨2, e2, rfl, by decide +kernel⟩
  · exact ⟨3, e3, rfl, by decide +kernel⟩
  · exact ⟨1, e1, rfl, by decide +kernel⟩
theorem sights_ok : sights.All fun v => Win g E v.x v.y v.ls := ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩, trivial⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩, trivial⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩⟩⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩, trivial⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, trivial, trivial⟩⟩⟩⟩

def km : WP := ⟨(106, 84), [], .home, .home⟩

theorem mate_ok : sights.get 17 = some u17 ∧ both g E rows u17 km km = true ∧
    kmate u17.ls.raw (km.st g E u17.x u17.y u17.ls) 433 498 = true := ⟨rfl, by decide +kernel, by decide +kernel⟩

theorem tame0 : tameP g E rowT rows 32 offs0 = true := by decide +kernel

theorem tame1 : tameP g E rowT rows 80 offs1 = true := by decide +kernel

theorem pic_ok : UOk g E 88 rows kit.zr := picF_spec (T := rowT) (H := offs) (by decide +kernel)
  (tameP_app 48 rfl tame0 (tame1))

theorem E_ok : E = be (some false) ++ ((ab (some false) ++ core ++ be (some false)) ++ ab (some false)) := by decide +kernel

end Fmate

end InfiniteChess.Tab
