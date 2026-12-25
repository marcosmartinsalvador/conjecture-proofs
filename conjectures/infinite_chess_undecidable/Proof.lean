import conjectures.infinite_chess_undecidable.Join
import conjectures.infinite_chess_undecidable.Fmid
import conjectures.infinite_chess_undecidable.FTym
import conjectures.infinite_chess_undecidable.FTxp
import conjectures.infinite_chess_undecidable.FTyz
import conjectures.infinite_chess_undecidable.FTloopS
import conjectures.infinite_chess_undecidable.FTloopE
import conjectures.infinite_chess_undecidable.FTlast
import conjectures.infinite_chess_undecidable.FFxm
import conjectures.infinite_chess_undecidable.FFyp
import conjectures.infinite_chess_undecidable.FFxz
import conjectures.infinite_chess_undecidable.FFmate
import conjectures.infinite_chess_undecidable.FFloopS
import conjectures.infinite_chess_undecidable.FFloopE
import conjectures.infinite_chess_undecidable.FFblockS
import conjectures.infinite_chess_undecidable.FFblockE
import conjectures.infinite_chess_undecidable.FFlast

/-!
# No algorithm tells whether White can force mate on an endless board

The 16 floors of the tower are put together. Written by `code/floor/whole.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

def kits : UK → Kit
  | .mid => mid.kit
  | .slab true .ym => Tym.kit
  | .slab true .xp => Txp.kit
  | .slab true .yz => Tyz.kit
  | .slab true .loopS => TloopS.kit
  | .slab true .loopE => TloopE.kit
  | .slab true .last => Tlast.kit
  | .slab false .xm => Fxm.kit
  | .slab false .yp => Fyp.kit
  | .slab false .xz => Fxz.kit
  | .slab false .mate => Fmate.kit
  | .slab false .loopS => FloopS.kit
  | .slab false .loopE => FloopE.kit
  | .slab false .blockS => FblockS.kit
  | .slab false .blockE => FblockE.kit
  | .slab false .last => Flast.kit
  | _ => mid.kit

def cores : UK → List ℕ
  | .mid => mid.core
  | .slab true .ym => Tym.core
  | .slab true .xp => Txp.core
  | .slab true .yz => Tyz.core
  | .slab true .loopS => TloopS.core
  | .slab true .loopE => TloopE.core
  | .slab true .last => Tlast.core
  | .slab false .xm => Fxm.core
  | .slab false .yp => Fyp.core
  | .slab false .xz => Fxz.core
  | .slab false .mate => Fmate.core
  | .slab false .loopS => FloopS.core
  | .slab false .loopE => FloopE.core
  | .slab false .blockS => FblockS.core
  | .slab false .blockE => FblockE.core
  | .slab false .last => Flast.core
  | _ => mid.core

def rowss : UK → List (Bool × ℕ × ℕ)
  | .mid => mid.rows
  | .slab true .ym => Tym.rows
  | .slab true .xp => Txp.rows
  | .slab true .yz => Tyz.rows
  | .slab true .loopS => TloopS.rows
  | .slab true .loopE => TloopE.rows
  | .slab true .last => Tlast.rows
  | .slab false .xm => Fxm.rows
  | .slab false .yp => Fyp.rows
  | .slab false .xz => Fxz.rows
  | .slab false .mate => Fmate.rows
  | .slab false .loopS => FloopS.rows
  | .slab false .loopE => FloopE.rows
  | .slab false .blockS => FblockS.rows
  | .slab false .blockE => FblockE.rows
  | .slab false .last => Flast.rows
  | _ => mid.rows

def B : Blue := ⟨C, ⟨gt, ⟨(218, 142), [], .home, .home⟩⟩, kits, cores, be, ab, rowss⟩

theorem mid_good : B.UGood (.mid) := by
  refine Blue.ugood mid.kit (co := mid.core) (R := mid.rows) (S := mid.sights) (lo := (ab (some false))) (hi := (be (some true))) rfl rfl rfl rfl rfl rfl
    (mid.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) mid.pic_ok mid.views_ok
    mid.tab_ok mid.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get mid.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.meet, none, .at true 0 .s), (.meet, none, .at false 0 .s), (.at true 0 .r, none, .meet), (.at false 0 .r, none, .meet)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, mid.way2⟩
    · exact ⟨_, mid.way3⟩
    · exact ⟨_, mid.way1⟩
    · exact ⟨_, mid.way0⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem Tym_good : B.UGood (.slab true .ym) := by
  refine Blue.ugood Tym.kit (co := Tym.core) (R := Tym.rows) (S := Tym.sights) (lo := (ab (some true))) (hi := (be (some true))) rfl rfl rfl rfl rfl rfl
    (Tym.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) Tym.pic_ok Tym.views_ok
    Tym.tab_ok Tym.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get Tym.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at true 0 .s, some .ym, .at true 1 .s), (.at true 1 .a, none, .at true 0 .a), (.at true 0 .b, none, .at true 1 .b), (.at true 1 .r, none, .at true 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, Tym.way2⟩
    · exact ⟨_, Tym.way0⟩
    · exact absurd hd (by decide)
    · exact ⟨_, Tym.way1⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem Txp_good : B.UGood (.slab true .xp) := by
  refine Blue.ugood Txp.kit (co := Txp.core) (R := Txp.rows) (S := Txp.sights) (lo := (ab (some true))) (hi := (be (some true))) rfl rfl rfl rfl rfl rfl
    (Txp.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) Txp.pic_ok Txp.views_ok
    Txp.tab_ok Txp.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get Txp.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at true 0 .s, some .xp, .at true 1 .s), (.at true 1 .a, none, .at true 0 .a), (.at true 0 .b, none, .at true 1 .b), (.at true 1 .r, none, .at true 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, Txp.way2⟩
    · exact ⟨_, Txp.way0⟩
    · exact absurd hd (by decide)
    · exact ⟨_, Txp.way1⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem Tyz_good : B.UGood (.slab true .yz) := by
  refine Blue.ugood Tyz.kit (co := Tyz.core) (R := Tyz.rows) (S := Tyz.sights) (lo := (ab (some true))) (hi := (be (some true))) rfl rfl rfl rfl rfl rfl
    (Tyz.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) Tyz.pic_ok Tyz.views_ok
    Tyz.tab_ok Tyz.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get Tyz.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at true 0 .s, some .yz, .at true 1 .s), (.at true 1 .a, none, .at true 0 .a), (.at true 0 .b, none, .at true 1 .b), (.at true 1 .r, none, .at true 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, Tyz.way2⟩
    · exact ⟨_, Tyz.way0⟩
    · exact absurd hd (by decide)
    · exact ⟨_, Tyz.way1⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem TloopS_good : B.UGood (.slab true .loopS) := by
  refine Blue.ugood TloopS.kit (co := TloopS.core) (R := TloopS.rows) (S := TloopS.sights) (lo := (ab (some true))) (hi := (be (some true))) rfl rfl rfl rfl rfl rfl
    (TloopS.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) TloopS.pic_ok TloopS.views_ok
    TloopS.tab_ok TloopS.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get TloopS.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at true 0 .s, none, .at true 1 .s), (.at true 1 .a, none, .at true 1 .s), (.at true 0 .b, none, .at true 1 .b), (.at true 1 .r, none, .at true 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, TloopS.way1⟩
    · exact ⟨_, TloopS.way2⟩
    · exact absurd hd (by decide)
    · exact ⟨_, TloopS.way0⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem TloopE_good : B.UGood (.slab true .loopE) := by
  refine Blue.ugood TloopE.kit (co := TloopE.core) (R := TloopE.rows) (S := TloopE.sights) (lo := (ab (some true))) (hi := (be (some true))) rfl rfl rfl rfl rfl rfl
    (TloopE.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) TloopE.pic_ok TloopE.views_ok
    TloopE.tab_ok TloopE.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get TloopE.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at true 0 .s, none, .at true 1 .s), (.at true 0 .s, none, .at true 0 .a), (.at true 0 .b, none, .at true 1 .b), (.at true 1 .r, none, .at true 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, TloopE.way1⟩
    · exact ⟨_, TloopE.way2⟩
    · exact absurd hd (by decide)
    · exact ⟨_, TloopE.way0⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem Tlast_good : B.UGood (.slab true .last) := by
  refine Blue.ugood Tlast.kit (co := Tlast.core) (R := Tlast.rows) (S := Tlast.sights) (lo := (ab (some true))) (hi := []) rfl rfl rfl rfl rfl rfl
    (Tlast.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) Tlast.pic_ok Tlast.views_ok
    Tlast.tab_ok Tlast.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get Tlast.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at true 1 .a, none, .at true 0 .a), (.at true 0 .b, none, .at true 1 .b), (.at true 0 .s, none, .at true 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact ⟨_, Tlast.way0⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem Fxm_good : B.UGood (.slab false .xm) := by
  refine Blue.ugood Fxm.kit (co := Fxm.core) (R := Fxm.rows) (S := Fxm.sights) (lo := (ab (some false))) (hi := (be (some false))) rfl rfl rfl rfl rfl rfl
    (Fxm.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) Fxm.pic_ok Fxm.views_ok
    Fxm.tab_ok Fxm.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get Fxm.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at false 0 .s, some .xm, .at false 1 .s), (.at false 1 .a, none, .at false 0 .a), (.at false 0 .b, none, .at false 1 .b), (.at false 1 .r, none, .at false 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, Fxm.way3⟩
    · exact ⟨_, Fxm.way1⟩
    · exact ⟨_, Fxm.way0⟩
    · exact ⟨_, Fxm.way2⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem Fyp_good : B.UGood (.slab false .yp) := by
  refine Blue.ugood Fyp.kit (co := Fyp.core) (R := Fyp.rows) (S := Fyp.sights) (lo := (ab (some false))) (hi := (be (some false))) rfl rfl rfl rfl rfl rfl
    (Fyp.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) Fyp.pic_ok Fyp.views_ok
    Fyp.tab_ok Fyp.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get Fyp.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at false 0 .s, some .yp, .at false 1 .s), (.at false 1 .a, none, .at false 0 .a), (.at false 0 .b, none, .at false 1 .b), (.at false 1 .r, none, .at false 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, Fyp.way3⟩
    · exact ⟨_, Fyp.way1⟩
    · exact ⟨_, Fyp.way0⟩
    · exact ⟨_, Fyp.way2⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem Fxz_good : B.UGood (.slab false .xz) := by
  refine Blue.ugood Fxz.kit (co := Fxz.core) (R := Fxz.rows) (S := Fxz.sights) (lo := (ab (some false))) (hi := (be (some false))) rfl rfl rfl rfl rfl rfl
    (Fxz.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) Fxz.pic_ok Fxz.views_ok
    Fxz.tab_ok Fxz.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get Fxz.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at false 0 .s, some .xz, .at false 1 .s), (.at false 1 .a, none, .at false 0 .a), (.at false 0 .b, none, .at false 1 .b), (.at false 1 .r, none, .at false 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, Fxz.way3⟩
    · exact ⟨_, Fxz.way1⟩
    · exact ⟨_, Fxz.way0⟩
    · exact ⟨_, Fxz.way2⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem Fmate_good : B.UGood (.slab false .mate) := by
  refine Blue.ugood Fmate.kit (co := Fmate.core) (R := Fmate.rows) (S := Fmate.sights) (lo := (ab (some false))) (hi := (be (some false))) rfl rfl rfl rfl rfl rfl
    (Fmate.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) Fmate.pic_ok Fmate.views_ok
    Fmate.tab_ok Fmate.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get Fmate.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at false 1 .a, none, .at false 0 .a), (.at false 0 .b, none, .at false 1 .b), (.at false 1 .r, none, .at false 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨_, Fmate.way0⟩
    · exact ⟨_, Fmate.way1⟩
    · exact ⟨_, Fmate.way2⟩
  · intro up h
    cases up
    · exact ⟨_, Fmate.km, 17, Fmate.u17, 433, 498, Fmate.way3, Fmate.mate_ok⟩
    · exact absurd h (by decide)

theorem FloopS_good : B.UGood (.slab false .loopS) := by
  refine Blue.ugood FloopS.kit (co := FloopS.core) (R := FloopS.rows) (S := FloopS.sights) (lo := (ab (some false))) (hi := (be (some false))) rfl rfl rfl rfl rfl rfl
    (FloopS.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) FloopS.pic_ok FloopS.views_ok
    FloopS.tab_ok FloopS.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get FloopS.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at false 0 .s, none, .at false 1 .s), (.at false 1 .a, none, .at false 1 .s), (.at false 0 .b, none, .at false 1 .b), (.at false 1 .r, none, .at false 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, FloopS.way2⟩
    · exact ⟨_, FloopS.way3⟩
    · exact ⟨_, FloopS.way1⟩
    · exact ⟨_, FloopS.way0⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem FloopE_good : B.UGood (.slab false .loopE) := by
  refine Blue.ugood FloopE.kit (co := FloopE.core) (R := FloopE.rows) (S := FloopE.sights) (lo := (ab (some false))) (hi := (be (some false))) rfl rfl rfl rfl rfl rfl
    (FloopE.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) FloopE.pic_ok FloopE.views_ok
    FloopE.tab_ok FloopE.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get FloopE.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at false 0 .s, none, .at false 1 .s), (.at false 0 .s, none, .at false 0 .a), (.at false 0 .b, none, .at false 1 .b), (.at false 1 .r, none, .at false 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, FloopE.way3⟩
    · exact ⟨_, FloopE.way2⟩
    · exact ⟨_, FloopE.way0⟩
    · exact ⟨_, FloopE.way1⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem FblockS_good : B.UGood (.slab false .blockS) := by
  refine Blue.ugood FblockS.kit (co := FblockS.core) (R := FblockS.rows) (S := FblockS.sights) (lo := (ab (some false))) (hi := (be (some false))) rfl rfl rfl rfl rfl rfl
    (FblockS.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) FblockS.pic_ok FblockS.views_ok
    FblockS.tab_ok FblockS.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get FblockS.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at false 0 .s, none, .at false 1 .s), (.at false 1 .a, none, .at false 0 .a), (.at false 0 .s, none, .at false 1 .b), (.at false 1 .r, none, .at false 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, FblockS.way2⟩
    · exact absurd hd (by decide)
    · exact ⟨_, FblockS.way1⟩
    · exact ⟨_, FblockS.way0⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem FblockE_good : B.UGood (.slab false .blockE) := by
  refine Blue.ugood FblockE.kit (co := FblockE.core) (R := FblockE.rows) (S := FblockE.sights) (lo := (ab (some false))) (hi := (be (some false))) rfl rfl rfl rfl rfl rfl
    (FblockE.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) FblockE.pic_ok FblockE.views_ok
    FblockE.tab_ok FblockE.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get FblockE.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at false 0 .s, none, .at false 1 .s), (.at false 1 .a, none, .at false 0 .a), (.at false 0 .b, none, .at false 1 .s), (.at false 1 .r, none, .at false 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨_, FblockE.way1⟩
    · exact absurd hd (by decide)
    · exact ⟨_, FblockE.way2⟩
    · exact ⟨_, FblockE.way0⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem Flast_good : B.UGood (.slab false .last) := by
  refine Blue.ugood Flast.kit (co := Flast.core) (R := Flast.rows) (S := Flast.sights) (lo := []) (hi := (be (some false))) rfl rfl rfl rfl rfl rfl
    (Flast.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) Flast.pic_ok Flast.views_ok
    Flast.tab_ok Flast.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get Flast.sights_ok h, ?_, ?_⟩
  · intro e he hd
    have he : e ∈ ([(.at false 1 .a, none, .at false 0 .a), (.at false 0 .b, none, .at false 1 .b), (.at false 0 .s, none, .at false 0 .r)] : List (Lab × Option Slab × Lab)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact ⟨_, Flast.way0⟩
  · intro up h
    exact absurd h (by cases up <;> decide)

theorem good : B.Good where
  ctx := C_ok
  st := by decide
  tm := by decide
  c := rfl
  be := by intro a; rcases a with _ | _ | _ <;> rfl
  ab := by intro a; rcases a with _ | _ | _ <;> rfl
  ends := by decide +kernel
  unit := by
    intro u hu
    have hu : u ∈ ([.mid, .slab true .ym, .slab true .xp, .slab true .yz, .slab true .loopS, .slab true .loopE, .slab true .last, .slab false .xm, .slab false .yp, .slab false .xz, .slab false .mate, .slab false .loopS, .slab false .loopE, .slab false .blockS, .slab false .blockE, .slab false .last] : List UK) := hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mid_good
    · exact Tym_good
    · exact Txp_good
    · exact Tyz_good
    · exact TloopS_good
    · exact TloopE_good
    · exact Tlast_good
    · exact Fxm_good
    · exact Fyp_good
    · exact Fxz_good
    · exact Fmate_good
    · exact FloopS_good
    · exact FloopE_good
    · exact FblockS_good
    · exact FblockE_good
    · exact Flast_good
  home := ⟨rfl, rfl⟩
  start := ⟨402, mid.e402, rfl, rfl⟩
  quiet := ⟨371, mid.v371, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

end InfiniteChess.Tab

theorem result : Claim := InfiniteChess.Tab.good.claim
