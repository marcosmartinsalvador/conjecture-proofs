import conjectures.meir_moser_squares.Statement
import conjectures.meir_moser_squares.Join
import conjectures.meir_moser_squares.TabOk
import conjectures.meir_moser_squares.Begin
import conjectures.meir_moser_squares.P0
import conjectures.meir_moser_squares.P1
import conjectures.meir_moser_squares.P2
import conjectures.meir_moser_squares.P3
import conjectures.meir_moser_squares.P4
import conjectures.meir_moser_squares.P5
import conjectures.meir_moser_squares.P6
import conjectures.meir_moser_squares.P7
import conjectures.meir_moser_squares.P8
import conjectures.meir_moser_squares.P9
import conjectures.meir_moser_squares.P10
import conjectures.meir_moser_squares.P11
import conjectures.meir_moser_squares.P12
import conjectures.meir_moser_squares.P13
import conjectures.meir_moser_squares.P14
import conjectures.meir_moser_squares.P15
import conjectures.meir_moser_squares.P16
import conjectures.meir_moser_squares.P17
import conjectures.meir_moser_squares.P18
import conjectures.meir_moser_squares.P19
import conjectures.meir_moser_squares.P20
import conjectures.meir_moser_squares.P21
import conjectures.meir_moser_squares.P22
import conjectures.meir_moser_squares.P23
import conjectures.meir_moser_squares.P24
import conjectures.meir_moser_squares.P25
import conjectures.meir_moser_squares.P26
import conjectures.meir_moser_squares.P27
import conjectures.meir_moser_squares.P28
import conjectures.meir_moser_squares.P29
import conjectures.meir_moser_squares.P30
import conjectures.meir_moser_squares.P31
import conjectures.meir_moser_squares.P32
import conjectures.meir_moser_squares.P33
import conjectures.meir_moser_squares.P34
import conjectures.meir_moser_squares.P35
import conjectures.meir_moser_squares.P36
import conjectures.meir_moser_squares.P37
import conjectures.meir_moser_squares.P38
import conjectures.meir_moser_squares.P39
import conjectures.meir_moser_squares.P40
import conjectures.meir_moser_squares.P41
import conjectures.meir_moser_squares.P42
import conjectures.meir_moser_squares.P43
import conjectures.meir_moser_squares.P44
import conjectures.meir_moser_squares.P45
import conjectures.meir_moser_squares.P46
import conjectures.meir_moser_squares.P47
import conjectures.meir_moser_squares.P48
import conjectures.meir_moser_squares.P49
import conjectures.meir_moser_squares.P50
import conjectures.meir_moser_squares.P51
import conjectures.meir_moser_squares.P52
import conjectures.meir_moser_squares.P53
import conjectures.meir_moser_squares.P54
import conjectures.meir_moser_squares.P55
import conjectures.meir_moser_squares.P56
import conjectures.meir_moser_squares.P57
import conjectures.meir_moser_squares.P58
import conjectures.meir_moser_squares.P59
import conjectures.meir_moser_squares.P60
import conjectures.meir_moser_squares.P61
import conjectures.meir_moser_squares.P62
import conjectures.meir_moser_squares.P63
import conjectures.meir_moser_squares.P64
import conjectures.meir_moser_squares.P65
import conjectures.meir_moser_squares.P66
import conjectures.meir_moser_squares.P67
import conjectures.meir_moser_squares.P68
import conjectures.meir_moser_squares.P69
import conjectures.meir_moser_squares.P70
import conjectures.meir_moser_squares.P71
import conjectures.meir_moser_squares.P72
import conjectures.meir_moser_squares.P73
import conjectures.meir_moser_squares.P74
import conjectures.meir_moser_squares.P75
import conjectures.meir_moser_squares.P76
import conjectures.meir_moser_squares.P77
import conjectures.meir_moser_squares.P78
import conjectures.meir_moser_squares.P79
import conjectures.meir_moser_squares.P80
import conjectures.meir_moser_squares.P81
import conjectures.meir_moser_squares.P82
import conjectures.meir_moser_squares.P83
import conjectures.meir_moser_squares.P84
import conjectures.meir_moser_squares.P85
import conjectures.meir_moser_squares.P86
import conjectures.meir_moser_squares.P87
import conjectures.meir_moser_squares.P88
import conjectures.meir_moser_squares.P89
import conjectures.meir_moser_squares.P90
import conjectures.meir_moser_squares.P91
import conjectures.meir_moser_squares.P92
import conjectures.meir_moser_squares.P93
import conjectures.meir_moser_squares.P94
import conjectures.meir_moser_squares.P95
import conjectures.meir_moser_squares.P96
import conjectures.meir_moser_squares.P97
import conjectures.meir_moser_squares.P98
import conjectures.meir_moser_squares.P99
import conjectures.meir_moser_squares.P100
import conjectures.meir_moser_squares.P101

/-!
**The proof of the claim.** The rectangle has the width `x = 8089517809914715 / 9007199254740992`.

* The squares `2, ..., 1999` stand by `seedOk` (`Begin.lean`), checked with exact fractions.
* The squares `2000, ..., 2^33 - 1` are placed by a tape of about two million steps, cut into 102 parts (`P0.lean`, ...); each part is checked by the kernel.
* All later squares follow by a theorem (`Extend.lean`).
-/

namespace MeirMoser.Check

set_option maxRecDepth 1000000 in
theorem last_ok : last c102 1024 = true := by decide +kernel

theorem claim_ok : Claim := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  set y : ℝ := (Real.pi ^ 2 / 6 - 1) / ((8089517809914715 : ℕ) / (9007199254740992 : ℕ) : ℝ) with hy
  have e1 : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 := by gcongr
  have e2 : Real.pi ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by gcongr
  have hx0 : (0 : ℝ) < (8089517809914715 : ℕ) / (9007199254740992 : ℕ) := by norm_num
  have hyx : y * ((8089517809914715 : ℕ) / (9007199254740992 : ℕ) : ℝ) = Real.pi ^ 2 / 6 - 1 := div_mul_cancel₀ _ hx0.ne'
  have hU : (U : ℝ) = 2 ^ 96 := by norm_num [U]
  have hlo : ((56893419390735403017350960352 : ℕ) : ℝ) ≤ U * y := by
    rw [hy, hU, ← mul_div_assoc, le_div_iff₀ hx0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right (div_le_div_of_nonneg_right e1.le (by norm_num : (0 : ℝ) ≤ 6)) 1) (by positivity))
    norm_num
  have hhi : (U : ℝ) * y ≤ ((56893419390735403018274754776 : ℕ) : ℝ) := by
    rw [hy, hU, ← mul_div_assoc, div_le_iff₀ hx0]
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (div_le_div_of_nonneg_right e2.le (by norm_num : (0 : ℝ) ≤ 6)) 1) (by positivity)) ?_
    norm_num
  have hy0 : 0 < y := div_pos (by linarith) hx0
  obtain ⟨W, H, S, a1, a2, a3, a4, a5, hm⟩ := seed_sound hlo hhi hy0.le eqS_sound (fun c => unB_eq b0 c Stk.nil) seedOk
  have m0 := Mid.first tab (unC c0) a1 a2 a3 a4 a5
  have m1 := part_sound tab_ok m0 p0
  have m2 := part_sound tab_ok m1 p1
  have m3 := part_sound tab_ok m2 p2
  have m4 := part_sound tab_ok m3 p3
  have m5 := part_sound tab_ok m4 p4
  have m6 := part_sound tab_ok m5 p5
  have m7 := part_sound tab_ok m6 p6
  have m8 := part_sound tab_ok m7 p7
  have m9 := part_sound tab_ok m8 p8
  have m10 := part_sound tab_ok m9 p9
  have m11 := part_sound tab_ok m10 p10
  have m12 := part_sound tab_ok m11 p11
  have m13 := part_sound tab_ok m12 p12
  have m14 := part_sound tab_ok m13 p13
  have m15 := part_sound tab_ok m14 p14
  have m16 := part_sound tab_ok m15 p15
  have m17 := part_sound tab_ok m16 p16
  have m18 := part_sound tab_ok m17 p17
  have m19 := part_sound tab_ok m18 p18
  have m20 := part_sound tab_ok m19 p19
  have m21 := part_sound tab_ok m20 p20
  have m22 := part_sound tab_ok m21 p21
  have m23 := part_sound tab_ok m22 p22
  have m24 := part_sound tab_ok m23 p23
  have m25 := part_sound tab_ok m24 p24
  have m26 := part_sound tab_ok m25 p25
  have m27 := part_sound tab_ok m26 p26
  have m28 := part_sound tab_ok m27 p27
  have m29 := part_sound tab_ok m28 p28
  have m30 := part_sound tab_ok m29 p29
  have m31 := part_sound tab_ok m30 p30
  have m32 := part_sound tab_ok m31 p31
  have m33 := part_sound tab_ok m32 p32
  have m34 := part_sound tab_ok m33 p33
  have m35 := part_sound tab_ok m34 p34
  have m36 := part_sound tab_ok m35 p35
  have m37 := part_sound tab_ok m36 p36
  have m38 := part_sound tab_ok m37 p37
  have m39 := part_sound tab_ok m38 p38
  have m40 := part_sound tab_ok m39 p39
  have m41 := part_sound tab_ok m40 p40
  have m42 := part_sound tab_ok m41 p41
  have m43 := part_sound tab_ok m42 p42
  have m44 := part_sound tab_ok m43 p43
  have m45 := part_sound tab_ok m44 p44
  have m46 := part_sound tab_ok m45 p45
  have m47 := part_sound tab_ok m46 p46
  have m48 := part_sound tab_ok m47 p47
  have m49 := part_sound tab_ok m48 p48
  have m50 := part_sound tab_ok m49 p49
  have m51 := part_sound tab_ok m50 p50
  have m52 := part_sound tab_ok m51 p51
  have m53 := part_sound tab_ok m52 p52
  have m54 := part_sound tab_ok m53 p53
  have m55 := part_sound tab_ok m54 p54
  have m56 := part_sound tab_ok m55 p55
  have m57 := part_sound tab_ok m56 p56
  have m58 := part_sound tab_ok m57 p57
  have m59 := part_sound tab_ok m58 p58
  have m60 := part_sound tab_ok m59 p59
  have m61 := part_sound tab_ok m60 p60
  have m62 := part_sound tab_ok m61 p61
  have m63 := part_sound tab_ok m62 p62
  have m64 := part_sound tab_ok m63 p63
  have m65 := part_sound tab_ok m64 p64
  have m66 := part_sound tab_ok m65 p65
  have m67 := part_sound tab_ok m66 p66
  have m68 := part_sound tab_ok m67 p67
  have m69 := part_sound tab_ok m68 p68
  have m70 := part_sound tab_ok m69 p69
  have m71 := part_sound tab_ok m70 p70
  have m72 := part_sound tab_ok m71 p71
  have m73 := part_sound tab_ok m72 p72
  have m74 := part_sound tab_ok m73 p73
  have m75 := part_sound tab_ok m74 p74
  have m76 := part_sound tab_ok m75 p75
  have m77 := part_sound tab_ok m76 p76
  have m78 := part_sound tab_ok m77 p77
  have m79 := part_sound tab_ok m78 p78
  have m80 := part_sound tab_ok m79 p79
  have m81 := part_sound tab_ok m80 p80
  have m82 := part_sound tab_ok m81 p81
  have m83 := part_sound tab_ok m82 p82
  have m84 := part_sound tab_ok m83 p83
  have m85 := part_sound tab_ok m84 p84
  have m86 := part_sound tab_ok m85 p85
  have m87 := part_sound tab_ok m86 p86
  have m88 := part_sound tab_ok m87 p87
  have m89 := part_sound tab_ok m88 p88
  have m90 := part_sound tab_ok m89 p89
  have m91 := part_sound tab_ok m90 p90
  have m92 := part_sound tab_ok m91 p91
  have m93 := part_sound tab_ok m92 p92
  have m94 := part_sound tab_ok m93 p93
  have m95 := part_sound tab_ok m94 p94
  have m96 := part_sound tab_ok m95 p95
  have m97 := part_sound tab_ok m96 p96
  have m98 := part_sound tab_ok m97 p97
  have m99 := part_sound tab_ok m98 p98
  have m100 := part_sound tab_ok m99 p99
  have m101 := part_sound tab_ok m100 p100
  have m102 := part_sound tab_ok m101 p101
  exact claim_of_last tab_ok hx0 hy0 (by rw [mul_comm]; exact hyx) hm m102 last_ok (by norm_num) (by norm_num) (by norm_num)

end MeirMoser.Check

theorem result : Claim := MeirMoser.Check.claim_ok
