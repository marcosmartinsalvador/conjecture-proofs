import conjectures.heawood_empire.W01
import conjectures.heawood_empire.W02
import conjectures.heawood_empire.W03
import conjectures.heawood_empire.W04
import conjectures.heawood_empire.W05
import conjectures.heawood_empire.W06
import conjectures.heawood_empire.W07
import conjectures.heawood_empire.W08
import conjectures.heawood_empire.W09
import conjectures.heawood_empire.W10
import conjectures.heawood_empire.W11
import conjectures.heawood_empire.W12
import conjectures.heawood_empire.W13
import conjectures.heawood_empire.W14
import conjectures.heawood_empire.W15
import conjectures.heawood_empire.W16
import conjectures.heawood_empire.W18
import conjectures.heawood_empire.W19
import conjectures.heawood_empire.W21
import conjectures.heawood_empire.W22
import conjectures.heawood_empire.W24
import conjectures.heawood_empire.W25
import conjectures.heawood_empire.W27
import conjectures.heawood_empire.W28
import conjectures.heawood_empire.W29
import conjectures.heawood_empire.W31
import conjectures.heawood_empire.W32
import conjectures.heawood_empire.W33
import conjectures.heawood_empire.W34
import conjectures.heawood_empire.W35
import conjectures.heawood_empire.W36
import conjectures.heawood_empire.W37
import conjectures.heawood_empire.W38
import conjectures.heawood_empire.W39
import conjectures.heawood_empire.W50
import conjectures.heawood_empire.W51
import conjectures.heawood_empire.W52
import conjectures.heawood_empire.W53
import conjectures.heawood_empire.W54
import conjectures.heawood_empire.W60
import conjectures.heawood_empire.W61
import conjectures.heawood_empire.W62
import conjectures.heawood_empire.W63
import conjectures.heawood_empire.W64
import conjectures.heawood_empire.W80
import conjectures.heawood_empire.W81
import conjectures.heawood_empire.W82

/-! # Ordinary surfaces: the single sizes put together -/

namespace HeawoodEmpire

theorem best_small {m n : ℕ} (hm : 2 ≤ m) (h : 6 * m < n) (hn : n < 169) : Best2 m n := by
  have h0 : 13 ≤ n := by omega
  interval_cases n
  · exact w13 m hm h
  · exact w14 m hm h
  · exact w15 m hm h
  · exact w16 m hm h
  · exact w17 m hm h
  · exact w18 m hm h
  · exact w19 m hm h
  · exact w20 m hm h
  · exact w21 m hm h
  · exact w22 m hm h
  · exact w23 m hm h
  · exact w24 m hm h
  · exact w25 m hm h
  · exact w26 m hm h
  · exact w27 m hm h
  · exact w28 m hm h
  · exact w29 m hm h
  · exact w30 m hm h
  · exact w31 m hm h
  · exact w32 m hm h
  · exact w33 m hm h
  · exact w34 m hm h
  · exact w35 m hm h
  · exact w36 m hm h
  · exact w37 m hm h
  · exact w38 m hm h
  · exact w39 m hm h
  · exact w40 m hm h
  · exact w41 m hm h
  · exact w42 m hm h
  · exact w43 m hm h
  · exact w44 m hm h
  · exact w45 m hm h
  · exact w46 m hm h
  · exact w47 m hm h
  · exact w48 m hm h
  · exact w49 m hm h
  · exact w50 m hm h
  · exact w51 m hm h
  · exact w52 m hm h
  · exact w53 m hm h
  · exact w54 m hm h
  · exact w55 m hm h
  · exact w56 m hm h
  · exact w57 m hm h
  · exact w58 m hm h
  · exact w59 m hm h
  · exact w60 m hm h
  · exact w61 m hm h
  · exact w62 m hm h
  · exact w63 m hm h
  · exact w64 m hm h
  · exact w65 m hm h
  · exact w66 m hm h
  · exact w67 m hm h
  · exact w68 m hm h
  · exact w69 m hm h
  · exact w70 m hm h
  · exact w71 m hm h
  · exact w72 m hm h
  · exact w73 m hm h
  · exact w74 m hm h
  · exact w75 m hm h
  · exact w76 m hm h
  · exact w77 m hm h
  · exact w78 m hm h
  · exact w79 m hm h
  · exact w80 m hm h
  · exact w81 m hm h
  · exact w82 m hm h
  · exact w83 m hm h
  · exact w84 m hm h
  · exact w85 m hm h
  · exact w86 m hm h
  · exact w87 m hm h
  · exact w88 m hm h
  · exact w89 m hm h
  · exact w90 m hm h
  · exact w91 m hm h
  · exact w92 m hm h
  · exact w93 m hm h
  · exact w94 m hm h
  · exact w95 m hm h
  · exact w96 m hm h
  · exact w97 m hm h
  · exact w98 m hm h
  · exact w99 m hm h
  · exact w100 m hm h
  · exact w101 m hm h
  · exact w102 m hm h
  · exact w103 m hm h
  · exact w104 m hm h
  · exact w105 m hm h
  · exact w106 m hm h
  · exact w107 m hm h
  · exact w108 m hm h
  · exact w109 m hm h
  · exact w110 m hm h
  · exact w111 m hm h
  · exact w112 m hm h
  · exact w113 m hm h
  · exact w114 m hm h
  · exact w115 m hm h
  · exact w116 m hm h
  · exact w117 m hm h
  · exact w118 m hm h
  · exact w119 m hm h
  · exact w120 m hm h
  · exact w121 m hm h
  · exact w122 m hm h
  · exact w123 m hm h
  · exact w124 m hm h
  · exact w125 m hm h
  · exact w126 m hm h
  · exact w127 m hm h
  · exact w128 m hm h
  · exact w129 m hm h
  · exact w130 m hm h
  · exact w131 m hm h
  · exact w132 m hm h
  · exact w133 m hm h
  · exact w134 m hm h
  · exact w135 m hm h
  · exact w136 m hm h
  · exact w137 m hm h
  · exact w138 m hm h
  · exact w139 m hm h
  · exact w140 m hm h
  · exact w141 m hm h
  · exact w142 m hm h
  · exact w143 m hm h
  · exact w144 m hm h
  · exact w145 m hm h
  · exact w146 m hm h
  · exact w147 m hm h
  · exact w148 m hm h
  · exact w149 m hm h
  · exact w150 m hm h
  · exact w151 m hm h
  · exact w152 m hm h
  · exact w153 m hm h
  · exact w154 m hm h
  · exact w155 m hm h
  · exact w156 m hm h
  · exact w157 m hm h
  · exact w158 m hm h
  · exact w159 m hm h
  · exact w160 m hm h
  · exact w161 m hm h
  · exact w162 m hm h
  · exact w163 m hm h
  · exact w164 m hm h
  · exact w165 m hm h
  · exact w166 m hm h
  · exact w167 m hm h
  · exact w168 m hm h

theorem best_six {m n : ℕ} (hm : 2 ≤ m) (h : 6 * m < n) (h0 : 169 ≤ n) (hn : n < 235) (h6 : n % 6 = 0) : Best2 m n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k := ⟨n / 6, by omega⟩
  have h1 : 29 ≤ k := by omega
  have h2 : k ≤ 39 := by omega
  interval_cases k
  · exact w174 m hm h
  · exact w180 m hm h
  · exact w186 m hm h
  · exact w192 m hm h
  · exact w198 m hm h
  · exact w204 m hm h
  · exact w210 m hm h
  · exact w216 m hm h
  · exact w222 m hm h
  · exact w228 m hm h
  · exact w234 m hm h

end HeawoodEmpire
