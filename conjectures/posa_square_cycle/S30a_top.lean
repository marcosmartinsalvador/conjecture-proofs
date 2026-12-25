import conjectures.posa_square_cycle.S30a_01
import conjectures.posa_square_cycle.S30a_02
import conjectures.posa_square_cycle.S30a_03
import conjectures.posa_square_cycle.S30a_04
import conjectures.posa_square_cycle.S30a_05
import conjectures.posa_square_cycle.S30a_06
import conjectures.posa_square_cycle.S30a_07
import conjectures.posa_square_cycle.S30a_08
import conjectures.posa_square_cycle.S30a_09
import conjectures.posa_square_cycle.S30a_10
import conjectures.posa_square_cycle.S30a_11
import conjectures.posa_square_cycle.S30a_12
import conjectures.posa_square_cycle.S30a_13
import conjectures.posa_square_cycle.S30a_14
import conjectures.posa_square_cycle.S30a_15
import conjectures.posa_square_cycle.S30a_16
import conjectures.posa_square_cycle.S30a_17
import conjectures.posa_square_cycle.S30a_18
import conjectures.posa_square_cycle.S30a_19
import conjectures.posa_square_cycle.S30a_20
import conjectures.posa_square_cycle.S30a_21
import conjectures.posa_square_cycle.S30a_22
import conjectures.posa_square_cycle.S30a_23
import conjectures.posa_square_cycle.S30a_24
import conjectures.posa_square_cycle.S30a_25
import conjectures.posa_square_cycle.S30a_26
import conjectures.posa_square_cycle.S30a_27
import conjectures.posa_square_cycle.S30a_28
import conjectures.posa_square_cycle.S30a_29
import conjectures.posa_square_cycle.S30a_30
import conjectures.posa_square_cycle.S30a_31
import conjectures.posa_square_cycle.S30a_32
import conjectures.posa_square_cycle.S30a_33
import conjectures.posa_square_cycle.S30a_34
import conjectures.posa_square_cycle.S30a_35
import conjectures.posa_square_cycle.S30a_36
import conjectures.posa_square_cycle.S30a_37
import conjectures.posa_square_cycle.S30a_38
import conjectures.posa_square_cycle.S30a_39
import conjectures.posa_square_cycle.S30a_40
import conjectures.posa_square_cycle.S30a_41
import conjectures.posa_square_cycle.S30a_42
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S30a

open Ns It T MT

theorem top : Ref mt Rm Cp (3 * 10 * 6) (0) (0) (nc (dig (3 * 10 * 2 + 3) + 2 ^ (24 * (3 * 10 * 6))) nz) :=
  Ref.node 46 (by norm_num) (Ref.node 68 (by norm_num) (Ref.node 69 (by norm_num) (Ref.node 117 (by norm_num) (Ref.node 116 (by norm_num) (Ref.node 66 (by norm_num) (p000000)
  (p000001))
  (Ref.node 70 (by norm_num) (p000010)
  (p000011)))
  (Ref.node 70 (by norm_num) (Ref.node 71 (by norm_num) (p000100)
  (p000101))
  (Ref.node 100 (by norm_num) (p000110)
  (p000111))))
  (Ref.node 117 (by norm_num) (Ref.node 116 (by norm_num) (Ref.node 115 (by norm_num) (p001000)
  (p001001))
  (Ref.node 66 (by norm_num) (p001010)
  (p001011)))
  (Ref.node 119 (by norm_num) (Ref.node 97 (by norm_num) (p001100)
  (p001101))
  (Ref.node 40 (by norm_num) (p001110)
  (p001111)))))
  (Ref.node 117 (by norm_num) (Ref.node 116 (by norm_num) (Ref.node 115 (by norm_num) (Ref.node 36 (by norm_num) (p010000)
  (p010001))
  (Ref.node 66 (by norm_num) (p010010)
  (p010011)))
  (Ref.node 66 (by norm_num) (Ref.node 35 (by norm_num) (p010100)
  (p010101))
  (Ref.node 96 (by norm_num) (p010110)
  (p010111))))
  (Ref.node 66 (by norm_num) (Ref.node 149 (by norm_num) (Ref.node 72 (by norm_num) (p011000)
  (p011001))
  (Ref.node 4 (by norm_num) (p011010)
  (p011011)))
  (Ref.node 37 (by norm_num) (Ref.node 144 (by norm_num) (p011100)
  (p011101))
  (Ref.node 58 (by norm_num) (p011110)
  (p011111))))))
  (Ref.node 45 (by norm_num) (Ref.node 68 (by norm_num) (Ref.node 69 (by norm_num) (Ref.node 70 (by norm_num) (p10000)
  (p10001))
  (Ref.node 117 (by norm_num) (p10010)
  (p10011)))
  (Ref.node 117 (by norm_num) (Ref.node 66 (by norm_num) (p10100)
  (p10101))
  (Ref.node 66 (by norm_num) (p10110)
  (p10111))))
  (Ref.node 68 (by norm_num) (Ref.node 69 (by norm_num) (Ref.node 96 (by norm_num) (p11000)
  (p11001))
  (Ref.node 117 (by norm_num) (p11010)
  (p11011)))
  (Ref.node 117 (by norm_num) (Ref.node 116 (by norm_num) (p11100)
  (p11101))
  (Ref.node 39 (by norm_num) (p11110)
  (p11111)))))

theorem noRound10 (h : NoRoundL 16 10 1 3) : NoRoundL 16 10 2 3 :=
  noRoundL (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hC ck top (by norm_num) (by norm_num) (fun _ => h)

end Posa.Cert.S30a
