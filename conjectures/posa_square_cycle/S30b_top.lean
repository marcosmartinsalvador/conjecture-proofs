import conjectures.posa_square_cycle.S30b_01
import conjectures.posa_square_cycle.S30b_02
import conjectures.posa_square_cycle.S30b_03
import conjectures.posa_square_cycle.S30b_04
import conjectures.posa_square_cycle.S30b_05
import conjectures.posa_square_cycle.S30b_06
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S30b

open Ns It T MT

theorem top : Ref mt Rm Cp (3 * 10 * 5) (0) (0) (nc (dig (3 * 10 * 1 + 3) + 2 ^ (24 * (3 * 10 * 5))) nz) :=
  Ref.node 35 (by norm_num) (Ref.node 66 (by norm_num) (Ref.node 69 (by norm_num) (Ref.node 46 (by norm_num) (Ref.node 76 (by norm_num) (Ref.node 108 (by norm_num) (p000000)
  (p000001))
  (Ref.node 72 (by norm_num) (p000010)
  (p000011)))
  (Ref.node 68 (by norm_num) (Ref.node 39 (by norm_num) (p000100)
  (p000101))
  (Ref.node 119 (by norm_num) (p000110)
  (p000111))))
  (Ref.node 77 (by norm_num) (Ref.node 73 (by norm_num) (Ref.node 89 (by norm_num) (p001000)
  (p001001))
  (Ref.node 71 (by norm_num) (p001010)
  (p001011)))
  (Ref.node 73 (by norm_num) (Ref.node 89 (by norm_num) (p001100)
  (p001101))
  (Ref.node 89 (by norm_num) (p001110)
  (p001111)))))
  (Ref.node 89 (by norm_num) (Ref.node 36 (by norm_num) (Ref.node 68 (by norm_num) (Ref.node 4 (by norm_num) (p010000)
  (p010001))
  (Ref.node 70 (by norm_num) (p010010)
  (p010011)))
  (Ref.node 39 (by norm_num) (Ref.node 40 (by norm_num) (p010100)
  (p010101))
  (Ref.node 38 (by norm_num) (p010110)
  (p010111))))
  (Ref.node 77 (by norm_num) (Ref.node 45 (by norm_num) (Ref.node 65 (by norm_num) (p011000)
  (p011001))
  (Ref.node 37 (by norm_num) (p011010)
  (p011011)))
  (Ref.node 109 (by norm_num) (Ref.node 96 (by norm_num) (p011100)
  (p011101))
  (Ref.node 41 (by norm_num) (p011110)
  (p011111))))))
  (Ref.node 108 (by norm_num) (Ref.node 111 (by norm_num) (Ref.node 78 (by norm_num) (Ref.node 81 (by norm_num) (p10000)
  (p10001))
  (Ref.node 46 (by norm_num) (p10010)
  (p10011)))
  (Ref.node 78 (by norm_num) (Ref.node 79 (by norm_num) (p10100)
  (p10101))
  (Ref.node 46 (by norm_num) (p10110)
  (p10111))))
  (Ref.node 83 (by norm_num) (Ref.node 46 (by norm_num) (Ref.node 76 (by norm_num) (p11000)
  (p11001))
  (Ref.node 113 (by norm_num) (p11010)
  (p11011)))
  (Ref.node 81 (by norm_num) (Ref.node 69 (by norm_num) (p11100)
  (p11101))
  (Ref.node 65 (by norm_num) (p11110)
  (p11111)))))

theorem noRound10 : NoRoundL 16 10 1 3 :=
  noRoundL (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hC ck top (by norm_num) (by norm_num)
    (fun h => absurd h (by simp))

end Posa.Cert.S30b
