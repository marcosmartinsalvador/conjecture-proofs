import conjectures.posa_square_cycle.S21b_01
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S21b

open Ns It T MT

theorem top : Ref mt Rm Cp (3 * 7 * 5) (0) (0) (nc (dig (3 * 7 * 1 + 3) + 2 ^ (24 * (3 * 7 * 5))) nz) :=
  Ref.node 3 (by norm_num) (Ref.node 25 (by norm_num) (Ref.node 79 (by norm_num) (Ref.node 26 (by norm_num) (Ref.node 83 (by norm_num) (Ref.node 78 (by norm_num) (p000000)
  (p000001))
  (Ref.node 48 (by norm_num) (p000010)
  (p000011)))
  (Ref.node 83 (by norm_num) (Ref.node 61 (by norm_num) (p000100)
  (p000101))
  (Ref.node 81 (by norm_num) (p000110)
  (p000111))))
  (Ref.node 82 (by norm_num) (Ref.node 83 (by norm_num) (p00100)
  (Ref.node 26 (by norm_num) (p001010)
  (p001011)))
  (Ref.node 48 (by norm_num) (Ref.node 49 (by norm_num) (p001100)
  (p001101))
  (Ref.node 26 (by norm_num) (p001110)
  (p001111)))))
  (Ref.node 61 (by norm_num) (Ref.node 60 (by norm_num) (Ref.node 69 (by norm_num) (Ref.node 102 (by norm_num) (p010000)
  (p010001))
  (Ref.node 81 (by norm_num) (p010010)
  (p010011)))
  (Ref.node 4 (by norm_num) (Ref.node 35 (by norm_num) (p010100)
  (p010101))
  (Ref.node 30 (by norm_num) (p010110)
  (p010111))))
  (Ref.node 4 (by norm_num) (Ref.node 58 (by norm_num) (p01100)
  (p01101))
  (Ref.node 28 (by norm_num) (Ref.node 30 (by norm_num) (p011100)
  (p011101))
  (Ref.node 47 (by norm_num) (p011110)
  (p011111))))))
  (Ref.node 25 (by norm_num) (Ref.node 48 (by norm_num) (Ref.node 49 (by norm_num) (Ref.node 40 (by norm_num) (Ref.node 7 (by norm_num) (p100000)
  (p100001))
  (Ref.node 28 (by norm_num) (p100010)
  (p100011)))
  (Ref.node 79 (by norm_num) (Ref.node 52 (by norm_num) (p100100)
  (p100101))
  (Ref.node 52 (by norm_num) (p100110)
  (p100111))))
  (Ref.node 4 (by norm_num) (Ref.node 51 (by norm_num) (p10100)
  (p10101))
  (Ref.node 81 (by norm_num) (Ref.node 79 (by norm_num) (p101100)
  (p101101))
  (Ref.node 62 (by norm_num) (p101110)
  (p101111)))))
  (Ref.node 57 (by norm_num) (Ref.node 78 (by norm_num) (Ref.node 7 (by norm_num) (Ref.node 28 (by norm_num) (p110000)
  (p110001))
  (Ref.node 27 (by norm_num) (p110010)
  (p110011)))
  (Ref.node 52 (by norm_num) (p11010)
  (p11011)))
  (Ref.node 80 (by norm_num) (Ref.node 81 (by norm_num) (p11100)
  (p11101))
  (Ref.node 52 (by norm_num) (p11110)
  (p11111)))))

theorem noRound7 : NoRound 7 1 3 :=
  noRound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hC ck top (fun h => absurd h (by simp))

end Posa.Cert.S21b
