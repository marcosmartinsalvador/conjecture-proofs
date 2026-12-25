import conjectures.posa_square_cycle.S18b_01
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S18b

open Ns It T MT

theorem top : Ref mt Rm Cp (3 * 6 * 5) (0) (0) (nc (dig (3 * 6 * 1 + 3) + 2 ^ (24 * (3 * 6 * 5))) nz) :=
  Ref.node 34 (by norm_num) (Ref.node 45 (by norm_num) (Ref.node 27 (by norm_num) (Ref.node 88 (by norm_num) (p0000)
  (p0001))
  (Ref.node 22 (by norm_num) (p0010)
  (p0011)))
  (Ref.node 24 (by norm_num) (Ref.node 50 (by norm_num) (p0100)
  (p0101))
  (Ref.node 60 (by norm_num) (p0110)
  (p0111))))
  (Ref.node 3 (by norm_num) (Ref.node 22 (by norm_num) (Ref.node 70 (by norm_num) (p1000)
  (p1001))
  (Ref.node 52 (by norm_num) (p1010)
  (p1011)))
  (Ref.node 49 (by norm_num) (Ref.node 60 (by norm_num) (p1100)
  (p1101))
  (Ref.node 60 (by norm_num) (p1110)
  (p1111))))

theorem noRound6 : NoRound 6 1 3 :=
  noRound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hC ck top (fun h => absurd h (by simp))

end Posa.Cert.S18b
