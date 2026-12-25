import conjectures.posa_square_cycle.S12b_01
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S12b

open Ns It T MT

theorem top : Ref mt Rm Cp (3 * 4 * 5) (0) (0) (nc (dig (3 * 4 * 1 + 3) + 2 ^ (24 * (3 * 4 * 5))) nz) :=
  p

theorem noRound4 : NoRound 4 1 3 :=
  noRound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hC ck top (fun h => absurd h (by simp))

end Posa.Cert.S12b
