import conjectures.posa_square_cycle.S12a_01
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S12a

open Ns It T MT

theorem top : Ref mt Rm Cp (3 * 4 * 6) (0) (0) (nc (dig (3 * 4 * 2 + 3) + 2 ^ (24 * (3 * 4 * 6))) nz) :=
  p

theorem noRound4 (h : NoRound 4 1 3) : NoRound 4 2 3 :=
  noRound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hC ck top (fun _ => h)

end Posa.Cert.S12a
