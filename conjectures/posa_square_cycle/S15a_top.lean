import conjectures.posa_square_cycle.S15a_01
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S15a

open Ns It T MT

theorem top : Ref mt Rm Cp (3 * 5 * 6) (0) (0) (nc (dig (3 * 5 * 2 + 3) + 2 ^ (24 * (3 * 5 * 6))) nz) :=
  p

theorem noRound5 (h : NoRound 5 1 3) : NoRound 5 2 3 :=
  noRound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hC ck top (fun _ => h)

end Posa.Cert.S15a
