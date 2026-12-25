import conjectures.posa_square_cycle.S06a
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S06a

open Ns It T MT

def t : T := (tl (nc 0 (nc 0 (nc 3 (nc 0 (nc 0 (nc 0 nz)))))) (c 0 3 z) (nc 3 nz))

theorem p : Ref mt Rm Cp (3 * 2 * 6) (0) (0) (nc (dig (3 * 2 * 2 + 3) + 2 ^ (24 * (3 * 2 * 6))) nz) :=
  Ref.of_run (rep_eq _ _) t (by decide +kernel)

end Posa.Cert.S06a
