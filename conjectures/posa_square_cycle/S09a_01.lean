import conjectures.posa_square_cycle.S09a
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S09a

open Ns It T MT

def t : T := (tl (nc 0 (nc 3 (nc 6 (nc 6 (nc 1 (nc 0 nz)))))) (c 0 2 (c 1 2 (c 2 1 (c 3 6 (c 4 1 (c 5 3 (c 6 6 z))))))) (nc 12 nz))

theorem p : Ref mt Rm Cp (3 * 3 * 6) (0) (0) (nc (dig (3 * 3 * 2 + 3) + 2 ^ (24 * (3 * 3 * 6))) nz) :=
  Ref.of_run (rep_eq _ _) t (by decide +kernel)

end Posa.Cert.S09a
