import conjectures.posa_square_cycle.S09b
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S09b

open Ns It T MT

def t : T := (tl (nc 0 (nc 3 (nc 1 (nc 3 (nc 0 nz))))) (c 0 3 (c 1 3 (c 2 1 (c 3 1 (c 4 1 (c 5 1 z)))))) (nc 6 nz))

theorem p : Ref mt Rm Cp (3 * 3 * 5) (0) (0) (nc (dig (3 * 3 * 1 + 3) + 2 ^ (24 * (3 * 3 * 5))) nz) :=
  Ref.of_run (rep_eq _ _) t (by decide +kernel)

end Posa.Cert.S09b
