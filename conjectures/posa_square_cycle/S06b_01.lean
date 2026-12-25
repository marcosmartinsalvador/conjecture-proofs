import conjectures.posa_square_cycle.S06b
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S06b

open Ns It T MT

def t : T := (tl (nc 0 (nc 2 (nc 0 (nc 2 (nc 0 nz))))) (c 0 2 z) (nc 4 nz))

theorem p : Ref mt Rm Cp (3 * 2 * 5) (0) (0) (nc (dig (3 * 2 * 1 + 3) + 2 ^ (24 * (3 * 2 * 5))) nz) :=
  Ref.of_run (rep_eq _ _) t (by decide +kernel)

end Posa.Cert.S06b
