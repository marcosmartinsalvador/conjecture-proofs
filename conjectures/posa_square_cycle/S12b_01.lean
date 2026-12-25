import conjectures.posa_square_cycle.S12b
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S12b

open Ns It T MT

def t : T := (tn 3 (tl (nc 2 (nc 16 (nc 9 (nc 5 (nc 0 nz))))) (c 0 5 (c 3 9 (c 10 16 (c 11 9 (c 1 2 (c 12 7 (c 4 2 (c 2 2 (c 13 7 (c 14 2 (c 15 2 (c 16 2 (c 5 5 (c 17 2 (c 18 2 (c 19 2 z)))))))))))))))) (nc 21 nz))
(tn 16 (tl (nc 2 (nc 1 (nc 2 (nc 9 (nc 2 nz))))) (c 0 9 (c 3 2 (c 6 2 (c 1 1 (c 2 2 (c 7 2 (c 8 1 (c 20 1 (c 9 2 (c 21 1 (c 22 2 (c 23 1 (c 24 2 (c 25 1 z)))))))))))))) (nc 11 (nc 10 nz)))
(tl (nc 81 (nc 255 (nc 81 (nc 257 (nc 94 nz))))) (c 0 24 (c 6 94 (c 26 53 (c 1 63 (c 27 175 (c 4 75 (c 2 2 (c 7 81 (c 28 27 (c 8 79 (c 29 25 (c 30 57 (c 31 40 (c 9 25 (c 32 15 (c 33 19 (c 5 79 (c 34 79 (c 35 32 (c 36 5 (c 37 9 (c 38 22 (c 39 27 (c 40 5 (c 41 18 z))))))))))))))))))))))))) (nc 325 (nc 338 (nc 512 nz))))))

theorem p : Ref mt Rm Cp (3 * 4 * 5) (0) (0) (nc (dig (3 * 4 * 1 + 3) + 2 ^ (24 * (3 * 4 * 5))) nz) :=
  Ref.of_run (rep_eq _ _) t (by decide +kernel)

end Posa.Cert.S12b
