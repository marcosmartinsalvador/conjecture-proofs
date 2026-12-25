import conjectures.posa_square_cycle.S12a
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S12a

open Ns It T MT

def t : T := (tn 43 (tn 29 (tl (nc 0 (nc 7 (nc 17 (nc 17 (nc 7 (nc 0 nz)))))) (c 18 14 (c 5 10 (c 6 3 (c 0 10 (c 7 3 (c 19 17 (c 20 7 (c 8 7 (c 1 7 (c 9 7 (c 2 7 (c 21 3 (c 10 7 (c 22 3 (c 11 7 z))))))))))))))) (nc 34 nz))
(tl (nc 0 (nc 2 (nc 6 (nc 3 (nc 1 (nc 0 nz)))))) (c 3 1 (c 12 1 (c 5 3 (c 23 1 (c 0 2 (c 4 1 (c 24 1 (c 1 1 (c 25 1 (c 2 3 (c 13 1 (c 10 1 (c 14 1 (c 26 1 (c 27 1 (c 11 2 z)))))))))))))))) (nc 6 (nc 9 nz))))
(tn 34 (tl (nc 0 (nc 3 (nc 10 (nc 16 (nc 3 (nc 0 nz)))))) (c 3 6 (c 0 10 (c 4 3 (c 8 3 (c 1 3 (c 15 2 (c 28 1 (c 29 1 (c 2 7 (c 13 3 (c 30 1 (c 16 6 (c 31 3 (c 17 3 (c 32 2 (c 33 1 z)))))))))))))))) (nc 16 (nc 26 nz)))
(tl (nc 0 (nc 5 (nc 19 (nc 20 (nc 4 (nc 0 nz)))))) (c 3 4 (c 12 5 (c 6 3 (c 4 5 (c 7 4 (c 34 3 (c 15 4 (c 9 1 (c 35 1 (c 36 2 (c 16 9 (c 37 1 (c 38 2 (c 14 4 (c 17 2 (c 39 4 (c 40 9 (c 41 2 (c 42 2 z))))))))))))))))))) (nc 19 (nc 20 (nc 39 nz))))))

theorem p : Ref mt Rm Cp (3 * 4 * 6) (0) (0) (nc (dig (3 * 4 * 2 + 3) + 2 ^ (24 * (3 * 4 * 6))) nz) :=
  Ref.of_run (rep_eq _ _) t (by decide +kernel)

end Posa.Cert.S12a
