import conjectures.posa_square_cycle.S18a_01
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S18a

open Ns It T MT

theorem top : Ref mt Rm Cp (3 * 6 * 6) (0) (0) (nc (dig (3 * 6 * 2 + 3) + 2 ^ (24 * (3 * 6 * 6))) nz) :=
  Ref.node 41 (by norm_num) (Ref.node 26 (by norm_num) (Ref.node 65 (by norm_num) (p000)
  (p001))
  (Ref.node 5 (by norm_num) (p010)
  (p011)))
  (Ref.node 3 (by norm_num) (Ref.node 45 (by norm_num) (p100)
  (p101))
  (Ref.node 44 (by norm_num) (p110)
  (p111)))

theorem noRound6 (h : NoRound 6 1 3) : NoRound 6 2 3 :=
  noRound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR hC ck top (fun _ => h)

end Posa.Cert.S18a
