import conjectures.posa_square_cycle.Case
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Posa.Cert.S06b

open Ns It T MT

/-- the clauses, packed -/
def mt : MT := (ml 0x40b)

/-- a cycle for each clause -/
def ct : MT := (ml 0x14641046)

def Rm : Ns := (nc 0x1000000000000000000 (nc 0x1000001000000000000000000000000000000000000000000000000000000 (nc 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (nc 0x1000000000000000000000000000000000001000000000000000000 (nc 0x1000000000000000000000000000000000000000000000000000000000000 nz)))))

def Cp : Ns := (nc 1 (nc 1 (nc 1 (nc 1 (nc 1 nz)))))

theorem ck : ckT false (3 * 2) 5 1 3 (2 * 2) (rep (3 * 2 * 5) 1) (rep (3 * 2 * 5) 8388608) mt ct = true := by
  decide +kernel

theorem hR : Rm = rws (3 * 2) 1 3 5 0 := by decide +kernel

theorem hC : Cp = cps (2 - 1) 5 := by decide +kernel

end Posa.Cert.S06b
