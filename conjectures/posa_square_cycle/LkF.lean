import conjectures.posa_square_cycle.LkE

/-! The arithmetic of the paths for a link: all edges are light. -/

namespace Posa.Lk

variable {k s t h a b a' b' n n' dr q J : ℕ}

set_option maxHeartbeats 1000000 in
/-- all edges are light, two points or fewer are dropped -/
theorem caseT (hh : h = k + s) (hk : 10 ≤ k) (hu : 2 * s ≤ k + 1) (hc : 16 + s ≤ 2 * k)
    (hs : t + 1 = s) (hd : dr ≤ 2) (hq : q + n + n' + dr = h) (t1 : Tail t 2 a b n)
    (t2 : Tail t 2 a' b' n') (hJ : Need t h q J a b a' b') : Fits s t a b a' b' dr q J := by
  interval_cases dr <;> lk_go t1 t2 hJ hh

end Posa.Lk
