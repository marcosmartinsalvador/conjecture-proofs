import conjectures.posa_square_cycle.LkA

/-! The arithmetic of the paths for a link: a star with its centre outside the ends, or at the first point. -/

namespace Posa.Lk

variable {k s t h a b a' b' n n' dr q J : ℕ}

/-- a star with its centre outside the ends -/
theorem caseB (hh : h = k + s) (hk : 10 ≤ k) (hu : 2 * s ≤ k + 1) (hc : 16 + s ≤ 2 * k)
    (hs : t + 1 = s) (hq : q + n + n' + 1 = h) (t1 : Tail t 2 a b n) (t2 : Tail s 2 a' b' n')
    (hJ : Need s h q J a b a' b') : Fits s t a b a' b' 1 q J := by
  lk_go t1 t2 hJ hh

/-- a star with its centre the first point -/
theorem caseX (hh : h = k + s) (hk : 10 ≤ k) (hu : 2 * s ≤ k + 1) (hc : 16 + s ≤ 2 * k)
    (hs : t + 1 = s) (hq : q + n + n' = h) (t1 : Tail s 3 a b n) (t2 : Tail s 2 a' b' n')
    (hJ : Need s h q J a b a' b') : Fits s t a b a' b' 0 q J := by
  lk_go t1 t2 hJ hh

end Posa.Lk
