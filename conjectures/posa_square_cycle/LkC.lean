import conjectures.posa_square_cycle.LkB

/-! The arithmetic of the paths for a link: a star with its centre at the second point. -/

namespace Posa.Lk

variable {k s t h a b a' b' n n' dr q J : ℕ}

set_option hygiene false in
macro "lk_fin2" : tactic => `(tactic| (
  first
  | omega
  | (by_contra hcon
     have hJ3 : J ≤ 3 := by omega
     have hs9 : s ≤ 9 := by omega
     have hk9 : k ≤ 25 := by omega
     interval_cases J <;> interval_cases s <;>
       first | omega | (have hm : m ≤ 12 := by omega
                        interval_cases m <;>
                          first | omega | (have hm0 : m0 ≤ 12 := by omega
                                           interval_cases m0 <;> omega)))))

/-- a star with its centre `y`, short end `x, y, z` -/
theorem caseY (hh : h = k + s) (hk : 10 ≤ k) (hu : 2 * s ≤ k + 1) (hc : 16 + s ≤ 2 * k)
    (hs : t + 1 = s) (hq : q + 3 + n' = h) (t1 : 2 * (a + 2 * b) ≤ 3 * s) (hb : b ≤ t) (ha : 3 * a + 2 ≤ h)
    (t2 : Tail s 2 a' b' n') (hJ : J = 0 ∨ ∃ m m0 e2 e3 e4, 2 * J + q ≤ 3 * m0 + 3 ∧ m0 + e2 + e3 + e4 ≤ m ∧ 3 * m + 2 ≤ h ∧
      See s m b e2 ∧ See s m a' e3 ∧ See s m b' e4) :
    Fits s t a b a' b' 0 q J := by
  subst hh
  rcases hJ with rfl | ⟨m, m0, e2, e3, e4, j1, j2, j3, g2, g3, g4⟩
  · unfold Tail at *; unfold Fits; omega
  · unfold Tail at *; unfold See at *; unfold Fits
    obtain ⟨t2a, t2b⟩ := t2
    rcases t2b with t2b | t2b <;> rcases g2 with g2 | g2 <;> rcases g3 with g3 | g3 <;>
      rcases g4 with g4 | g4 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> lk_fin2

/-- the same, when the other end is light -/
theorem caseZ (hh : h = k + s) (hk : 10 ≤ k) (hu : 2 * s ≤ k + 1) (hc : 16 + s ≤ 2 * k)
    (hs : t + 1 = s) (hq : q + 3 + n' = h) (t1 : 2 * (a + 2 * b) ≤ 3 * s) (hb : b ≤ t) (ha : 3 * a + 2 ≤ h)
    (t2 : Tail t 2 a' b' n') (hJ : J = 0 ∨ ∃ m m0 e2 e3 e4, 2 * J + q ≤ 3 * m0 + 3 ∧ m0 + e2 + e3 + e4 ≤ m ∧ 3 * m + 2 ≤ h ∧
      See s m b e2 ∧ See s m a' e3 ∧ See s m b' e4) :
    Fits s s a b a' b' 0 q J := by
  subst hh
  rcases hJ with rfl | ⟨m, m0, e2, e3, e4, j1, j2, j3, g2, g3, g4⟩
  · unfold Tail at *; unfold Fits; omega
  · unfold Tail at *; unfold See at *; unfold Fits
    obtain ⟨t2a, t2b⟩ := t2
    rcases t2b with t2b | t2b <;> rcases g2 with g2 | g2 <;> rcases g3 with g3 | g3 <;>
      rcases g4 with g4 | g4 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> lk_fin2

end Posa.Lk
