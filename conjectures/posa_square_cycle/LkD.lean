import conjectures.posa_square_cycle.LkC

/-! The arithmetic of the paths for a link: a star with its centre at the second point, longer end. -/

namespace Posa.Lk

variable {k s t h a b a' b' n n' dr q J : ℕ}

/-- a star with its centre `y`, longer end -/
theorem caseV {z : ℕ} (hh : h = k + s) (hk : 10 ≤ k) (hu : 2 * s ≤ k + 1) (hc : 16 + s ≤ 2 * k)
    (hs : t + 1 = s) (hq : q + n + n' = h) (t1 : Tail t 4 a b n) (t2 : Tail s 2 a' b' n')
    (h2 : 7 * s + 7 ≤ 2 * k + 12 * z) (h3 : (n = 4 ∧ z = a) ∨ (n = 5 ∧ z + a ≤ t))
    (hJ : Need s h q J a b a' b') : Fits s t a b a' b' 0 q J := by
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, h3⟩
  · have h1 : z + b ≤ t ∧ 2 * b ≤ t := by unfold Tail at t1; omega
    clear t1
    rcases hJ with rfl | ⟨m, m0, e1, e2, e3, e4, j1, j2, j3, g1, g2, g3, g4⟩
    · unfold Tail at *; unfold Fits; omega
    · unfold Tail at *; unfold See at *; unfold Fits
      obtain ⟨t2a, t2b⟩ := t2
      rcases t2b with t2b | t2b <;>
        rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> rcases g3 with g3 | g3 <;>
        rcases g4 with g4 | g4 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> lk_fin hh
  · have h1 : a + b ≤ t ∧ t < 2 * a := by unfold Tail at t1; omega
    have h4 : 7 * s + 7 + 12 * a ≤ 2 * k + 12 * t := by omega
    clear t1 h3 h2
    rcases hJ with rfl | ⟨m, m0, e1, e2, e3, e4, j1, j2, j3, g1, g2, g3, g4⟩
    · unfold Tail at *; unfold Fits; omega
    · unfold Tail at *; unfold See at *; unfold Fits
      obtain ⟨t2a, t2b⟩ := t2
      rcases t2b with t2b | t2b <;>
        rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> rcases g3 with g3 | g3 <;>
        rcases g4 with g4 | g4 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> lk_fin hh

end Posa.Lk
