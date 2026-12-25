import Mathlib

/-!
The arithmetic of the paths for a link: the two ends of the path, how many points are dropped, and
what a point with too many non-neighbours says about the ends. `s = u - 1`, `t = s - 1`.
-/

namespace Posa.Lk

/-- the last two points `a, b` of an end with `n0` or `n0 + 1` points (their misses) -/
def Tail (t n0 a b n : ℕ) : Prop := a + b ≤ t ∧ ((n = n0 ∧ 2 * b ≤ t) ∨ (n = n0 + 1 ∧ t < 2 * a))

/-- one of the points at the ends, `d` its misses, `e = 1` if the bad point misses it -/
def See (r m d e : ℕ) : Prop := e = 1 ∨ e = 0 ∧ m + d ≤ r

/-- what is needed: `J` more points may be dropped from the rest of `q` points -/
def Fits (s r a b a' b' dr q J : ℕ) : Prop :=
  a + 2 * b + (a' + 2 * b') + 2 * dr + 2 * J ≤ 3 * s + 1 ∧ a + 2 * b + 2 + J ≤ q ∧
    a' + 2 * b' + 2 + J ≤ q ∧ (J = 0 ∨ r ≤ (q + 1) / 3 + (q - J - 2) / 3)

/-- `J` is zero, or a point with `m` misses, `m0` of them in the rest, needs it -/
def Need (r h q J a b a' b' : ℕ) : Prop := J = 0 ∨ ∃ m m0 e1 e2 e3 e4, 2 * J + q ≤ 3 * m0 + 3 ∧
  m0 + e1 + e2 + e3 + e4 ≤ m ∧ 3 * m + 2 ≤ h ∧ See r m a e1 ∧ See r m b e2 ∧ See r m a' e3 ∧ See r m b' e4

variable {k s t h a b a' b' n n' dr q J : ℕ}

set_option hygiene false in
macro "lk_fin" hh:ident : tactic => `(tactic| (
  first
  | omega
  | (by_contra hcon
     have hJ3 : J ≤ 3 := by omega
     have hs9 : s ≤ 9 := by omega
     have hk9 : k ≤ 25 := by omega
     clear $hh
     interval_cases J <;> interval_cases s <;> omega)))

set_option hygiene false in
macro "lk_go" t1:ident t2:ident hJ:ident hh:ident : tactic => `(tactic| (
  rcases $hJ:ident with rfl | ⟨m, m0, e1, e2, e3, e4, j1, j2, j3, g1, g2, g3, g4⟩
  · unfold Tail at *; unfold Fits; omega
  · unfold Tail at *; unfold See at *; unfold Fits
    obtain ⟨t1a, t1b⟩ := $t1:ident
    obtain ⟨t2a, t2b⟩ := $t2:ident
    rcases t1b with t1b | t1b <;> rcases t2b with t2b | t2b <;>
      rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> rcases g3 with g3 | g3 <;>
      rcases g4 with g4 | g4 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> lk_fin $hh:ident))

/-- no fat edge -/
theorem caseA (hh : h = k + s) (hk : 10 ≤ k) (hu : 2 * s ≤ k + 1) (hc : 16 + s ≤ 2 * k)
    (hq : q + n + n' = h) (t1 : Tail s 2 a b n) (t2 : Tail s 2 a' b' n')
    (hJ : Need s h q J a b a' b') : Fits s s a b a' b' 0 q J := by
  lk_go t1 t2 hJ hh

end Posa.Lk
