import conjectures.tilted_r_polynomial_comparison.Statement
/-! Pointwise sanity checks of the Theorem B definitions of `Statement.lean` (`liftPerm`,
`liftTrans`, `hyT`, He-Yu's `s_0`) against the Python model `lean_dev/thmB/tests/hy_model.py`.
Not part of the statement; `Proof.lean` imports this file so that the checker runs them. -/
namespace TiltedCore

-- liftPerm: q n + r ↦ q n + z r ; z = swap 0 1 in S_3: window (1, 0, 2)
example : liftPerm 3 (Equiv.swap 0 1) 4 = 3 := by decide
example : liftPerm 3 (Equiv.swap 0 1) (-3) = -2 := by decide
example : liftPerm 3 (Equiv.swap 0 1) (-1) = -1 := by decide
-- liftTrans: p ↦ p + n λ_{p mod n}
example : liftTrans 3 ![2, -1, -1] 4 = 1 := by decide
example : liftTrans 3 ![2, -1, -1] (-3) = 3 := by decide
-- hyT λ : p ↦ p - n λ_{p mod n}
example : hyT 3 ![2, -1, -1] 3 = -3 := by decide
-- s_0 = t^{-θ^∨} s_θ (θ = e_0 - e_2) is affSimple 3 2 (swaps 2 ↔ 3, -1 ↔ 0): pointwise
example : (hyT 3 (-![1, 0, -1]) * liftPerm 3 (Equiv.swap 0 2)) 0 = -1 := by decide
example : (hyT 3 (-![1, 0, -1]) * liftPerm 3 (Equiv.swap 0 2)) 2 = 3 := by decide
example : (hyT 3 (-![1, 0, -1]) * liftPerm 3 (Equiv.swap 0 2)) 1 = 1 := by decide
example : (hyT 3 (-![1, 0, -1]) * liftPerm 3 (Equiv.swap 0 2)) 5 = 6 := by decide
example : affSimple 3 2 0 = -1 ∧ affSimple 3 2 2 = 3 ∧ affSimple 3 2 1 = 1 ∧ affSimple 3 2 5 = 6 := by
  decide
-- corootEps on HY's example: wt(u,v) = α_1^∨ + α_2^∨ = [1,0,-1,0,0,0]
example : corootEps (![1, 1, 0, 0, 0, 0] : Fin 6 → ℤ) = ![1, 0, -1, 0, 0, 0] := by decide
-- ℓ(w_0) for n = 6 is 15, so HY's bound is 48 and their μ = [120,72,24,-24,-72,-120] qualifies
example : invCount (Fin.revPerm : Perm 6) = 15 := by decide

end TiltedCore
