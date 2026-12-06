import conjectures.tilted_r_polynomial_comparison.AfRoot
import conjectures.tilted_r_polynomial_comparison.AfBridge2

/-!
# Closed form of `affLabel` on affine transpositions (Theorem B job)

`affLabel_affRefl`: for `a < b`, `a ≢ b (mod n)`,
`affLabel hn f (affRefl n a b) = (∑_{a ≤ j < b} f (α_{j mod n})) / (b - a)`.
-/

namespace TiltedCore

open OAI.KLInvariance OAI.KLInvariance.TitsSpace

theorem affLabel_affRefl {n : ℕ} (hn : 2 ≤ n) (f : Module.Dual ℝ (Fin n → ℝ)) {a b : ℤ}
    (hab : a < b) (hmod : ¬ a ≡ b [ZMOD n]) :
    affLabel hn f (affRefl n a b) =
      (∑ j ∈ Finset.Ico a b, f (OAI.KLInvariance.TitsSpace.root (affRes n (by omega) j))) / ((b - a : ℤ) : ℝ) := by
  have h := isAffRefl_affRefl hn hmod
  rw [affLabel_eq hn f h]
  exact dual_normalizedRoot_affRefl hn hab hmod _ (show affRefl n a b = affRefl n a b from rfl) f

theorem affLabel_affRefl_coeff {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℝ) {a b : ℤ}
    (hab : a < b) (hmod : ¬ a ≡ b [ZMOD n]) :
    affLabel hn (coeffFunctional n c) (affRefl n a b) =
      (∑ j ∈ Finset.Ico a b, c (affRes n (by omega) j)) / ((b - a : ℤ) : ℝ) := by
  rw [affLabel_affRefl hn _ hab hmod]
  simp only [coeffFunctional_root]

end TiltedCore
