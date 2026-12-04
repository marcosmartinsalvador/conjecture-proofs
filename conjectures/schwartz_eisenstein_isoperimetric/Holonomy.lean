import conjectures.schwartz_eisenstein_isoperimetric.Local

/-!
# The linear part of the folding map, in the dihedral group of order 6

Crossing a fold of class `d` multiplies by the reflection `sref d`; a rotation by `ω^k`
acts as `Rk k`. These identities are finite checks.
-/

namespace Schwartz

abbrev S3 := DihedralGroup 3

def sref (d : Fin 3) : S3 := DihedralGroup.sr ((d.val : ℕ) : ZMod 3)

def Rk (k : Fin 3) : S3 := DihedralGroup.r (-((k.val : ℕ) : ZMod 3))

/-- The element carried by an edge: `sref d` if it is a fold (in the chosen fold set),
else `1`. -/
def stepS (b : Bool) (d : Fin 3) : S3 := if b then sref d else 1

theorem sref_mul_self (d : Fin 3) : sref d * sref d = 1 := by
  revert d; decide

theorem stepS_mul_self (b : Bool) (d : Fin 3) : stepS b d * stepS b d = 1 := by
  revert b d; decide

/-- The product round a vertex is `1` exactly for the good patterns (only `→` is needed). -/
theorem cocycle6 (col : Fin 6 → Bool) (h : good6 col) :
    stepS (col 0 != col 1) 1 * stepS (col 1 != col 2) 2 * stepS (col 2 != col 3) 0 *
      stepS (col 3 != col 4) 1 * stepS (col 4 != col 5) 2 * stepS (col 5 != col 0) 0 = 1 := by
  unfold good6 at h
  revert col h; decide

theorem Rk_add (k l : Fin 3) : Rk (k + l) = Rk k * Rk l := by
  revert k l; decide

theorem Rk_zero : Rk 0 = 1 := by
  decide

theorem conj_sref (k d : Fin 3) : Rk k * sref d * (Rk k)⁻¹ = sref (d - k) := by
  revert k d; decide

/-- Going a third of the way round a star (two folds of consecutive classes) undoes a
rotation by `ω`. -/
theorem star_third (i : Fin 6) : sref (cl6 (i + 1)) * sref (cl6 (i + 2)) * Rk 1 = 1 := by
  revert i; decide

theorem conj_Rk_ne_one (x : S3) : x * Rk 1 * x⁻¹ ≠ 1 := by
  revert x; decide

end Schwartz
