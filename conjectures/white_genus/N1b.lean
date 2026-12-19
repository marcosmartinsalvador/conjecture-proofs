import conjectures.white_genus.N1
import conjectures.white_genus.Swap
import conjectures.white_genus.C2Base
import conjectures.white_genus.C2F4
import conjectures.white_genus.C2F0
import conjectures.white_genus.C2Small

/-!
# The case `n = 1`, `m ≡ 3 (mod 4)` (PROOF.md, section 6)

`m = 4 t + 3`. Here `(l - 2) (m + 1 - 2) = (l - 2) (4 t + 2)`.

* `l = m + 1` (`n1b_plus`): `M = m + 1 = 4 t + 4`. A base list on `ZMod M` (`baseList_F4` for
  `M = 8 q + 4`; `baseList_8, 16, 24, 32`; `baseList_F0` for `M = 8 q`, `q ≥ 5`) and
  `BaseList.rot` give a rotation system of `K_{m+1,m,1}` with all faces triangles and
  quadrangles. `(m + 1 - 2) (m - 1) = (4 t + 2)²` is divisible by `4`: `isMin_of_tight`.
* `l = m` (`n1b_base`): `K_{m,m-2,1}` has White's genus (`isMin_n1 m (m - 2)`, as
  `m - 2 ≡ 1 (mod 4)`). Exchange the first two parts (`Rot.swap`: a rotation system of
  `K_{m-2,m,1}` with the same number of faces) and add two vertices to the first part
  (`extend`, which needs no order between the parts; `m + 1` is even): a rotation system of
  `K_{m,m,1}` with `m + 1` more faces. Arithmetic: `W m (m - 2) 1 = 4 t² + t`
  (`(4 t + 1) (4 t) / 4`, exact), `W m m 1 = 4 t² + 3 t + 1` (`((4 t + 1) (4 t + 2) + 3) / 4`),
  and Euler's formula gives `IsMin` for the new system.
* `l = m + 2 j` and `l = m + 1 + 2 j`: `isMin_extend_many`.
-/

open Function

namespace WhiteGenus

private theorem n1b_list (M : ℕ) (hM : M % 4 = 0) (hM4 : 4 ≤ M) : Nonempty (BaseList M) := by
  obtain ⟨q, hq | hq⟩ : ∃ q, M = 8 * q + 4 ∨ M = 8 * q := ⟨M / 8, by omega⟩
  · rw [hq]; exact baseList_F4 q
  · rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with h | h | h | h | h
    · subst h; rw [hq]; exact baseList_8
    · subst h; rw [hq]; exact baseList_16
    · subst h; rw [hq]; exact baseList_24
    · subst h; rw [hq]; exact baseList_32
    · rw [hq]; exact baseList_F0 q h

/-- `K_{m+1,m,1}` for `m ≡ 3 (mod 4)`: all faces triangles and quadrangles. -/
theorem n1b_plus (m : ℕ) (hm : m % 4 = 3) :
    ∃ R : Rot (m + 1) m 1, 2 * R.faces = (m + 1) * (m + 1) + 2 * (m * 1) := by
  obtain ⟨L⟩ := n1b_list (m + 1) (by omega) (by omega)
  obtain ⟨R, hR⟩ := BaseList.rot (M := m + 1) (by omega) L
  exact ⟨R, hR⟩

/-- `K_{m,m,1}` for `m ≡ 3 (mod 4)` has White's genus. -/
theorem n1b_base (m : ℕ) (hm : m % 4 = 3) : ∃ R : Rot m m 1, IsMin R := by
  obtain ⟨t, rfl⟩ : ∃ t, m = 4 * t + 1 + 2 := ⟨m / 4, by omega⟩
  obtain ⟨R, hR⟩ := isMin_n1 (4 * t + 1 + 2) (4 * t + 1) (by omega) (by omega)
  obtain ⟨R', hR'⟩ := Rot.swap R
  obtain ⟨R'', hR''⟩ := extend (by omega) (by omega) (by omega) (by omega) R'
  refine ⟨R'', ?_⟩
  have hW1 : W (4 * t + 1 + 2) (4 * t + 1) 1 = 4 * (t * t) + t := by
    unfold W
    rw [show 4 * t + 1 + 2 - 2 = 4 * t + 1 by omega, show 4 * t + 1 + 1 - 2 = 4 * t by omega,
      show (4 * t + 1) * (4 * t) + 3 = 4 * (4 * (t * t) + t) + 3 by ring]
    omega
  have hW2 : W (4 * t + 1 + 2) (4 * t + 1 + 2) 1 = 4 * (t * t) + 3 * t + 1 := by
    unfold W
    rw [show 4 * t + 1 + 2 - 2 = 4 * t + 1 by omega, show 4 * t + 1 + 2 + 1 - 2 = 4 * t + 2 by omega,
      show (4 * t + 1) * (4 * t + 2) + 3 = 4 * (4 * (t * t) + 3 * t + 1) + 1 by ring]
    omega
  unfold IsMin at hR ⊢
  rw [hW1] at hR
  rw [hW2, hR'', hR']
  have e2 : (4 * t + 1 + 2) * (4 * t + 1 + 2) + (4 * t + 1 + 2) * 1 + (4 * t + 1 + 2) * 1 =
      16 * (t * t) + 32 * t + 15 := by ring
  rw [e2]
  rw [show (4 * t + 1 + 2) * (4 * t + 1) + (4 * t + 1 + 2) * 1 + (4 * t + 1) * 1 =
      16 * (t * t) + 24 * t + 7 by ring] at hR
  omega

/-- White's value is reached for `l ≥ m`, `n = 1`, `m ≡ 3 (mod 4)`. -/
theorem isMin_n1b (l m : ℕ) (hml : m ≤ l) (hm : m % 4 = 3) : ∃ R : Rot l m 1, IsMin R := by
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (l - m)
  · obtain rfl : l = m + 2 * j := by omega
    obtain ⟨R, hR⟩ := n1b_base m hm
    exact isMin_extend_many le_rfl (by omega) le_rfl (by omega) R hR j
  · obtain rfl : l = m + 1 + 2 * j := by omega
    obtain ⟨R, hR⟩ := n1b_plus m hm
    have h4 : ((m + 1 - 2) * (m + 1 - 2)) % 4 = 0 := by
      obtain ⟨a, ha⟩ : ∃ a, m + 1 - 2 = 2 * a := ⟨(m + 1 - 2) / 2, by omega⟩
      rw [ha, show 2 * a * (2 * a) = 4 * (a * a) by ring, Nat.mul_mod_right]
    have hmin : IsMin R := isMin_of_tight le_rfl (by omega) (by omega) R h4 hR
    exact isMin_extend_many le_rfl (by omega) (by omega) (by omega) R hmin j

end WhiteGenus
