import conjectures.white_genus.BothOdd
import conjectures.white_genus.Ringel

/-!
# Smallest part one, even middle part: what follows from the results already proved

`K_{l,m,1}` with `m` even.

* `m = 2`: the wheel `K_{2,2,1}` is planar (five faces, checked by `decide +kernel`), and
  `isMin_from_tight` gives every `l ≥ 2` (`isMin_l21`).
* `m ≥ 4`, `l ≥ m`, `l ≢ 2 (mod 4)` (`isMin_n1_even`): start from a rotation system of
  `K_{m,m-1,1}` of White's genus (`isMin_both_odd`; its defect is `0`, because
  `4 ∣ (m - 2) (m - 2)`). Read with the first two parts exchanged (`Rot.swap`) it is a rotation
  system of `K_{m-1,m,1}` with defect `1`. Adding `j = l - m + 1` rows (`dsum_rows`) costs
  `dmin (j + 2) (m + 1)`, and `1 + dmin (j + 2) (m + 1) ≡ dmin l (m + 1) (mod 4)`; the two
  sides are equal unless `dmin l (m + 1) = 0`, that is unless `l ≡ 2 (mod 4)`.

The case `l ≡ 2 (mod 4)` (where White's bound is an integer before rounding) is not covered
here.
-/

namespace WhiteGenus

def seedL2_2_1 : List (List ℕ) := [[2,3,4],[2,4,3],[0,4,1,3],[0,2,1],[0,1,2]]

/-- A planar rotation system of the wheel `K_{2,2,1}`. -/
def seedR2_2_1 : Rot 2 2 1 :=
  seedMk 2 2 1 (by norm_num) seedL2_2_1 (by decide +kernel) (by decide +kernel)

theorem seedR2_2_1_faces : seedR2_2_1.faces = 5 :=
  seed_faces seedR2_2_1 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- White's value for `K_{l,2,1}`, `l ≥ 2`. -/
theorem isMin_l21 (l : ℕ) (hl : 2 ≤ l) : ∃ R : Rot l 2 1, IsMin R :=
  isMin_from_tight (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) seedR2_2_1
    (by rw [seedR2_2_1_faces]) (by norm_num) l hl

private lemma n1e_dmin (j m : ℕ) (hm : 4 ≤ m) (hm2 : m % 2 = 0) (hl4 : (m - 1 + j) % 4 ≠ 2) :
    dmin (j + 2) (m + 1) + 1 ≤ dmin (m - 1 + j) (m + 1) := by
  rw [dmin_mod, dmin_mod]
  have h1 : (j + 2 - 2) % 4 = j % 4 := by rw [Nat.add_sub_cancel]
  have h2 : (m + 1 - 2) % 4 = (m - 1) % 4 := by congr 1
  have h3 : (m - 1 + j - 2) % 4 = (j % 4 + (m - 1) % 4 + 2) % 4 := by omega
  rw [h1, h2, h3]
  have ha : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hu : (m - 1) % 4 = 1 ∨ (m - 1) % 4 = 3 := by omega
  have hne : (j % 4 + (m - 1) % 4 + 2) % 4 ≠ 0 := by omega
  generalize j % 4 = a at *
  generalize (m - 1) % 4 = u at *
  rcases hu with rfl | rfl <;> interval_cases a <;> simp_all

/-- White's value for `K_{l,m,1}`, `m ≥ 4` even, `l ≥ m`, `l ≢ 2 (mod 4)`. -/
theorem isMin_n1_even (l m : ℕ) (hm : 4 ≤ m) (hm2 : m % 2 = 0) (hml : m ≤ l) (hl4 : l % 4 ≠ 2) :
    ∃ R : Rot l m 1, IsMin R := by
  obtain ⟨R₀, h₀⟩ := isMin_both_odd m (m - 1) 1 le_rfl (by omega) (by omega) (by omega)
    (by norm_num)
  have d₀ := defect_of_isMin (by omega) (by omega) R₀ h₀
  obtain ⟨R₁, h₁⟩ := R₀.swap
  obtain ⟨j, rfl⟩ : ∃ j, l = (m - 1) + j := ⟨l - (m - 1), by omega⟩
  obtain ⟨R₂, h₂⟩ := dsum_rows (by omega) (by omega) R₁ j (by omega)
  refine ⟨R₂, isMin_of_defect le_rfl (by omega) hml R₂ ?_⟩
  have hd := n1e_dmin j m hm hm2 hl4
  have e : m - 1 + 1 = m := by omega
  rw [e] at d₀
  have e0 : dmin m m = 0 := by
    unfold dmin
    obtain ⟨g, rfl⟩ : ∃ g, m = 2 * g + 2 := ⟨(m - 2) / 2, by omega⟩
    rw [show (2 * g + 2 - 2) * (2 * g + 2 - 2) = 4 * (g * g) by rw [Nat.add_sub_cancel]; ring,
      Nat.mul_mod_right]
  have e1 : (m - 1) * (m + 1) + 1 = m * m := by
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [e0] at d₀
  rw [h₁] at h₂
  generalize (m - 1 + j) * (m + 1) = A at *
  generalize (m - 1) * (m + 1) = B at *
  generalize m * m = C at *
  generalize dmin (j + 2) (m + 1) = dj at *
  generalize dmin (m - 1 + j) (m + 1) = dL at *
  omega

end WhiteGenus
