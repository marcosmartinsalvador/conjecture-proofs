import Mathlib
import conjectures.tree_product_linear_growth.Statement
import conjectures.tree_product_linear_growth.Ladder
import conjectures.tree_product_linear_growth.TreeMetric

/-!
`PROOF.md` (G1), in the form needed for the growth bound: a ball of the graph `ladder L 𝒜` lies
in a sub-level set of the explicit function `hb` (centre a base vertex) or `hr` (centre an
internal vertex of a rung). Both functions change by at most 1 along every edge.
-/

namespace TPLG

theorem hb_lip (x0 : ℕ) : ∀ u v : LV, LV.adj u v → hb x0 v ≤ hb x0 u + 1 ∧ hb x0 u ≤ hb x0 v + 1 := by
  intro u v h
  cases u with
  | base x =>
    cases v with
    | base y => simp only [hb, absd, LV.adj] at h ⊢; omega
    | rung a l i =>
      simp only [hb, absd, LV.adj] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · constructor
        · exact (min_le_left _ _).trans (by omega)
        · rw [min_def]; split_ifs <;> omega
      · constructor
        · exact (min_le_right _ _).trans (by omega)
        · rw [min_def]; split_ifs <;> omega
  | rung a l i =>
    cases v with
    | base y =>
      simp only [hb, absd, LV.adj] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · constructor
        · rw [min_def]; split_ifs <;> omega
        · exact (min_le_left _ _).trans (by omega)
      · constructor
        · rw [min_def]; split_ifs <;> omega
        · exact (min_le_right _ _).trans (by omega)
    | rung a' l' i' =>
      simp only [LV.adj] at h
      obtain ⟨rfl, rfl, h⟩ := h
      simp only [hb, absd]
      constructor
      · rw [min_def, min_def]; split_ifs <;> omega
      · rw [min_def, min_def]; split_ifs <;> omega

theorem absd_comm (a b : ℕ) : absd a b = absd b a := by
  simp only [absd]; omega

theorem min_lip (c d x x' y y' : ℕ) (hx : x' ≤ x + 1) (hy : y' ≤ y + 1) :
    min (c + x') (d + y') ≤ min (c + x) (d + y) + 1 := by
  rcases le_total (c + x) (d + y) with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by omega)
  · rw [min_eq_right h]; exact (min_le_right _ _).trans (by omega)

/-- Away from the rung of `(a0, l0)`, `hr` is a minimum of two shifted copies of `hb`. -/
def hrAway (a0 l0 i0 : ℕ) (v : LV) : ℕ := min (i0 + hb a0 v) ((l0 - i0) + hb (a0 + l0) v)

theorem hr_base (a0 l0 i0 y : ℕ) : hr a0 l0 i0 (.base y) = hrAway a0 l0 i0 (.base y) := by
  simp only [hr, hrAway, hb, absd_comm a0 y, absd_comm (a0 + l0) y]

theorem hr_rung_ne (a0 l0 i0 a l i : ℕ) (hA : ¬(a = a0 ∧ l = l0)) :
    hr a0 l0 i0 (.rung a l i) = hrAway a0 l0 i0 (.rung a l i) := by
  simp only [hr, hrAway, hA, ↓reduceIte]

theorem hr_rung_eq (a0 l0 i0 i : ℕ) : hr a0 l0 i0 (.rung a0 l0 i) = absd i i0 := by
  simp [hr]

theorem hrAway_lip (a0 l0 i0 : ℕ) (u v : LV) (h : LV.adj u v) :
    hrAway a0 l0 i0 v ≤ hrAway a0 l0 i0 u + 1 :=
  min_lip _ _ _ _ _ _ (hb_lip a0 u v h).1 (hb_lip (a0 + l0) u v h).1

theorem hrAway_base_a0 (a0 l0 i0 : ℕ) (h1 : i0 < l0) : hrAway a0 l0 i0 (.base a0) = i0 := by
  simp only [hrAway, hb, absd]; rw [min_def]; split_ifs <;> omega

theorem hrAway_base_a0l0 (a0 l0 i0 : ℕ) (h1 : i0 < l0) :
    hrAway a0 l0 i0 (.base (a0 + l0)) = l0 - i0 := by
  simp only [hrAway, hb, absd]; rw [min_def]; split_ifs <;> omega

theorem hr_lip (a0 l0 i0 : ℕ) (h0 : 0 < i0) (h1 : i0 < l0) :
    ∀ u v : LV, LV.adj u v → hr a0 l0 i0 v ≤ hr a0 l0 i0 u + 1 := by
  intro u v h
  cases u with
  | base x =>
    cases v with
    | base y => rw [hr_base, hr_base]; exact hrAway_lip a0 l0 i0 _ _ h
    | rung a l i =>
      rw [hr_base]
      by_cases hA : a = a0 ∧ l = l0
      · obtain ⟨rfl, rfl⟩ := hA
        rw [hr_rung_eq]
        simp only [LV.adj] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hrAway_base_a0 _ _ _ h1]; simp only [absd]; omega
        · rw [hrAway_base_a0l0 _ _ _ h1]; simp only [absd]; omega
      · rw [hr_rung_ne _ _ _ _ _ _ hA]; exact hrAway_lip a0 l0 i0 _ _ h
  | rung a l i =>
    cases v with
    | base y =>
      rw [hr_base]
      by_cases hA : a = a0 ∧ l = l0
      · obtain ⟨rfl, rfl⟩ := hA
        rw [hr_rung_eq]
        simp only [LV.adj] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hrAway_base_a0 _ _ _ h1]; simp only [absd]; omega
        · rw [hrAway_base_a0l0 _ _ _ h1]; simp only [absd]; omega
      · rw [hr_rung_ne _ _ _ _ _ _ hA]; exact hrAway_lip a0 l0 i0 _ _ h
    | rung a' l' i' =>
      have h' := h
      simp only [LV.adj] at h'
      obtain ⟨rfl, rfl, h'⟩ := h'
      by_cases hA : a = a0 ∧ l = l0
      · obtain ⟨rfl, rfl⟩ := hA
        rw [hr_rung_eq, hr_rung_eq]; simp only [absd]; omega
      · rw [hr_rung_ne _ _ _ _ _ _ hA, hr_rung_ne _ _ _ _ _ _ hA]
        exact hrAway_lip a0 l0 i0 _ _ h

/-- The ball of radius `r` around the base vertex `x0` lies in `{hb x0 ≤ r}`. -/
theorem hb_ball (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) (x0 : ℕ) (hx : x0 ≤ L) (r : ℕ)
    (u : LVert L 𝒜) (hu : u ∈ closedBall (ladder L 𝒜) (baseV L 𝒜 x0 hx) r) :
    hb x0 u.1 ≤ r := by
  obtain ⟨p, hp⟩ := hu
  have := le_add_length_of_lipschitz (ladder L 𝒜) (fun w => hb x0 w.1)
    (fun u v h => (hb_lip x0 u.1 v.1 h).1) p
  have hc : hb x0 (baseV L 𝒜 x0 hx).1 = 0 := by simp [baseV, hb, absd]
  simp only [hc] at this
  omega

/-- The ball of radius `r` around the internal vertex `i0` of the rung of `(a0, l0)` lies in
`{hr a0 l0 i0 ≤ r}`. -/
theorem hr_ball (L : ℕ) (𝒜 : Finset (ℕ × ℕ)) (a0 l0 i0 : ℕ)
    (hv : (LV.rung a0 l0 i0).Valid L 𝒜) (r : ℕ)
    (u : LVert L 𝒜) (hu : u ∈ closedBall (ladder L 𝒜) ⟨.rung a0 l0 i0, hv⟩ r) :
    hr a0 l0 i0 u.1 ≤ r := by
  obtain ⟨p, hp⟩ := hu
  have h0 : 0 < i0 := hv.2.1
  have h1 : i0 < l0 := hv.2.2
  have := le_add_length_of_lipschitz (ladder L 𝒜) (fun w => hr a0 l0 i0 w.1)
    (fun u v h => hr_lip a0 l0 i0 h0 h1 u.1 v.1 h) p
  have hc : hr a0 l0 i0 (LV.rung a0 l0 i0) = 0 := by simp [hr, absd]
  simp only [hc] at this
  omega

end TPLG
