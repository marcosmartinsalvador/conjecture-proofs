import conjectures.polyhedral_genus_half.Pattern
import conjectures.polyhedral_genus_half.Key

/-! # No triangle of the pattern is crossed by an edge of the pattern -/

namespace PolyhedralSurface

open Vtx AlmostDisjoint

/-- the number of a vertex -/
def lab (m : ℕ) : Vtx → ℕ
  | A i => 8 * i + 4
  | X j => 8 * (4 * m + j) + 3
  | Y l => 8 * (4 * m + l) + 5

/-- the length -/
def len (m : ℕ) : ℕ := 8 * (14 * m + 1)

theorem free_intro {L : ℕ} {t₁ t₂ t₃ e₁ e₂ : ℕ} (h1 : t₁ < t₂) (h2 : t₂ < t₃) (h3 : e₁ < e₂)
    (h : ¬ Crossing L t₁ t₂ t₃ e₁ e₂) : Free L {t₁, t₂, t₃} {e₁, e₂} :=
  ⟨t₁, t₂, t₃, e₁, e₂, h1, h2, h3, rfl, rfl, h⟩

/-- what is used of an edge -/
def Edge (m : ℕ) : Vtx → Vtx → Prop
  | A i, X j => i < 4 * m ∧ j < 4 * m ∧ 2 * m ≤ i + j ∧ i + j ≤ 6 * m ∧ i + 2 * j ≠ 6 * m ∧
      i + 2 * j ≠ 6 * m + 1
  | A i, Y l => i < 4 * m ∧ l < 4 * m ∧ 2 * m ≤ i + l ∧ i + l ≤ 6 * m ∧ i + 2 * l + 1 ≠ 6 * m ∧
      i + 2 * l + 2 ≠ 6 * m
  | X j, Y l => j < 4 * m ∧ l < 4 * m ∧ (j = l ∨ j = l + 1 ∨
      2 * m ≤ j + l ∧ j + l ≤ 6 * m ∧ (j + l = 2 * m ∨ j + l = 6 * m ∨ j ≠ l + 2))
  | Y j, Y l => j < l ∧ l < 4 * m ∧ (j + l = 2 * m ∨ j + l = 6 * m ∨
      j + 1 = l ∧ (l = m ∨ l = 3 * m))
  | _, _ => False

theorem edge_of_T {m : ℕ} (hm : 2 ≤ m) {u v w : Vtx} (h : T m u v w) : Edge m u v ∨ Edge m v u := by
  rcases u with i | j | j <;> rcases v with i' | j' | j' <;> rcases w with i'' | l | l <;>
    simp [T, Tri] at h <;> simp only [Edge, false_or, or_false] <;> omega

theorem free_AXY {m i j l : ℕ} (hm : 2 ≤ m) (h : Tri m (A i) (X j) (Y l)) {u v : Vtx}
    (he : Edge m u v) (hu : u ≠ A i ∧ u ≠ X j ∧ u ≠ Y l) (hv : v ≠ A i ∧ v ≠ X j ∧ v ≠ Y l) :
    Free (len m) {lab m (A i), lab m (X j), lab m (Y l)} {lab m u, lab m v} := by
  simp only [Tri] at h
  rcases u with a | a | a <;> rcases v with b | b | b <;> simp only [Edge] at he <;>
    simp only [ne_eq, A.injEq, X.injEq, Y.injEq, reduceCtorEq, not_false_eq_true, true_and,
      and_true] at hu hv
  · -- edge `A a`, `X b`
    rcases le_or_gt j l with hjl | hjl
    · refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
    · rw [Finset.pair_comm (lab m (X j))]
      refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
  · -- edge `A a`, `Y b`
    rcases le_or_gt j l with hjl | hjl
    · refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
    · rw [Finset.pair_comm (lab m (X j))]
      refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
  · -- edge `X a`, `Y b`
    rcases le_or_gt a b with hab | hab
    · rcases le_or_gt j l with hjl | hjl
      · refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
          (by simp only [lab]; omega) ?_
        unfold Crossing
        simp only [lab, len]
        rintro (h1 | h1 | h1 | h1) <;> omega
      · rw [Finset.pair_comm (lab m (X j))]
        refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
          (by simp only [lab]; omega) ?_
        unfold Crossing
        simp only [lab, len]
        rintro (h1 | h1 | h1 | h1) <;> omega
    · rw [Finset.pair_comm (lab m (X a))]
      rcases le_or_gt j l with hjl | hjl
      · refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
          (by simp only [lab]; omega) ?_
        unfold Crossing
        simp only [lab, len]
        rintro (h1 | h1 | h1 | h1) <;> omega
      · rw [Finset.pair_comm (lab m (X j))]
        refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
          (by simp only [lab]; omega) ?_
        unfold Crossing
        simp only [lab, len]
        rintro (h1 | h1 | h1 | h1) <;> omega
  · -- edge `Y a`, `Y b`
    rcases le_or_gt j l with hjl | hjl
    · refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
    · rw [Finset.pair_comm (lab m (X j))]
      refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega

theorem free_XYY {m p j l : ℕ} (h : Tri m (X p) (Y j) (Y l)) {u v : Vtx}
    (he : Edge m u v) (hu : u ≠ X p ∧ u ≠ Y j ∧ u ≠ Y l) (hv : v ≠ X p ∧ v ≠ Y j ∧ v ≠ Y l) :
    Free (len m) {lab m (X p), lab m (Y j), lab m (Y l)} {lab m u, lab m v} := by
  simp only [Tri] at h
  have hp : p = j ∨ p = l ∨ p = l + 1 := by omega
  rcases u with a | a | a <;> rcases v with b | b | b <;> simp only [Edge] at he <;>
    simp only [ne_eq, X.injEq, Y.injEq, reduceCtorEq, not_false_eq_true, true_and,
      and_true] at hu hv
  · -- edge `A a`, `X b`
    rcases hp with hp | hp | hp
    · refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
    · rw [Finset.insert_comm (lab m (X p))]
      refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
    · rw [Finset.insert_comm (lab m (X p)), Finset.pair_comm (lab m (X p))]
      refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
  · -- edge `A a`, `Y b`
    rcases hp with hp | hp | hp
    · refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
    · rw [Finset.insert_comm (lab m (X p))]
      refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
    · rw [Finset.insert_comm (lab m (X p)), Finset.pair_comm (lab m (X p))]
      refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
  · -- edge `X a`, `Y b`
    rcases le_or_gt a b with hab | hab
    · rcases hp with hp | hp | hp
      · refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
          (by simp only [lab]; omega) ?_
        unfold Crossing
        simp only [lab, len]
        rintro (h1 | h1 | h1 | h1) <;> omega
      · rw [Finset.insert_comm (lab m (X p))]
        refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
          (by simp only [lab]; omega) ?_
        unfold Crossing
        simp only [lab, len]
        rintro (h1 | h1 | h1 | h1) <;> omega
      · rw [Finset.insert_comm (lab m (X p)), Finset.pair_comm (lab m (X p))]
        refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
          (by simp only [lab]; omega) ?_
        unfold Crossing
        simp only [lab, len]
        rintro (h1 | h1 | h1 | h1) <;> omega
    · rw [Finset.pair_comm (lab m (X a))]
      rcases hp with hp | hp | hp
      · refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
          (by simp only [lab]; omega) ?_
        unfold Crossing
        simp only [lab, len]
        rintro (h1 | h1 | h1 | h1) <;> omega
      · rw [Finset.insert_comm (lab m (X p))]
        refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
          (by simp only [lab]; omega) ?_
        unfold Crossing
        simp only [lab, len]
        rintro (h1 | h1 | h1 | h1) <;> omega
      · rw [Finset.insert_comm (lab m (X p)), Finset.pair_comm (lab m (X p))]
        refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
          (by simp only [lab]; omega) ?_
        unfold Crossing
        simp only [lab, len]
        rintro (h1 | h1 | h1 | h1) <;> omega
  · -- edge `Y a`, `Y b`
    rcases hp with hp | hp | hp
    · refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
    · rw [Finset.insert_comm (lab m (X p))]
      refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega
    · rw [Finset.insert_comm (lab m (X p)), Finset.pair_comm (lab m (X p))]
      refine free_intro (by simp only [lab]; omega) (by simp only [lab]; omega)
        (by simp only [lab]; omega) ?_
      unfold Crossing
      simp only [lab, len]
      rintro (h1 | h1 | h1 | h1) <;> omega

/-- No edge of the pattern crosses a triangle of the pattern. -/
theorem free_all {m : ℕ} (hm : 2 ≤ m) {x y z u v w : Vtx} (h : Tri m x y z) (he : T m u v w)
    (hu : u ≠ x ∧ u ≠ y ∧ u ≠ z) (hv : v ≠ x ∧ v ≠ y ∧ v ≠ z) :
    Free (len m) {lab m x, lab m y, lab m z} {lab m u, lab m v} := by
  have key : ∀ u v, Edge m u v → (u ≠ x ∧ u ≠ y ∧ u ≠ z) → (v ≠ x ∧ v ≠ y ∧ v ≠ z) →
      Free (len m) {lab m x, lab m y, lab m z} {lab m u, lab m v} := by
    intro u v he hu hv
    rcases x with i | j | j <;> rcases y with i' | j' | j' <;> rcases z with i'' | l | l <;>
      try (simp [Tri] at h; done)
    · exact free_AXY hm h he hu hv
    · exact free_XYY h he hu hv
  rcases edge_of_T hm he with he | he
  · exact key u v he hu hv
  · rw [Finset.pair_comm (lab m u)]
    exact key v u he hv hu

/-! ### The numbers are allowed and different -/

/-- the vertex with a given number -/
def unlab (m n : ℕ) : Vtx :=
  if n % 8 = 4 then A (n / 8) else if n % 8 = 3 then X (n / 8 - 4 * m) else Y (n / 8 - 4 * m)

theorem unlab_lab (m : ℕ) (v : Vtx) : unlab m (lab m v) = v := by
  rcases v with i | j | l <;> unfold unlab lab <;> simp only
  · rw [ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega

theorem lab_injective (m : ℕ) : Function.Injective (lab m) :=
  Function.LeftInverse.injective (unlab_lab m)

theorem nice_lab {m : ℕ} {x y z : Vtx} (h : T m x y z) : Nice (len m) (lab m x) := by
  rcases x with i | j | j <;> rcases y with i' | j' | j' <;> rcases z with i'' | l | l <;>
    simp [T, Tri] at h <;> simp only [Nice, lab, len] <;> omega

end PolyhedralSurface
