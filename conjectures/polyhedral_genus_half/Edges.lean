import conjectures.polyhedral_genus_half.Pattern

/-! # The other edges: again exactly two triangles -/

namespace PolyhedralSurface

open Vtx

theorem two_XY {m j l : ℕ} (hm : 2 ≤ m) (h : ∃ z, T m (X j) (Y l) z) : Two m (X j) (Y l) := by
  have h : j < 4 * m ∧ l < 4 * m ∧ (j = l ∨ 2 * m ≤ j + l + 1 ∧ j + l ≤ 6 * m + 1 ∧
      (j + l = 2 * m ∨ j + l = 6 * m ∨ j = l + 1 ∨ 2 * m < j + l ∧ j + l < 6 * m ∧ j ≠ l + 2)) := by
    obtain ⟨z, h⟩ := h
    rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
  have aa : ∀ a b, a ≠ b → (∀ w, T m (X j) (Y l) w ↔ w = A a ∨ w = A b) →
      Two m (X j) (Y l) := fun a b hab h => ⟨A a, A b, by simpa using hab, h⟩
  have ay : ∀ a b, (∀ w, T m (X j) (Y l) w ↔ w = A a ∨ w = Y b) →
      Two m (X j) (Y l) := fun a b h => ⟨A a, Y b, by simp, h⟩
  have yy : ∀ a b, a ≠ b → (∀ w, T m (X j) (Y l) w ↔ w = Y a ∨ w = Y b) →
      Two m (X j) (Y l) := fun a b hab h => ⟨Y a, Y b, by simpa using hab, h⟩
  by_cases h0 : j = l
  · subst h0
    by_cases h1 : j ≤ 2 * m
    · by_cases h2 : j = m
      · refine ay (2 * m - j) (j - 1) ?_
        rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
      · refine ay (2 * m - j) (2 * m - j) ?_
        rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
    · by_cases h2 : j = 3 * m
      · refine ay (6 * m - j) (j - 1) ?_
        rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
      · refine ay (6 * m - j) (6 * m - j) ?_
        rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  by_cases h1 : j = l + 1
  · subst h1
    by_cases h2 : l + 1 = m
    · refine ay (4 * m - 1) m ?_
      rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
    by_cases h3 : l = m
    · refine ay (4 * m - 3) (m - 1) ?_
      rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
    by_cases h4 : l + 1 = 3 * m
    · refine ay 2 (3 * m) ?_
      rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
    by_cases h5 : l = 3 * m
    · refine ay 0 (3 * m - 1) ?_
      rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
    · refine aa (6 * m - 3 - 2 * l) (6 * m - 2 * l) (by omega) ?_
      rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  by_cases h2 : j + l = 2 * m
  · by_cases h3 : j = l + 2
    · refine yy j (j - 1) (by omega) ?_
      rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
    · refine ay (4 * m - 1) j ?_
      rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  by_cases h4 : j + l = 6 * m
  · by_cases h3 : j = l + 2
    · refine yy j (j - 1) (by omega) ?_
      rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
    · refine ay 0 j ?_
      rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  · refine aa (6 * m - j - l) (6 * m - 1 - j - l) (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega

theorem two_YY {m j l : ℕ} (hm : 2 ≤ m) (h : ∃ z, T m (Y j) (Y l) z) : Two m (Y j) (Y l) := by
  have h : j < 4 * m ∧ l < 4 * m ∧ j ≠ l ∧ (j + l = 2 * m ∨ j + l = 6 * m ∨
      j + 1 = l ∧ (l = m ∨ l = 3 * m) ∨ l + 1 = j ∧ (j = m ∨ j = 3 * m)) := by
    obtain ⟨z, h⟩ := h
    rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
  have xx : ∀ a b, a ≠ b → (∀ w, T m (Y j) (Y l) w ↔ w = X a ∨ w = X b) →
      Two m (Y j) (Y l) := fun a b hab h => ⟨X a, X b, by simpa using hab, h⟩
  by_cases h1 : j + l = 2 * m ∨ j + l = 6 * m
  · refine xx j l (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  · refine xx (max j l) (max j l + 1) (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega

theorem two_all {m : ℕ} (hm : 2 ≤ m) {x y : Vtx} (h : ∃ z, T m x y z) : Two m x y := by
  have h' : ∃ z, T m y x z := h.imp fun _ => T.swap
  rcases x with i | j | j <;> rcases y with i' | j' | j'
  · obtain ⟨z, h⟩ := h
    rcases z with i' | j' | j' <;> simp [T, Tri] at h
  · exact two_AX hm h
  · exact two_AY hm h
  · exact (two_AX hm h').symm
  · obtain ⟨z, h⟩ := h
    rcases z with i' | j' | j' <;> simp [T, Tri] at h
  · exact two_XY hm h
  · exact (two_AY hm h').symm
  · exact (two_XY hm h').symm
  · exact two_YY hm h

end PolyhedralSurface
