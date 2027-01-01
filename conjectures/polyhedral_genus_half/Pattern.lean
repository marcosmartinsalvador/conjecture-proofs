import conjectures.polyhedral_genus_half.Statement
import Mathlib.Tactic

/-! # The pattern of triangles is a closed surface -/

namespace PolyhedralSurface

/-- The vertices: `A i`, and two nearby copies `X j`, `Y j` of a point `j`. -/
inductive Vtx
  | A (i : ℕ)
  | X (j : ℕ)
  | Y (j : ℕ)
  deriving DecidableEq

open Vtx

/-- The triangles, each listed once. -/
def Tri (m : ℕ) : Vtx → Vtx → Vtx → Prop
  | A i, X j, Y l => i < 4 * m ∧ j < 4 * m ∧ l < 4 * m ∧
      ((j < l ∨ l + 3 ≤ j) ∧ (i + j + l + 1 = 6 * m ∨ i + j + l = 6 * m) ∨
        j = l + 1 ∧ (i + 2 * l + 3 = 6 * m ∨ i + 2 * l = 6 * m) ∨
        j = l ∧ (i + j = 2 * m ∨ i + j = 6 * m))
  | X p, Y j, Y l => p < 4 * m ∧ j < l ∧ l < 4 * m ∧
      ((j + l = 2 * m ∨ j + l = 6 * m) ∧ (p = j ∨ p = l) ∨
        j + 1 = l ∧ (l = m ∨ l = 3 * m) ∧ (p = l ∨ p = l + 1))
  | _, _, _ => False

/-- The faces: non-empty subsets of the triangles. -/
def Pat (m : ℕ) : Set (Finset Vtx) :=
  {s | s.Nonempty ∧ ∃ x y z, Tri m x y z ∧ s ⊆ {x, y, z}}

/-- `x y z` is a triangle, in any order. -/
def T (m : ℕ) (x y z : Vtx) : Prop :=
  Tri m x y z ∨ Tri m x z y ∨ Tri m y x z ∨ Tri m y z x ∨ Tri m z x y ∨ Tri m z y x

theorem T.swap {m : ℕ} {x y z : Vtx} (h : T m x y z) : T m y x z := by
  unfold T at *; tauto

theorem T.rot {m : ℕ} {x y z : Vtx} (h : T m x y z) : T m y z x := by
  unfold T at *; tauto

theorem T.swap' {m : ℕ} {x y z : Vtx} (h : T m x y z) : T m x z y := by
  unfold T at *; tauto

theorem Tri.ne {m : ℕ} {x y z : Vtx} (h : Tri m x y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rcases x with i | j | j <;> rcases y with i' | j' | j' <;> rcases z with i'' | j'' | j'' <;>
    simp [Tri] at h ⊢ <;> omega

theorem T.ne {m : ℕ} {x y z : Vtx} (h : T m x y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rcases h with h | h | h | h | h | h <;> have := h.ne <;> simp only [ne_eq] at this ⊢ <;>
    refine ⟨?_, ?_, ?_⟩ <;> tauto

theorem card3 {α : Type*} [DecidableEq α] {x y z : α} :
    ({x, y, z} : Finset α).card = 3 ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · have := Finset.card_le_two (a := x) (b := z)
      simp at h; omega
    · have := Finset.card_le_two (a := x) (b := y)
      rw [Finset.pair_comm y x, Finset.insert_idem] at h
      omega
    · have := Finset.card_le_two (a := x) (b := y)
      simp at h; omega
  · rintro ⟨h1, h2, h3⟩
    exact Finset.card_eq_three.2 ⟨x, y, z, h1, h2, h3, rfl⟩

theorem mem3 {m : ℕ} {x y z : Vtx} :
    (({x, y, z} : Finset Vtx).card = 3 ∧ {x, y, z} ∈ Pat m) ↔ T m x y z := by
  constructor
  · rintro ⟨h3, -, a, b, c, h, hs⟩
    obtain ⟨h1, h2, h3⟩ := card3.1 h3
    have hx : x ∈ ({a, b, c} : Finset Vtx) := hs (by simp)
    have hy : y ∈ ({a, b, c} : Finset Vtx) := hs (by simp)
    have hz : z ∈ ({a, b, c} : Finset Vtx) := hs (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    unfold T
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> tauto
  · intro h
    refine ⟨card3.2 h.ne, by simp, ?_⟩
    rcases h with h | h | h | h | h | h <;> exact ⟨_, _, _, h, by intro; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

theorem mem2 {m : ℕ} {x y : Vtx} : (x ≠ y ∧ {x, y} ∈ Pat m) ↔ ∃ z, T m x y z := by
  constructor
  · rintro ⟨h1, -, a, b, c, h, hs⟩
    have hx : x ∈ ({a, b, c} : Finset Vtx) := hs (by simp)
    have hy : y ∈ ({a, b, c} : Finset Vtx) := hs (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hT : T m a b c := Or.inl h
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | exact ⟨_, hT⟩
      | exact ⟨_, hT.swap⟩
      | exact ⟨_, hT.rot⟩
      | exact ⟨_, hT.swap'⟩
      | exact ⟨_, hT.rot.rot⟩
      | exact ⟨_, hT.rot.swap⟩
  · rintro ⟨z, h⟩
    obtain ⟨-, a, b, c, h', hs⟩ := (mem3.2 h).2
    exact ⟨h.ne.1, by simp, a, b, c, h', fun w hw => hs (by simp at hw ⊢; tauto)⟩

theorem mem1 {m : ℕ} {x : Vtx} : {x} ∈ Pat m ↔ ∃ y z, T m x y z := by
  constructor
  · rintro ⟨-, a, b, c, h, hs⟩
    have hx : x ∈ ({a, b, c} : Finset Vtx) := hs (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hT : T m a b c := Or.inl h
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, _, hT⟩
    · exact ⟨_, _, hT.rot⟩
    · exact ⟨_, _, hT.rot.rot⟩
  · rintro ⟨y, z, h⟩
    obtain ⟨-, a, b, c, h', hs⟩ := (mem3.2 h).2
    exact ⟨by simp, a, b, c, h', fun w hw => hs (by simp at hw ⊢; tauto)⟩

/-! ### Every edge lies in exactly two triangles -/

/-- There are exactly two ways to complete `x y` to a triangle. -/
def Two (m : ℕ) (x y : Vtx) : Prop := ∃ w₁ w₂, w₁ ≠ w₂ ∧ ∀ w, T m x y w ↔ w = w₁ ∨ w = w₂

theorem Two.symm {m : ℕ} {x y : Vtx} (h : Two m x y) : Two m y x := by
  obtain ⟨w₁, w₂, h1, h2⟩ := h
  exact ⟨w₁, w₂, h1, fun w => ⟨fun h => (h2 w).1 h.swap, fun h => ((h2 w).2 h).swap⟩⟩

theorem two_AX {m i j : ℕ} (hm : 2 ≤ m) (h : ∃ z, T m (A i) (X j) z) : Two m (A i) (X j) := by
  have h : i < 4 * m ∧ j < 4 * m ∧ 2 * m ≤ i + j ∧ i + j ≤ 6 * m ∧ i + 2 * j ≠ 6 * m ∧
      i + 2 * j ≠ 6 * m + 1 := by
    obtain ⟨z, h⟩ := h
    rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
  have two : ∀ a b, a ≠ b → (∀ w, T m (A i) (X j) w ↔ w = Y a ∨ w = Y b) →
      Two m (A i) (X j) := fun a b hab h => ⟨Y a, Y b, by simpa using hab, h⟩
  by_cases h1 : i + j = 2 * m
  · refine two j (4 * m - 1) (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  by_cases h2 : i + j = 6 * m
  · refine two j 0 (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  by_cases h3 : i + 2 * j + 1 = 6 * m
  · refine two (j + 1) (j - 1) (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  by_cases h4 : i + 2 * j = 6 * m + 2
  · refine two (j - 1) (j - 3) (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  · refine two (6 * m - i - j) (6 * m - 1 - i - j) (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega

theorem two_AY {m i l : ℕ} (hm : 2 ≤ m) (h : ∃ z, T m (A i) (Y l) z) : Two m (A i) (Y l) := by
  have h : i < 4 * m ∧ l < 4 * m ∧ 2 * m ≤ i + l ∧ i + l ≤ 6 * m ∧ i + 2 * l + 1 ≠ 6 * m ∧
      i + 2 * l + 2 ≠ 6 * m := by
    obtain ⟨z, h⟩ := h
    rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
  have two : ∀ a b, a ≠ b → (∀ w, T m (A i) (Y l) w ↔ w = X a ∨ w = X b) →
      Two m (A i) (Y l) := fun a b hab h => ⟨X a, X b, by simpa using hab, h⟩
  by_cases h1 : i + l = 2 * m
  · refine two l (4 * m - 1) (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  by_cases h2 : i + l = 6 * m
  · refine two l 0 (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  by_cases h3 : i + 2 * l + 3 = 6 * m
  · refine two (l + 1) (l + 3) (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  by_cases h4 : i + 2 * l = 6 * m
  · refine two (l - 1) (l + 1) (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega
  · refine two (6 * m - i - l) (6 * m - 1 - i - l) (by omega) ?_
    rintro (i' | j' | j') <;> simp [T, Tri] <;> omega

end PolyhedralSurface
