import conjectures.polyhedral_genus_half.Pattern

/-! # The triangles around a vertex form one cycle, and the surface is connected -/

namespace PolyhedralSurface

open Vtx

theorem link_adj {m : ℕ} {v a b : Vtx} : (linkGraph (Pat m) v).Adj a b ↔ T m v a b := mem3

theorem edge_adj {m : ℕ} {a b : Vtx} : (edgeGraph (Pat m)).Adj a b ↔ ∃ z, T m a b z := mem2

/-- If every point other than `base` has a neighbour closer to `base`, all are reachable. -/
theorem reach_of_measure {α : Type*} {G : SimpleGraph α} {S : α → Prop} {base : α} (μ : α → ℕ)
    (h : ∀ a, S a → a = base ∨ ∃ b, S b ∧ G.Adj b a ∧ μ b < μ a) :
    ∀ a, S a → G.Reachable base a := by
  have key : ∀ n a, μ a = n → S a → G.Reachable base a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha hS
      rcases h a hS with rfl | ⟨b, hb, hab, hlt⟩
      · exact SimpleGraph.Reachable.refl _
      · exact (ih (μ b) (ha ▸ hlt) b rfl hb).trans hab.reachable
  exact fun a hS => key _ a rfl hS

/-- the same, with the neighbours read off from the triangles at `v` -/
theorem link_reach {m : ℕ} {v base : Vtx} (μ : Vtx → ℕ)
    (h : ∀ a, (∃ z, T m v a z) → a = base ∨ ∃ b, T m v b a ∧ μ b < μ a) :
    ∀ a, (∃ z, T m v a z) → (linkGraph (Pat m) v).Reachable base a :=
  reach_of_measure μ fun a ha => (h a ha).imp id fun ⟨b, hb, hlt⟩ =>
    ⟨b, ⟨a, hb⟩, link_adj.2 hb, hlt⟩

/-- distance functions along the ring of triangles at a vertex -/
def muXlow (m j : ℕ) : Vtx → ℕ
  | A i => 2 * i + 1
  | X _ => 0
  | Y l => if l = j then 0 else 2 * (6 * m - j - l)

@[inherit_doc muXlow]
def muXhigh (m j : ℕ) : Vtx → ℕ
  | A i => 2 * (6 * m - j - i) + 1
  | X _ => 0
  | Y l => if l = j then 0 else 2 * l + 2

@[inherit_doc muXlow]
def muYlow (m l : ℕ) : Vtx → ℕ
  | A i => 2 * i + 1
  | X j => if j = l then 0 else 2 * (6 * m - l - j)
  | Y l' => if l + l' = 2 * m then 1 else 20 * m

@[inherit_doc muXlow]
def muYhigh (m l : ℕ) : Vtx → ℕ
  | A i => 2 * (6 * m - l - i) + 1
  | X j => if j = l then 0 else 2 * j + 2
  | Y l' => if l + l' = 6 * m then 1 else 20 * m

theorem link_X_low {m j : ℕ} (hm : 2 ≤ m) (hj : j ≤ 2 * m) :
    ∀ a, (∃ z, T m (X j) a z) → (linkGraph (Pat m) (X j)).Reachable (Y j) a := by
  refine link_reach (muXlow m j) ?_
  rintro a ⟨z, h⟩
  rcases a with i | l | l
  · right
    have h : i < 4 * m ∧ 2 * m ≤ i + j ∧ i + j ≤ 6 * m ∧ i + 2 * j ≠ 6 * m ∧
      i + 2 * j ≠ 6 * m + 1 := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h1 : i + j = 2 * m
    · exact ⟨Y j, by simp [T, Tri]; omega, by simp [muXlow]⟩
    by_cases h2 : i + 2 * j = 6 * m + 2
    · refine ⟨Y (j - 1), by simp [T, Tri]; omega, ?_⟩
      show (if j - 1 = j then 0 else 2 * (6 * m - j - (j - 1))) < 2 * i + 1
      split_ifs <;> omega
    · refine ⟨Y (6 * m - j - i), by simp [T, Tri]; omega, ?_⟩
      show (if 6 * m - j - i = j then 0 else 2 * (6 * m - j - (6 * m - j - i))) < 2 * i + 1
      split_ifs <;> omega
  · rcases z with i' | j' | j' <;> simp [T, Tri] at h
  · by_cases h0 : l = j
    · exact Or.inl (by rw [h0])
    right
    have h : l < 4 * m ∧ (j + l = 2 * m ∨ j = l + 1 ∧ m ≤ j ∨
        2 * m < j + l ∧ j + l < 6 * m ∧ j ≠ l + 2) := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h1 : j + l = 2 * m
    · refine ⟨Y j, by simp [T, Tri]; omega, ?_⟩
      show (if j = j then 0 else _) < (if l = j then 0 else 2 * (6 * m - j - l))
      rw [ite_eq_left rfl, ite_eq_right h0]; omega
    by_cases h2 : j = l + 1
    · refine ⟨A (6 * m - 1 - 2 * j), by simp [T, Tri]; omega, ?_⟩
      show 2 * (6 * m - 1 - 2 * j) + 1 < (if l = j then 0 else 2 * (6 * m - j - l))
      rw [ite_eq_right h0]; omega
    · refine ⟨A (6 * m - 1 - j - l), by simp [T, Tri]; omega, ?_⟩
      show 2 * (6 * m - 1 - j - l) + 1 < (if l = j then 0 else 2 * (6 * m - j - l))
      rw [ite_eq_right h0]; omega

theorem link_X_high {m j : ℕ} (hm : 2 ≤ m) (hj : 2 * m < j) :
    ∀ a, (∃ z, T m (X j) a z) → (linkGraph (Pat m) (X j)).Reachable (Y j) a := by
  refine link_reach (muXhigh m j) ?_
  rintro a ⟨z, h⟩
  rcases a with i | l | l
  · right
    have h : j < 4 * m ∧ i < 4 * m ∧ 2 * m ≤ i + j ∧ i + j ≤ 6 * m ∧ i + 2 * j ≠ 6 * m ∧
      i + 2 * j ≠ 6 * m + 1 := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h1 : i + j = 6 * m
    · exact ⟨Y j, by simp [T, Tri]; omega, by simp [muXhigh]⟩
    by_cases h2 : i + 2 * j + 1 = 6 * m
    · refine ⟨Y (j - 1), by simp [T, Tri]; omega, ?_⟩
      show (if j - 1 = j then 0 else 2 * (j - 1) + 2) < 2 * (6 * m - j - i) + 1
      split_ifs <;> omega
    · refine ⟨Y (6 * m - 1 - j - i), by simp [T, Tri]; omega, ?_⟩
      show (if 6 * m - 1 - j - i = j then 0 else 2 * (6 * m - 1 - j - i) + 2) <
        2 * (6 * m - j - i) + 1
      split_ifs <;> omega
  · rcases z with i' | j' | j' <;> simp [T, Tri] at h
  · by_cases h0 : l = j
    · exact Or.inl (by rw [h0])
    right
    have h : j < 4 * m ∧ l < 4 * m ∧ (j + l = 6 * m ∨ j = l + 1 ∧ j ≤ 3 * m + 1 ∨
        2 * m < j + l ∧ j + l < 6 * m ∧ j ≠ l + 2) := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h1 : j + l = 6 * m
    · refine ⟨Y j, by simp [T, Tri]; omega, ?_⟩
      show (if j = j then 0 else _) < (if l = j then 0 else 2 * l + 2)
      rw [ite_eq_left rfl, ite_eq_right h0]; omega
    by_cases h2 : j = l + 1
    · refine ⟨A (6 * m + 2 - 2 * j), by simp [T, Tri]; omega, ?_⟩
      show 2 * (6 * m - j - (6 * m + 2 - 2 * j)) + 1 < (if l = j then 0 else 2 * l + 2)
      rw [ite_eq_right h0]; omega
    · refine ⟨A (6 * m - j - l), by simp [T, Tri]; omega, ?_⟩
      show 2 * (6 * m - j - (6 * m - j - l)) + 1 < (if l = j then 0 else 2 * l + 2)
      rw [ite_eq_right h0]; omega

theorem link_Y_low {m l : ℕ} (hm : 2 ≤ m) (hl : l ≤ 2 * m) :
    ∀ a, (∃ z, T m (Y l) a z) → (linkGraph (Pat m) (Y l)).Reachable (X l) a := by
  refine link_reach (muYlow m l) ?_
  rintro a ⟨z, h⟩
  rcases a with i | j | l'
  · right
    have h : i < 4 * m ∧ 2 * m ≤ i + l ∧ i + l ≤ 6 * m ∧ i + 2 * l + 1 ≠ 6 * m ∧
      i + 2 * l + 2 ≠ 6 * m := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h1 : i + l = 2 * m
    · exact ⟨X l, by simp [T, Tri]; omega, by simp [muYlow]⟩
    by_cases h2 : i + 2 * l = 6 * m
    · refine ⟨X (l + 1), by simp [T, Tri]; omega, ?_⟩
      show (if l + 1 = l then 0 else 2 * (6 * m - l - (l + 1))) < 2 * i + 1
      split_ifs <;> omega
    · refine ⟨X (6 * m - l - i), by simp [T, Tri]; omega, ?_⟩
      show (if 6 * m - l - i = l then 0 else 2 * (6 * m - l - (6 * m - l - i))) < 2 * i + 1
      split_ifs <;> omega
  · by_cases h0 : j = l
    · exact Or.inl (by rw [h0])
    right
    have h : j < 4 * m ∧ (j + l = 2 * m ∨ j = l + 1 ∧ m ≤ j ∨
        2 * m < j + l ∧ j + l < 6 * m ∧ j ≠ l + 2) := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h1 : j + l = 2 * m
    · refine ⟨Y (2 * m - l), by simp [T, Tri]; omega, ?_⟩
      show (if l + (2 * m - l) = 2 * m then 1 else 20 * m) < (if j = l then 0 else
        2 * (6 * m - l - j))
      rw [ite_eq_left (by omega), ite_eq_right h0]; omega
    by_cases h2 : j = l + 1
    · refine ⟨A (6 * m - 3 - 2 * l), by simp [T, Tri]; omega, ?_⟩
      show 2 * (6 * m - 3 - 2 * l) + 1 < (if j = l then 0 else 2 * (6 * m - l - j))
      rw [ite_eq_right h0]; omega
    · refine ⟨A (6 * m - 1 - l - j), by simp [T, Tri]; omega, ?_⟩
      show 2 * (6 * m - 1 - l - j) + 1 < (if j = l then 0 else 2 * (6 * m - l - j))
      rw [ite_eq_right h0]; omega
  · right
    have h : l' < 4 * m ∧ (l + l' = 2 * m ∧ l ≠ l' ∨ l + 1 = l' ∧ l' = m ∨ l' + 1 = l ∧ l = m) := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h1 : l + l' = 2 * m
    · refine ⟨X l, by simp [T, Tri]; omega, ?_⟩
      show (if l = l then 0 else _) < (if l + l' = 2 * m then 1 else 20 * m)
      rw [ite_eq_left rfl]; split_ifs <;> omega
    · refine ⟨X m, by simp [T, Tri]; omega, ?_⟩
      show (if m = l then 0 else 2 * (6 * m - l - m)) < (if l + l' = 2 * m then 1 else 20 * m)
      rw [ite_eq_right h1]; split_ifs <;> omega

theorem link_Y_high {m l : ℕ} (hm : 2 ≤ m) (hl : 2 * m < l) :
    ∀ a, (∃ z, T m (Y l) a z) → (linkGraph (Pat m) (Y l)).Reachable (X l) a := by
  refine link_reach (muYhigh m l) ?_
  rintro a ⟨z, h⟩
  rcases a with i | j | l'
  · right
    have h : l < 4 * m ∧ i < 4 * m ∧ 2 * m ≤ i + l ∧ i + l ≤ 6 * m ∧ i + 2 * l + 1 ≠ 6 * m ∧
      i + 2 * l + 2 ≠ 6 * m := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h1 : i + l = 6 * m
    · exact ⟨X l, by simp [T, Tri]; omega, by simp [muYhigh]⟩
    by_cases h2 : i + 2 * l + 3 = 6 * m
    · refine ⟨X (l + 1), by simp [T, Tri]; omega, ?_⟩
      show (if l + 1 = l then 0 else 2 * (l + 1) + 2) < 2 * (6 * m - l - i) + 1
      split_ifs <;> omega
    · refine ⟨X (6 * m - 1 - l - i), by simp [T, Tri]; omega, ?_⟩
      show (if 6 * m - 1 - l - i = l then 0 else 2 * (6 * m - 1 - l - i) + 2) <
        2 * (6 * m - l - i) + 1
      split_ifs <;> omega
  · by_cases h0 : j = l
    · exact Or.inl (by rw [h0])
    right
    have h : l < 4 * m ∧ j < 4 * m ∧ (j + l = 6 * m ∨ j = l + 1 ∧ l ≤ 3 * m ∨
        2 * m < j + l ∧ j + l < 6 * m ∧ j ≠ l + 2) := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h1 : j + l = 6 * m
    · refine ⟨Y (6 * m - l), by simp [T, Tri]; omega, ?_⟩
      show (if l + (6 * m - l) = 6 * m then 1 else 20 * m) < (if j = l then 0 else 2 * j + 2)
      rw [ite_eq_left (by omega), ite_eq_right h0]; omega
    by_cases h2 : j = l + 1
    · refine ⟨A (6 * m - 2 * l), by simp [T, Tri]; omega, ?_⟩
      show 2 * (6 * m - l - (6 * m - 2 * l)) + 1 < (if j = l then 0 else 2 * j + 2)
      rw [ite_eq_right h0]; omega
    · refine ⟨A (6 * m - l - j), by simp [T, Tri]; omega, ?_⟩
      show 2 * (6 * m - l - (6 * m - l - j)) + 1 < (if j = l then 0 else 2 * j + 2)
      rw [ite_eq_right h0]; omega
  · right
    have h : l < 4 * m ∧ l' < 4 * m ∧ (l + l' = 6 * m ∧ l ≠ l' ∨ l + 1 = l' ∧ l' = 3 * m ∨
        l' + 1 = l ∧ l = 3 * m) := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h1 : l + l' = 6 * m
    · refine ⟨X l, by simp [T, Tri]; omega, ?_⟩
      show (if l = l then 0 else _) < (if l + l' = 6 * m then 1 else 20 * m)
      rw [ite_eq_left rfl]; split_ifs <;> omega
    · refine ⟨X (3 * m), by simp [T, Tri]; omega, ?_⟩
      show (if 3 * m = l then 0 else 2 * (3 * m) + 2) < (if l + l' = 6 * m then 1 else 20 * m)
      rw [ite_eq_right h1]; split_ifs <;> omega

/-- distance along the ring of triangles at `A i` -/
def muA (m i : ℕ) : Vtx → ℕ
  | A _ => 0
  | X j => 2 * j + 1
  | Y l => 2 * (6 * m - i - l)

theorem link_A {m i : ℕ} (hm : 2 ≤ m) (hi : i < 4 * m) :
    ∃ base, ∀ a, (∃ z, T m (A i) a z) → (linkGraph (Pat m) (A i)).Reachable base a := by
  refine ⟨if i ≤ 2 * m then X (2 * m - i) else Y (6 * m - i), link_reach (muA m i) ?_⟩
  rintro a ⟨z, h⟩
  rcases a with i' | j | l
  · rcases z with i' | j' | j' <;> simp [T, Tri] at h
  · have h : j < 4 * m ∧ 2 * m ≤ i + j ∧ i + j ≤ 6 * m ∧ i + 2 * j ≠ 6 * m ∧
      i + 2 * j ≠ 6 * m + 1 := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h0 : i + j = 2 * m
    · left
      rw [ite_eq_left (by omega)]; congr 1; omega
    right
    by_cases h1 : i + 2 * j = 6 * m + 2
    · refine ⟨Y (j - 1), by simp [T, Tri]; omega, ?_⟩
      show 2 * (6 * m - i - (j - 1)) < 2 * j + 1
      omega
    · refine ⟨Y (6 * m - i - j), by simp [T, Tri]; omega, ?_⟩
      show 2 * (6 * m - i - (6 * m - i - j)) < 2 * j + 1
      omega
  · have h : l < 4 * m ∧ 2 * m ≤ i + l ∧ i + l ≤ 6 * m ∧ i + 2 * l + 1 ≠ 6 * m ∧
      i + 2 * l + 2 ≠ 6 * m := by
      rcases z with i' | j' | j' <;> simp [T, Tri] at h <;> omega
    by_cases h0 : i + l = 6 * m
    · left
      rw [ite_eq_right (by omega)]; congr 1; omega
    right
    by_cases h1 : i + 2 * l + 3 = 6 * m
    · refine ⟨X (l + 1), by simp [T, Tri]; omega, ?_⟩
      show 2 * (l + 1) + 1 < 2 * (6 * m - i - l)
      omega
    · refine ⟨X (6 * m - 1 - i - l), by simp [T, Tri]; omega, ?_⟩
      show 2 * (6 * m - 1 - i - l) + 1 < 2 * (6 * m - i - l)
      omega

/-- the triangles around any vertex form one ring -/
theorem link_all {m : ℕ} (hm : 2 ≤ m) {v a b : Vtx} (ha : ∃ z, T m v a z) (hb : ∃ z, T m v b z) :
    (linkGraph (Pat m) v).Reachable a b := by
  obtain ⟨base, hbase⟩ : ∃ base, ∀ a, (∃ z, T m v a z) →
      (linkGraph (Pat m) v).Reachable base a := by
    rcases v with i | j | l
    · refine link_A hm ?_
      obtain ⟨z, h⟩ := ha
      rcases a with i' | j' | j' <;> rcases z with i'' | j'' | j'' <;> simp [T, Tri] at h <;> omega
    · rcases le_or_gt j (2 * m) with h | h
      · exact ⟨_, link_X_low hm h⟩
      · exact ⟨_, link_X_high hm h⟩
    · rcases le_or_gt l (2 * m) with h | h
      · exact ⟨_, link_Y_low hm h⟩
      · exact ⟨_, link_Y_high hm h⟩
  exact (hbase a ha).symm.trans (hbase b hb)

/-! ### The surface is connected -/

/-- the vertices that are used -/
def Used (m : ℕ) : Vtx → Prop
  | A i => i < 4 * m
  | X j => j < 4 * m
  | Y l => l < 4 * m

theorem used_of_T {m : ℕ} {a b c : Vtx} (h : T m a b c) : Used m a := by
  rcases a with i | j | j <;> rcases b with i' | j' | j' <;> rcases c with i'' | j'' | j'' <;>
    simp [T, Tri] at h <;> simp only [Used] <;> omega

/-- distance from `A (2 m)` -/
def muE (m : ℕ) : Vtx → ℕ
  | A i => if i = 2 * m then 0 else 4
  | X j => if j = 2 * m then 3 else 1
  | Y _ => 2

theorem edge_reach {m : ℕ} (hm : 2 ≤ m) :
    ∀ a, Used m a → (edgeGraph (Pat m)).Reachable (A (2 * m)) a := by
  refine reach_of_measure (muE m) ?_
  have rung : ∀ j, j < 4 * m → ∃ z, T m (Y j) (X j) z := by
    intro j hj
    by_cases h : j ≤ 2 * m
    · exact ⟨A (2 * m - j), by simp [T, Tri]; omega⟩
    · exact ⟨A (6 * m - j), by simp [T, Tri]; omega⟩
  have ax : ∀ i j, i < 4 * m → j < 4 * m → 2 * m ≤ i + j → i + j ≤ 6 * m → i + 2 * j ≠ 6 * m →
      i + 2 * j ≠ 6 * m + 1 → ∃ z, T m (X j) (A i) z := by
    intro i j _ _ _ _ _ _
    by_cases h0 : i + j = 2 * m
    · exact ⟨Y j, by simp [T, Tri]; omega⟩
    by_cases h1 : i + 2 * j = 6 * m + 2
    · exact ⟨Y (j - 1), by simp [T, Tri]; omega⟩
    · exact ⟨Y (6 * m - i - j), by simp [T, Tri]; omega⟩
  rintro (i | j | l) ha
  · replace ha : i < 4 * m := ha
    by_cases h0 : i = 2 * m
    · exact Or.inl (by rw [h0])
    right
    obtain ⟨j, hj, hj', hT⟩ : ∃ j, j < 4 * m ∧ j ≠ 2 * m ∧ ∃ z, T m (X j) (A i) z := by
      by_cases h1 : 2 * m < i
      · exact ⟨6 * m - i, by omega, by omega, ax _ _ ha (by omega) (by omega) (by omega)
          (by omega) (by omega)⟩
      by_cases h2 : i = 0
      · exact ⟨2 * m + 1, by omega, by omega, ax _ _ ha (by omega) (by omega) (by omega)
          (by omega) (by omega)⟩
      · exact ⟨2 * m - i, by omega, by omega, ax _ _ ha (by omega) (by omega) (by omega)
          (by omega) (by omega)⟩
    refine ⟨X j, hj, edge_adj.2 hT, ?_⟩
    show (if j = 2 * m then 3 else 1) < (if i = 2 * m then 0 else 4)
    rw [ite_eq_right hj', ite_eq_right h0]; omega
  · replace ha : j < 4 * m := ha
    right
    by_cases h0 : j = 2 * m
    · refine ⟨Y j, ha, edge_adj.2 (rung j ha), ?_⟩
      show 2 < (if j = 2 * m then 3 else 1)
      rw [ite_eq_left h0]; omega
    · refine ⟨A (2 * m), (by show 2 * m < 4 * m; omega), edge_adj.2 ?_, ?_⟩
      · obtain ⟨z, h⟩ := ax (2 * m) j (by omega) ha (by omega) (by omega) (by omega) (by omega)
        exact ⟨z, h.swap⟩
      · show (if 2 * m = 2 * m then 0 else 4) < (if j = 2 * m then 3 else 1)
        rw [ite_eq_left rfl, ite_eq_right h0]; omega
  · replace ha : l < 4 * m := ha
    right
    by_cases h0 : l = 2 * m
    · subst h0
      refine ⟨A (2 * m), (by show 2 * m < 4 * m; omega), edge_adj.2 ⟨X (2 * m - 1), ?_⟩, ?_⟩
      · simp [T, Tri]; omega
      · show (if 2 * m = 2 * m then 0 else 4) < 2
        rw [ite_eq_left rfl]; omega
    · refine ⟨X l, ha, edge_adj.2 ?_, ?_⟩
      · obtain ⟨z, h⟩ := rung l ha
        exact ⟨z, h.swap⟩
      · show (if l = 2 * m then 3 else 1) < 2
        rw [ite_eq_right h0]; omega

end PolyhedralSurface
