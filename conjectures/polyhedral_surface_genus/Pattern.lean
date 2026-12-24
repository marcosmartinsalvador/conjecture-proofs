import conjectures.polyhedral_surface_genus.Statement
import Mathlib.Tactic

/-! # The pattern of triangles is a closed surface -/

namespace PolyhedralSurface

/-- The vertices: `A i`, and two copies of `B j` and of `C k`. -/
inductive Vtx
  | A (i : ℕ)
  | B (j : ℕ) (e : Bool)
  | C (k : ℕ) (e : Bool)
  deriving DecidableEq

open Vtx

/-- The triangles, each listed once. -/
def Tri (m : ℕ) : Vtx → Vtx → Vtx → Prop
  | A i, B j e, C k e' =>
      e = e' ∧ m ≤ j + 1 ∧ j + 1 < 2 * m ∧ k < m ∧ (i + k = j ∨ i + k = j + 1)
  | A i, B j false, B j' true => j = j' ∧ m ≤ j + 1 ∧ j + 1 < 2 * m ∧ (i = j + 1 ∨ i + m = j + 1)
  | A i, C k false, C k' true => k = k' ∧ k < m ∧ (i + k + 1 = m ∨ i + k + 1 = 2 * m)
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
  rcases x with i | ⟨j, _ | _⟩ | ⟨k, _ | _⟩ <;> rcases y with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
    rcases z with i'' | ⟨j'', _ | _⟩ | ⟨k'', _ | _⟩ <;> simp [Tri] at h ⊢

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

macro "pat_two" : tactic => `(tactic|
  (rintro (i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩) <;> simp [T, Tri] <;> omega))

theorem two_AB {m i j : ℕ} {e : Bool} (h : ∃ z, T m (A i) (B j e) z) : Two m (A i) (B j e) := by
  have h : m ≤ j + 1 ∧ j + 1 < 2 * m ∧ i ≤ j + 1 ∧ j + 1 ≤ i + m := by
    obtain ⟨z, h⟩ := h
    rcases e with _ | _ <;> rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
      simp [T, Tri] at h <;> omega
  by_cases h1 : i = j + 1
  · refine ⟨B j (!e), C 0 e, by simp, ?_⟩
    rcases e with _ | _ <;> pat_two
  · by_cases h2 : i + m = j + 1
    · refine ⟨B j (!e), C (m - 1) e, by simp, ?_⟩
      rcases e with _ | _ <;> pat_two
    · refine ⟨C (j - i) e, C (j + 1 - i) e, by simp; omega, ?_⟩
      rcases e with _ | _ <;> pat_two

theorem two_AC {m i k : ℕ} {e : Bool} (h : ∃ z, T m (A i) (C k e) z) : Two m (A i) (C k e) := by
  have h : k < m ∧ m ≤ i + k + 1 ∧ i + k + 1 ≤ 2 * m := by
    obtain ⟨z, h⟩ := h
    rcases e with _ | _ <;> rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
      simp [T, Tri] at h <;> omega
  by_cases h1 : i + k + 1 = m
  · refine ⟨C k (!e), B (i + k) e, by simp, ?_⟩
    rcases e with _ | _ <;> pat_two
  · by_cases h2 : i + k + 1 = 2 * m
    · refine ⟨C k (!e), B (i + k - 1) e, by simp, ?_⟩
      rcases e with _ | _ <;> pat_two
    · refine ⟨B (i + k) e, B (i + k - 1) e, by simp; omega, ?_⟩
      rcases e with _ | _ <;> pat_two

theorem two_BC {m j k : ℕ} {e e' : Bool} (h : ∃ z, T m (B j e) (C k e') z) :
    Two m (B j e) (C k e') := by
  have h : e = e' ∧ m ≤ j + 1 ∧ j + 1 < 2 * m ∧ k < m := by
    obtain ⟨z, h⟩ := h
    rcases e with _ | _ <;> rcases e' with _ | _ <;>
      rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h ⊢ <;> omega
  obtain ⟨rfl, h⟩ := h
  refine ⟨A (j - k), A (j + 1 - k), by simp; omega, ?_⟩
  rcases e with _ | _ <;> pat_two

theorem two_BB {m j j' : ℕ} {e e' : Bool} (h : ∃ z, T m (B j e) (B j' e') z) :
    Two m (B j e) (B j' e') := by
  have h : e' = !e ∧ j = j' ∧ m ≤ j + 1 ∧ j + 1 < 2 * m := by
    obtain ⟨z, h⟩ := h
    rcases e with _ | _ <;> rcases e' with _ | _ <;>
      rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h ⊢ <;> omega
  obtain ⟨rfl, rfl, h⟩ := h
  refine ⟨A (j + 1), A (j + 1 - m), by simp; omega, ?_⟩
  rcases e with _ | _ <;> pat_two

theorem two_CC {m k k' : ℕ} {e e' : Bool} (h : ∃ z, T m (C k e) (C k' e') z) :
    Two m (C k e) (C k' e') := by
  have h : e' = !e ∧ k = k' ∧ k < m := by
    obtain ⟨z, h⟩ := h
    rcases e with _ | _ <;> rcases e' with _ | _ <;>
      rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h ⊢ <;> omega
  obtain ⟨rfl, rfl, h⟩ := h
  refine ⟨A (m - 1 - k), A (2 * m - 1 - k), by simp; omega, ?_⟩
  rcases e with _ | _ <;> pat_two

theorem two_all {m : ℕ} {x y : Vtx} (h : ∃ z, T m x y z) : Two m x y := by
  have h' : ∃ z, T m y x z := h.imp fun _ => T.swap
  rcases x with i | ⟨j, e⟩ | ⟨k, e⟩ <;> rcases y with i' | ⟨j', e'⟩ | ⟨k', e'⟩
  · obtain ⟨z, h⟩ := h
    rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h
  · exact two_AB h
  · exact two_AC h
  · exact (two_AB h').symm
  · exact two_BB h
  · exact two_BC h
  · exact (two_AC h').symm
  · exact (two_BC h').symm
  · exact two_CC h

/-! ### Links and connectedness -/

theorem link_adj {m : ℕ} {v a b : Vtx} : (linkGraph (Pat m) v).Adj a b ↔ T m v a b := mem3

theorem edge_adj {m : ℕ} {a b : Vtx} : (edgeGraph (Pat m)).Adj a b ↔ ∃ z, T m a b z := mem2

theorem link_B {m j : ℕ} {e : Bool} {a : Vtx} (h : ∃ z, T m (B j e) a z) :
    (linkGraph (Pat m) (B j e)).Reachable (A (j + 1)) a := by
  have hj : m ≤ j + 1 ∧ j + 1 < 2 * m := by
    obtain ⟨z, h⟩ := h
    rcases e with _ | _ <;> rcases a with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
      rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h <;> omega
  have hA : ∀ d ≤ m, (linkGraph (Pat m) (B j e)).Reachable (A (j + 1)) (A (j + 1 - d)) := by
    intro d
    induction d with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro hd
      have h1 : (linkGraph (Pat m) (B j e)).Adj (A (j + 1 - d)) (C d e) := by
        rw [link_adj]; rcases e with _ | _ <;> simp [T, Tri] <;> omega
      have h2 : (linkGraph (Pat m) (B j e)).Adj (C d e) (A (j + 1 - (d + 1))) := by
        rw [link_adj]; rcases e with _ | _ <;> simp [T, Tri] <;> omega
      exact ((ih (by omega)).trans h1.reachable).trans h2.reachable
  rcases a with i | ⟨j', e'⟩ | ⟨k, e'⟩
  · have hi : i ≤ j + 1 ∧ j + 1 ≤ i + m := by
      obtain ⟨z, h⟩ := h
      rcases e with _ | _ <;> rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
        simp [T, Tri] at h <;> omega
    have := hA (j + 1 - i) (by omega)
    rwa [show j + 1 - (j + 1 - i) = i by omega] at this
  · have hi : e' = !e ∧ j' = j := by
      obtain ⟨z, h⟩ := h
      rcases e with _ | _ <;> rcases e' with _ | _ <;>
        rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h ⊢ <;> omega
    obtain ⟨rfl, rfl⟩ := hi
    refine SimpleGraph.Adj.reachable ?_
    rw [link_adj]; rcases e with _ | _ <;> simp [T, Tri] <;> omega
  · have hi : e' = e ∧ k < m := by
      obtain ⟨z, h⟩ := h
      rcases e with _ | _ <;> rcases e' with _ | _ <;>
        rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h ⊢ <;> omega
    obtain ⟨rfl, hk⟩ := hi
    refine (hA k (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    rw [link_adj]; rcases e' with _ | _ <;> simp [T, Tri] <;> omega

theorem link_C {m k : ℕ} {e : Bool} {a : Vtx} (h : ∃ z, T m (C k e) a z) :
    (linkGraph (Pat m) (C k e)).Reachable (A (m - 1 - k)) a := by
  have hk : k < m := by
    obtain ⟨z, h⟩ := h
    rcases e with _ | _ <;> rcases a with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
      rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h <;> omega
  have hA : ∀ d ≤ m, (linkGraph (Pat m) (C k e)).Reachable (A (m - 1 - k)) (A (m - 1 - k + d)) := by
    intro d
    induction d with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro hd
      have h1 : (linkGraph (Pat m) (C k e)).Adj (A (m - 1 - k + d)) (B (m - 1 + d) e) := by
        rw [link_adj]; rcases e with _ | _ <;> simp [T, Tri] <;> omega
      have h2 : (linkGraph (Pat m) (C k e)).Adj (B (m - 1 + d) e) (A (m - 1 - k + (d + 1))) := by
        rw [link_adj]; rcases e with _ | _ <;> simp [T, Tri] <;> omega
      exact ((ih (by omega)).trans h1.reachable).trans h2.reachable
  rcases a with i | ⟨j, e'⟩ | ⟨k', e'⟩
  · have hi : m ≤ i + k + 1 ∧ i + k + 1 ≤ 2 * m := by
      obtain ⟨z, h⟩ := h
      rcases e with _ | _ <;> rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
        simp [T, Tri] at h <;> omega
    have := hA (i + k + 1 - m) (by omega)
    rwa [show m - 1 - k + (i + k + 1 - m) = i by omega] at this
  · have hi : e' = e ∧ m ≤ j + 1 ∧ j + 1 < 2 * m := by
      obtain ⟨z, h⟩ := h
      rcases e with _ | _ <;> rcases e' with _ | _ <;>
        rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h ⊢ <;> omega
    obtain ⟨rfl, hj⟩ := hi
    refine (hA (j + 1 - m) (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    rw [link_adj]; rcases e' with _ | _ <;> simp [T, Tri] <;> omega
  · have hi : e' = !e ∧ k' = k := by
      obtain ⟨z, h⟩ := h
      rcases e with _ | _ <;> rcases e' with _ | _ <;>
        rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h ⊢ <;> omega
    obtain ⟨rfl, rfl⟩ := hi
    refine SimpleGraph.Adj.reachable ?_
    rw [link_adj]; rcases e with _ | _ <;> simp [T, Tri] <;> omega

theorem link_A {m i : ℕ} {a : Vtx} (h : ∃ z, T m (A i) a z) :
    (linkGraph (Pat m) (A i)).Reachable (B (max (i - 1) (m - 1)) false) a := by
  have hi : i < 2 * m := by
    obtain ⟨z, h⟩ := h
    rcases a with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
      rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h <;> omega
  have hB : ∀ (e : Bool) (d : ℕ), max (i - 1) (m - 1) + d + 1 < 2 * m →
      max (i - 1) (m - 1) + d + 1 ≤ i + m →
      (linkGraph (Pat m) (A i)).Reachable (B (max (i - 1) (m - 1)) e)
        (B (max (i - 1) (m - 1) + d) e) := by
    intro e d
    induction d with
    | zero => intro _ _; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro h1 h2
      have h3 : (linkGraph (Pat m) (A i)).Adj (B (max (i - 1) (m - 1) + d) e)
          (C (max (i - 1) (m - 1) + d + 1 - i) e) := by
        rw [link_adj]; rcases e with _ | _ <;> simp [T, Tri] <;> omega
      have h4 : (linkGraph (Pat m) (A i)).Adj (C (max (i - 1) (m - 1) + d + 1 - i) e)
          (B (max (i - 1) (m - 1) + (d + 1)) e) := by
        rw [link_adj]; rcases e with _ | _ <;> simp [T, Tri] <;> omega
      exact ((ih (by omega) (by omega)).trans h3.reachable).trans h4.reachable
  have hB' : ∀ (e : Bool) (j : ℕ), m ≤ j + 1 → j + 1 < 2 * m → i ≤ j + 1 → j + 1 ≤ i + m →
      (linkGraph (Pat m) (A i)).Reachable (B (max (i - 1) (m - 1)) e) (B j e) := by
    intro e j h1 h2 h3 h4
    have := hB e (j - max (i - 1) (m - 1)) (by omega) (by omega)
    rwa [show max (i - 1) (m - 1) + (j - max (i - 1) (m - 1)) = j by omega] at this
  have hff : ∀ e : Bool, (linkGraph (Pat m) (A i)).Reachable (B (max (i - 1) (m - 1)) false)
      (B (max (i - 1) (m - 1)) e) := by
    intro e
    rcases e with _ | _
    · exact SimpleGraph.Reachable.refl _
    · by_cases him : m ≤ i
      · refine SimpleGraph.Adj.reachable ?_
        rw [link_adj]; simp [T, Tri]; omega
      · have h1 := hB' false (i + m - 1) (by omega) (by omega) (by omega) (by omega)
        have h2 := hB' true (i + m - 1) (by omega) (by omega) (by omega) (by omega)
        refine (h1.trans (SimpleGraph.Adj.reachable ?_)).trans h2.symm
        rw [link_adj]; simp [T, Tri]; omega
  rcases a with i' | ⟨j, e⟩ | ⟨k, e⟩
  · obtain ⟨z, h⟩ := h
    rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h
  · have hj : m ≤ j + 1 ∧ j + 1 < 2 * m ∧ i ≤ j + 1 ∧ j + 1 ≤ i + m := by
      obtain ⟨z, h⟩ := h
      rcases e with _ | _ <;> rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
        simp [T, Tri] at h <;> omega
    exact (hff e).trans (hB' e j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2)
  · have hk : k < m ∧ m ≤ i + k + 1 ∧ i + k + 1 ≤ 2 * m := by
      obtain ⟨z, h⟩ := h
      rcases e with _ | _ <;> rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
        simp [T, Tri] at h <;> omega
    by_cases h1 : i + k + 1 = 2 * m
    · refine ((hff e).trans (hB' e (i + k - 1) (by omega) (by omega) (by omega) (by omega))).trans
        (SimpleGraph.Adj.reachable ?_)
      rw [link_adj]; rcases e with _ | _ <;> simp [T, Tri] <;> omega
    · refine ((hff e).trans (hB' e (i + k) (by omega) (by omega) (by omega) (by omega))).trans
        (SimpleGraph.Adj.reachable ?_)
      rw [link_adj]; rcases e with _ | _ <;> simp [T, Tri] <;> omega

theorem pat_connected {m : ℕ} {a : Vtx} (h : {a} ∈ Pat m) :
    (edgeGraph (Pat m)).Reachable (C 0 false) a := by
  rw [mem1] at h
  have hm : 0 < m := by
    obtain ⟨y, z, h⟩ := h
    rcases a with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
      rcases y with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
      rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h <;> omega
  have hBC : ∀ e j k, m ≤ j + 1 → j + 1 < 2 * m → k < m →
      (edgeGraph (Pat m)).Adj (C k e) (B j e) := by
    intro e j k h1 h2 h3
    rw [edge_adj]
    refine ⟨A (j - k), ?_⟩
    rcases e with _ | _ <;> simp [T, Tri] <;> omega
  have hCC : (edgeGraph (Pat m)).Adj (C 0 false) (C 0 true) := by
    rw [edge_adj]
    refine ⟨A (m - 1), ?_⟩
    have h1 : m - 1 + 1 = m := by omega
    simp [T, Tri, h1, hm]
  have hC0 : ∀ e, (edgeGraph (Pat m)).Reachable (C 0 false) (C 0 e) := by
    rintro (_ | _)
    · exact SimpleGraph.Reachable.refl _
    · exact hCC.reachable
  have hB : ∀ e j, m ≤ j + 1 → j + 1 < 2 * m →
      (edgeGraph (Pat m)).Reachable (C 0 false) (B j e) := fun e j h1 h2 =>
    (hC0 e).trans (hBC e j 0 h1 h2 hm).reachable
  obtain ⟨y, z, h⟩ := h
  rcases a with i | ⟨j, e⟩ | ⟨k, e⟩
  · have hi : i < 2 * m := by
      rcases y with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
        rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h <;> omega
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ :
        ∃ j, m ≤ j + 1 ∧ j + 1 < 2 * m ∧ i ≤ j + 1 ∧ j + 1 < i + m + 1 := by
      by_cases him : m ≤ i
      · exact ⟨i - 1, by omega, by omega, by omega, by omega⟩
      · exact ⟨m - 1, by omega, by omega, by omega, by omega⟩
    refine (hB false j hj1 hj2).trans (SimpleGraph.Adj.reachable ?_)
    rw [edge_adj]
    by_cases h1 : j + 1 = i + m
    · refine ⟨C (j - i) false, ?_⟩
      simp [T, Tri]; omega
    · refine ⟨C (j + 1 - i) false, ?_⟩
      simp [T, Tri]; omega
  · have hj : m ≤ j + 1 ∧ j + 1 < 2 * m := by
      rcases e with _ | _ <;> rcases y with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
        rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h <;> omega
    exact hB e j hj.1 hj.2
  · have hk : k < m := by
      rcases e with _ | _ <;> rcases y with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;>
        rcases z with i' | ⟨j', _ | _⟩ | ⟨k', _ | _⟩ <;> simp [T, Tri] at h <;> omega
    exact (hB e (m - 1) (by omega) (by omega)).trans
      (hBC e (m - 1) k (by omega) (by omega) hk).symm.reachable

end PolyhedralSurface
