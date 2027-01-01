import conjectures.polyhedral_genus_half.Free
import conjectures.polyhedral_genus_half.Pair
import conjectures.polyhedral_genus_half.Statement

/-! # Points of space that carry the pattern -/

namespace PolyhedralSurface

open Vtx AlmostDisjoint Finset

/-- the large base -/
noncomputable def base (m : ℕ) : ℝ := 24 * (len m : ℝ) + 1

/-- the point of space for a vertex -/
noncomputable def pos (m : ℕ) (v : Vtx) : EuclideanSpace ℝ (Fin 3) :=
  !₂[U (base m) (len m) (lab m v), V (base m) (len m) (lab m v), (lab m v : ℝ)]

theorem pos_injective (m : ℕ) : Function.Injective (pos m) := by
  intro u v h
  have c2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  simp only [pos, PiLp.toLp_apply, Matrix.cons_val] at c2
  exact lab_injective m (by exact_mod_cast c2)

/-- sum over the numbers of a triangle -/
theorem sum_tri {m : ℕ} {x y z : Vtx} (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) (G : ℕ → ℝ) :
    ∑ n ∈ {lab m x, lab m y, lab m z}, G n = G (lab m x) + G (lab m y) + G (lab m z) := by
  have i := lab_injective m
  rw [sum_insert (by simp [i.eq_iff, h.1, h.2.1]), sum_pair (i.ne h.2.2), add_assoc]

/-- a side of a triangle, as two vertices and the third -/
theorem side {m : ℕ} {x y z : Vtx} (h : Tri m x y z) {e : Finset ℕ}
    (he : e ⊆ {lab m x, lab m y, lab m z}) (h2 : e.card = 2) :
    ∃ u v w, T m u v w ∧ e = {lab m u, lab m v} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
  have t : T m x y z := Or.inl h
  have ha := he (mem_insert_self a {b})
  have hb := he (mem_insert_of_mem (mem_singleton_self b))
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ⟨x, y, z, t, rfl⟩
  · exact ⟨x, z, y, t.rot.rot.swap, rfl⟩
  · exact ⟨y, x, z, t.swap, rfl⟩
  · exact absurd rfl hab
  · exact ⟨y, z, x, t.rot, rfl⟩
  · exact ⟨z, x, y, t.rot.rot, rfl⟩
  · exact ⟨z, y, x, t.rot.swap, rfl⟩
  · exact absurd rfl hab

theorem free_sides {m : ℕ} (hm : 2 ≤ m) {x y z x' y' z' : Vtx} (h : Tri m x y z)
    (h' : Tri m x' y' z') : ∀ e ⊆ {lab m x', lab m y', lab m z'}, e.card = 2 →
      Disjoint e {lab m x, lab m y, lab m z} → Free (len m) {lab m x, lab m y, lab m z} e := by
  intro e he h2 hd
  obtain ⟨u, v, w, t, rfl⟩ := side h' he h2
  have hu := disjoint_left.1 hd (mem_insert_self _ _)
  have hv := disjoint_left.1 hd (mem_insert_of_mem (mem_singleton_self _))
  simp only [mem_insert, mem_singleton, (lab_injective m).eq_iff, not_or] at hu hv
  exact free_all hm h t hu hv

theorem points_unique {m : ℕ} (hm : 2 ≤ m) {f g : Vtx → ℝ} (hf : ∀ v, 0 ≤ f v)
    (hg : ∀ v, 0 ≤ g v) {x y z x' y' z' : Vtx} (h : Tri m x y z) (h' : Tri m x' y' z')
    (hfs : ∀ v, v ≠ x → v ≠ y → v ≠ z → f v = 0)
    (hgs : ∀ v, v ≠ x' → v ≠ y' → v ≠ z' → g v = 0)
    (h1 : f x + f y + f z = g x' + g y' + g z')
    (h2 : f x • pos m x + f y • pos m y + f z • pos m z
      = g x' • pos m x' + g y' • pos m y' + g z' • pos m z') : f = g := by
  have c : ∀ n : Fin 3, f x * pos m x n + f y * pos m y n + f z * pos m z n
      = g x' * pos m x' n + g y' * pos m y' n + g z' * pos m z' n := by
    intro n
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v n) h2
    simpa using this
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  simp only [pos, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at c0 c1 c2
  have t : T m x y z := Or.inl h
  have t' : T m x' y' z' := Or.inl h'
  have n1 := h.ne
  have n2 := h'.ne
  set P : Finset ℕ := {lab m x, lab m y, lab m z} with hP
  set Q : Finset ℕ := {lab m x', lab m y', lab m z'} with hQ
  have inj := lab_injective m
  have un := unlab_lab m
  have cardP : P.card = 3 := card_eq_three.2 ⟨_, _, _, inj.ne n1.1, inj.ne n1.2.1, inj.ne n1.2.2, rfl⟩
  have cardQ : Q.card = 3 := card_eq_three.2 ⟨_, _, _, inj.ne n2.1, inj.ne n2.2.1, inj.ne n2.2.2, rfl⟩
  have ok : Ok (len m) (P ∪ Q) := by
    intro n hn
    simp only [hP, hQ, mem_union, mem_insert, mem_singleton] at hn
    rcases hn with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    exacts [nice_lab t, nice_lab t.rot, nice_lab t.rot.rot, nice_lab t', nice_lab t'.rot,
      nice_lab t'.rot.rot]
  -- every index comes from a vertex
  have vert : ∀ n ∈ P ∪ Q, ∃ v, lab m v = n := by
    intro n hn
    simp only [hP, hQ, mem_union, mem_insert, mem_singleton] at hn
    rcases hn with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have f0 : ∀ n ∈ P ∪ Q, n ∉ P → f (unlab m n) = 0 := by
    intro n hn hnP
    obtain ⟨v, rfl⟩ := vert n hn
    simp only [hP, mem_insert, mem_singleton, inj.eq_iff, not_or] at hnP
    rw [un]; exact hfs v hnP.1 hnP.2.1 hnP.2.2
  have g0 : ∀ n ∈ P ∪ Q, n ∉ Q → g (unlab m n) = 0 := by
    intro n hn hnQ
    obtain ⟨v, rfl⟩ := vert n hn
    simp only [hQ, mem_insert, mem_singleton, inj.eq_iff, not_or] at hnQ
    rw [un]; exact hgs v hnQ.1 hnQ.2.1 hnQ.2.2
  have sf : ∀ W : ℕ → ℝ, ∑ n ∈ P ∪ Q, f (unlab m n) * W n =
      f x * W (lab m x) + f y * W (lab m y) + f z * W (lab m z) := by
    intro W
    rw [← sum_subset subset_union_left fun n hn hnP => by rw [f0 n hn hnP, zero_mul], hP,
      sum_tri n1, un, un, un]
  have sg : ∀ W : ℕ → ℝ, ∑ n ∈ P ∪ Q, g (unlab m n) * W n =
      g x' * W (lab m x') + g y' * W (lab m y') + g z' * W (lab m z') := by
    intro W
    rw [← sum_subset subset_union_right fun n hn hnQ => by rw [g0 n hn hnQ, zero_mul], hQ,
      sum_tri n2, un, un, un]
  have dep : Dep (base m) (len m) (P ∪ Q) fun n => f (unlab m n) - g (unlab m n) := by
    constructor
    · have a := sf fun _ => 1
      have b := sg fun _ => 1
      simp only [mul_one] at a b
      rw [sum_sub_distrib, a, b]; linarith
    all_goals
      simp only [sub_mul]
      rw [sum_sub_distrib]
    · rw [sf fun n => (n : ℝ), sg fun n => (n : ℝ)]; linarith
    · rw [sf (U (base m) (len m)), sg (U (base m) (len m))]; linarith
    · rw [sf (V (base m) (len m)), sg (V (base m) (len m))]; linarith
  have hL : len m % 8 = 0 := by unfold len; omega
  have hL0 : 17 ≤ len m := by unfold len; omega
  have zero := zero_of_free cardP cardQ ok (by unfold base; linarith) hL hL0
    (free_sides hm h h') (free_sides hm h' h) dep
    (fun n hn hnQ => by
      rw [g0 n (mem_union_left _ hn) hnQ, sub_zero]; exact hf _)
    (fun n hn hnP => by
      rw [f0 n (mem_union_right _ hn) hnP, zero_sub]; linarith [hg (unlab m n)])
  funext v
  by_cases hv : lab m v ∈ P ∪ Q
  · have := zero _ hv
    simp only [un] at this
    linarith
  · simp only [hP, hQ, mem_union, mem_insert, mem_singleton, inj.eq_iff, not_or] at hv
    rw [hfs v hv.1.1 hv.1.2.1 hv.1.2.2, hgs v hv.2.1 hv.2.2.1 hv.2.2.2]

end PolyhedralSurface
