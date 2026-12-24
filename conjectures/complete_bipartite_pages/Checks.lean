import conjectures.complete_bipartite_pages.Statement
import Mathlib

/-! Two small facts that would fail if the definition of a book embedding were wrong: a 4-cycle
fits on one page, and `K_{2,3}`, which is not outerplanar, does not. -/

namespace CompleteBipartitePages

theorem four_cycle_one_page :
    HasBookEmbedding (completeBipartiteGraph (Fin 2) (Fin 2)) 1 := by
  refine ⟨Sum.elim (fun i => 2 * i) (fun i => 2 * i + 1), fun _ => 0, ?_, fun _ _ => by simp, ?_⟩
  · rintro (a | a) (b | b) h <;> simp at h ⊢ <;> omega
  · rintro (a | a) (b | b) (c | c) (d | d) h1 h2 - <;>
      simp [completeBipartiteGraph] at h1 h2 ⊢ <;> omega

/-- The edges `up` and `vq` do not cross, in any order of naming their ends. -/
def NoCross (u v p q : ℕ) : Prop :=
  ¬ (u < v ∧ v < p ∧ p < q) ∧ ¬ (u < q ∧ q < p ∧ p < v) ∧ ¬ (p < v ∧ v < u ∧ u < q) ∧
  ¬ (p < q ∧ q < u ∧ u < v) ∧ ¬ (v < u ∧ u < q ∧ q < p) ∧ ¬ (v < p ∧ p < q ∧ q < u) ∧
  ¬ (q < u ∧ u < v ∧ v < p) ∧ ¬ (q < p ∧ p < v ∧ v < u)

/-- Two partners on the same side of `u` and `v` give a crossing. -/
theorem no_order_four {u v p q : ℕ} (n1 : u ≠ v) (n2 : u ≠ p) (n3 : u ≠ q) (n5 : v ≠ p)
    (n6 : v ≠ q) (n8 : p ≠ q) (a1 : NoCross u v p q) (a2 : NoCross u v q p)
    (h : (u < p ∧ p < v ∨ v < p ∧ p < u) ↔ (u < q ∧ q < v ∨ v < q ∧ q < u)) : False := by
  unfold NoCross at a1 a2
  rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne n3 with h3 | h3 <;> rcases lt_or_gt_of_ne n5 with h5 | h5 <;>
    rcases lt_or_gt_of_ne n6 with h6 | h6 <;> rcases lt_or_gt_of_ne n8 with h8 | h8 <;> omega

theorem no_order (u v p q r : ℕ) (n1 : u ≠ v) (n2 : u ≠ p) (n3 : u ≠ q) (n4 : u ≠ r)
    (n5 : v ≠ p) (n6 : v ≠ q) (n7 : v ≠ r) (n8 : p ≠ q) (n9 : p ≠ r) (n10 : q ≠ r)
    (a1 : NoCross u v p q) (a2 : NoCross u v q p) (a3 : NoCross u v p r) (a4 : NoCross u v r p)
    (a5 : NoCross u v q r) (a6 : NoCross u v r q) : False := by
  by_cases h1 : (u < p ∧ p < v ∨ v < p ∧ p < u) <;>
    by_cases h2 : (u < q ∧ q < v ∨ v < q ∧ q < u) <;>
    by_cases h3 : (u < r ∧ r < v ∨ v < r ∧ r < u)
  · exact no_order_four n1 n2 n3 n5 n6 n8 a1 a2 (iff_of_true h1 h2)
  · exact no_order_four n1 n2 n3 n5 n6 n8 a1 a2 (iff_of_true h1 h2)
  · exact no_order_four n1 n2 n4 n5 n7 n9 a3 a4 (iff_of_true h1 h3)
  · exact no_order_four n1 n3 n4 n6 n7 n10 a5 a6 (iff_of_false h2 h3)
  · exact no_order_four n1 n3 n4 n6 n7 n10 a5 a6 (iff_of_true h2 h3)
  · exact no_order_four n1 n2 n4 n5 n7 n9 a3 a4 (iff_of_false h1 h3)
  · exact no_order_four n1 n2 n3 n5 n6 n8 a1 a2 (iff_of_false h1 h2)
  · exact no_order_four n1 n2 n3 n5 n6 n8 a1 a2 (iff_of_false h1 h2)

theorem k23_not_one_page :
    ¬ HasBookEmbedding (completeBipartiteGraph (Fin 2) (Fin 3)) 1 := by
  rintro ⟨pos, page, hinj, hpage, hcross⟩
  have key : ∀ (a c : Fin 2) (b d : Fin 3), ∀ x y z w : Fin 2 ⊕ Fin 3,
      (x = Sum.inl a ∧ y = Sum.inr b ∨ x = Sum.inr b ∧ y = Sum.inl a) →
      (z = Sum.inl c ∧ w = Sum.inr d ∨ z = Sum.inr d ∧ w = Sum.inl c) →
      ¬ (pos x < pos z ∧ pos z < pos y ∧ pos y < pos w) := by
    intro a c b d x y z w h1 h2
    have e1 : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj x y := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [completeBipartiteGraph]
    have e2 : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj z w := by
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [completeBipartiteGraph]
    have p1 := hpage s(x, y) e1
    have p2 := hpage s(z, w) e2
    exact hcross x y z w e1 e2 (by omega)
  have ne : ∀ x y : Fin 2 ⊕ Fin 3, x ≠ y → pos x ≠ pos y := fun x y h h' => h (hinj h')
  -- two edges with four different ends do not cross, in any of the ways to name them
  have a1 : ∀ i : Fin 6, NoCross (pos (.inl 0)) (pos (.inl 1))
      (pos (.inr (![0, 1, 0, 2, 1, 2] i))) (pos (.inr (![1, 0, 2, 0, 2, 1] i))) := fun i =>
    ⟨key 0 1 _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩),
      key 0 1 _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩),
      key 0 1 _ _ _ _ _ _ (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩),
      key 0 1 _ _ _ _ _ _ (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩),
      key 1 0 _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩),
      key 1 0 _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩),
      key 1 0 _ _ _ _ _ _ (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩),
      key 1 0 _ _ _ _ _ _ (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)⟩
  exact no_order _ _ _ _ _ (ne _ _ (by simp)) (ne _ _ (by simp)) (ne _ _ (by simp))
    (ne _ _ (by simp)) (ne _ _ (by simp)) (ne _ _ (by simp)) (ne _ _ (by simp))
    (ne _ _ (by simp)) (ne _ _ (by simp)) (ne _ _ (by simp)) (a1 0) (a1 1) (a1 2) (a1 3) (a1 4) (a1 5)

end CompleteBipartitePages
