import conjectures.boolean_dimension_planar.Contract
import conjectures.boolean_dimension_planar.Orders

/-!
Planar digraphs with directed cycles: contract edges until there is no cycle left.
-/

namespace BDP

open Classical

universe u

variable {V : Type u} [Fintype V]

/-- contraction does not change what can be reached -/
theorem reach_contract {G : V → V → Prop} {a b : V} (hab : G a b) (hba : Reach G b a) (u v : V) :
    let f : V → V := fun v => if v = b then a else v
    Reach G u v ↔ Reach (fun x y => x ≠ y ∧ ∃ u v, f u = x ∧ f v = y ∧ G u v) (f u) (f v) := by
  intro f
  have same : ∀ u v, f u = f v → Reach G u v := by
    intro u v h
    by_cases q : u = b <;> by_cases k : v = b
    · rw [q, k]
    · have h : (if u = b then a else u) = if v = b then a else v := h
      rw [ite_eq_left q, ite_eq_right k] at h
      rw [q, ← h]; exact hba
    · have h : (if u = b then a else u) = if v = b then a else v := h
      rw [ite_eq_right q, ite_eq_left k] at h
      rw [h, k]; exact Relation.ReflTransGen.single hab
    · have h : (if u = b then a else u) = if v = b then a else v := h
      rw [ite_eq_right q, ite_eq_right k] at h
      rw [h]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y _ h ih =>
      by_cases q : f x = f y
      · rw [← q]; exact ih
      · exact ih.tail ⟨q, x, y, rfl, rfl, h⟩
  · intro h
    have : ∀ y, Reach (fun x y => x ≠ y ∧ ∃ u v, f u = x ∧ f v = y ∧ G u v) (f u) y → ∀ v, f v = y → Reach G u v := by
      intro y h
      induction h with
      | refl => intro v hv; exact same _ _ hv.symm
      | tail _ h ih =>
        intro v hv
        obtain ⟨-, x, z, h1, h2, h3⟩ := h
        exact ((ih x h1).tail h3).trans (same _ _ (h2.trans hv.symm))
    exact this _ h v rfl

theorem exists_quot : ∀ (n : ℕ) (P : PMap V) (G : V → V → Prop), (∀ v, ¬ P.adj v v) → (∀ u v, G u v → P.adj u v) →
    (Finset.univ.filter fun v => ∃ c, P.adj v c).card ≤ n →
    ∃ (Q : PMap V) (H : V → V → Prop) (f : V → V), (∀ v, ¬ Q.adj v v) ∧ (∀ u v, H u v → Q.adj u v) ∧
      (∀ u v, Reach H u v → Reach H v u → u = v) ∧ ∀ u v, Reach G u v ↔ Reach H (f u) (f v) := by
  intro n
  induction n with
  | zero =>
    intro P G irr hG hn
    have h0 : ∀ u v, ¬ G u v := by
      intro u v h
      have : u ∈ Finset.univ.filter fun v => ∃ c, P.adj v c :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hG _ _ h⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at this
      exact absurd this (Finset.notMem_empty _)
    refine ⟨P, G, id, irr, hG, fun u v h _ => ?_, fun _ _ => Iff.rfl⟩
    rcases Relation.ReflTransGen.cases_head h with h | ⟨z, h, -⟩
    · exact h
    · exact absurd h (h0 _ _)
  | succ n ih =>
    intro P G irr hG hn
    by_cases ac : ∀ u v, Reach G u v → Reach G v u → u = v
    · exact ⟨P, G, id, irr, hG, ac, fun _ _ => Iff.rfl⟩
    push Not at ac
    obtain ⟨a, w, h1, h2, hne⟩ := ac
    obtain ⟨b, hab, hba⟩ : ∃ b, G a b ∧ Reach G b a := by
      rcases Relation.ReflTransGen.cases_head h1 with h | ⟨z, h, h'⟩
      · exact absurd h hne
      · exact ⟨z, h, h'.trans h2⟩
    have e := hG _ _ hab
    have hab' : a ≠ b := fun q => irr b (by rw [q] at e; exact e)
    obtain ⟨Q, H, f, q1, q2, q3, q4⟩ := ih (P.contract irr e)
      (fun x y => x ≠ y ∧ ∃ u v, (if u = b then a else u) = x ∧ (if v = b then a else v) = y ∧ G u v)
      (fun v h => h.2.2.1 rfl) (by
        rintro x y ⟨h, u, v, rfl, rfl, h3⟩
        exact contract_adj P irr e (hG _ _ h3) h) (by
        have : (Finset.univ.filter fun v => ∃ c, (P.contract irr e).adj v c) ⊂
            Finset.univ.filter fun v => ∃ c, P.adj v c := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun v hv => ?_, fun q => ?_⟩
          · obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hv).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rcases hc.2.2.2 with h | h | h
            · exact ⟨_, h⟩
            · rw [h.1]; exact ⟨_, e⟩
            · exact ⟨_, h.2⟩
          · have : b ∈ Finset.univ.filter fun v => ∃ c, P.adj v c :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, a, P.symm _ _ e⟩
            rw [← q] at this
            obtain ⟨c, hc⟩ := (Finset.mem_filter.1 this).2
            exact hc.1 rfl
        have := Finset.card_lt_card this
        omega)
    exact ⟨Q, H, fun v => f (if v = b then a else v), q1, q2, q3, fun u v =>
      (reach_contract hab hba u v).trans (q4 _ _)⟩

/-- **Reachability in a planar digraph**, with comparisons. `f` gives the strong component. -/
theorem digraph_tst (P : PMap V) (irr : ∀ v, ¬ P.adj v v) (G : V → V → Prop) (hG : ∀ u v, G u v → P.adj u v) :
    ∃ (f : V → V) (g : Fin nt → V → ℤ) (Φ : (Fin nt → Prop) → Prop), ∀ u v,
      Reach G u v ↔ f u = f v ∨ f u ≠ f v ∧ Φ fun i => g i (f u) < g i (f v) := by
  obtain ⟨Q, H, f, q1, q2, q3, q4⟩ := exists_quot _ P G irr hG le_rfl
  letI O : PartialOrder V :=
    { le := Reach H
      le_refl := fun _ => Relation.ReflTransGen.refl
      le_trans := fun _ _ _ => Relation.ReflTransGen.trans
      le_antisymm := q3 }
  have cov : ∀ x y : V, x ⋖ y → H x y := by
    intro x y h
    have h1 : Reach H x y := h.1.le
    rcases Relation.ReflTransGen.cases_head h1 with k | ⟨z, k, k'⟩
    · exact absurd k h.1.ne
    · have hz : x ≤ z := Relation.ReflTransGen.single k
      have hz' : x ≠ z := fun w => q1 x (by have := q2 _ _ k; rw [← w] at this; exact this)
      have hy : z ≤ y := k'
      by_cases w : z = y
      · rw [← w]; exact k
      · exact absurd (lt_of_le_of_ne hy w) (h.2 (lt_of_le_of_ne hz hz'))
  obtain ⟨g, Φ, h⟩ := map_tst (Q.restrict (fun a b : V => a ⋖ b ∨ b ⋖ a) (fun _ _ => Or.symm) (by
    rintro u v (h | h)
    · exact q2 _ _ (cov _ _ h)
    · exact Q.symm _ _ (q2 _ _ (cov _ _ h)))) rfl
  refine ⟨f, g, Φ, fun u v => (q4 u v).trans ?_⟩
  by_cases e : f u = f v
  · rw [e]; exact ⟨fun _ => Or.inl rfl, fun _ => Relation.ReflTransGen.refl⟩
  · refine Iff.trans ?_ ((h _ _ e).trans ⟨fun k => Or.inr ⟨e, k⟩, fun k => ?_⟩)
    · exact ⟨fun k => lt_of_le_of_ne k e, fun k => k.le⟩
    · rcases k with k | k
      · exact absurd k e
      · exact k.2

end BDP
