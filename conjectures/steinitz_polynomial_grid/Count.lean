import conjectures.steinitz_polynomial_grid.Space

/-! Counting triangles by their middle corners, before the number of triangles is known (compare `Sphere.lean`). -/

namespace PolyhedraGrid

open Finset Classical

namespace Pre

variable {V : Type} [Fintype V] {S : Pre V}

/-- Neighbours. -/
def Adj (S : Pre V) (x y : V) : Prop := ∃ z, S.T x y z

theorem irr₂ {x y z : V} (h : S.T x y z) : y ≠ z := S.irr (S.cyc h)

theorem irr₃ {x y z : V} (h : S.T x y z) : z ≠ x := S.irr (cyc' h)

theorem adj₃ {x y z : V} (h : S.T x y z) : S.Adj x z := succ h

theorem Adj.pred {x y : V} (h : S.Adj x y) : ∃ w, S.T x w y := by
  obtain ⟨z, h⟩ := h; exact Pre.pred h

variable (S)

/-- the pairs of consecutive link corners at `v`, the first lower and the second higher than `v` -/
noncomputable def s {α : Type*} [LinearOrder α] (r : V → α) (v : V) : ℕ :=
  #{p : V × V | S.T v p.1 p.2 ∧ r p.1 < r v ∧ r v < r p.2}

noncomputable def s' {α : Type*} [LinearOrder α] (r : V → α) (v : V) : ℕ :=
  #{p : V × V | S.T v p.1 p.2 ∧ r p.2 < r v ∧ r v < r p.1}

variable {S} {α : Type*} [LinearOrder α] {r : V → α}

theorem s_eq_s' (hr : Function.Injective r) (v : V) : S.s r v = S.s' r v := by
  have h1 : #{p : V × V | S.T v p.1 p.2 ∧ r p.1 < r v} = #{y | S.Adj v y ∧ r y < r v} := by
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨⟨_, hp.1⟩, hp.2⟩
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
      simp only [mem_filter, mem_univ, true_and] at hp hq h; subst h
      rw [S.uniq hp.1 hq.1]
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨⟨z, hz⟩, h⟩ := hy; exact ⟨(y, z), by simp [hz, h], rfl⟩
  have h2 : #{p : V × V | S.T v p.1 p.2 ∧ r p.2 < r v} = #{y | S.Adj v y ∧ r y < r v} := by
    refine card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨adj₃ hp.1, hp.2⟩
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
      simp only [mem_filter, mem_univ, true_and] at hp hq h; subst h
      rw [uniq' hp.1 hq.1]
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨h0, h⟩ := hy; obtain ⟨z, hz⟩ := h0.pred; exact ⟨(z, y), by simp [hz, h], rfl⟩
  have key : ∀ (f g : V × V → V), (∀ p, S.T v p.1 p.2 → g p ≠ v) →
      #{p : V × V | S.T v p.1 p.2 ∧ r (f p) < r v} =
      #{p : V × V | S.T v p.1 p.2 ∧ r (f p) < r v ∧ r v < r (g p)} +
      #{p : V × V | S.T v p.1 p.2 ∧ r (f p) < r v ∧ r (g p) < r v} := by
    intro f g hg
    rw [← card_union_of_disjoint]
    · congr 1; ext p; simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨h, h'⟩
        rcases lt_or_gt_of_ne (hr.ne (hg p h)) with h3 | h3
        · exact Or.inr ⟨h, h', h3⟩
        · exact Or.inl ⟨h, h', h3⟩
      · rintro (⟨h, h', -⟩ | ⟨h, h', -⟩) <;> exact ⟨h, h'⟩
    · rw [disjoint_left]; intro p hp hq
      simp only [mem_filter, mem_univ, true_and] at hp hq
      exact lt_asymm hp.2.2 hq.2.2
  have k1 := key Prod.fst Prod.snd (fun p hp => irr₃ hp)
  have k2 := key Prod.snd Prod.fst (fun p hp => (S.irr hp).symm)
  have e : #{p : V × V | S.T v p.1 p.2 ∧ r p.1 < r v ∧ r p.2 < r v} =
      #{p : V × V | S.T v p.1 p.2 ∧ r p.2 < r v ∧ r p.1 < r v} := by
    congr 1; ext p; simp only [mem_filter, mem_univ, true_and]; tauto
  unfold s s'
  omega

/-- three directed triangles for each triangle, and each triangle has a middle corner -/
theorem card_T (hr : Function.Injective r) : #{t : V × V × V | S.T t.1 t.2.1 t.2.2} = 6 * ∑ v, S.s r v := by
  let P : Finset (V × V × V) := {t | S.T t.1 t.2.1 t.2.2}
  let mid : V → V → V → Prop := fun x y z => (r y < r x ∧ r x < r z) ∨ (r z < r x ∧ r x < r y)
  let M0 : Finset (V × V × V) := {t | S.T t.1 t.2.1 t.2.2 ∧ mid t.1 t.2.1 t.2.2}
  let M1 : Finset (V × V × V) := {t | S.T t.1 t.2.1 t.2.2 ∧ mid t.2.1 t.2.2 t.1}
  let M2 : Finset (V × V × V) := {t | S.T t.1 t.2.1 t.2.2 ∧ mid t.2.2 t.1 t.2.1}
  have hM1 : #M1 = #M0 := by
    refine card_bij (fun t _ => (t.2.1, t.2.2, t.1)) ?_ ?_ ?_
    · intro t ht; simp only [M0, M1, mem_filter, mem_univ, true_and] at ht ⊢; exact ⟨S.cyc ht.1, ht.2⟩
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h; simp only [Prod.mk.injEq] at h ⊢; tauto
    · rintro ⟨a, b, c⟩ ht; simp only [M0, mem_filter, mem_univ, true_and] at ht
      exact ⟨(c, a, b), by simp only [M1, mem_filter, mem_univ, true_and]; exact ⟨cyc' ht.1, ht.2⟩, rfl⟩
  have hM2 : #M2 = #M0 := by
    refine card_bij (fun t _ => (t.2.2, t.1, t.2.1)) ?_ ?_ ?_
    · intro t ht; simp only [M0, M2, mem_filter, mem_univ, true_and] at ht ⊢; exact ⟨cyc' ht.1, ht.2⟩
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h; simp only [Prod.mk.injEq] at h ⊢; tauto
    · rintro ⟨a, b, c⟩ ht; simp only [M0, mem_filter, mem_univ, true_and] at ht
      exact ⟨(b, c, a), by simp only [M2, mem_filter, mem_univ, true_and]; exact ⟨S.cyc ht.1, ht.2⟩, rfl⟩
  have hsum : #P = #M0 + #M1 + #M2 := by
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · congr 1; ext ⟨a, b, c⟩
      simp only [P, M0, M1, M2, mid, mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h
        have h1 := hr.ne (S.irr h); have h2 := hr.ne (irr₂ h); have h3 := hr.ne (irr₃ h)
        rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
          rcases lt_or_gt_of_ne h3 with h3 | h3 <;> tauto
      · tauto
    · rw [disjoint_left]; rintro ⟨a, b, c⟩ h1 h2
      simp only [M0, M1, M2, mid, mem_filter, mem_univ, true_and, mem_union] at h1 h2
      rcases h1 with ⟨-, h1 | h1⟩ | ⟨-, h1 | h1⟩ <;> rcases h2 with ⟨-, h2 | h2⟩ <;>
        (obtain ⟨_, _⟩ := h1; obtain ⟨_, _⟩ := h2; order)
    · rw [disjoint_left]; rintro ⟨a, b, c⟩ h1 h2
      simp only [M0, M1, mid, mem_filter, mem_univ, true_and] at h1 h2
      rcases h1 with ⟨-, h1 | h1⟩ <;> rcases h2 with ⟨-, h2 | h2⟩ <;>
        (obtain ⟨_, _⟩ := h1; obtain ⟨_, _⟩ := h2; order)
  have hM0 : #M0 = ∑ v, (S.s r v + S.s' r v) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun v _ => ?_
    unfold s s'
    rw [← card_union_of_disjoint]
    · refine card_bij (fun t _ => t.2) ?_ ?_ ?_
      · rintro ⟨a, b, c⟩ ht
        simp only [M0, mid, mem_filter, mem_univ, true_and, mem_union] at ht ⊢
        obtain ⟨⟨h, h'⟩, rfl⟩ := ht; tauto
      · rintro ⟨a, b, c⟩ h1 ⟨a', b', c'⟩ h2 h
        simp only [mem_filter] at h1 h2 h
        rw [Prod.mk.injEq]; exact ⟨h1.2.trans h2.2.symm, h⟩
      · rintro ⟨b, c⟩ h
        refine ⟨(v, b, c), ?_, rfl⟩
        simp only [M0, mid, mem_filter, mem_univ, true_and, mem_union] at h ⊢; tauto
    · rw [disjoint_left]; rintro ⟨a, b⟩ h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact lt_asymm h1.2.1 h2.2.2
  have : ∑ v, (S.s r v + S.s' r v) = 2 * ∑ v, S.s r v := by
    rw [mul_sum]; refine sum_congr rfl fun v _ => ?_; rw [← s_eq_s' hr v]; ring
  change #P = _
  omega

end Pre

end PolyhedraGrid
