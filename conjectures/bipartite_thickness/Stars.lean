import conjectures.bipartite_thickness.Tiles

/-! Split every arc at its midpoint. Half-arcs on the same side can
meet only at their common vertex. Opposite halves can meet only when
they come from the same edge. Include singletons for isolated vertices. -/

namespace BT
open Set
variable {m n : ℕ} (A : Finset (Fin m × Fin n))

abbrev Left := Fin m ⊕ ↥A
abbrev Right := Fin n ⊕ ↥A

def rowOf : Left A → Fin m := Sum.elim id fun e => e.val.1
def colOf : Right A → Fin n := Sum.elim id fun e => e.val.2

structure Stars where
  row : Fin m → Point
  col : Fin n → Point
  L : Left A → Set Point
  R : Right A → Set Point
  lc : ∀ i, IsCompact (L i)
  rc : ∀ j, IsCompact (R j)
  lp : ∀ i, IsPreconnected (L i)
  rp : ∀ j, IsPreconnected (R j)
  lm : ∀ i, row (rowOf A i) ∈ L i
  rm : ∀ j, col (colOf A j) ∈ R j
  ll : ∀ i k x, x ∈ L i → x ∈ L k → rowOf A i = rowOf A k
  rr : ∀ j k x, x ∈ R j → x ∈ R k → colOf A j = colOf A k
  lr : ∀ i j x, x ∈ L i → x ∈ R j → ∃ e : ↥A, i = .inr e ∧ j = .inr e
  mid : ∀ e : ↥A, (L (.inr e) ∩ R (.inr e)).Nonempty

variable {A}

theorem Plane.stars (H : Plane A) : Nonempty (Stars A) := by
  obtain ⟨r,c,a,ri,ci,d,h,g⟩ := H
  let L : Left A → Set Point := Sum.elim (fun i => {r i})
    (fun e => a e.val '' Icc 0 (1/2))
  let R : Right A → Set Point := Sum.elim (fun i => {c i})
    (fun e => a e.val '' Icc (1/2) 1)
  have lh (e : ↥A) : ContinuousOn (a e.val) (Icc 0 (1/2)) :=
    (h _ e.property).1.mono (Icc_subset_Icc le_rfl (by norm_num))
  have rh (e : ↥A) : ContinuousOn (a e.val) (Icc (1/2) 1) :=
    (h _ e.property).1.mono (Icc_subset_Icc (by norm_num) le_rfl)
  let Inside (e : ↥A) (t : ℝ) (x : Point) := t ∈ Ioo (0:ℝ) 1 ∧ a e.val t = x
  have off (e : ↥A) (t x) (hi : Inside e t x) :
      (∀ i, x ≠ r i) ∧ (∀ j, x ≠ c j) := by
    rw [← hi.2]
    exact (h _ e.property).2.2.2.2 t hi.1
  have same (e f : ↥A) (t u x) (he : Inside e t x) (hf : Inside f u x) : e = f := by
    apply Subtype.ext
    by_contra ne
    exact g _ e.property _ f.property ne _ he.1 _ hf.1 (he.2.trans hf.2.symm)
  have left (i) (x) (hx : x ∈ L i) : x = r (rowOf A i) ∨
      ∃ (e : ↥A) (t : ℝ), i = .inr e ∧ Inside e t x := by
    cases i with
    | inl i => exact Or.inl hx
    | inr e =>
      obtain ⟨t,⟨ht,hu⟩,rfl⟩ := hx
      rcases ht.eq_or_lt with he|he
      · subst t; exact Or.inl (h _ e.property).2.2.1
      · exact Or.inr ⟨e,t,rfl,⟨he,by linarith⟩,rfl⟩
  have right (j) (x) (hx : x ∈ R j) : x = c (colOf A j) ∨
      ∃ (e : ↥A) (t : ℝ), j = .inr e ∧ Inside e t x := by
    cases j with
    | inl i => exact Or.inl hx
    | inr e =>
      obtain ⟨t,⟨ht,hu⟩,rfl⟩ := hx
      rcases hu.eq_or_lt with he|he
      · subst t; exact Or.inl (h _ e.property).2.2.2.1
      · exact Or.inr ⟨e,t,rfl,⟨by linarith,he⟩,rfl⟩
  refine ⟨⟨r,c,L,R,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro (i|e)
    · exact isCompact_singleton
    · exact isCompact_Icc.image_of_continuousOn (lh e)
  · rintro (j|e)
    · exact isCompact_singleton
    · exact isCompact_Icc.image_of_continuousOn (rh e)
  · rintro (i|e)
    · exact isPreconnected_singleton
    · exact isPreconnected_Icc.image _ (lh e)
  · rintro (j|e)
    · exact isPreconnected_singleton
    · exact isPreconnected_Icc.image _ (rh e)
  · rintro (i|e)
    · exact rfl
    · exact ⟨0,⟨le_rfl,by norm_num⟩,(h _ e.property).2.2.1⟩
  · rintro (j|e)
    · exact rfl
    · exact ⟨1,⟨by norm_num,le_rfl⟩,(h _ e.property).2.2.2.1⟩
  · intro i j x hx hy
    rcases left _ _ hx with l|⟨e,t,rfl,l⟩ <;> rcases left _ _ hy with k|⟨f,u,rfl,k⟩
    · exact ri (l.symm.trans k)
    · exact ((off _ _ _ k).1 _ l).elim
    · exact ((off _ _ _ l).1 _ k).elim
    · rw [same _ _ _ _ _ l k]
  · intro i j x hx hy
    rcases right _ _ hx with l|⟨e,t,rfl,l⟩ <;> rcases right _ _ hy with k|⟨f,u,rfl,k⟩
    · exact ci (l.symm.trans k)
    · exact ((off _ _ _ k).2 _ l).elim
    · exact ((off _ _ _ l).2 _ k).elim
    · rw [same _ _ _ _ _ l k]
  · intro i j x hx hy
    rcases left _ _ hx with l|⟨e,t,rfl,l⟩ <;> rcases right _ _ hy with k|⟨f,u,rfl,k⟩
    · exact (d _ _ (l.symm.trans k)).elim
    · exact ((off _ _ _ k).1 _ l).elim
    · exact ((off _ _ _ l).2 _ k).elim
    · exact ⟨e,rfl,congrArg Sum.inr (same _ _ _ _ _ l k).symm⟩
  · intro e
    exact ⟨a e.val (1/2),⟨1/2,⟨by norm_num,le_rfl⟩,rfl⟩,⟨1/2,⟨le_rfl,by norm_num⟩,rfl⟩⟩

end BT
