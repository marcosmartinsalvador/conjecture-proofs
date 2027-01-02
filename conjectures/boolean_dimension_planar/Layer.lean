import conjectures.boolean_dimension_planar.Fam

/-!
PROOF.md, part B: (B3), one layer. `S` is a connected set, `W` a set of elements without
neighbours in `S`, each with a neighbour that has a neighbour in `S`.
-/

namespace BDP

open Finset

universe u

variable {V : Type u} [Fintype V] {l m f : V → ℤ}

/-- Joined, in one of the two directions. -/
def Adj (l m f : V → ℤ) (u v : V) : Prop := E l m f u v ∨ E l m f v u

open Classical in
/-- The points of the elements of `S`. -/
noncomputable def pts (l m f : V → ℤ) (S : V → Prop) : Finset ℤ :=
  (univ.filter S).image l ∪ (univ.filter S).image m ∪ (univ.filter S).image f

omit [Fintype V] in
theorem mem_pts [Fintype V] (S : V → Prop) (z : ℤ) :
    z ∈ pts l m f S ↔ ∃ s, S s ∧ (z = l s ∨ z = m s ∨ z = f s) := by
  classical
  simp only [pts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨s, h1, rfl⟩ | ⟨s, h1, rfl⟩) | ⟨s, h1, rfl⟩)
    · exact ⟨s, h1, Or.inl rfl⟩
    · exact ⟨s, h1, Or.inr (Or.inl rfl)⟩
    · exact ⟨s, h1, Or.inr (Or.inr rfl)⟩
  · rintro ⟨s, h1, rfl | rfl | rfl⟩
    · exact Or.inl (Or.inl ⟨s, h1, rfl⟩)
    · exact Or.inl (Or.inr ⟨s, h1, rfl⟩)
    · exact Or.inr ⟨s, h1, rfl⟩

/-- `S` has a point in the left interval of `w`. -/
def HJ (l m f : V → ℤ) (S : V → Prop) (w : V) : Prop := ∃ z ∈ pts l m f S, l w < z ∧ z < m w

/-- `S` has a point in the right interval of `w`. -/
def HA (l m f : V → ℤ) (S : V → Prop) (w : V) : Prop := ∃ z ∈ pts l m f S, m w < z ∧ z < f w

/-- What the points of `S` and the elements outside `S` have to do with each other. -/
theorem out_ne (F : Fam l m f) {S : V → Prop} {w : V} (hw : ¬ S w) {z : ℤ}
    (hz : z ∈ pts l m f S) : z ≠ l w ∧ z ≠ m w ∧ z ≠ f w := by
  obtain ⟨s, hs, h⟩ := (mem_pts S z).1 hz
  have h0 : s ≠ w := fun h => hw (h ▸ hs)
  have h1 := F.ll s w; have h2 := F.mm s w; have h3 := F.ff s w
  have h4 := F.nlm s w; have h5 := F.nlm w s; have h6 := F.nlf s w; have h7 := F.nlf w s
  have h8 := F.nmf s w; have h9 := F.nmf w s
  refine ⟨?_, ?_, ?_⟩ <;> intro h10 <;> rcases h with h | h | h <;>
    first | exact h0 (h1 (by omega)) | exact h0 (h2 (by omega)) | exact h0 (h3 (by omega))

/-- W_1 -/
theorem w1 (F : Fam l m f) (S : V → Prop) :
    ∃ c : V → Fin 3, ∀ u w, ¬ S u → ¬ S w → ¬ HA l m f S u → HJ l m f S w →
      E l m f u w → c u ≠ c w := by
  obtain ⟨h1, h1a, h1b⟩ := slots (pts l m f S) l m F.J
  refine ⟨fun v => h1 (m v), ?_⟩
  intro u w hu hw hA ⟨z, hz, hz1, hz2⟩ ⟨e1, e2, e3⟩ heq
  apply h1b w ⟨z, hz, by omega, hz2⟩
  dsimp only at heq
  rw [← heq]
  apply h1a
  intro y hy
  have := out_ne F hu hy
  constructor
  · intro h
    by_contra h2
    exact hA ⟨y, hy, by omega, by omega⟩
  · intro; omega

/-- W_2 -/
theorem w2 (F : Fam l m f) (S : V → Prop) :
    ∃ c : V → Fin 3, ∀ u w, ¬ S u → ¬ S w → HA l m f S u → ¬ HJ l m f S w →
      E l m f u w → c u ≠ c w := by
  obtain ⟨h1, h1a, h1b⟩ := slots (pts l m f S) m f F.A
  refine ⟨fun v => h1 (m v), ?_⟩
  intro u w hu hw ⟨z, hz, hz1, hz2⟩ hJ ⟨e1, e2, e3⟩ heq
  apply h1b u ⟨z, hz, by omega, hz2⟩
  dsimp only at heq
  rw [heq]
  apply h1a
  intro y hy
  have := out_ne F hw hy
  constructor
  · intro h
    by_contra h2
    exact hJ ⟨y, hy, by omega, by omega⟩
  · intro; omega

/-- W_0 -/
theorem w0 (F : Fam l m f) (S W : V → Prop) (hWS : ∀ w, W w → ¬ S w)
    (hW : ∀ w, W w → ¬ HJ l m f S w ∧ ¬ HA l m f S w)
    (hp : ∀ w, W w → ∃ p, Adj l m f w p ∧ ¬ S p ∧ ∃ s, S s ∧ Adj l m f p s) :
    ∃ c : V → (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3), ∀ u w, W u → W w → E l m f u w → c u ≠ c w := by
  classical
  let R : ℤ → V → Prop := fun z w => W w ∧ z ∈ pts l m f S ∧ f w < z ∧
    (∀ y ∈ pts l m f S, m w < y → z ≤ y) ∧ ∃ p, Adj l m f w p ∧ l p < z ∧ z < f p
  let L : ℤ → V → Prop := fun z w => W w ∧ z ∈ pts l m f S ∧ z < l w ∧
    (∀ y ∈ pts l m f S, y < m w → y ≤ z) ∧ ∃ p, Adj l m f w p ∧ l p < z ∧ z < f p
  have hR : ∀ z, ∃ c : V → Fin 3 × Fin 3, ∀ u w, R z u → R z w → E l m f u w → c u ≠ c w := by
    intro z
    apply c2 F z
    rintro w ⟨_, _, h1, _, p, h2, h3⟩
    exact ⟨h1, p, h2, h3⟩
  have hL : ∀ z, ∃ c : V → Fin 3 × Fin 3, ∀ u w, L z u → L z w → E l m f u w → c u ≠ c w := by
    intro z
    apply c2' F z
    rintro w ⟨_, _, h1, _, p, h2, h3⟩
    exact ⟨h1, p, h2, h3⟩
  choose cR hcR using hR
  choose cL hcL using hL
  have ex : ∀ w, W w → (∃ z, R z w) ∨ ∃ z, L z w := by
    intro w hw
    obtain ⟨p, hwp, hpS, s, hs, hps⟩ := hp w hw
    obtain ⟨h1, h2⟩ := hW w hw
    have mw := F.lm w; have fw := F.mf w; have mp := F.lm p; have fp := F.mf p
    have hz0 : ∃ z ∈ pts l m f S, l p < z ∧ z < f p := by
      rcases hps with h | h
      · exact ⟨l s, (mem_pts S _).2 ⟨s, hs, Or.inl rfl⟩, by unfold E at h; omega⟩
      · exact ⟨f s, (mem_pts S _).2 ⟨s, hs, Or.inr (Or.inr rfl)⟩, by unfold E at h; omega⟩
    have nospan : ∀ y ∈ pts l m f S, y < l w ∨ f w < y := by
      intro y hy
      have := out_ne F (hWS w hw) hy
      by_contra hcon
      by_cases h3 : y < m w
      · exact h1 ⟨y, hy, by omega, h3⟩
      · exact h2 ⟨y, hy, by omega, by omega⟩
    obtain ⟨z0, hz0, hz1, hz2⟩ := hz0
    have hwp' : l p < f w ∧ l w < f p := by
      unfold Adj E at hwp; omega
    rcases nospan z0 hz0 with h3 | h3
    · right
      let T := (pts l m f S).filter (· < m w)
      have hT : T.Nonempty := ⟨z0, Finset.mem_filter.2 ⟨hz0, by omega⟩⟩
      have t1 := Finset.mem_filter.1 (T.max'_mem hT)
      have t2 := nospan _ t1.1
      have t3 := T.le_max' z0 (Finset.mem_filter.2 ⟨hz0, by omega⟩)
      refine ⟨T.max' hT, hw, t1.1, by omega, ?_, p, hwp, by omega, by omega⟩
      intro y hy hym
      exact T.le_max' y (Finset.mem_filter.2 ⟨hy, hym⟩)
    · left
      let T := (pts l m f S).filter (m w < ·)
      have hT : T.Nonempty := ⟨z0, Finset.mem_filter.2 ⟨hz0, by omega⟩⟩
      have t1 := Finset.mem_filter.1 (T.min'_mem hT)
      have t2 := nospan _ t1.1
      have t3 := T.min'_le z0 (Finset.mem_filter.2 ⟨hz0, by omega⟩)
      refine ⟨T.min' hT, hw, t1.1, by omega, ?_, p, hwp, by omega, by omega⟩
      intro y hy hym
      exact T.min'_le y (Finset.mem_filter.2 ⟨hy, hym⟩)
  refine ⟨fun w => if h : ∃ z, R z w then Sum.inl (cR h.choose w) else
    if h : ∃ z, L z w then Sum.inr (cL h.choose w) else Sum.inl (0, 0), ?_⟩
  intro u w hu hw e
  have nospan : ∀ v, W v → ∀ y ∈ pts l m f S, y < l v ∨ f v < y := by
    intro v hv y hy
    obtain ⟨h1, h2⟩ := hW v hv
    have := out_ne F (hWS v hv) hy
    by_contra hcon
    by_cases h3 : y < m v
    · exact h1 ⟨y, hy, by omega, h3⟩
    · exact h2 ⟨y, hy, by omega, by omega⟩
  have mw := F.lm w; have fw := F.mf w; have mu := F.lm u; have fu := F.mf u
  have e' := e
  obtain ⟨e1, e2, e3⟩ := e
  by_cases r1 : ∃ z, R z u
  · by_cases r2 : ∃ z, R z w
    · have g1 := r1.choose_spec
      have g2 := r2.choose_spec
      have h3 : r1.choose = r2.choose := by
        obtain ⟨_, a1, a2, a3, _⟩ := g1
        obtain ⟨_, b1, b2, b3, _⟩ := g2
        have := nospan w hw _ a1
        have := a3 _ b1 (by omega)
        have := b3 _ a1 (by omega)
        omega
      simp only [r1, r2, dite_eq_left, ne_eq, Sum.inl.injEq]
      have := hcR _ u w g1 (h3 ▸ g2) e'
      rwa [← h3]
    · have r3 := (ex w hw).resolve_left r2
      simp only [r1, r2, r3, dite_eq_left, dite_eq_right, not_false_eq_true, ne_eq, reduceCtorEq]
  · have r3 := (ex u hu).resolve_left r1
    by_cases r2 : ∃ z, R z w
    · simp only [r1, r2, r3, dite_eq_left, dite_eq_right, not_false_eq_true, ne_eq, reduceCtorEq]
    · have r4 := (ex w hw).resolve_left r2
      have g1 := r3.choose_spec
      have g2 := r4.choose_spec
      have h3 : r3.choose = r4.choose := by
        obtain ⟨_, a1, a2, a3, _⟩ := g1
        obtain ⟨_, b1, b2, b3, _⟩ := g2
        have := nospan u hu _ b1
        have := b3 _ a1 (by omega)
        have := a3 _ b1 (by omega)
        omega
      simp only [r1, r2, r3, r4, dite_eq_left, dite_eq_right, not_false_eq_true, ne_eq, Sum.inr.injEq]
      have := hcL _ u w g1 (h3 ▸ g2) e'
      rwa [← h3]

end BDP
