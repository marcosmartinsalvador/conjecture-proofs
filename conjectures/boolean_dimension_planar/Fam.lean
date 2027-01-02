import conjectures.boolean_dimension_planar.Slots
import conjectures.boolean_dimension_planar.Forest

/-!
PROOF.md, part B: two families of intervals on a line, (B2), and the pieces of (B3).
-/

namespace BDP

open Finset

universe u

variable {V : Type u}

/-- Three numbers `l v < m v < f v` for every `v`, all different; the intervals `(l v, m v)` are
nested or disjoint, and the intervals `(m v, f v)` too. -/
structure Fam (l m f : V → ℤ) : Prop where
  lm : ∀ v, l v < m v
  mf : ∀ v, m v < f v
  ll : ∀ u v, l u = l v → u = v
  mm : ∀ u v, m u = m v → u = v
  ff : ∀ u v, f u = f v → u = v
  nlm : ∀ u v, l u ≠ m v
  nlf : ∀ u v, l u ≠ f v
  nmf : ∀ u v, m u ≠ f v
  J : ∀ u v, l u < l v → l v < m u → m u < m v → False
  A : ∀ u v, m u < m v → m v < f u → f u < f v → False

/-- The right interval of `u` crosses the left interval of `v`. -/
def E (l m f : V → ℤ) (u v : V) : Prop := m u < l v ∧ l v < f u ∧ f u < m v

variable {l m f : V → ℤ}

theorem Fam.mirror (F : Fam l m f) : Fam (fun v => - f v) (fun v => - m v) (fun v => - l v) where
  lm v := by have := F.mf v; omega
  mf v := by have := F.lm v; omega
  ll u v h := F.ff u v (by omega)
  mm u v h := F.mm u v (by omega)
  ff u v h := F.ll u v (by omega)
  nlm u v h := F.nmf v u (by omega)
  nlf u v h := F.nlf v u (by omega)
  nmf u v h := F.nlm v u (by omega)
  J u v h1 h2 h3 := F.A v u (by omega) (by omega) (by omega)
  A u v h1 h2 h3 := F.J v u (by omega) (by omega) (by omega)

theorem E_mirror (u v : V) :
    E (fun v => - f v) (fun v => - m v) (fun v => - l v) u v ↔ E l m f v u := by
  unfold E; dsimp only; omega

/-- (B0) -/
theorem c0 {a b c : V} (h1 : E l m f a b) (h2 : E l m f b c) (h3 : E l m f a c) : False := by
  unfold E at *; omega

/-- (B2) -/
theorem c2 [Fintype V] (F : Fam l m f) (σ : ℤ) (W : V → Prop)
    (h : ∀ w, W w → f w < σ ∧ ∃ p, (E l m f w p ∨ E l m f p w) ∧ l p < σ ∧ σ < f p) :
    ∃ c : V → Fin 3 × Fin 3, ∀ u w, W u → W w → E l m f u w → c u ≠ c w := by
  classical
  have h' : ∀ w, W w → ∃ p, E l m f w p ∧ l p < σ ∧ σ < f p := by
    intro w hw
    obtain ⟨h1, p, h2 | h2, h3⟩ := h w hw
    · exact ⟨p, h2, h3⟩
    · have := F.mf w
      unfold E at h2; omega
  let P : Finset V := univ.filter (fun p => l p < σ ∧ σ < f p)
  let PL : Finset ℤ := (P.filter (fun p => m p < σ)).image m
  let PS : Finset ℤ := PL ∪ P.image l
  have memL : ∀ z, z ∈ PL ↔ ∃ p, (l p < σ ∧ σ < f p) ∧ m p < σ ∧ m p = z := by
    intro z; simp [PL, P, and_assoc]
  have memS : ∀ z, z ∈ PS ↔ z ∈ PL ∨ ∃ p, (l p < σ ∧ σ < f p) ∧ l p = z := by
    intro z; simp [PS, P, and_assoc]
  obtain ⟨h1, h1a, h1b⟩ := slots PL l m F.J
  obtain ⟨h2, h2a, h2b⟩ := slots PS m f F.A
  refine ⟨fun v => (h1 (m v), h2 (m v)), ?_⟩
  intro u w hu hw e heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨e1, e2⟩ := heq
  have fu := (h u hu).1
  have fw := (h w hw).1
  have mfw := F.mf w
  obtain ⟨e3, e4, e5⟩ := e
  have a1 : h1 (m u) = h1 (l w) := by
    apply h1a
    intro z hz
    obtain ⟨p, hp, hp2, rfl⟩ := (memL z).1 hz
    have b1 := F.A u p
    have b2 := F.nlm w p
    have b3 : m p ≠ m u := by
      intro h3; have := F.mm _ _ h3; subst this; omega
    constructor
    · intro; omega
    · intro h4
      by_contra h5
      exact b1 (by omega) (by omega) (by omega)
  have hz : ¬ ∃ z ∈ PL, l w ≤ z ∧ z < m w := by
    intro hz
    exact h1b w hz (by rw [← a1, e1])
  have a2 : h2 (f u) = h2 (m w) := by
    apply h2a
    intro z hzS
    constructor
    · intro; omega
    · intro h4
      by_contra h5
      rcases (memS z).1 hzS with h6 | ⟨p, hp, rfl⟩
      · exact hz ⟨z, h6, by omega, h4⟩
      · have b1 := F.J w p
        have b2 := F.lm p
        have b3 : m p ≠ m w := by
          intro h3; have := F.mm _ _ h3; subst this; omega
        have b4 : m p < m w := by
          by_contra h6
          exact b1 (by omega) (by omega) (by omega)
        exact hz ⟨m p, (memL _).2 ⟨p, hp, by omega, rfl⟩, by omega, b4⟩
  obtain ⟨p, ⟨p1, p2, p3⟩, hp⟩ := h' u hu
  exact h2b u ⟨l p, (memS _).2 (Or.inr ⟨p, hp, rfl⟩), by omega, p2⟩ (by rw [a2, e2])

/-- (B2), mirrored. -/
theorem c2' [Fintype V] (F : Fam l m f) (σ : ℤ) (W : V → Prop)
    (h : ∀ w, W w → σ < l w ∧ ∃ p, (E l m f w p ∨ E l m f p w) ∧ l p < σ ∧ σ < f p) :
    ∃ c : V → Fin 3 × Fin 3, ∀ u w, W u → W w → E l m f u w → c u ≠ c w := by
  obtain ⟨c, hc⟩ := c2 F.mirror (-σ) W (by
    intro w hw
    obtain ⟨h1, p, h2, h3, h4⟩ := h w hw
    refine ⟨by omega, p, ?_, by omega, by omega⟩
    rw [E_mirror, E_mirror]; exact h2.symm)
  exact ⟨c, fun u w hu hw e => (hc w u hw hu ((E_mirror w u).2 e)).symm⟩

/-- The piece of the line, cut at the points of `P`, that contains `t`. It is named after its left
end; the two outermost pieces count as one. -/
theorem piece (P : Finset ℤ) (hP : P.Nonempty) (t : ℤ) (ht : t ∉ P) :
    ∃ z ∈ P, ∀ a ∈ P, ∀ b ∈ P, a < b → ((a ≤ z ∧ z < b) ↔ (a < t ∧ t < b)) := by
  classical
  by_cases h : (P.filter (· < t)).Nonempty
  · have h1 := (P.filter (· < t)).max'_mem h
    rw [Finset.mem_filter] at h1
    refine ⟨_, h1.1, ?_⟩
    intro a ha b hb _
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨by omega, ?_⟩
      by_contra h5
      have h6 : b ≠ t := fun h => ht (h ▸ hb)
      have := (P.filter (· < t)).le_max' b (Finset.mem_filter.2 ⟨hb, by omega⟩)
      omega
    · rintro ⟨h3, h4⟩
      exact ⟨(P.filter (· < t)).le_max' a (Finset.mem_filter.2 ⟨ha, h3⟩), by omega⟩
  · refine ⟨_, P.max'_mem hP, ?_⟩
    intro a ha b hb _
    constructor
    · rintro ⟨_, h4⟩
      have := P.le_max' b hb
      omega
    · rintro ⟨h3, _⟩
      exact absurd ⟨a, Finset.mem_filter.2 ⟨ha, h3⟩⟩ h

/-- Sums over unions of classes. -/
theorem sum_classes {β P : Type*} [Fintype β] [DecidableEq P] (p : β → P) (x : β → ZMod 2)
    (hp : ∀ a, ∑ b with p b = a, x b = 0) (T : β → Prop) [DecidablePred T]
    (hT : ∀ b b', p b = p b' → T b → T b') : ∑ b with T b, x b = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := univ.image p) (fun b _ => by simp)]
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : ∃ b, T b ∧ p b = a
  · obtain ⟨b, h1, h2⟩ := h
    rw [← hp a]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hT b c (h2.trans h.symm) h1, h⟩⟩
  · rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
    intro c hc hca
    exact h ⟨c, (Finset.mem_filter.1 hc).2, hca⟩

end BDP
