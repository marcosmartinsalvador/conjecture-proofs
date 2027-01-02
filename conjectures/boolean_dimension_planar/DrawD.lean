import conjectures.boolean_dimension_planar.DrawC
import conjectures.boolean_dimension_planar.Map

/-!
From a drawing in the plane with straight edges to a plane map, last part: turn the plane a little, so
that no two vertices are above one another.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V]

/-- two edges meet at most in a common end -/
def Straight (adj : V → V → Prop) (φ : V → ℝ × ℝ) : Prop :=
  ∀ a b c d, adj a b → adj c d → ¬ (a = c ∧ b = d) → ¬ (a = d ∧ b = c) →
    ∀ p, p ∈ segment ℝ (φ a) (φ b) → p ∈ segment ℝ (φ c) (φ d) →
      (p = φ a ∨ p = φ b) ∧ (p = φ c ∨ p = φ d)

theorem exists_shear (φ : V → ℝ × ℝ) : ∃ t : ℝ, ∀ a b,
    (φ a).1 + t * (φ a).2 = (φ b).1 + t * (φ b).2 → φ a = φ b := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image fun p : V × V => - ((φ p.1).1 - (φ p.2).1) / ((φ p.1).2 - (φ p.2).2))
  refine ⟨t, fun a b h => ?_⟩
  by_cases e : (φ a).2 = (φ b).2
  · rw [e] at h; exact Prod.ext (by linarith) e
  · exfalso; apply ht
    rw [Finset.mem_image]
    refine ⟨(a, b), Finset.mem_univ _, ?_⟩
    have : (φ a).2 - (φ b).2 ≠ 0 := sub_ne_zero.2 e
    simp only
    field_simp
    linarith

theorem exists_pmap {adj : V → V → Prop} (symm : ∀ a b, adj a b → adj b a) (irr : ∀ a, ¬ adj a a)
    {φ : V → ℝ × ℝ} (inj : Function.Injective φ) (h : Straight adj φ) :
    ∃ P : PMap V, P.adj = adj := by
  obtain ⟨t, ht⟩ := exists_shear φ
  refine Dr.pmap (X := fun v => (φ v).1 + t * (φ v).2) (Y := fun v => (φ v).2)
    ⟨symm, irr, fun a b e => inj (ht a b e), ?_⟩
  intro a b c d hab hcd h1 h2 hne x x1 x2 x3 x4 he
  -- the point of the edge `a b` over `x`
  have pt : ∀ a b : V, (φ a).1 + t * (φ a).2 < (φ b).1 + t * (φ b).2 →
      (φ a).1 + t * (φ a).2 ≤ x → x ≤ (φ b).1 + t * (φ b).2 → ∀ y,
      ln (fun v => (φ v).1 + t * (φ v).2) (fun v => (φ v).2) a b x = y →
      (x - t * y, y) ∈ segment ℝ (φ a) (φ b) := by
    intro a b hl l1 l2 y hy
    rw [segment_eq_image']
    have hd : (0 : ℝ) < ((φ b).1 + t * (φ b).2) - ((φ a).1 + t * (φ a).2) := by linarith
    refine ⟨(x - ((φ a).1 + t * (φ a).2)) / (((φ b).1 + t * (φ b).2) - ((φ a).1 + t * (φ a).2)),
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, ?_⟩
    have e2 : (φ a).2 + (x - ((φ a).1 + t * (φ a).2)) /
        (((φ b).1 + t * (φ b).2) - ((φ a).1 + t * (φ a).2)) * ((φ b).2 - (φ a).2) = y := by
      rw [← hy]; unfold ln sl; simp only; field_simp
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      rw [← e2]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      exact e2
  have p1 := pt a b h1 x1 x2 _ rfl
  have p2 := pt c d h2 x3 x4 _ he.symm
  have hx : ∀ v : V, ∀ y, (x - t * y, y) = φ v → x = (φ v).1 + t * (φ v).2 := by
    intro v y e; rw [← e]; simp
  obtain ⟨q1, q2⟩ := h a b c d hab hcd hne (by rintro ⟨rfl, rfl⟩; linarith) _ p1 p2
  exact ⟨q1.imp (hx a _) (hx b _), q2.imp (hx c _) (hx d _)⟩

end BDP
