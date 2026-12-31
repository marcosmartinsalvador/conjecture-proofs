import conjectures.robot_wall_lower_bound.Content

/-! What the robot has not seen has no influence: the forms of this that the induction step needs. -/

namespace WallLower

open Finset

section Agree

variable {T : ℕ} [NeZero T] {Λ : TopLaw T} {n l : ℕ} {c : Str × ℤ}
  {h : Cnt Λ (l + 1) → ℤ → Str → Bool} {P : Cnt Λ (l + 1) → ℕ → ℤ × Str}

/-- the hypotheses of the statement of the induction -/
structure Hyp (h : Cnt Λ (l + 1) → ℤ → Str → Bool) (P : Cnt Λ (l + 1) → ℕ → ℤ × Str)
    (c : Str × ℤ) : Prop where
  good : ∀ ω, GoodP T (P ω)
  na : NA h P
  hin : ∀ ω z a, Ein T (l + 1) c z a → h ω z a = blk Λ (l + 1) ω z a
  hout : ∀ ω ω' z a, ¬ Ein T (l + 1) c z a → h ω z a = h ω' z a

variable (H : Hyp h P c)
include H

lemma Hyp.h_upd (θ : Λ.Θ) (u : Fin T × Bool → Cnt Λ l) (B : Fin T × Bool) (v v' : Cnt Λ l)
    (z : ℤ) (a : Str) (hn : ¬ Ein T l (sbc c B.1 B.2) z a) :
    h (mkC θ (Function.update u B v)) z a = h (mkC θ (Function.update u B v')) z a := by
  by_cases h1 : Ein T (l + 1) c z a
  · rw [H.hin _ _ _ h1, H.hin _ _ _ h1]
    have h2 : (slt (T := T) (z / qq T l), upr l a 0) ≠ B := by
      rintro rfl
      exact hn (ein_sub.2 ⟨h1, rfl, rfl⟩)
    simp only [blk_mk, Function.update_of_ne h2]
  · exact H.hout _ _ _ _ h1

lemma Hyp.h_sub (θ : Λ.Θ) (u : Fin T × Bool → Cnt Λ l) (B : Fin T × Bool) (v : Cnt Λ l)
    (hB : Λ.on θ B.1 B.2 = true) (z : ℤ) (a : Str) (hn : Ein T l (sbc c B.1 B.2) z a) :
    h (mkC θ (Function.update u B v)) z a = blk Λ l v z a := by
  obtain ⟨h1, h2, h3⟩ := ein_sub.1 hn
  rw [H.hin _ _ _ h1]
  have h4 : (slt (T := T) (z / qq T l), upr l a 0) = B := Prod.ext h2 h3
  simp only [blk_mk, h2, h3, hB, Bool.true_and]
  rw [show ((B.1, B.2) : Fin T × Bool) = B from rfl, Function.update_self]

/-- until a small copy is opened, its content has no influence -/
lemma Hyp.path_upd (θ : Λ.Θ) (u : Fin T × Bool → Cnt Λ l) (B : Fin T × Bool) (v v' : Cnt Λ l)
    {i : ℕ} (ho : opn1 (qq T l) (pl l (P (mkC θ (Function.update u B v)))) (sbc c B.1 B.2) i) :
    ∀ j ≤ i, P (mkC θ (Function.update u B v)) j = P (mkC θ (Function.update u B v')) j := by
  exact H.na _ _ i fun j hj z hz => H.h_upd θ u B v v' z _ fun h1 =>
    ho.2 j hj (inn_of_ein h1 hz)

omit H in
lemma pl_congr {p p' : ℕ → ℤ × Str} {i : ℕ} (h : ∀ j ≤ i, p j = p' j) (l : ℕ) :
    ∀ j ≤ i, pl l p j = pl l p' j := by
  intro j hj; rw [pl_apply, pl_apply, h j hj]

lemma Hyp.opd_upd (θ : Λ.Θ) (u : Fin T × Bool → Cnt Λ l) (B : Fin T × Bool) (v v' : Cnt Λ l)
    (ho : ∃ i ≤ n, opd (qq T l) (pl l (P (mkC θ (Function.update u B v)))) c B.1 B.2 i) :
    ∃ i ≤ n, opd (qq T l) (pl l (P (mkC θ (Function.update u B v')))) c B.1 B.2 i := by
  obtain ⟨i, hi, h1⟩ := ho
  exact ⟨i, hi, (opd_congr (pl_congr (H.path_upd θ u B v v' h1.1) l)).1 h1⟩

/-- until the big copy is opened, its content has no influence -/
lemma Hyp.path_open {ω : Cnt Λ (l + 1)} (ω' : Cnt Λ (l + 1)) {i : ℕ}
    (ho : opn1 (qq T (l + 1)) (pl (l + 1) (P ω)) c i) : ∀ j ≤ i, P ω j = P ω' j := by
  exact H.na _ _ i fun j hj z hz => H.hout _ _ z _ fun h1 => ho.2 j hj (inn_of_ein h1 hz)

/-- only the pattern of the small copies matters, not the rest of the randomness of the level -/
lemma Hyp.path_on {θ θ' : Λ.Θ} (hon : Λ.on θ = Λ.on θ') (u : Fin T × Bool → Cnt Λ l) :
    P (mkC θ u) = P (mkC θ' u) := by
  funext i
  refine H.na _ _ i (fun j hj z hz => ?_) i le_rfl
  by_cases h1 : Ein T (l + 1) c z (P (mkC θ u) j).2
  · rw [H.hin _ _ _ h1, H.hin _ _ _ h1]
    simp only [blk_mk, hon]
  · exact H.hout _ _ _ _ h1

/-- two patterns that agree on everything opened so far give the same path -/
lemma Hyp.agree {θ θ' : Λ.Θ} {u : Fin T × Bool → Cnt Λ l} {i : ℕ}
    (hA : ∀ j < i, inn (qq T (l + 1)) (pl (l + 1) (P (mkC θ u))) c j →
      act (qq T (l + 1)) (pl (l + 1) (P (mkC θ u))) c j)
    (hB : ∀ t σ, ∀ j < i, ent (qq T l) (pl l (P (mkC θ u))) c t σ j → Λ.on θ t σ = Λ.on θ' t σ) :
    ∀ j ≤ i, P (mkC θ u) j = P (mkC θ' u) j := by
  refine H.na _ _ i fun j hj z hz => ?_
  by_cases h1 : Ein T (l + 1) c z (P (mkC θ u) j).2
  · rw [H.hin _ _ _ h1, H.hin _ _ _ h1]
    have h2 : Ein T l (sbc c (slt (z / qq T l)) (upr l (P (mkC θ u) j).2 0)) z (P (mkC θ u) j).2 :=
      ein_sub.2 ⟨h1, rfl, rfl⟩
    have h8 := hB _ _ j hj ⟨inn_of_ein h2 hz, hA j hj (inn_of_ein h1 hz)⟩
    simp only [blk_mk, h8]
  · exact H.hout _ _ _ _ h1

end Agree

end WallLower
