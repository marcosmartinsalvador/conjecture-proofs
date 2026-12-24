import conjectures.grzesik_transitive_triangle.Statement
import Mathlib.Tactic

/-! Small facts that would fail if a definition in the statement were wrong. -/

namespace GrzesikOne

/-- The blow-up of the directed cycle of length `g`: `d` points in each of `g` places. -/
def blowUp (g d : ℕ) : Digraph (ZMod g × Fin d) where
  Adj x y := y.1 = x.1 + 1

/-- It has `g * d` points. -/
example (g d : ℕ) [NeZero g] : Fintype.card (ZMod g × Fin d) = g * d := by simp [ZMod.card]

/-- Every point has exactly `d` arcs going out, so the bound of the theorem is attained. -/
theorem blowUp_outDegree (g d : ℕ) (x : ZMod g × Fin d) : (blowUp g d).outDegree x = d := by
  have : {y | (blowUp g d).Adj x y} = (fun i : Fin d => (x.1 + 1, i)) '' Set.univ := by
    ext ⟨a, i⟩
    simp [blowUp, eq_comm]
  rw [Digraph.outDegree, this, Set.ncard_image_of_injective _ (fun i j h => by simpa using h)]
  simp

/-- It is an oriented graph when `g ≥ 3`. -/
theorem blowUp_oriented (g d : ℕ) (hg : 3 ≤ g) : (blowUp g d).IsOrientedGraph := by
  intro x y h h'
  have h : y.1 = x.1 + 1 := h
  have h' : x.1 = y.1 + 1 := h'
  have h2 : ((2 : ℕ) : ZMod g) = 0 := by
    have : x.1 = x.1 + 1 + 1 := by rw [← h]; exact h'
    push_cast
    linear_combination -this
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 g).mp h2)
  omega

/-- It has no transitive triangle when `g ≥ 2`. -/
theorem blowUp_triangle (g d : ℕ) (hg : 2 ≤ g) : ¬ (blowUp g d).HasTransitiveTriangle := by
  rintro ⟨x, y, z, h1, h2, h3⟩
  have h1 : y.1 = x.1 + 1 := h1
  have h2 : z.1 = y.1 + 1 := h2
  have h3 : z.1 = x.1 + 1 := h3
  have h4 : ((1 : ℕ) : ZMod g) = 0 := by
    push_cast
    linear_combination h3 - h2 - h1
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 1 g).mp h4)
  omega

/-- It has no directed cycle shorter than `g`. -/
theorem blowUp_cycle (g d m : ℕ) (hm : 1 ≤ m) (hmg : m < g) :
    ¬ (blowUp g d).HasDirectedCycle m := by
  rintro ⟨v, -, h⟩
  have h : ∀ i, (v (i + 1)).1 = (v i).1 + 1 := h
  have key : ∀ t : ℕ, (v (t : ZMod m)).1 = (v 0).1 + t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => push_cast; rw [h, ih]; ring
  have h0 := key m
  rw [ZMod.natCast_self] at h0
  have h4 : ((m : ℕ) : ZMod g) = 0 := by linear_combination -h0
  have := Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m g).mp h4)
  omega

/-- The directed triangle does have a directed cycle of length 3. -/
example : (blowUp 3 1).HasDirectedCycle 3 :=
  ⟨fun i => (i, 0), fun i j h => by simpa using h, fun i => rfl⟩

end GrzesikOne
