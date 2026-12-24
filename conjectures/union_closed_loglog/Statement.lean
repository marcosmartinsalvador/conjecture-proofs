import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Frankl's union-closed sets conjecture for families that are large compared with their VC dimension: there is an absolute constant
`K` such that a union-closed family of VC dimension at most `d` with at least `exp (exp (K (d + 1) log (d + 2)))` members has an
element in more than half of its members. -/

open Finset Real

def Claim : Prop :=
  ∃ K : ℝ, ∀ (d : ℕ) (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → F.vcDim ≤ d →
    exp (exp (K * ((d + 1) * log (d + 2)))) ≤ F.card →
      ∃ x : α, F.card < 2 * (F.filter (fun A => x ∈ A)).card
