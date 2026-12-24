import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-- Every finite union-closed family `F` with at least two members has an element that lies in at
least `(1/2 - 5 (d / ln N) (1 + ln (ln N / d))) N` of the members, where `N` is the number of
members and `d` is the VC dimension of `F` (Mathlib's `Finset.vcDim`: the largest size of a set
that `F` shatters). -/
def Claim : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → 2 ≤ F.card →
      ∃ x : α,
        (1 / 2 - 5 * (F.vcDim / Real.log F.card) *
          (1 + Real.log (Real.log F.card / F.vcDim))) * F.card
            ≤ (F.filter (fun A => x ∈ A)).card
