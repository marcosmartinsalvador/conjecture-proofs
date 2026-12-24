import Mathlib.Combinatorics.SetFamily.Shatter

/-- For every `d` there is `N₀` such that every finite union-closed family `F` of VC dimension at most `d`
(Mathlib's `Finset.vcDim`: the largest size of a set that `F` shatters) with at least `N₀` members has an
element that lies in more than half of the members. -/
def Claim : Prop :=
  ∀ d : ℕ, ∃ N₀ : ℕ, ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → F.vcDim ≤ d → N₀ ≤ F.card →
      ∃ x : α, F.card < 2 * (F.filter (fun A => x ∈ A)).card
