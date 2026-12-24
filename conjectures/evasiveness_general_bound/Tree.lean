import conjectures.evasiveness_general_bound.Statement

/-!
Decision trees as objects, with their depth. `decidedIn_iff`: `DecidedIn f d` says exactly that a
tree of depth at most `d` computes `f`.
-/

namespace Evasive

/-- Decision trees whose questions are elements of `α`. -/
inductive DTree (α : Type) : Type
  | leaf : Bool → DTree α
  | node : α → DTree α → DTree α → DTree α

/-- Run a decision tree on the answers `x`: a node asking `a` goes on to its second subtree
when `x a` is `true`, to its first when `x a` is `false`. -/
def DTree.eval {α : Type} : DTree α → (α → Bool) → Bool
  | .leaf b, _ => b
  | .node a t₀ t₁, x => if x a then t₁.eval x else t₀.eval x

/-- The depth of a tree: the most questions it asks on any input. -/
def DTree.depth {α : Type} : DTree α → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => max t₀.depth t₁.depth + 1

theorem decidedIn_eval {α : Type} (t : DTree α) :
    ∀ d, t.depth ≤ d → DecidedIn (fun x => t.eval x = true) d := by
  induction t with
  | leaf b => exact fun d _ => .const (b = true) d
  | node a t₀ t₁ ih₀ ih₁ =>
    intro d hd
    simp only [DTree.depth] at hd
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have h := DecidedIn.ask a _ _ d (ih₀ d (by omega)) (ih₁ d (by omega))
    have e : (fun x : α → Bool => (DTree.node a t₀ t₁).eval x = true) =
        fun x => if x a = true then t₁.eval x = true else t₀.eval x = true := by
      funext x
      cases hx : x a <;> simp [DTree.eval, hx]
    rw [e]; exact h

/-- `DecidedIn f d` means: a decision tree of depth at most `d` computes `f`. -/
theorem decidedIn_iff {α : Type} (f : (α → Bool) → Prop) (d : ℕ) :
    DecidedIn f d ↔ ∃ t : DTree α, (∀ x, t.eval x = true ↔ f x) ∧ t.depth ≤ d := by
  classical
  constructor
  · intro h
    induction h with
    | const b d => exact ⟨.leaf (decide b), fun x => by simp [DTree.eval], Nat.zero_le _⟩
    | ask a f₀ f₁ d _ _ ih₀ ih₁ =>
      obtain ⟨t₀, h₀, d₀⟩ := ih₀
      obtain ⟨t₁, h₁, d₁⟩ := ih₁
      refine ⟨.node a t₀ t₁, fun x => ?_, by simp only [DTree.depth]; omega⟩
      cases hx : x a <;> simp [DTree.eval, hx, h₀, h₁]
  · rintro ⟨t, ht, hd⟩
    have e : f = fun x => t.eval x = true := funext fun x => propext (ht x).symm
    rw [e]; exact decidedIn_eval t d hd

/-- The form in which the proof has it: a tree of depth below `c`. -/
theorem decidedIn_of_tree {α : Type} {f : (α → Bool) → Prop} {c : ℕ}
    (h : ∃ t : DTree α, (∀ x, t.eval x = true ↔ f x) ∧ t.depth < c) : ∃ d < c, DecidedIn f d := by
  obtain ⟨t, ht, hd⟩ := h
  exact ⟨t.depth, hd, (decidedIn_iff f _).mpr ⟨t, ht, le_rfl⟩⟩

end Evasive
