import conjectures.evasiveness_general_bound.Tree

/-!
Restricting a decision tree: some questions get fixed answers, the others are renamed.
Flipping a tree: every answer is read the other way round.
-/

namespace Evasive

/-- `f a = .inl b`: the question `a` gets the fixed answer `b`; `f a = .inr q`: ask `q` instead. -/
def DTree.restrict {α β : Type} (f : α → Bool ⊕ β) : DTree α → DTree β
  | .leaf b => .leaf b
  | .node a t₀ t₁ =>
    match f a with
    | .inl b => if b then DTree.restrict f t₁ else DTree.restrict f t₀
    | .inr q => .node q (DTree.restrict f t₀) (DTree.restrict f t₁)

/-- The answers to the old questions: fixed by `f`, or read from `y`. -/
def combine {α β : Type} (f : α → Bool ⊕ β) (y : β → Bool) (a : α) : Bool :=
  match f a with
  | .inl b => b
  | .inr q => y q

theorem DTree.eval_restrict {α β : Type} (f : α → Bool ⊕ β) (t : DTree α) (y : β → Bool) :
    (t.restrict f).eval y = t.eval (combine f y) := by
  induction t with
  | leaf b => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    cases h : f a with
    | inl b =>
      cases b <;> simp [DTree.restrict, DTree.eval, combine, h, ih₀, ih₁]
    | inr q =>
      simp [DTree.restrict, DTree.eval, combine, h, ih₀, ih₁]

theorem DTree.depth_restrict {α β : Type} (f : α → Bool ⊕ β) (t : DTree α) :
    (t.restrict f).depth ≤ t.depth := by
  induction t with
  | leaf b => simp [DTree.restrict, DTree.depth]
  | node a t₀ t₁ ih₀ ih₁ =>
    cases h : f a with
    | inl b =>
      cases b <;> simp [DTree.restrict, DTree.depth, h] <;> omega
    | inr q =>
      simp [DTree.restrict, DTree.depth, h]
      omega

/-- Swap the two subtrees of every node. -/
def DTree.flip {α : Type} : DTree α → DTree α
  | .leaf b => .leaf b
  | .node a t₀ t₁ => .node a (DTree.flip t₁) (DTree.flip t₀)

theorem DTree.eval_flip {α : Type} (t : DTree α) (x : α → Bool) :
    t.flip.eval x = t.eval (fun a => !x a) := by
  induction t with
  | leaf b => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    cases h : x a <;> simp [DTree.flip, DTree.eval, h, ih₀, ih₁]

theorem DTree.depth_flip {α : Type} (t : DTree α) : t.flip.depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    simp [DTree.flip, DTree.depth, ih₀, ih₁, max_comm]

end Evasive
