import conjectures.large_sets_kirkman.Snd2
import conjectures.large_sets_kirkman.Trip
import conjectures.large_sets_kirkman.FamR

/-! What the data files use. -/
namespace Kirk
namespace Chk
theorem T.fl {α : Type} {P : α → Prop} {a : α} (h : P a) : ∀ j, P ((T.l a).get j) := fun _ => h
theorem T.fn {α : Type} {P : α → Prop} {x y : T α} (hx : ∀ j, P (x.get j)) (hy : ∀ j, P (y.get j)) : ∀ j, P ((T.n x y).get j) := by
  intro j
  have e : (T.n x y).get j = Bool.rec (motive := fun _ => α) (x.get (j / 2)) (y.get (j / 2)) (Nat.beq (j % 2) 1) := rfl
  rw [e]
  cases Nat.beq (j % 2) 1
  exacts [hx _, hy _]
theorem fc {P : ℕ → Prop} {a : ℕ} {l : List ℕ} (h : P a) (h' : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := List.forall_mem_cons.mpr ⟨h, h'⟩
theorem f0 {P : ℕ → Prop} : ∀ x ∈ ([] : List ℕ), P x := List.forall_mem_nil P
/-- the trivial symmetry is never needed: with no symmetries all points are in the list -/
def bits (xs : List ℕ) : ℕ := xs.foldr (fun x a => a ||| 1 <<< x) 0
end Chk
end Kirk
