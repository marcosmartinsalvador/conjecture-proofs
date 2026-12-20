import conjectures.erdos_579_density.Statement
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
Definitions used by the proof. They are the definitions of the Lean answer to Erdős
problem 579 that this folder builds on, moved here unchanged so that `Statement.lean`
holds only what the claim needs.
-/

open SimpleGraph Filter Finset
open Classical

namespace Oct

/-- Erdős problem 579, as in `FormalConjectures/ErdosProblems/579.lean`. -/
def Question : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), octahedron.Free G →
      δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card → c * n ≤ (G.indepNum : ℝ)

noncomputable def countP {V : Type} [Fintype V] (f : V → Prop) : ℕ :=
  (univ.filter f).card

def Small {V : Type} [Fintype V] (G : SimpleGraph V) (h r : ℕ) : Prop :=
  ∀ f : V → Prop, (∀ x y, f x → f y → ¬ G.Adj x y) →
    h * countP f ≤ r * Fintype.card V

def ShortFree {V : Type} (G : SimpleGraph V) : Prop :=
  (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False) ∧
  (∀ x y u v, x ≠ y → G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v)

noncomputable def overlap {I X : Type} (s : X → Finset I) (t : ℕ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ (s x ∩ s y).card < t
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Input from Lemma 1, using the layer of sets of size one third. -/
def Layers : Prop :=
  ∀ h : ℕ, 0 < h → ∃ t : ℕ, 0 < t ∧
    ∀ (I : Type) [Fintype I], 3 ∣ Fintype.card I → 3 * t ≤ Fintype.card I →
    ∃ (X : Type) (_ : Fintype X) (s : X → Finset I),
      Nonempty X ∧ (∀ x, 3 * (s x).card = Fintype.card I) ∧ Small (overlap s t) h 1

/-- Input from Lemma 2, using equal class sizes divisible by three. -/
def Sparsify : Prop :=
  ∀ (X : Type) [Fintype X] (T : SimpleGraph X) (h r N : ℕ), 1 < h → Nonempty X →
    Small T h r →
    ∃ L : ℕ, N ≤ L ∧ 3 ∣ L ∧
      ∃ G : SimpleGraph (X × Fin L), ShortFree G ∧ Small G h (r + 1) ∧
        ∀ x y, G.Adj x y → T.Adj x.1 y.1

end Oct
