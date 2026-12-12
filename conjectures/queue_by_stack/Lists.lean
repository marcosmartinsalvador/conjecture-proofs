import conjectures.queue_by_stack.Basic
import conjectures.queue_by_stack.CoreDef

/-!
# Lists as step functions with unit cells

Definitions shared by the modules that connect the
finite operator `J` with the Hilbert transform of step functions, and the one statement
that links them (`JUnitAverage`), as a proposition. No proofs here.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

variable {m : ℕ}

/-- The values of `g` along the list with label `w`, in the order of `Y`: the `i`-th entry
is `g y` for the point `y` of that list with `lrank Y W y = i` (zero if there is none). -/
def listVals {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι) (g : Pt m → ℂ) (w : ι)
    (N : ℕ) (i : Fin N) : ℂ :=
  ∑ y, if W y = w ∧ lrank Y W y = i.val then g y else 0

/-- The Hilbert transform of the step function with values `v 0, …, v (N-1)` on the unit
cells `[0,1), …, [N-1,N)`. -/
def unitHilbert (N : ℕ) (v : Fin N → ℂ) (t : ℝ) : ℂ :=
  stepHilbert (fun k : Fin (N + 1) => (k.val : ℝ)) v t

/-- `J_W g` at a point is the average over that point's unit cell of the Hilbert transform
of the step function of its list. -/
def JUnitAverage : Prop :=
  ∀ (m : ℕ) (Y : Pt m → ℕ) (ι : Type) [DecidableEq ι] (W : Pt m → ι) (g : Pt m → ℂ) (x : Pt m),
    Function.Injective Y →
      J Y W g x = ∫ t in (lrank Y W x : ℝ)..((lrank Y W x : ℝ) + 1),
        unitHilbert (fibreCard W x) (listVals Y W g (W x) (fibreCard W x)) t

end

end QueueByStack.Analysis
