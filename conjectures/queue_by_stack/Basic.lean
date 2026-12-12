import Mathlib

/-!
# Queue-number versus stack-number: the analysis part, basic definitions

The analysis part proves the statement `Core` about orderings (`CoreDef.lean`) from the three
classical theorems stated in `Classical.lean`. This file holds its basic definitions.

Everything here is finite. The points are the residues modulo `2 ^ m` with the uniform
measure. A *labelling* is any function on the points; its fibres, ordered by the rank `Y`,
are the *lists* of the Hilbert-transform part of the written proof.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

/-- The points: residues modulo `2 ^ m`. -/
abbrev Pt (m : ℕ) := ZMod (2 ^ m)

variable {m : ℕ}

/-- Mean of a complex function over the points. -/
def mean (g : Pt m → ℂ) : ℂ := (∑ x, g x) / (2 ^ m : ℂ)

/-- Inner product of the Hilbert-transform part of the written proof: the mean of `conj (g x) * h x`. -/
def inner (g h : Pt m → ℂ) : ℂ := mean fun x => (starRingEnd ℂ) (g x) * h x

/-- Squared `L²` norm with respect to the uniform probability measure. -/
def normSq (g : Pt m → ℂ) : ℝ := (∑ x, ‖g x‖ ^ 2) / 2 ^ m

/-- Fourth power of the `L⁴` norm with respect to the uniform probability measure. -/
def normFour (g : Pt m → ℂ) : ℝ := (∑ x, ‖g x‖ ^ 4) / 2 ^ m

/-- The first `j` bits of the point `x`, read as an `m`-bit word (`X_j` in the written proof). -/
def Xb (j : ℕ) (x : Pt m) : ℕ := x.val / 2 ^ (m - j)

/-- The first `j` bits of the rank of `x` (`Y_j` in the written proof). -/
def Yb (Y : Pt m → ℕ) (j : ℕ) (x : Pt m) : ℕ := Y x / 2 ^ (m - j)

/-- The reflection `R_s x = s - x`. -/
def refl (s x : Pt m) : Pt m := s - x

/-- Number of points with the same label as `x`. -/
def fibreCard {ι : Type} [DecidableEq ι] (W : Pt m → ι) (x : Pt m) : ℕ :=
  (univ.filter fun y => W y = W x).card

/-- Rank of `x` inside its list: how many points have the same label and smaller `Y`. -/
def lrank {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι) (x : Pt m) : ℕ :=
  (univ.filter fun y => W y = W x ∧ Y y < Y x).card

/-- Conditional expectation given a labelling: the mean over the fibre of `x`. -/
def condExp {ι : Type} [DecidableEq ι] (W : Pt m → ι) (g : Pt m → ℂ) (x : Pt m) : ℂ :=
  (∑ y, if W y = W x then g y else 0) / (fibreCard W x : ℂ)

/-- `Φ(t) = t log |t|`, with `Φ(0) = 0`. A double primitive of `1 / t`. -/
def Phi (t : ℝ) : ℝ := t * Real.log |t|

/-- Kernel of the Hilbert transform between two unit intervals at signed distance `k`:
`(1/π) ∫_0^1 ∫_0^1 dt du / (k + t - u)`, the principal value when `k = 0`. -/
def kappa (k : ℤ) : ℝ := (Phi ((k : ℝ) + 1) - 2 * Phi (k : ℝ) + Phi ((k : ℝ) - 1)) / Real.pi

/-- The operator `J_W` of the Hilbert-transform part of the written proof: put each list of `W` on consecutive unit
intervals in the order of `Y`, apply the Hilbert transform, average back on unit intervals. -/
def J {ι : Type} [DecidableEq ι] (Y : Pt m → ℕ) (W : Pt m → ι) (g : Pt m → ℂ) (x : Pt m) : ℂ :=
  ∑ y, if W y = W x then ((kappa ((lrank Y W x : ℤ) - (lrank Y W y : ℤ)) : ℝ) : ℂ) * g y else 0

/-- The character `f(x) = exp(2πi 2^r x / 2^m)` of the set-up and entropy part of the written proof. -/
def chi (r : ℕ) (x : Pt m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((2 ^ r * x.val : ℕ) : ℂ) / (2 ^ m : ℂ))

/-- Condition (1) of the written proof: every nontrivial character has mean of modulus at most `1/2`
over the list of residues `S`. -/
def Spectral (m : ℕ) (S : Fin (64 * m) → Pt m) : Prop :=
  ∀ k : Pt m, k ≠ 0 →
    ‖(∑ i, Complex.exp (2 * Real.pi * Complex.I * ((k.val * (S i).val : ℕ) : ℂ) / (2 ^ m : ℂ)))
        / ((64 * m : ℕ) : ℂ)‖ ≤ 1 / 2

/-- The labelling `A = X_a`. -/
def labA (a : ℕ) (x : Pt m) : ℕ := Xb a x

/-- The labelling `(X_a, Y_j)`. `P, U, V, F` of the written proof are this with
`j = a + L, a + 2L, a + L⁴, a + T`. -/
def labAY (Y : Pt m → ℕ) (a j : ℕ) (x : Pt m) : ℕ × ℕ := (Xb a x, Yb Y j x)

/-- The labelling `D_s = (C_s, X_a ∘ R_s)` for the residue `s` and colouring `Cs`. -/
def labD {K : ℕ} (a : ℕ) (s : Pt m) (Cs : Pt m → Fin K) (x : Pt m) : Fin K × ℕ :=
  (Cs x, Xb a (refl s x))

/-- The labelling `(A, D_s)`. -/
def labAD {K : ℕ} (a : ℕ) (s : Pt m) (Cs : Pt m → Fin K) (x : Pt m) : ℕ × (Fin K × ℕ) :=
  (Xb a x, labD a s Cs x)

/-- The labelling `((X_a, Y_j), D_s)`. -/
def labAYD {K : ℕ} (Y : Pt m → ℕ) (a j : ℕ) (s : Pt m) (Cs : Pt m → Fin K) (x : Pt m) :
    (ℕ × ℕ) × (Fin K × ℕ) :=
  (labAY Y a j x, labD a s Cs x)

end

end QueueByStack.Analysis
