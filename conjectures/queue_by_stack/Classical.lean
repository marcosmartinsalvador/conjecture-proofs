import Mathlib

/-!
# Three classical theorems about the Hilbert transform, for step functions

The three propositions `HilbertL2`, `HilbertL4` and `CalderonJump`. They are stated for *step
functions* only (finitely many cells, a constant value on each, zero elsewhere), where the
Hilbert transform has a closed formula, so no principal-value integral is needed.

* `HilbertL2`: the Hilbert transform preserves the `L²` norm.
* `HilbertL4`: the Hilbert transform is bounded on `L⁴` (M. Riesz).
* `CalderonJump`: Calderón's first commutator estimate in the form `L⁴ × L² → L^{4/3}`,
  evaluated on step functions.

All three are proved in this folder (`Bridge2.lean`, `Bridge5.lean`).

## Conventions

A step function with `N` cells is given by its edges `e 0 ≤ e 1 ≤ … ≤ e N` and its values
`u 0, …, u (N-1)`; it equals `u j` on `[e j, e (j+1))` and `0` outside `[e 0, e N)`.
Cells of width zero are allowed.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

/-- The jump of the step function with values `u` at its `k`-th edge: the value on the
right of the edge minus the value on the left (the function is `0` outside its cells). -/
def jump {N : ℕ} (u : Fin N → ℂ) (k : Fin (N + 1)) : ℂ :=
  (if h : k.val < N then u ⟨k.val, h⟩ else 0) -
    (if h : 0 < k.val then u ⟨k.val - 1, by omega⟩ else 0)

/-- The Hilbert transform `(1/π) pv ∫ g(z) / (x - z) dz` of the step function `g` with edges
`e` and values `u`, by its closed formula: `(1/π) ∑ₖ (jump at edge k) · log |x - e k|`.
(For the indicator of `[a, b]` this is `(1/π) log |(x - a) / (x - b)|`.) -/
def stepHilbert {N : ℕ} (e : Fin (N + 1) → ℝ) (u : Fin N → ℂ) (x : ℝ) : ℂ :=
  (1 / Real.pi : ℝ) * ∑ k, jump u k * (Real.log |x - e k| : ℝ)

/-- Width of the `j`-th cell. -/
def cellWidth {N : ℕ} (e : Fin (N + 1) → ℝ) (j : Fin N) : ℝ := e j.succ - e j.castSucc

/-- `∫ |g|^q` for the step function with edges `e` and values `u`. -/
def stepPow {N : ℕ} (q : ℕ) (e : Fin (N + 1) → ℝ) (u : Fin N → ℂ) : ℝ :=
  ∑ j, cellWidth e j * ‖u j‖ ^ q

/-- **Classical assumption 1.** The Hilbert transform is an isometry of `L²(ℝ)`, here for
step functions: `∫ |Hg|² = ∫ |g|²`. -/
def HilbertL2 : Prop :=
  ∀ (N : ℕ) (e : Fin (N + 1) → ℝ) (u : Fin N → ℂ), Monotone e →
    MeasureTheory.Integrable (fun x : ℝ => ‖stepHilbert e u x‖ ^ 2) ∧
      ∫ x : ℝ, ‖stepHilbert e u x‖ ^ 2 = stepPow 2 e u

/-- **Classical assumption 2.** The Hilbert transform is bounded on `L⁴(ℝ)` (M. Riesz), here
for step functions: `∫ |Hg|⁴ ≤ C ∫ |g|⁴` with an absolute constant `C`. -/
def HilbertL4 : Prop :=
  ∃ C : ℝ, ∀ (N : ℕ) (e : Fin (N + 1) → ℝ) (u : Fin N → ℂ), Monotone e →
    MeasureTheory.Integrable (fun x : ℝ => ‖stepHilbert e u x‖ ^ 4) ∧
      ∫ x : ℝ, ‖stepHilbert e u x‖ ^ 4 ≤ C * stepPow 4 e u

/-- **Classical assumption 3.** Calderón's first commutator estimate on step functions.

Take step functions `g` (values `u`) and `h` (values `v`) on the same cells, and move the
edges with velocities `B k` (so the velocity field is continuous and linear on every cell,
with derivative `b = (B (j+1) - B j) / width` on cell `j`). The derivative of
`∫ conj(h) · Hg` along this motion is `-(1/π)` times the double sum below, and by Calderón's
theorem together with the `L⁴` bound it is at most `C ‖h‖₄ ‖g‖₄ ‖b‖₂`.

A cell of width zero must not be stretched: its two edges get the same velocity. -/
def CalderonJump : Prop :=
  ∃ C : ℝ, ∀ (N : ℕ) (e : Fin (N + 1) → ℝ) (u v : Fin N → ℂ) (B : Fin (N + 1) → ℝ),
    Monotone e → (∀ j : Fin N, cellWidth e j = 0 → B j.succ = B j.castSucc) →
      ‖∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
          (((B k - B l) * Real.log |e k - e l| : ℝ) : ℂ)‖ ≤
        C * stepPow 4 e v ^ (1 / 4 : ℝ) * stepPow 4 e u ^ (1 / 4 : ℝ) *
          Real.sqrt (∑ j : Fin N, (B j.succ - B j.castSucc) ^ 2 / cellWidth e j)

end

end QueueByStack.Analysis
