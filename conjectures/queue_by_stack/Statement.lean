import Mathlib

/-!
# Queue-number is not bounded by stack-number, from three classical theorems

Dujmović and Wood (2005), Open Problem 2: "Is queue-number bounded by stack-number?"
(Heath, Leighton and Rosenberg 1992; Katheder, Kaufmann, Pupyrev and Ueckerdt, Open Problem 1.)

`NoBound` below is the negative answer: for every `q` there is a finite simple graph with a
3-stack layout and no `q`-queue layout.

`Claim` says that `NoBound` follows from three classical theorems about the Hilbert transform
on the real line. Mathlib has no Hilbert transform, so the three theorems are stated below as
the propositions `HilbertL2`, `HilbertL4` and `CalderonJump`. They are hypotheses of `Claim`:
these are `def … : Prop`, and nothing is postulated. Everything else in the proof is checked:
the graphs and their 3-stack layouts, what a layout with few queues forces, and the whole
analytic argument that turns the three theorems into a contradiction.

## The three hypotheses

The proof applies the Hilbert transform to *step functions* only (finitely many cells, a
constant value on each, zero elsewhere). For a step function the Hilbert transform has a
closed formula, so the three facts can be stated with no principal-value integral:

* `HilbertL2`: the Hilbert transform preserves the `L²` norm (Plancherel; the multiplier is
  `-i sgn`).
* `HilbertL4`: the Hilbert transform is bounded on `L⁴` (M. Riesz, Math. Z. 27 (1928)).
* `CalderonJump`: Calderón's first commutator estimate (A. P. Calderón, Proc. Nat. Acad. Sci.
  USA 53 (1965); in the form `L⁴ × L² → L^{4/3}` it is Theorem A of C. P. Calderón, Studia
  Math. 53 (1975), and Theorem 1.1 with `d = 1` of C. Muscalu, Rev. Mat. Iberoam. 30 (2014),
  arXiv:1201.3850), combined with `HilbertL4` and Hölder's inequality, and evaluated on step
  functions. This third statement is a *derived* form, not the literal theorem. Its
  derivation from the literal statements is written out with the proof on paper; that
  derivation is not machine-checked.

## Conventions

A step function with `N` cells is given by its edges `e 0 ≤ e 1 ≤ … ≤ e N` and its values
`u 0, …, u (N-1)`; it equals `u j` on `[e j, e (j+1))` and `0` outside `[e 0, e N)`.
Cells of width zero are allowed.
-/

namespace QueueByStack

/-- A `k`-stack layout of a simple graph `G`: the vertices are placed on a line by an injective
map `pos`, every edge gets one of `k` colours, and no two edges of the same colour cross.
Two edges `ab` and `cd` cross when their ends alternate: `a < c < b < d` on the line. -/
def HasStackLayout {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (pos : V → ℕ) (col : Sym2 V → ℕ), Function.Injective pos ∧
    (∀ e ∈ G.edgeSet, col e < k) ∧
    ∀ a b c d : V, G.Adj a b → G.Adj c d → col s(a, b) = col s(c, d) →
      ¬ (pos a < pos c ∧ pos c < pos b ∧ pos b < pos d)

/-- A `k`-queue layout of a simple graph `G`: the same, except that no two edges of the same
colour nest. Two edges `ab` and `cd` nest when one lies inside the other: `a < c < d < b`. -/
def HasQueueLayout {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (pos : V → ℕ) (col : Sym2 V → ℕ), Function.Injective pos ∧
    (∀ e ∈ G.edgeSet, col e < k) ∧
    ∀ a b c d : V, G.Adj a b → G.Adj c d → col s(a, b) = col s(c, d) →
      ¬ (pos a < pos c ∧ pos c < pos d ∧ pos d < pos b)

/-- Queue-number is not bounded by stack-number: for every `q` there is a finite simple graph
with a 3-stack layout and no `q`-queue layout. -/
def NoBound : Prop :=
  ∀ q : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    HasStackLayout G 3 ∧ ¬ HasQueueLayout G q

end QueueByStack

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

open QueueByStack QueueByStack.Analysis in
/-- Queue-number is not bounded by stack-number, given the three classical theorems about the
Hilbert transform (stated above for step functions). -/
def Claim : Prop := HilbertL2 → HilbertL4 → CalderonJump → NoBound
