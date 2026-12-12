import conjectures.queue_by_stack.CoreDef
import conjectures.queue_by_stack.Basic

/-!
# Blueprint: the statements of sections 3 to 6, as propositions

This file contains no proofs. It fixes the *statements*
through which the modules of the analysis part talk to each other. Each rung is a
`def … : Prop`; the module files prove implications between them:

* `Section3`      (the set-up and entropy part of the written proof; no classical assumption)
* `HilbertL2 → HilbertL4 → Toolkit`
* `HilbertL2 → HilbertL4 → Section3 → Section4`   (the Hilbert-transform part of the written proof)
* `CalderonJump → Lemma7`                          (the stability lemma of the written proof)
* `Lemma7 → R9`                                    (the sublist estimates of the written proof, estimate (9))
* `Toolkit → Section3 → Section4 → R9 → R10`       (the sublist estimates of the written proof, estimate (10))
* `R6c → R10 → Core`                               (the last step of the written proof, with `Endgame.lean`)

The words "section 3" to "section 7" in the comments of these files, and the names `Section3`
and `Section4`, are names for the five stages of the analytic argument: 3 the entropy
estimates, 4 the Hilbert transform on the lists (localising, keeping the norm, resolving at
`F`), 5 the stability lemma, 6 the estimates (9) and (10) on sublists, 7 the last step. They
need not agree with the section numbers of a written proof kept beside these files.

Notation of the written proof: `n = 2^m`, `L = ⌊m^{1/6}⌋`, `T = L⁴ + L`, `f = chi r`, `A = X_a`,
`P = (A, Y_{a+L})`, `U = (A, Y_{a+2L})`, `V = (A, Y_{a+L⁴})`, `F = (A, Y_{a+T})`,
`D_s = (C_s, X_a ∘ R_s)`.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

/-- `L = ⌊m^{1/6}⌋`. -/
def Lp (m : ℕ) : ℕ := Nat.findGreatest (fun L => L ^ 6 ≤ m) m

/-- `T = L⁴ + L`. -/
def Tp (m : ℕ) : ℕ := Lp m ^ 4 + Lp m

/-- Average over the scale `a ∈ {0, …, m - T}` and the frequency
`r ∈ {a + L², …, a + 2L² - 1}` (the set-up and entropy part of the written proof). -/
def avgAR (m : ℕ) (φ : ℕ → ℕ → ℝ) : ℝ :=
  (∑ a ∈ range (m - Tp m + 1), ∑ ρ ∈ range (Lp m ^ 2), φ a (a + Lp m ^ 2 + ρ)) /
    (((m - Tp m + 1) * Lp m ^ 2 : ℕ) : ℝ)

/-- Average over the scale `a ∈ {0, …, m - T}` only. -/
def avgA (m : ℕ) (φ : ℕ → ℝ) : ℝ :=
  (∑ a ∈ range (m - Tp m + 1), φ a) / ((m - Tp m + 1 : ℕ) : ℝ)

/-- Average over the `64 m` residues. -/
def avgS {m : ℕ} (φ : Fin (64 * m) → ℝ) : ℝ := (∑ i, φ i) / ((64 * m : ℕ) : ℝ)

/-- `Small Q`: the quantity `Q`, computed from an instance of the constraints of section 2
with `K = m ^ c` colours, tends to zero as `m → ∞`, uniformly over the instances, for every
fixed exponent `c`. This is the `o(1)` of the written proof. -/
def Small (Q : ∀ m c : ℕ, (Fin (64 * m) → Pt m) → (Pt m → ℕ) →
    (Fin (64 * m) → Pt m → Fin (m ^ c)) → ℝ) : Prop :=
  ∀ c : ℕ, ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ (S : Fin (64 * m) → Pt m) (Y : Pt m → ℕ) (C : Fin (64 * m) → Pt m → Fin (m ^ c)),
      Constraints m (m ^ c) S Y C → Q m c S Y C ≤ ε

variable {m : ℕ}

/-- `P = (X_a, Y_{a+L})`. -/
def labP (Y : Pt m → ℕ) (a : ℕ) : Pt m → ℕ × ℕ := labAY Y a (a + Lp m)

/-- `U = (X_a, Y_{a+2L})`. -/
def labU (Y : Pt m → ℕ) (a : ℕ) : Pt m → ℕ × ℕ := labAY Y a (a + 2 * Lp m)

/-- `V = (X_a, Y_{a+L⁴})`. -/
def labV (Y : Pt m → ℕ) (a : ℕ) : Pt m → ℕ × ℕ := labAY Y a (a + Lp m ^ 4)

/-- `F = (X_a, Y_{a+T})`. -/
def labF (Y : Pt m → ℕ) (a : ℕ) : Pt m → ℕ × ℕ := labAY Y a (a + Tp m)

/-- `(P, D_s)`. -/
def labPD {K : ℕ} (Y : Pt m → ℕ) (a : ℕ) (s : Pt m) (Cs : Pt m → Fin K) :
    Pt m → (ℕ × ℕ) × (Fin K × ℕ) := labAYD Y a (a + Lp m) s Cs

/-- `(U, D_s)`. -/
def labUD {K : ℕ} (Y : Pt m → ℕ) (a : ℕ) (s : Pt m) (Cs : Pt m → Fin K) :
    Pt m → (ℕ × ℕ) × (Fin K × ℕ) := labAYD Y a (a + 2 * Lp m) s Cs

/-- How much the labelling `D` depends on `F` once `P` is known, in total variation: the
mean over the points `x` of the `ℓ¹` distance between the law of `F` on the points with the
labels `(P x, D x)` and the law of `F` on the points with the label `P x`.
(By Pinsker's inequality it is at most `√(2 ln 2 · I(D; F | P))`.) -/
def dep {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Pt m → α) (D : Pt m → β) (F : Pt m → γ) : ℝ :=
  (∑ x : Pt m, ∑ φ ∈ univ.image F,
    |((univ.filter fun y => F y = φ ∧ P y = P x ∧ D y = D x).card : ℝ) /
          ((univ.filter fun y => P y = P x ∧ D y = D x).card : ℝ) -
        ((univ.filter fun y => F y = φ ∧ P y = P x).card : ℝ) /
          ((univ.filter fun y => P y = P x).card : ℝ)|) / 2 ^ m

/-! ## Section 3 -/

/-- (3), first line: `E_{a,r} ‖E_U f‖² = o(1)`. -/
def R3a : Prop :=
  Small fun m _ _ Y _ => avgAR m fun a r => normSq (condExp (labU Y a) (chi r))

/-- (3), second line: `E_{a,r} ‖f - E_V f‖² = o(1)`. -/
def R3b : Prop :=
  Small fun m _ _ Y _ => avgAR m fun a r =>
    normSq fun x => chi r x - condExp (labV Y a) (chi r) x

/-- (3), third line, in total variation: `E_{a,s} dep(D_s; F | P) = o(1)`. -/
def R3c : Prop :=
  Small fun m _ S Y C => avgA m fun a => avgS fun i =>
    dep (labP Y a) (labD a (S i) (C i)) (labF Y a)

/-- (5): `E_{a,r,s} ‖E_{U,D_s} f‖² = o(1)`. -/
def R5 : Prop :=
  Small fun m _ S Y C => avgAR m fun a r => avgS fun i =>
    normSq (condExp (labUD Y a (S i) (C i)) (chi r))

/-- the set-up and entropy part of the written proof. -/
def Section3 : Prop := R3a ∧ R3b ∧ R3c ∧ R5

/-! ## Toolkit: the operator `J_W` is an `L²` contraction and bounded on `L⁴` -/

/-- `‖J_W g‖₂ ≤ ‖g‖₂`. -/
def JContraction : Prop :=
  ∀ (m : ℕ) (Y : Pt m → ℕ) (ι : Type) [DecidableEq ι] (W : Pt m → ι) (g : Pt m → ℂ),
    Function.Injective Y → normSq (J Y W g) ≤ normSq g

/-- `‖J_W g‖₄⁴ ≤ C ‖g‖₄⁴` with an absolute constant. -/
def JBoundedL4 : Prop :=
  ∃ C : ℝ, ∀ (m : ℕ) (Y : Pt m → ℕ) (ι : Type) [DecidableEq ι] (W : Pt m → ι) (g : Pt m → ℂ),
    Function.Injective Y → normFour (J Y W g) ≤ C * normFour g

/-- The two operator bounds. -/
def Toolkit : Prop := JContraction ∧ JBoundedL4

/-! ## Section 4 -/

/-- (6): `J_A f - J_P f = o_{L²}(1)`. -/
def R6a : Prop :=
  Small fun m _ _ Y _ => avgAR m fun a r =>
    normSq fun x => J Y (labA a) (chi r) x - J Y (labP Y a) (chi r) x

/-- (6): `J_{A,D} f - J_{P,D} f = o_{L²}(1)`. -/
def R6b : Prop :=
  Small fun m _ S Y C => avgAR m fun a r => avgS fun i =>
    normSq fun x => J Y (labAD a (S i) (C i)) (chi r) x - J Y (labPD Y a (S i) (C i)) (chi r) x

/-- (6): `E_{a,r} ‖J_A f‖² = 1 - o(1)`. -/
def R6c : Prop :=
  Small fun m _ _ Y _ => avgAR m fun a r => 1 - normSq (J Y (labA a) (chi r))

/-- (6): `J_A f - E_F J_A f = o_{L²}(1)`. -/
def R6d : Prop :=
  Small fun m _ _ Y _ => avgAR m fun a r =>
    normSq fun x => J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x

/-- the Hilbert-transform part of the written proof. -/
def Section4 : Prop := R6a ∧ R6b ∧ R6c ∧ R6d

/-! ## Section 5 -/

/-- Edges of consecutive cells of widths `p 0, p 1, …`, starting at `0`. -/
def edgesOf {N : ℕ} (p : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  ∑ j : Fin N, if j.val < k.val then p j else 0

/-- `𝓑(p) = ∫ conj(v_p) · H u_p` of the stability lemma of the written proof, in closed form: the step functions
`u_p, v_p` take the values `u j, v j` on consecutive cells of widths `p j`. -/
def pairing {N : ℕ} (p : Fin N → ℝ) (u v : Fin N → ℂ) : ℂ :=
  -((1 / Real.pi : ℝ) : ℂ) * ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
    ((Phi (edgesOf p k - edgesOf p l) : ℝ) : ℂ)

/-- The stability lemma (7): `|𝓑(p) - 𝓑(p')| ≤ C ‖p - p'‖₁^{1/2}`, with `C` independent of
the number of cells. -/
def Lemma7 : Prop :=
  ∃ C : ℝ, ∀ (N : ℕ) (p p' : Fin N → ℝ) (u v : Fin N → ℂ),
    (∀ j, 0 ≤ p j) → (∀ j, 0 ≤ p' j) → ∑ j, p j = 1 → ∑ j, p' j = 1 →
    (∀ j, ‖u j‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) →
      ‖pairing p u v - pairing p' u v‖ ≤ C * Real.sqrt (∑ j, |p j - p' j|)

/-! ## Section 6 -/

/-- Estimate (9), in total variation. `F` refines `P`, the cells of `F` are intervals of the
lists of `P` in the order `Y`, and `u, v` are functions of `F` bounded by `1`. Then
`|⟨v, (J_{P,D} - J_P) u⟩| ≤ C √(dep(D; F | P))`. -/
def R9 : Prop :=
  ∃ C : ℝ, ∀ (m : ℕ) (Y : Pt m → ℕ) (α β γ : Type) [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (P : Pt m → α) (D : Pt m → β) (F : Pt m → γ) (u v : Pt m → ℂ),
    Function.Injective Y →
    (∀ x y, F x = F y → P x = P y) →
    (∀ x y z, F x = F z → P y = P x → Y x ≤ Y y → Y y ≤ Y z → F y = F x) →
    (∀ x y, F x = F y → u x = u y) → (∀ x y, F x = F y → v x = v y) →
    (∀ x, ‖u x‖ ≤ 1) → (∀ x, ‖v x‖ ≤ 1) →
      ‖inner v fun x => J Y (fun y => (P y, D y)) u x - J Y P u x‖ ≤ C * Real.sqrt (dep P D F)

/-- (10): `E_{a,r,s} ‖J_{A,D_s} f - J_A f‖² = o(1)`. -/
def R10 : Prop :=
  Small fun m _ S Y C => avgAR m fun a r => avgS fun i =>
    normSq fun x => J Y (labAD a (S i) (C i)) (chi r) x - J Y (labA a) (chi r) x

end

end QueueByStack.Analysis
