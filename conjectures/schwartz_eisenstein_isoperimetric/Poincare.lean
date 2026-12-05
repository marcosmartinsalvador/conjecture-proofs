import conjectures.schwartz_eisenstein_isoperimetric.Cells

/-!
# A discrete Poincaré lemma on the faces of `𝒯`

If each edge carries an involution of a group `Γ` and the product round every vertex is `1`,
there is a function on faces that changes by right multiplication with the edge's element
when one crosses an edge (from its up face to its down face). The faces of `𝒯` are
connected across edges. This replaces "the plane is simply connected" in Lemma 2 of
`PROOF.md`.

Construction: on up faces `Φ (x, y, false) = R x * C x y`, where `R` is the path product
along the row `y = 0` (steps `τ (x,0,2) * τ (x+1,0,1)`) and `C x` the path product along the
column `x` (steps `τ (x,y,2) * τ (x,y+1,0)`); on down faces `Φ (x, y, true) =
Φ (x, y, false) * τ (x, y, 2)`. The row rule for every `y` follows from the row `y = 0` by
uniqueness of solutions of `g (y + 1) = g y * b y`, using the cocycle at `(x + 1, y + 1)`.
-/

namespace Schwartz

section PoincareAux

variable {Γ : Type*} [Group Γ]

/-- Path product on the nonnegative integers: `a 0 * a 1 * ... * a (n - 1)`. -/
def poincarePathNat (a : ℤ → Γ) : ℕ → Γ
  | 0 => 1
  | n + 1 => poincarePathNat a n * a n

/-- Path product towards the negative integers: value at `-n`. -/
def poincarePathNeg (a : ℤ → Γ) : ℕ → Γ
  | 0 => 1
  | n + 1 => poincarePathNeg a n * (a (-(n : ℤ) - 1))⁻¹

/-- The path product `P` with `P 0 = 1` and `P (z + 1) = P z * a z`. -/
def poincarePath (a : ℤ → Γ) : ℤ → Γ
  | Int.ofNat n => poincarePathNat a n
  | Int.negSucc n => poincarePathNeg a (n + 1)

theorem poincarePath_zero (a : ℤ → Γ) : poincarePath a 0 = 1 := rfl

theorem poincarePath_succ (a : ℤ → Γ) (z : ℤ) :
    poincarePath a (z + 1) = poincarePath a z * a z := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      have h1 : Int.negSucc 0 + 1 = 0 := rfl
      have h2 : Int.negSucc 0 = -((0 : ℕ) : ℤ) - 1 := by omega
      rw [h1, poincarePath_zero]
      simp only [poincarePath, poincarePathNeg]
      rw [← h2]
      simp
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      have h2 : Int.negSucc (m + 1) = -((m + 1 : ℕ) : ℤ) - 1 := by omega
      rw [h1]
      show poincarePathNeg a (m + 1) = poincarePathNeg a (m + 1 + 1) * a (Int.negSucc (m + 1))
      have e : poincarePathNeg a (m + 1 + 1) =
          poincarePathNeg a (m + 1) * (a (-((m + 1 : ℕ) : ℤ) - 1))⁻¹ := rfl
      rw [e, h2, inv_mul_cancel_right]

/-- Two solutions of `g (z + 1) = g z * b z` that agree at `0` agree everywhere. -/
theorem poincare_uniq (b f g : ℤ → Γ) (hf : ∀ z, f (z + 1) = f z * b z)
    (hg : ∀ z, g (z + 1) = g z * b z) (h0 : f 0 = g 0) : ∀ z, f z = g z := by
  intro z
  induction z using Int.induction_on with
  | zero => exact h0
  | succ n ih => rw [hf, hg, ih]
  | pred n ih =>
    have e1 := hf (-(n : ℤ) - 1)
    have e2 := hg (-(n : ℤ) - 1)
    rw [sub_add_cancel] at e1 e2
    rw [ih, e2] at e1
    exact (mul_right_cancel e1).symm

/-- Six involution-like elements with product `1`: reversing half of the cycle. -/
theorem poincare_six (a b c d e f : Γ) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (h : a * b * c * d * e * f = 1) : c * b * a = d * e * f := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hc' : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have h' : (a * b * c) * (d * e * f) = 1 := by
    rw [← h]; simp only [mul_assoc]
  have h'' := eq_inv_of_mul_eq_one_right h'
  rw [h'', mul_inv_rev, mul_inv_rev, ha', hb', hc', mul_assoc]

theorem poincare_downOf0 (x y : ℤ) : downOf (x, y, 0) = (x, y - 1, true) := by
  simp [downOf]

theorem poincare_downOf1 (x y : ℤ) : downOf (x, y, 1) = (x - 1, y, true) := by
  simp [downOf]

theorem poincare_downOf2 (x y : ℤ) : downOf (x, y, 2) = (x, y, true) := by
  simp [downOf]

theorem poincare_upOf (x y : ℤ) (d : Fin 3) : upOf (x, y, d) = (x, y, false) := rfl

/-- A function on `ℤ` that does not change from `z` to `z + 1` is constant. -/
theorem poincare_const {X : Type*} (g : ℤ → X) (h : ∀ z, g (z + 1) = g z) :
    ∀ z, g z = g 0 := by
  intro z
  induction z using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [h, ih]
  | pred n ih =>
    have e1 := h (-(n : ℤ) - 1)
    rw [sub_add_cancel] at e1
    rw [← e1, ih]

end PoincareAux

theorem poincare {Γ : Type*} [Group Γ] (τ : EIdx → Γ) (hinv : ∀ e, τ e * τ e = 1)
    (hcoc : ∀ p : Pt, τ (edgeAround p 1) * τ (edgeAround p 2) * τ (edgeAround p 3) *
      τ (edgeAround p 4) * τ (edgeAround p 5) * τ (edgeAround p 0) = 1) :
    ∃ Φ : FIdx → Γ, ∀ e : EIdx, Φ (downOf e) = Φ (upOf e) * τ e := by
  -- column steps and row steps
  let c : ℤ → ℤ → Γ := fun x y => τ (x, y, 2) * τ (x, y + 1, 0)
  let r : ℤ → ℤ → Γ := fun x y => τ (x, y, 2) * τ (x + 1, y, 1)
  let R : ℤ → Γ := poincarePath (fun x => r x 0)
  let U : ℤ → ℤ → Γ := fun x y => R x * poincarePath (c x) y
  have hcol : ∀ x y, U x (y + 1) = U x y * c x y := by
    intro x y
    simp only [U]
    rw [poincarePath_succ, mul_assoc]
  have hkey : ∀ x y, c x y * r x (y + 1) = r x y * c (x + 1) y := by
    intro x y
    have h := hcoc (x + 1, y + 1)
    simp only [edgeAround, Matrix.cons_val, add_sub_cancel_right] at h
    have h6 := poincare_six _ _ _ _ _ _ (hinv _) (hinv _) (hinv _) h
    calc c x y * r x (y + 1)
        = τ (x, y, 2) * (τ (x, y + 1, 0) * τ (x, y + 1, 2) * τ (x + 1, y + 1, 1)) := by
          simp only [c, r, mul_assoc]
      _ = τ (x, y, 2) * (τ (x + 1, y, 1) * τ (x + 1, y, 2) * τ (x + 1, y + 1, 0)) := by
          rw [h6]
      _ = r x y * c (x + 1) y := by simp only [c, r, mul_assoc]
  have hrow : ∀ x y, U (x + 1) y = U x y * r x y := by
    intro x
    apply poincare_uniq (c (x + 1)) (fun y => U (x + 1) y) (fun y => U x y * r x y)
    · intro y; exact hcol (x + 1) y
    · intro y
      show U x (y + 1) * r x (y + 1) = U x y * r x y * c (x + 1) y
      rw [hcol, mul_assoc, hkey, ← mul_assoc]
    · show R (x + 1) * poincarePath (c (x + 1)) 0 = R x * poincarePath (c x) 0 * r x 0
      rw [poincarePath_zero, poincarePath_zero, mul_one, mul_one]
      exact poincarePath_succ _ x
  let Φ : FIdx → Γ := fun f => if f.2.2 then U f.1 f.2.1 * τ (f.1, f.2.1, 2) else U f.1 f.2.1
  have hΦ0 : ∀ x y : ℤ, Φ (downOf (x, y, 0)) = Φ (upOf (x, y, 0)) * τ (x, y, 0) := by
    intro x y
    rw [poincare_downOf0, poincare_upOf]
    simp only [Φ, Bool.false_eq_true, ↓reduceIte]
    have h := hcol x (y - 1)
    rw [sub_add_cancel] at h
    rw [h]
    simp only [c, sub_add_cancel, mul_assoc, hinv, mul_one]
  have hΦ1 : ∀ x y : ℤ, Φ (downOf (x, y, 1)) = Φ (upOf (x, y, 1)) * τ (x, y, 1) := by
    intro x y
    rw [poincare_downOf1, poincare_upOf]
    simp only [Φ, Bool.false_eq_true, ↓reduceIte]
    have h := hrow (x - 1) y
    rw [sub_add_cancel] at h
    rw [h]
    simp only [r, sub_add_cancel, mul_assoc, hinv, mul_one]
  have hΦ2 : ∀ x y : ℤ, Φ (downOf (x, y, 2)) = Φ (upOf (x, y, 2)) * τ (x, y, 2) := by
    intro x y
    rw [poincare_downOf2, poincare_upOf]
    simp only [Φ, Bool.false_eq_true, ↓reduceIte]
  refine ⟨Φ, ?_⟩
  rintro ⟨x, y, d⟩
  fin_cases d
  · exact hΦ0 x y
  · exact hΦ1 x y
  · exact hΦ2 x y

/-- A function on faces that does not change across any edge is constant. -/
theorem face_connected {X : Type*} (ψ : FIdx → X) (h : ∀ e : EIdx, ψ (downOf e) = ψ (upOf e))
    (f f' : FIdx) : ψ f = ψ f' := by
  have hdown : ∀ x y : ℤ, ψ (x, y, true) = ψ (x, y, false) := by
    intro x y
    have := h (x, y, 2)
    rwa [poincare_downOf2, poincare_upOf] at this
  have hcol : ∀ x y : ℤ, ψ (x, y, false) = ψ (x, 0, false) := by
    intro x
    apply poincare_const (fun y => ψ (x, y, false))
    intro y
    have := h (x, y + 1, 0)
    rw [poincare_downOf0, poincare_upOf, add_sub_cancel_right] at this
    rw [← this, hdown]
  have hrow : ∀ x : ℤ, ψ (x, 0, false) = ψ (0, 0, false) := by
    apply poincare_const (fun x => ψ (x, 0, false))
    intro x
    have := h (x + 1, 0, 1)
    rw [poincare_downOf1, poincare_upOf, add_sub_cancel_right] at this
    rw [← this, hdown]
  have hall : ∀ g : FIdx, ψ g = ψ (0, 0, false) := by
    rintro ⟨x, y, b⟩
    cases b
    · rw [hcol, hrow]
    · rw [hdown, hcol, hrow]
  rw [hall f, hall f']

end Schwartz
