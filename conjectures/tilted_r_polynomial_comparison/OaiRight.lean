import conjectures.tilted_r_polynomial_comparison.OaiReflectionOrders

/-!
# He and Yu's R-polynomials (right descents) on top of the ported openai/math library

For any Mathlib `CoxeterSystem cs` (any rank, any group):

* `RightBruhatStep`, `RightBruhatLE`: the Bruhat graph and order written with RIGHT multiplication
  by reflections (`v = u * t`, `ℓ u < ℓ v`); `bruhatLE_iff_right` says this is openai/math's
  `BruhatLE` (left multiplication).
* `rightR cs u v := OrdinaryR.polynomial cs u⁻¹ v⁻¹`, and `HYRulesCox cs R`, He and Yu's three
  rules (section 4.1 of arXiv:2610.14991): zero unless Bruhat-below, one on the diagonal, and the
  right-descent recursion. `rightR_hyRules`: `rightR` satisfies them; `hyRules_unique`: it is the
  only family that does.
* `rightR_normalization`: `R(q²) = q^(ℓ v − ℓ u) · R̃(q − q⁻¹)` with `R̃ = Hecke.rTilde cs u⁻¹ v⁻¹`.

For finite rank (`[Fintype I]`), Dyer's formula for any linear functional `f` that is injective on
normalised positive roots:

* `rTilde_eq_dyer` / `mem_dyerPaths`: left Bruhat graph (openai/math's edges `x → t x`), sum over
  paths `x → y` whose labels strictly DEcrease in `f (normalizedRoot ·)`;
* `rTilde_inv_eq_rightDyer` / `mem_rightPaths`: the same in the right Bruhat graph (edges
  `w → w t`, labelled by the positive root of `t`), from `u` to `v`;
* `rightR_eq_dyer`: `rightR cs u v` at `q²` equals `q^(ℓ v − ℓ u) · Σ_paths (q − q⁻¹)^length`;
* `mem_rightPaths_neg`: the increasing convention (use `-f`).
-/

namespace TiltedCore

open Polynomial OAI.KLInvariance

section General

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A Bruhat-graph edge written with right multiplication: `v = u * t`, `t` a reflection,
`ℓ u < ℓ v`. Same shape as `affBruhatStep` of PLAN.md. -/
def RightBruhatStep (u v : W) : Prop :=
  ∃ t : W, cs.IsReflection t ∧ v = u * t ∧ cs.length u < cs.length v

/-- Bruhat order through right multiplication by reflections. -/
def RightBruhatLE : W → W → Prop := Relation.ReflTransGen (RightBruhatStep cs)

theorem bruhatStep_iff_right (u v : W) : BruhatStep cs u v ↔ RightBruhatStep cs u v := by
  constructor
  · rintro ⟨hl, t, ht, rfl⟩
    exact ⟨u⁻¹ * t * u, by simpa using ht.conj u⁻¹, by group, hl⟩
  · rintro ⟨t, ht, rfl, hl⟩
    exact ⟨hl, u * t * u⁻¹, ht.conj u, by group⟩

theorem bruhatStep_eq_right : BruhatStep cs = RightBruhatStep cs := by
  funext u v
  exact propext (bruhatStep_iff_right cs u v)

/-- openai/math's Bruhat order (left multiplication) is the right-multiplication one. -/
theorem bruhatLE_iff_right (u v : W) : BruhatLE cs u v ↔ RightBruhatLE cs u v := by
  unfold BruhatLE RightBruhatLE
  rw [bruhatStep_eq_right]

theorem bruhatLE_inv {x y : W} (h : BruhatLE cs x y) : BruhatLE cs x⁻¹ y⁻¹ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (bruhatStep_inv cs hstep)

theorem bruhatLE_inv_iff (x y : W) : BruhatLE cs x⁻¹ y⁻¹ ↔ BruhatLE cs x y :=
  ⟨fun h => by simpa using bruhatLE_inv cs h, bruhatLE_inv cs⟩

theorem length_le_of_rightBruhatLE {x y : W} (h : RightBruhatLE cs x y) :
    cs.length x ≤ cs.length y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨_, _, _, hl⟩ := hs
    exact ih.trans hl.le

/-- He and Yu's R-polynomial (right descents), from openai/math's left-descent R. -/
noncomputable def rightR (u v : W) : ℤ[X] := OrdinaryR.polynomial cs u⁻¹ v⁻¹

/-- He and Yu's three rules (their section 4.1) for a family `R` on a Coxeter system; the same
shape as `HYRules` of PLAN.md. -/
def HYRulesCox (R : W → W → ℤ[X]) : Prop :=
  (∀ u v, ¬ RightBruhatLE cs u v → R u v = 0) ∧
  (∀ u, R u u = 1) ∧
  (∀ u v (i : B), cs.length (v * cs.simple i) < cs.length v →
    R u v = if cs.length (u * cs.simple i) < cs.length u
      then R (u * cs.simple i) (v * cs.simple i)
      else Polynomial.X * R (u * cs.simple i) (v * cs.simple i)
           + (Polynomial.X - 1) * R u (v * cs.simple i))

theorem rightR_diag (u : W) : rightR cs u u = 1 := by
  simp [rightR]

theorem rightR_zero (u v : W) (h : ¬ BruhatLE cs u v) : rightR cs u v = 0 := by
  apply OrdinaryR.polynomial_zero
  intro h'
  exact h (by simpa using bruhatLE_inv cs h')

theorem rightR_zero' (u v : W) (h : ¬ RightBruhatLE cs u v) : rightR cs u v = 0 :=
  rightR_zero cs u v (by rwa [bruhatLE_iff_right])

theorem rightR_recursion (u v : W) (i : B)
    (hv : cs.length (v * cs.simple i) < cs.length v) :
    rightR cs u v =
      if cs.length (u * cs.simple i) < cs.length u then
        rightR cs (u * cs.simple i) (v * cs.simple i)
      else X * rightR cs (u * cs.simple i) (v * cs.simple i) +
        (X - 1) * rightR cs u (v * cs.simple i) := by
  have hinv (w : W) : (w * cs.simple i)⁻¹ = cs.simple i * w⁻¹ := by
    simp [mul_inv_rev, cs.inv_simple]
  have hl (w : W) : cs.length (w * cs.simple i) = cs.length (cs.simple i * w⁻¹) := by
    rw [← hinv, cs.length_inv]
  have hv' : cs.length (cs.simple i * v⁻¹) < cs.length v⁻¹ := by
    rw [cs.length_inv, ← hl]; exact hv
  unfold rightR
  rw [OrdinaryR.polynomial_recursion cs u⁻¹ v⁻¹ i hv', hinv, hinv, hl, cs.length_inv]
  split_ifs <;> ring

theorem rightR_hyRules : HYRulesCox cs (rightR cs) :=
  ⟨rightR_zero' cs, rightR_diag cs, rightR_recursion cs⟩

/-- Uniqueness: a family satisfying He and Yu's three rules is `rightR`. -/
theorem hyRules_unique {R : W → W → ℤ[X]} (hR : HYRulesCox cs R) : R = rightR cs := by
  obtain ⟨h0, h1, hrec⟩ := hR
  suffices key : ∀ n : ℕ, ∀ v : W, cs.length v = n → ∀ u, R u v = rightR cs u v by
    funext u v
    exact key _ v rfl u
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v hv u
  by_cases hv1 : v = 1
  · subst hv1
    by_cases hu : u = 1
    · subst hu
      rw [h1, rightR_diag]
    · have hn : ¬ RightBruhatLE cs u 1 := by
        intro h
        have hle := length_le_of_rightBruhatLE cs h
        rw [cs.length_one] at hle
        exact hu (cs.length_eq_zero_iff.mp (Nat.le_zero.mp hle))
      rw [h0 u 1 hn, rightR_zero' cs u 1 hn]
  · obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hv1
    have hi' : cs.length (v * cs.simple i) < cs.length v := hi
    have hlt : cs.length (v * cs.simple i) < n := hv ▸ hi'
    have key : ∀ u', R u' (v * cs.simple i) = rightR cs u' (v * cs.simple i) :=
      ih _ hlt _ rfl
    rw [hrec u v i hi', rightR_recursion cs u v i hi']
    simp only [key]

/-- Existence and uniqueness together. -/
theorem hyRules_iff (R : W → W → ℤ[X]) : HYRulesCox cs R ↔ R = rightR cs :=
  ⟨hyRules_unique cs, fun h => h ▸ rightR_hyRules cs⟩

/-- The normalisation `R(q²) = q^(ℓ v − ℓ u) · R̃(q − q⁻¹)`, with `R̃ = Hecke.rTilde cs u⁻¹ v⁻¹`. -/
theorem rightR_normalization {C : Type*} [Field C] (q : C) (hq : q ≠ 0) (u v : W) :
    eval₂ (Int.castRingHom C) (q ^ 2) (rightR cs u v) =
      q ^ ((cs.length v : ℤ) - cs.length u) *
        eval₂ (Int.castRingHom C) (q - q⁻¹) (Hecke.rTilde cs u⁻¹ v⁻¹) := by
  have h := rPolynomial_normalization cs q hq u⁻¹ v⁻¹
  rw [rPolynomial_eq_constructed, cs.length_inv, cs.length_inv] at h
  exact h

end General

section Dyer

open SchedulePaths TitsSpace AdaptedDyer WallDyer

universe u v
variable {I : Type u} [Fintype I] {M : CoxeterMatrix I} {W : Type v} [Group W]
  {cs : CoxeterSystem M W}

variable (cs) in
/-- Paths `x → y` in openai/math's (left) Bruhat graph selected by the schedule of `f`. -/
noncomputable def dyerPaths (f : Module.Dual ℝ (I → ℝ)) (x y : W) :
    Finset (List (AdaptedDyer.Edge cs)) :=
  subpaths (source cs) (target cs) (WallDyer.schedule f y) x y

theorem mem_subpaths_schedule (f : Module.Dual ℝ (I → ℝ))
    (hf : Function.Injective (fun a : PositiveRoot M cs => f (normalizedRoot a)))
    (b x y : W) (hy : BruhatLE cs y b) (p : List (AdaptedDyer.Edge cs)) :
    p ∈ subpaths (source cs) (target cs) (WallDyer.schedule f b) x y ↔
      IsPath (source cs) (target cs) x y p ∧
        p.Pairwise (fun e e' => f (normalizedRoot (rootLabel cs e')) <
          f (normalizedRoot (rootLabel cs e))) := by
  rw [mem_subpaths]
  constructor
  · rintro ⟨hsub, hp⟩
    refine ⟨hp, ?_⟩
    have hs := (sortedSchedule_pairwise (edgeFinset cs b) (lexEdgeScore f)).sublist hsub
    have hstrict := decreasing_of_schedule_path (source cs) (target cs) (lexEdgeScore f)
      (lexEdgeScore_ties f) hp hs
    apply hstrict.imp
    intro e e' h
    change toLex (f (normalizedRoot (rootLabel cs e')), geometricSlope (rootLabel cs e')) <
      toLex (f (normalizedRoot (rootLabel cs e)), geometricSlope (rootLabel cs e)) at h
    rcases Prod.Lex.toLex_lt_toLex.mp h with h1 | ⟨h1, h2⟩
    · exact h1
    · have hl : rootLabel cs e' = rootLabel cs e := hf h1
      rw [hl] at h2
      exact absurd h2 (lt_irrefl _)
  · rintro ⟨hp, hord⟩
    refine ⟨?_, hp⟩
    apply sublist_of_decreasing_subset (lexEdgeScore f)
    · apply hord.imp
      intro e e' he
      apply Prod.Lex.toLex_lt_toLex.mpr
      left
      exact he
    · exact sortedSchedule_pairwise _ _
    · intro e he
      apply (mem_sortedSchedule _ _ _).mpr
      exact (mem_edgeFinset cs b e).mpr ((path_targets_le cs hp e he).trans hy)

/-- Membership in `dyerPaths`: a path `x → y` in the left Bruhat graph whose labels strictly
decrease in `f (normalizedRoot ·)`. -/
theorem mem_dyerPaths (f : Module.Dual ℝ (I → ℝ))
    (hf : Function.Injective (fun a : PositiveRoot M cs => f (normalizedRoot a)))
    (x y : W) (p : List (AdaptedDyer.Edge cs)) :
    p ∈ dyerPaths cs f x y ↔
      IsPath (source cs) (target cs) x y p ∧
        p.Pairwise (fun e e' => f (normalizedRoot (rootLabel cs e')) <
          f (normalizedRoot (rootLabel cs e))) :=
  mem_subpaths_schedule f hf y x y Relation.ReflTransGen.refl p

/-- Dyer's formula, left Bruhat graph, any `f` injective on normalised positive roots, no
hypothesis on `x, y` (both sides vanish unless `x ≤ y`). -/
theorem rTilde_eq_dyer (f : Module.Dual ℝ (I → ℝ))
    (hf : Function.Injective (fun a : PositiveRoot M cs => f (normalizedRoot a)))
    (x y : W) :
    Hecke.rTilde cs x y = ∑ p ∈ dyerPaths cs f x y, (Polynomial.X : ℤ[X]) ^ p.length := by
  by_cases hxy : BruhatLE cs x y
  · rw [← entry_eq_rTilde f hf y x y hxy Relation.ReflTransGen.refl]
    unfold WallDyer.entry
    rw [dispatch_eq_subpaths_sum _ _ _ _
      (show (WallDyer.schedule f y).Nodup from sortedSchedule_nodup _ _)]
    rfl
  · rw [Hecke.rTilde_zero cs x y hxy]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    exact absurd (path_le cs ((mem_dyerPaths f hf x y p).mp hp).1) hxy

variable (cs)

/-- Edges of the right Bruhat graph: `w → w t`. -/
abbrev RightEdge := {e : W × W // RightBruhatStep cs e.1 e.2}

/-- Source and target of a right edge. -/
def rsource (e : RightEdge cs) : W := e.val.1
def rtarget (e : RightEdge cs) : W := e.val.2

/-- The reflection `t = source⁻¹ * target` of a right edge. -/
def rightRefl (e : RightEdge cs) : {t : W // cs.IsReflection t} :=
  ⟨e.val.1⁻¹ * e.val.2, by
    obtain ⟨t, ht, hv, -⟩ := e.property
    rw [hv]
    simpa using ht⟩

/-- Label of a right edge `w → w t`: the positive root of `t`. -/
noncomputable def rightLabel (e : RightEdge cs) : PositiveRoot M cs :=
  positiveRoot M cs (rightRefl cs e)

/-- The positive root of a reflection `t` is the nonnegative root representing it: if
`t = w s_i w⁻¹`, `a = action M cs w (root i)` and all coordinates of `a` are `≥ 0`, then the
positive root of `t` is `a`. -/
theorem positiveRoot_val_eq {t : W} (ht : cs.IsReflection t) (w : W) (i : I)
    (hti : t = w * cs.simple i * w⁻¹) (hp : ∀ j, 0 ≤ action M cs w (root i) j) :
    (positiveRoot M cs ⟨t, ht⟩).val = action M cs w (root i) :=
  (positiveRoot_represents M cs ⟨t, ht⟩).unique_positive ⟨w, i, hti, rfl⟩
    (positiveRoot M cs ⟨t, ht⟩).property.2 hp

/-- Computing the label of a right edge `(u, u t)` with `t = w s_i w⁻¹`. -/
theorem rightLabel_val_eq (e : RightEdge cs) (w : W) (i : I)
    (hti : (rsource cs e)⁻¹ * rtarget cs e = w * cs.simple i * w⁻¹)
    (hp : ∀ j, 0 ≤ action M cs w (root i) j) :
    (rightLabel cs e).val = action M cs w (root i) :=
  positiveRoot_val_eq cs _ w i hti hp

/-- Inversion turns a right edge `(u, u t)` into the left edge `(u⁻¹, t u⁻¹)`. -/
def leftOfRight (e : RightEdge cs) : AdaptedDyer.Edge cs :=
  ⟨(e.val.1⁻¹, e.val.2⁻¹), bruhatStep_inv cs ((bruhatStep_iff_right cs _ _).mpr e.property)⟩

def rightOfLeft (e : AdaptedDyer.Edge cs) : RightEdge cs :=
  ⟨(e.val.1⁻¹, e.val.2⁻¹), (bruhatStep_iff_right cs _ _).mp (bruhatStep_inv cs e.property)⟩

omit [Fintype I] in
theorem leftOfRight_rightOfLeft (e : AdaptedDyer.Edge cs) :
    leftOfRight cs (rightOfLeft cs e) = e := by
  apply Subtype.ext
  simp [leftOfRight, rightOfLeft]

omit [Fintype I] in
theorem rightOfLeft_leftOfRight (e : RightEdge cs) :
    rightOfLeft cs (leftOfRight cs e) = e := by
  apply Subtype.ext
  simp [leftOfRight, rightOfLeft]

theorem rootLabel_leftOfRight (e : RightEdge cs) :
    rootLabel cs (leftOfRight cs e) = rightLabel cs e := by
  unfold rootLabel rightLabel graphRoot
  congr 1
  apply Subtype.ext
  obtain ⟨t, ht, hv, -⟩ := e.property
  change e.val.2⁻¹ * (e.val.1⁻¹)⁻¹ = e.val.1⁻¹ * e.val.2
  rw [hv, inv_inv, mul_inv_rev, ht.inv]
  group

omit [Fintype I] in
theorem isPath_right_iff (u v : W) (p : List (RightEdge cs)) :
    IsPath (rsource cs) (rtarget cs) u v p ↔
      IsPath (source cs) (target cs) u⁻¹ v⁻¹ (p.map (leftOfRight cs)) := by
  induction p generalizing u with
  | nil =>
    change u = v ↔ u⁻¹ = v⁻¹
    exact inv_inj.symm
  | cons e p ih =>
    change (rsource cs e = u ∧ IsPath (rsource cs) (rtarget cs) (rtarget cs e) v p) ↔
      ((rsource cs e)⁻¹ = u⁻¹ ∧
        IsPath (source cs) (target cs) (rtarget cs e)⁻¹ v⁻¹ (p.map (leftOfRight cs)))
    rw [inv_inj, ih]

omit [Fintype I] in
theorem map_leftOfRight_injective :
    Function.Injective (List.map (leftOfRight cs)) := by
  apply List.map_injective_iff.mpr
  intro a b h
  rw [← rightOfLeft_leftOfRight cs a, h, rightOfLeft_leftOfRight]

omit [Fintype I] in
theorem map_rightOfLeft_injective :
    Function.Injective (List.map (rightOfLeft cs)) := by
  apply List.map_injective_iff.mpr
  intro a b h
  rw [← leftOfRight_rightOfLeft cs a, h, leftOfRight_rightOfLeft]

variable {cs}

variable (cs) in
/-- Dyer paths `u → v` in the right Bruhat graph, for the functional `f` (labels strictly
decreasing in `f (normalizedRoot ·)`; see `mem_rightPaths`). -/
noncomputable def rightPaths (f : Module.Dual ℝ (I → ℝ)) (u v : W) :
    Finset (List (RightEdge cs)) :=
  (dyerPaths cs f u⁻¹ v⁻¹).map ⟨List.map (rightOfLeft cs), map_rightOfLeft_injective cs⟩

theorem mem_rightPaths_iff_left (f : Module.Dual ℝ (I → ℝ)) (u v : W)
    (p : List (RightEdge cs)) :
    p ∈ rightPaths cs f u v ↔ p.map (leftOfRight cs) ∈ dyerPaths cs f u⁻¹ v⁻¹ := by
  have hlr : ∀ q : List (AdaptedDyer.Edge cs),
      (q.map (rightOfLeft cs)).map (leftOfRight cs) = q := by
    intro q
    rw [List.map_map]
    conv_rhs => rw [← List.map_id q]
    apply List.map_congr_left
    intro e _
    exact leftOfRight_rightOfLeft cs e
  have hrl : (p.map (leftOfRight cs)).map (rightOfLeft cs) = p := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id p]
    apply List.map_congr_left
    intro e _
    exact rightOfLeft_leftOfRight cs e
  rw [rightPaths, Finset.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    change (q.map (rightOfLeft cs)).map (leftOfRight cs) ∈ _
    rw [hlr]
    exact hq
  · intro h
    exact ⟨_, h, hrl⟩

/-- Membership in `rightPaths`: a path `u → v` in the right Bruhat graph (edges `w → w t`) whose
labels (the positive roots of the `t`) strictly decrease in `f (normalizedRoot ·)`. -/
theorem mem_rightPaths (f : Module.Dual ℝ (I → ℝ))
    (hf : Function.Injective (fun a : PositiveRoot M cs => f (normalizedRoot a)))
    (u v : W) (p : List (RightEdge cs)) :
    p ∈ rightPaths cs f u v ↔
      IsPath (rsource cs) (rtarget cs) u v p ∧
        p.Pairwise (fun e e' => f (normalizedRoot (rightLabel cs e')) <
          f (normalizedRoot (rightLabel cs e))) := by
  rw [mem_rightPaths_iff_left, mem_dyerPaths f hf, ← isPath_right_iff, List.pairwise_map]
  simp only [rootLabel_leftOfRight]

/-- The increasing convention: `rightPaths cs (-f)` are the paths whose labels strictly INcrease
in `f (normalizedRoot ·)`. -/
theorem mem_rightPaths_neg (f : Module.Dual ℝ (I → ℝ))
    (hf : Function.Injective (fun a : PositiveRoot M cs => f (normalizedRoot a)))
    (u v : W) (p : List (RightEdge cs)) :
    p ∈ rightPaths cs (-f) u v ↔
      IsPath (rsource cs) (rtarget cs) u v p ∧
        p.Pairwise (fun e e' => f (normalizedRoot (rightLabel cs e)) <
          f (normalizedRoot (rightLabel cs e'))) := by
  have hf' : Function.Injective (fun a : PositiveRoot M cs => (-f) (normalizedRoot a)) := by
    intro a b h
    apply hf
    simpa using h
  rw [mem_rightPaths (-f) hf']
  simp only [LinearMap.neg_apply, neg_lt_neg_iff]

/-- Dyer's formula in the right Bruhat graph. -/
theorem rTilde_inv_eq_rightDyer (f : Module.Dual ℝ (I → ℝ))
    (hf : Function.Injective (fun a : PositiveRoot M cs => f (normalizedRoot a)))
    (u v : W) :
    Hecke.rTilde cs u⁻¹ v⁻¹ = ∑ p ∈ rightPaths cs f u v, (Polynomial.X : ℤ[X]) ^ p.length := by
  rw [rTilde_eq_dyer f hf, rightPaths, Finset.sum_map]
  simp

/-- He and Yu's R-polynomial through Dyer's formula in the right Bruhat graph:
`R_{u,v}(q²) = q^(ℓ v − ℓ u) · Σ_{p ∈ rightPaths cs f u v} (q − q⁻¹)^(length p)`. -/
theorem rightR_eq_dyer {C : Type*} [Field C] (q : C) (hq : q ≠ 0)
    (f : Module.Dual ℝ (I → ℝ))
    (hf : Function.Injective (fun a : PositiveRoot M cs => f (normalizedRoot a)))
    (u v : W) :
    eval₂ (Int.castRingHom C) (q ^ 2) (rightR cs u v) =
      q ^ ((cs.length v : ℤ) - cs.length u) *
        ∑ p ∈ rightPaths cs f u v, (q - q⁻¹) ^ p.length := by
  rw [rightR_normalization cs q hq, rTilde_inv_eq_rightDyer f hf, ← Polynomial.coe_eval₂RingHom,
    map_sum]
  simp

end Dyer

end TiltedCore
