import conjectures.planar_layout_area.Rect
import conjectures.planar_layout_area.Pieces

/-! Quadtrees of squares and their needs. -/

noncomputable section

namespace PlanarLayout

open Reg Classical

/-- A quadtree: tiles with a set of nodes and a need. -/
inductive QT (N : Type*)
  | tile (S : Finset N) (y : ℝ)
  | node (f : Bool → Bool → QT N)

/-- the sum of four numbers -/
def su (F : Bool → Bool → ℝ) : ℝ := F false false + F false true + F true false + F true true

/-- the sum of the squares of the differences -/
def pr (F : Bool → Bool → ℝ) : ℝ := 4 * su (fun r u => F r u ^ 2) - su F ^ 2

theorem pr_ge (F : Bool → Bool → ℝ) (r u r' u' : Bool) : (F r u - F r' u') ^ 2 ≤ pr F := by
  unfold pr su
  cases r <;> cases u <;> cases r' <;> cases u' <;> simp only <;>
    nlinarith [sq_nonneg (F false false - F false true), sq_nonneg (F false false - F true false), sq_nonneg (F false false - F true true), sq_nonneg (F false true - F true false), sq_nonneg (F false true - F true true), sq_nonneg (F true false - F true true)]

theorem pr_nonneg (F : Bool → Bool → ℝ) : 0 ≤ pr F := (sq_nonneg _).trans (pr_ge F false false false false)

theorem pr_shift (F : Bool → Bool → ℝ) (x : ℝ) : pr F = 4 * su (fun r u => (F r u - x) ^ 2) - (su F - 4 * x) ^ 2 := by
  unfold pr su; ring

theorem su_le {F F' : Bool → Bool → ℝ} (h : ∀ r u, F r u ≤ F' r u) : su F ≤ su F' := by
  unfold su; linarith [h false false, h false true, h true false, h true true]

theorem su_const (x : ℝ) : su (fun _ _ => x) = 4 * x := by unfold su; ring

theorem su_add (F F' : Bool → Bool → ℝ) : su (fun r u => F r u + F' r u) = su F + su F' := by unfold su; ring

theorem su_mul (F : Bool → Bool → ℝ) (x : ℝ) : su (fun r u => x * F r u) = x * su F := by unfold su; ring

namespace QT

variable {N : Type*}

/-- the nodes -/
def set : QT N → Finset N
  | tile S _ => S
  | node f => ((f false false).set ∪ (f false true).set) ∪ ((f true false).set ∪ (f true true).set)

/-- the sum of the needs of the tiles -/
def sum : QT N → ℝ
  | tile _ y => y
  | node f => su fun r u => (f r u).sum

/-- the need: a little more than the sum -/
def nd (K : ℝ) : QT N → ℝ → ℝ
  | tile _ y, _ => y
  | node f, L => su (fun r u => (f r u).nd K (L / 2)) + K * (pr (fun r u => (f r u).nd K (L / 2)) / L ^ 2)

/-- the sum of the squares of the relative errors, weighted with the areas -/
def en : QT N → ℝ → ℝ
  | tile _ y, L => (y - L ^ 2) ^ 2 / L ^ 2
  | node f, L => su fun r u => (f r u).en (L / 2)

/-- the area of every tile is near its need -/
def Near (δ : ℝ) : QT N → ℝ → Prop
  | tile _ y, L => |y - L ^ 2| ≤ δ * L ^ 2
  | node f, L => ∀ r u, (f r u).Near δ (L / 2)

theorem nd_bounds {K δ : ℝ} (hK : 0 ≤ K) (hK' : K ≤ 1 / 100) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 100) (T : QT N) : ∀ L : ℝ, 0 < L → T.Near δ L →
    |T.sum - L ^ 2| ≤ δ * L ^ 2 ∧ T.en L ≤ δ ^ 2 * L ^ 2 ∧ T.sum ≤ T.nd K L ∧ T.nd K L ≤ T.sum + 2 * K * (T.en L - (T.nd K L - L ^ 2) ^ 2 / L ^ 2) := by
  induction T with
  | tile S y =>
    intro L hL h
    refine ⟨h, ?_, le_rfl, ?_⟩
    · simp only [en]
      rw [div_le_iff₀ (by positivity)]
      calc (y - L ^ 2) ^ 2 = |y - L ^ 2| ^ 2 := (sq_abs _).symm
        _ ≤ (δ * L ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := by ring
    · simp only [en, nd, sum, sub_self, mul_zero, add_zero, le_refl]
  | node f ih =>
    intro L hL h
    have ih := fun r u => ih r u (L / 2) (by linarith) (h r u)
    have L2 : 0 < L ^ 2 := by positivity
    have e4 : (L / 2) ^ 2 = L ^ 2 / 4 := by ring
    obtain ⟨F, hF⟩ : ∃ F : Bool → Bool → ℝ, F = fun r u => (f r u).nd K (L / 2) := ⟨_, rfl⟩
    have a1 : ∀ r u, -(δ * (L ^ 2 / 4)) ≤ (f r u).sum - L ^ 2 / 4 ∧ (f r u).sum - L ^ 2 / 4 ≤ δ * (L ^ 2 / 4) := fun r u => by have := abs_le.1 (ih r u).1; rwa [e4] at this
    have a2 : ∀ r u, (f r u).en (L / 2) ≤ δ ^ 2 * (L ^ 2 / 4) := fun r u => by have := (ih r u).2.1; rwa [e4] at this
    have a3 : ∀ r u, (f r u).sum ≤ F r u := fun r u => by rw [hF]; exact (ih r u).2.2.1
    have a4 : ∀ r u, F r u ≤ (f r u).sum + 2 * K * ((f r u).en (L / 2) - (F r u - L ^ 2 / 4) ^ 2 * (4 / L ^ 2)) := fun r u => by
      have := (ih r u).2.2.2
      rw [e4] at this
      rw [hF]
      refine this.trans (le_of_eq ?_)
      congr 3; field_simp
    have hKδ : 2 * K * δ ^ 2 ≤ δ := by nlinarith
    have a5 : ∀ r u, |F r u - L ^ 2 / 4| ≤ 2 * δ * (L ^ 2 / 4) := fun r u => by
      have h1 := a1 r u; have h2 := a2 r u; have h3 := a3 r u; have h4 := a4 r u
      have h5 : 0 ≤ (F r u - L ^ 2 / 4) ^ 2 * (4 / L ^ 2) := by positivity
      have h6 : 2 * K * ((f r u).en (L / 2)) ≤ 2 * K * (δ ^ 2 * (L ^ 2 / 4)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h7 : 2 * K * δ ^ 2 * (L ^ 2 / 4) ≤ δ * (L ^ 2 / 4) := mul_le_mul_of_nonneg_right hKδ (by positivity)
      have h8 : 0 ≤ K * ((F r u - L ^ 2 / 4) ^ 2 * (4 / L ^ 2)) := by positivity
      rw [abs_le]; constructor <;> linarith
    obtain ⟨V, hV⟩ : ∃ V, V = su fun r u => (F r u - L ^ 2 / 4) ^ 2 := ⟨_, rfl⟩
    have b1 : pr F = 4 * V - (su F - L ^ 2) ^ 2 := by rw [pr_shift F (L ^ 2 / 4), hV]; ring
    have b2 : V ≤ 4 * (δ * L ^ 2 / 2) ^ 2 := by
      rw [hV, ← su_const]
      refine su_le fun r u => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((a5 r u).trans (by linarith)) 2
    obtain ⟨x, hx⟩ : ∃ x, x = K * (pr F / L ^ 2) := ⟨_, rfl⟩
    have x0 : 0 ≤ x := by have := pr_nonneg F; rw [hx]; positivity
    have xL : x * L ^ 2 = K * pr F := by rw [hx]; field_simp
    have x1 : x ≤ L ^ 2 := by
      have h1 : pr F ≤ 4 * (4 * (δ * L ^ 2 / 2) ^ 2) := by rw [b1]; nlinarith [sq_nonneg (su F - L ^ 2)]
      have h2 : x * L ^ 2 ≤ 1 * (L ^ 2 * L ^ 2) := by
        rw [xL]
        calc K * pr F ≤ 1 / 100 * (4 * (4 * (δ * L ^ 2 / 2) ^ 2)) := mul_le_mul hK' h1 (pr_nonneg F) (by norm_num)
          _ = (4 / 100 * δ ^ 2) * (L ^ 2 * L ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      exact le_of_mul_le_mul_right (by linarith) L2
    have s1 : -(δ * L ^ 2) ≤ (node f).sum - L ^ 2 ∧ (node f).sum - L ^ 2 ≤ δ * L ^ 2 := by
      simp only [sum, su]
      constructor <;> linarith [a1 false false, a1 false true, a1 true false, a1 true true]
    have s2 : (node f).en L ≤ δ ^ 2 * L ^ 2 := by
      simp only [en, su]; linarith [a2 false false, a2 false true, a2 true false, a2 true true]
    have s3 : (node f).sum ≤ su F := su_le a3
    have s4 : su F ≤ (node f).sum + 2 * K * ((node f).en L - V * (4 / L ^ 2)) := by
      refine (su_le a4).trans (le_of_eq ?_)
      rw [hV]; simp only [sum, en, su]; ring
    have e : (node f).nd K L = su F + x := by rw [hx, hF]; rfl
    rw [e]
    refine ⟨abs_le.2 s1, s2, by linarith, ?_⟩
    obtain ⟨B, hB⟩ : ∃ B, B = su F - L ^ 2 := ⟨_, rfl⟩
    have B1 : B ≤ L ^ 2 := by
      have h5 : 0 ≤ K * (V * (4 / L ^ 2)) := by
        have : 0 ≤ V := by rw [hV]; unfold su; positivity
        positivity
      have h6 : 2 * K * (node f).en L ≤ 2 * K * (δ ^ 2 * L ^ 2) := mul_le_mul_of_nonneg_left s2 (by positivity)
      have h7 : 2 * K * δ ^ 2 * L ^ 2 ≤ δ * L ^ 2 := mul_le_mul_of_nonneg_right hKδ L2.le
      have h8 : δ * L ^ 2 ≤ 1 / 100 * L ^ 2 := mul_le_mul_of_nonneg_right hδ' L2.le
      rw [hB]; linarith
    have key : x * L ^ 2 ≤ 2 * K * (4 * V - (B + x) ^ 2) := by
      have h1 : K * (4 * B + 2 * x) * x ≤ L ^ 2 * x := by
        refine mul_le_mul_of_nonneg_right ?_ x0
        calc K * (4 * B + 2 * x) ≤ K * (6 * L ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hK
          _ ≤ 1 / 100 * (6 * L ^ 2) := mul_le_mul_of_nonneg_right hK' (by positivity)
          _ ≤ _ := by linarith
      rw [b1, ← hB] at xL
      nlinarith
    have key2 : x ≤ 2 * K * (V * (4 / L ^ 2) - (su F + x - L ^ 2) ^ 2 / L ^ 2) := by
      rw [show V * (4 / L ^ 2) - (su F + x - L ^ 2) ^ 2 / L ^ 2 = (4 * V - (B + x) ^ 2) / L ^ 2 by rw [hB]; field_simp; ring, ← mul_div_assoc, le_div_iff₀ L2]
      exact key
    linarith

end QT

end PlanarLayout
