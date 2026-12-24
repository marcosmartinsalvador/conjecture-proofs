import conjectures.complete_bipartite_pages.Count

/-! The page number of an edge between two blocks, one with long runs and fine dust (`y`), one with
short runs and coarse dust (`x`). -/

namespace CompleteBipartitePages

/-- Data of two blocks: `cx` colours the block with the short runs, `mn` marks the dust and `run`
numbers the runs of the block with the long runs. -/
structure Pair (θ lam : ℝ) where
  cx : ℕ → Bool
  mn : ℕ → Bool
  run : ℕ → ℕ
  cell : ℕ → ℕ
  d : ℝ
  R : ℝ
  d0 : 0 ≤ d
  R0 : 0 ≤ R
  run_mono : Monotone run
  cell_mono : Monotone cell
  hcell : ∀ x x', cell x = cell x' → cx x = cx x'
  hcx : ∀ c x, |(Nat.count (fun t => cx t = c) x : ℝ) - 1 / 2 * x| ≤ R
  hmn : ∀ c y, |(Nat.count (fun t => mn t = c) y : ℝ) - (bif c then lam else 1 - lam) * y| ≤
    (bif c then lam else 1 - lam) * d

namespace Pair

variable {θ lam : ℝ} (P : Pair θ lam)

/-- The colour in the block with the long runs. -/
def cy (y : ℕ) : Bool := xor (decide (P.run y % 2 = 1)) (P.mn y)

noncomputable def F (y : ℕ) : ℝ :=
  θ / (bif P.mn y then lam else 1 - lam) * Nat.count (fun t => P.mn t = P.mn y) y

/-- The page number, up to rounding. -/
noncomputable def L (x y : ℕ) : ℝ :=
  P.F y + 2 * θ * Nat.count (fun t => P.cx t = !decide (P.run y % 2 = 1)) x
    + (1 + 2 * P.d) * P.cell x + (1 + 2 * P.d + 4 * P.R) * P.run y

theorem F_bound (h0 : 0 < lam) (h1 : lam < 1) (hθ : 0 ≤ θ) (hθ1 : 2 * θ ≤ 1) (y : ℕ) :
    |P.F y - θ * y| ≤ P.d := by
  have hw : 0 < (bif P.mn y then lam else 1 - lam) := by
    cases P.mn y <;> simp <;> linarith
  have h := P.hmn (P.mn y) y
  unfold F
  set w := (bif P.mn y then lam else 1 - lam)
  set c := (Nat.count (fun t => P.mn t = P.mn y) y : ℝ)
  have e : θ / w * c - θ * y = θ / w * (c - w * y) := by field_simp
  rw [e, abs_mul, abs_of_nonneg (div_nonneg hθ hw.le)]
  calc θ / w * |c - w * y| ≤ θ / w * (w * P.d) :=
        mul_le_mul_of_nonneg_left h (div_nonneg hθ hw.le)
    _ = θ * P.d := by field_simp
    _ ≤ P.d := by nlinarith [P.d0]

theorem L_bound (h0 : 0 < lam) (h1 : lam < 1) (hθ : 0 ≤ θ) (hθ1 : 2 * θ ≤ 1) (x y : ℕ) :
    |P.L x y - θ * (x + y)| ≤ P.d + P.R + (1 + 2 * P.d) * P.cell x
      + (1 + 2 * P.d + 4 * P.R) * P.run y := by
  have hF := abs_le.1 (P.F_bound h0 h1 hθ hθ1 y)
  have hc := abs_le.1 (P.hcx (!decide (P.run y % 2 = 1)) x)
  unfold L
  set c := (Nat.count (fun t => P.cx t = !decide (P.run y % 2 = 1)) x : ℝ)
  have h2 : 2 * θ * c - θ * x = 2 * θ * (c - 1 / 2 * x) := by ring
  have h3 : |2 * θ * (c - 1 / 2 * x)| ≤ P.R := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    nlinarith [abs_le.2 hc, P.R0, abs_nonneg (c - 1 / 2 * x)]
  have h3' := abs_le.1 h3
  have h4 : 0 ≤ (1 + 2 * P.d) * (P.cell x : ℝ) := by have := P.d0; positivity
  have h5 : 0 ≤ (1 + 2 * P.d + 4 * P.R) * (P.run y : ℝ) := by
    have := P.d0; have := P.R0; positivity
  rw [abs_le]
  constructor <;> linarith [hF.1, hF.2, h3'.1, h3'.2]

theorem L_step (h0 : 0 < lam) (h1 : lam < 1) (hθ : lam ≤ θ) (hθ1 : 2 * θ ≤ 1)
    (hθ2 : 2 * θ + θ / (1 - lam) = 1) {x x' y y' : ℕ} (hx : x < x') (hy : y < y')
    (hb : P.cx x ≠ P.cy y) (hb' : P.cx x' ≠ P.cy y') : P.L x y + 1 ≤ P.L x' y' := by
  have hθ0 : 0 ≤ θ := h0.le.trans hθ
  have hF := abs_le.1 (P.F_bound h0 h1 hθ0 hθ1 y)
  have hF' := abs_le.1 (P.F_bound h0 h1 hθ0 hθ1 y')
  have hxr : (x : ℝ) ≤ x' := by exact_mod_cast hx.le
  have hyr : (y : ℝ) ≤ y' := by exact_mod_cast hy.le
  have hθy : θ * y ≤ θ * y' := mul_le_mul_of_nonneg_left hyr hθ0
  have hcell : (P.cell x : ℝ) ≤ P.cell x' := by exact_mod_cast P.cell_mono hx.le
  have d0 := P.d0
  have R0 := P.R0
  have hcell' : (1 + 2 * P.d) * (P.cell x : ℝ) ≤ (1 + 2 * P.d) * P.cell x' :=
    mul_le_mul_of_nonneg_left hcell (by linarith)
  rcases (P.run_mono hy.le).lt_or_eq with hr | hr
  · -- the two edges end in different long runs
    have hr' : (P.run y : ℝ) + 1 ≤ P.run y' := by exact_mod_cast hr
    have hc := abs_le.1 (P.hcx (!decide (P.run y % 2 = 1)) x)
    have hc' := abs_le.1 (P.hcx (!decide (P.run y' % 2 = 1)) x')
    unfold L
    set c := (Nat.count (fun t => P.cx t = !decide (P.run y % 2 = 1)) x : ℝ)
    set c' := (Nat.count (fun t => P.cx t = !decide (P.run y' % 2 = 1)) x' : ℝ)
    have h3 : 2 * θ * (c - c') ≤ 2 * P.R := by
      have : c - c' ≤ 2 * P.R := by linarith [hc.2, hc'.1]
      nlinarith
    have h4 : (1 + 2 * P.d + 4 * P.R) * ((P.run y : ℝ) + 1) ≤
        (1 + 2 * P.d + 4 * P.R) * P.run y' := mul_le_mul_of_nonneg_left hr' (by linarith)
    nlinarith [hF.2, hF'.1]
  · have hcount : (Nat.count (fun t => P.cx t = !decide (P.run y % 2 = 1)) x : ℝ) ≤
        Nat.count (fun t => P.cx t = !decide (P.run y % 2 = 1)) x' := by
      exact_mod_cast Nat.count_monotone _ hx.le
    rcases (P.cell_mono hx.le).lt_or_eq with hv | hv
    · -- the same long run, different cells
      have hv' : (P.cell x : ℝ) + 1 ≤ P.cell x' := by exact_mod_cast hv
      have h4 : (1 + 2 * P.d) * ((P.cell x : ℝ) + 1) ≤ (1 + 2 * P.d) * P.cell x' :=
        mul_le_mul_of_nonneg_left hv' (by linarith)
      unfold L
      rw [← hr]
      have := mul_le_mul_of_nonneg_left hcount (by linarith : 0 ≤ 2 * θ)
      nlinarith [hF.2, hF'.1]
    · -- the same long run and the same colours
      have hcc := P.hcell x x' hv
      have hm : P.mn y = P.mn y' := by
        unfold cy at hb hb'
        rw [← hcc, ← hr] at hb'
        revert hb hb'
        cases P.cx x <;> cases P.mn y <;> cases P.mn y' <;>
          cases (decide (P.run y % 2 = 1)) <;> simp
      have hFc : (Nat.count (fun t => P.mn t = P.mn y) y : ℝ) + 1 ≤
          Nat.count (fun t => P.mn t = P.mn y) y' := count_succ_le (p := fun t => P.mn t = P.mn y) rfl hy
      unfold L F
      rw [← hr, ← hm, ← hv]
      cases hmy : P.mn y
      · -- not dust: the partner has the other colour
        have hcy : P.cx x = !decide (P.run y % 2 = 1) := by
          unfold cy at hb
          rw [hmy] at hb
          revert hb
          cases P.cx x <;> cases (decide (P.run y % 2 = 1)) <;> simp
        have h5 := count_succ_le (p := fun t => P.cx t = !decide (P.run y % 2 = 1)) hcy hx
        rw [hmy] at hFc
        simp only [Bool.cond_false]
        have h6 : 0 ≤ θ / (1 - lam) := div_nonneg hθ0 (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hFc h6, mul_le_mul_of_nonneg_left h5 hθ0]
      · rw [hmy] at hFc
        simp only [Bool.cond_true]
        have h6 : 1 ≤ θ / lam := by rwa [le_div_iff₀ h0, one_mul]
        nlinarith [mul_le_mul_of_nonneg_left hFc (by linarith : 0 ≤ θ / lam),
          mul_le_mul_of_nonneg_left hcount hθ0]

end Pair

end CompleteBipartitePages
