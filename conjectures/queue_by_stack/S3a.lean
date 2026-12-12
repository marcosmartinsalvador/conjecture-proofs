import conjectures.queue_by_stack.Ent6
import conjectures.queue_by_stack.S3Lim

/-!
# Section 3, first line of (3): cancellation at `U`

`E_{a,r} ‖E_U f‖² ≤ 4 ln 2 · (2L + k₀) / L²`, hence `R3a`.

For `a ≤ r < m`, put `Z_k = (X_a, lowB k)` (the prefix `X_a` and the bits after `b_k`).
Then `chi r = (-1)^{b_{r+1}} φ` with `φ` a function of `Z_{r+1}`, the bit `b_{r+1}` is fair
on every fibre of `Z_{r+1}`, and Pinsker gives
`‖E_U chi r‖² ≤ 4 ln 2 · (H(Y_t | Z_{r+1}) - H(Y_t | Z_r))`. The right side telescopes over
consecutive `r`.
-/

namespace QueueByStack.Analysis

open Finset Ent1 Ent2 Ent3 Ent4 Ent5 Ent6 S3Avg S3Lim

noncomputable section

namespace S3a

variable {m : ℕ}

/-- The image of a fair bit is `{0, 1}`. -/
private theorem image_bit {γ : Type} [DecidableEq γ] (Z' : Pt m → γ) (β : Pt m → ℕ)
    (hβ : ∀ x, β x < 2)
    (heven : ∀ x, 2 * (univ.filter fun y => Z' y = Z' x ∧ β y = 0).card = fibreCard Z' x) :
    univ.image β = {0, 1} := by
  ext b
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    have := hβ y
    omega
  · -- some point exists
    have x : Pt m := 0
    have hpos := fibreCard_pos Z' x
    have h2 := heven x
    rintro (rfl | rfl)
    · by_contra hne
      simp only [not_exists] at hne
      have : (univ.filter fun y => Z' y = Z' x ∧ β y = 0) = ∅ := by
        ext y; simp [hne y]
      rw [this] at h2
      simp at h2
      omega
    · by_contra hne
      simp only [not_exists] at hne
      have : (univ.filter fun y => Z' y = Z' x ∧ β y = 0) = univ.filter fun y => Z' y = Z' x := by
        ext y
        have := hβ y
        have := hne y
        simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
        intro _
        omega
      rw [this] at h2
      unfold fibreCard at hpos h2
      omega

/-- Pointwise bound for `sign_pinsker`. -/
private theorem norm_condExp_sign_le {α γ : Type} [DecidableEq α] [DecidableEq γ] (G : Pt m → α)
    (Z' : Pt m → γ) (β : Pt m → ℕ) (φ : Pt m → ℂ) (hβ : ∀ x, β x < 2)
    (heven : ∀ x, 2 * (univ.filter fun y => Z' y = Z' x ∧ β y = 0).card = fibreCard Z' x)
    (hφ : ∀ x y, G x = G y → φ x = φ y) (hφ1 : ∀ x, ‖φ x‖ ≤ 1) (x : Pt m) :
    ‖condExp G (fun x => (-1 : ℂ) ^ β x * φ x) x‖ ≤ tvAt β G Z' x := by
  have him := image_bit Z' β hβ heven
  set c0 := (univ.filter fun y => β y = 0 ∧ G y = G x).card with hc0
  set c1 := (univ.filter fun y => β y = 1 ∧ G y = G x).card with hc1
  have hnG : (0 : ℝ) < fibreCard G x := by exact_mod_cast fibreCard_pos G x
  have hnum : (∑ y, if G y = G x then (-1 : ℂ) ^ β y * φ y else 0) = ((c0 : ℂ) - c1) * φ x := by
    calc (∑ y, if G y = G x then (-1 : ℂ) ^ β y * φ y else 0)
        = ∑ y, ((if β y = 0 ∧ G y = G x then (1 : ℂ) else 0) -
            (if β y = 1 ∧ G y = G x then (1 : ℂ) else 0)) * φ x := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : G y = G x
          · rw [hφ y x hy]
            rcases (show β y = 0 ∨ β y = 1 by have := hβ y; omega) with h | h <;> simp [h, hy]
          · simp [hy]
      _ = ((c0 : ℂ) - c1) * φ x := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hce : condExp G (fun x => (-1 : ℂ) ^ β x * φ x) x =
      ((cprob β G 0 x - cprob β G 1 x : ℝ) : ℂ) * φ x := by
    unfold condExp cprob
    rw [hnum]
    have : (fibreCard G x : ℂ) ≠ 0 := by exact_mod_cast hnG.ne'
    push_cast
    field_simp
    rw [← hc0, ← hc1]
    ring
  have hq0 : cprob β Z' 0 x = 1 / 2 := by
    unfold cprob
    have h2 := heven x
    have hpos := fibreCard_pos Z' x
    have : (univ.filter fun y => β y = 0 ∧ Z' y = Z' x) =
        univ.filter fun y => Z' y = Z' x ∧ β y = 0 := by
      ext y; simp [and_comm]
    rw [this]
    have hp : (0 : ℝ) < fibreCard Z' x := by exact_mod_cast hpos
    rw [div_eq_iff hp.ne']
    have h2' : (2 : ℝ) * ((univ.filter fun y => Z' y = Z' x ∧ β y = 0).card : ℝ) =
        fibreCard Z' x := by exact_mod_cast h2
    linarith
  have hq1 : cprob β Z' 1 x = 1 / 2 := by
    have := sum_cprob β Z' x
    rw [him, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), hq0] at this
    linarith
  rw [hce, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |cprob β G 0 x - cprob β G 1 x| * ‖φ x‖ ≤ |cprob β G 0 x - cprob β G 1 x| * 1 :=
        mul_le_mul_of_nonneg_left (hφ1 x) (abs_nonneg _)
    _ = |(cprob β G 0 x - cprob β Z' 0 x) - (cprob β G 1 x - cprob β Z' 1 x)| := by
        rw [hq0, hq1]; ring_nf
    _ ≤ |cprob β G 0 x - cprob β Z' 0 x| + |cprob β G 1 x - cprob β Z' 1 x| := abs_sub _ _
    _ = tvAt β G Z' x := by
        unfold tvAt
        rw [him, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]

/-- Pinsker for a sign times a phase: if `G` refines `Z'`, the bit `β` is fair on every
fibre of `Z'`, and `φ` is a function of `G` bounded by `1`, then
`‖E_G ((-1)^β φ)‖² ≤ 4 ln 2 · (H(β | Z') - H(β | G))`. -/
theorem sign_pinsker {α γ : Type} [DecidableEq α] [DecidableEq γ] (G : Pt m → α)
    (Z' : Pt m → γ) (β : Pt m → ℕ) (φ : Pt m → ℂ)
    (hGZ : ∀ x y, G x = G y → Z' x = Z' y) (hβ : ∀ x, β x < 2)
    (heven : ∀ x, 2 * (univ.filter fun y => Z' y = Z' x ∧ β y = 0).card = fibreCard Z' x)
    (hφ : ∀ x y, G x = G y → φ x = φ y) (hφ1 : ∀ x, ‖φ x‖ ≤ 1) :
    normSq (condExp G fun x => (-1 : ℂ) ^ β x * φ x) ≤
      4 * Real.log 2 * (condEnt β Z' - condEnt β G) := by
  have hpt : ∀ x, ‖condExp G (fun x => (-1 : ℂ) ^ β x * φ x) x‖ ≤ tvAt β G Z' x := by
    intro x
    exact norm_condExp_sign_le G Z' β φ hβ heven hφ hφ1 x
  calc normSq (condExp G fun x => (-1 : ℂ) ^ β x * φ x)
      ≤ (∑ x, tvAt β G Z' x ^ 2) / 2 ^ m := by
        apply normSq_le_of_le
        intro x
        exact pow_le_pow_left₀ (norm_nonneg _) (hpt x) 2
    _ ≤ 4 * Real.log 2 * (condEnt β Z' - condEnt β G) := sum_tvAt_sq_le β G Z' hGZ

/-- `hY Y a t k = H(Y_t | X_a, lowB k)`. -/
def hY (Y : Pt m → ℕ) (a t k : ℕ) : ℝ := condEnt (Yb Y t) (pr (Xb a) (lowB k))

/-- One frequency: `‖E_{(X_a, Y_t)} chi r‖² ≤ 4 ln 2 · (hY (r+1) - hY r)`. -/
theorem normSq_condExp_chi_le (Y : Pt m → ℕ) {a t r : ℕ} (har : a ≤ r) (hr : r + 1 ≤ m) :
    normSq (condExp (labAY Y a t) (chi r)) ≤ 4 * Real.log 2 * (hY Y a t (r + 1) - hY Y a t r) := by
  set Z' : Pt m → ℕ × ℕ := pr (Xb a) (lowB (r + 1)) with hZ'
  set G : Pt m → (ℕ × ℕ) × ℕ := pr Z' (Yb Y t) with hG
  set φ : Pt m → ℂ := fun x =>
    Complex.exp (2 * Real.pi * Complex.I * (lowB (r + 1) x : ℂ) / (2 ^ (m - r) : ℂ)) with hφdef
  have hchi : chi r = fun x => (-1 : ℂ) ^ bitB (r + 1) x * φ x := by
    funext x; exact chi_eq hr x
  have h1 : normSq (condExp (labAY Y a t) (chi r)) ≤ normSq (condExp G (chi r)) := by
    apply normSq_condExp_le_of_refine
    intro x y hxy
    simp only [hG, hZ', pr, Prod.mk.injEq] at hxy
    simp only [labAY, hxy.1.1, hxy.2]
  have hGZ : ∀ x y, G x = G y → Z' x = Z' y := by
    intro x y hxy
    simp only [hG, pr, Prod.mk.injEq] at hxy
    exact hxy.1
  have hφ : ∀ x y, G x = G y → φ x = φ y := by
    intro x y hxy
    simp only [hG, hZ', pr, Prod.mk.injEq] at hxy
    simp only [hφdef, hxy.1.2]
  have hφ1 : ∀ x, ‖φ x‖ ≤ 1 := by
    intro x
    have : 2 * Real.pi * Complex.I * (lowB (r + 1) x : ℂ) / (2 ^ (m - r) : ℂ) =
        ((2 * Real.pi * (lowB (r + 1) x : ℝ) / 2 ^ (m - r) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [hφdef, this, Complex.norm_exp_ofReal_mul_I, le_refl]
  have h2 := sign_pinsker G Z' (bitB (r + 1)) φ hGZ (fun x => bitB_lt _ x)
    (fun x => even_split har hr x) hφ hφ1
  rw [← hchi] at h2
  have h3 : condEnt (bitB (r + 1)) Z' - condEnt (bitB (r + 1)) G =
      hY Y a t (r + 1) - hY Y a t r := by
    rw [hG, condEnt_sub_symm]
    unfold hY
    congr 1
    exact condEnt_congr _ _ _ _ (fun _ _ => Iff.rfl) (fun x y => lowB_succ_iff har hr x y)
  rw [h3] at h2
  exact h1.trans h2

theorem hY_mono (Y : Pt m → ℕ) (a t : ℕ) {k k' : ℕ} (hak : a ≤ k) (hkk' : k ≤ k') (hk' : k' ≤ m) :
    hY Y a t k ≤ hY Y a t k' := by
  unfold hY
  apply condEnt_anti
  intro x y hxy
  simp only [pr, Prod.mk.injEq] at hxy ⊢
  refine ⟨hxy.1, ?_⟩
  have hd : 2 ^ (m - k') ∣ 2 ^ (m - k) := Nat.pow_dvd_pow 2 (by omega)
  unfold lowB at hxy ⊢
  rw [← Nat.mod_mod_of_dvd x.val hd, ← Nat.mod_mod_of_dvd y.val hd, hxy.2]

theorem hY_self (Y : Pt m → ℕ) (a t : ℕ) : hY Y a t a = 0 := by
  unfold hY
  apply condEnt_eq_zero
  intro x y hxy
  rw [pr_Xb_lowB_injective a hxy]

theorem hY_top (Y : Pt m → ℕ) (a t : ℕ) : hY Y a t m = condEnt (Yb Y t) (Xb a) := by
  unfold hY
  apply condEnt_congr _ _ _ _ (fun _ _ => Iff.rfl)
  intro x y
  simp only [pr, Prod.mk.injEq, lowB_self, and_true]

/-- A window of consecutive frequencies `r = a + R₀ + ρ`, `ρ < R`, with `a + R₀ + R ≤ m`. -/
theorem sum_window_le (Y : Pt m → ℕ) (a t R₀ R : ℕ) (h : a + R₀ + R ≤ m) :
    ∑ ρ ∈ range R, normSq (condExp (labAY Y a t) (chi (a + R₀ + ρ))) ≤
      4 * Real.log 2 * condEnt (Yb Y t) (Xb a) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc ∑ ρ ∈ range R, normSq (condExp (labAY Y a t) (chi (a + R₀ + ρ)))
      ≤ ∑ ρ ∈ range R, 4 * Real.log 2 *
          (hY Y a t (a + R₀ + (ρ + 1)) - hY Y a t (a + R₀ + ρ)) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [mem_range] at hρ
        have := normSq_condExp_chi_le Y (a := a) (t := t) (r := a + R₀ + ρ) (by omega) (by omega)
        simpa only [Nat.add_assoc] using this
    _ = 4 * Real.log 2 * (hY Y a t (a + R₀ + R) - hY Y a t (a + R₀)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => hY Y a t (a + R₀ + i))]
        simp only [Nat.add_zero]
    _ ≤ 4 * Real.log 2 * condEnt (Yb Y t) (Xb a) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 := hY_mono Y a t (k := a + R₀ + R) (k' := m) (by omega) h le_rfl
        have h2 : 0 ≤ hY Y a t (a + R₀) := condEnt_nonneg _ _
        rw [hY_top] at h1
        linarith

/-- The averaged bound. -/
theorem avg_bound {c : ℕ} {S : Fin (64 * m) → Pt m} {Y : Pt m → ℕ}
    {C : Fin (64 * m) → Pt m → Fin (m ^ c)} (hm : 64 ≤ m)
    (hC : QueueByStack.Constraints m (m ^ c) S Y C) :
    avgAR m (fun a r => normSq (condExp (labU Y a) (chi r))) ≤ B3a m c := by
  obtain ⟨hL1, -, h2L, hL4T, h2L2, -, -⟩ := levels hm
  have hT := Tp_le hm
  unfold B3a
  apply avgAR_le_of_sum_le hL1
  intro a ha
  have hw := sum_window_le Y a (a + 2 * Lp m) (Lp m ^ 2) (Lp m ^ 2) (by omega)
  have hc := condEnt_Yb_Xb_le' hC (a := a) (t := a + 2 * Lp m) (by omega) (by omega)
  have hsub : ((a + 2 * Lp m - a : ℕ) : ℝ) = 2 * (Lp m : ℝ) := by
    rw [Nat.add_sub_cancel_left]; push_cast; ring
  rw [hsub] at hc
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc ∑ ρ ∈ range (Lp m ^ 2), normSq (condExp (labU Y a) (chi (a + Lp m ^ 2 + ρ)))
      ≤ 4 * Real.log 2 * condEnt (Yb Y (a + 2 * Lp m)) (Xb a) := hw
    _ ≤ 4 * Real.log 2 * (2 * (Lp m : ℝ) + k0 (m ^ c)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)

end S3a

open S3Avg S3Lim in
/-- The first line of (3). -/
theorem r3a : R3a := by
  unfold R3a
  refine small_of_bound B3a tendsto_B3a fun c => ⟨64, fun m hm S Y C hC => ?_⟩
  exact S3a.avg_bound hm hC

end

end QueueByStack.Analysis
