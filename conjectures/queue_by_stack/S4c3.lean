import conjectures.queue_by_stack.S4c2
import conjectures.queue_by_stack.S4a2
import conjectures.queue_by_stack.Step12

/-!
# Section 4, rung R6c: `E_{a,r} ‖J_A f‖² = 1 - o(1)`

Replace `f` by `g = E_V f` (R3b, contraction); apply
`norm_retain` with `W = A`, `V = V`, `Q = U`, `b = 2^(m - (a + 2L))`, `w = 2^(m - (a + L))`;
`E_U g = E_U f` is controlled by R3a.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

namespace S4c3

open Step3 Step10 Step11 S4a2 S4c2

/-- The deterministic error of R6c: jumps `(4K + 2) 2^(-L)`, near strips `2 √(32 C₄ 2^(-L))`,
far tails `4096 · 2^(-3L)`, with `K = m^c`. -/
def deltaC (m c : ℕ) (C4 : ℝ) : ℝ :=
  (4 * (m : ℝ) ^ c + 2) / 2 ^ Lp m + 2 * Real.sqrt (32 * C4 / 2 ^ Lp m) +
    4096 / 2 ^ (3 * Lp m)

theorem deltaC_small (c : ℕ) (C4 : ℝ) (hC4 : 0 ≤ C4) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → deltaC m c C4 ≤ ε := by
  set δ : ℝ := min (ε / 8204) (ε ^ 2 / (512 * (C4 + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨m1, hm1⟩ := Step12.decay c 1 one_pos δ hδ0
  obtain ⟨m2, hm2⟩ := Step12.decay 0 1 one_pos δ hδ0
  refine ⟨max m1 m2, fun m hm => ?_⟩
  have hu := hm1 m (le_trans (le_max_left _ _) hm)
  have hv := hm2 m (le_trans (le_max_right _ _) hm)
  rw [Nat.div_one] at hu hv
  rw [pow_zero] at hv
  set L := Lp m
  have hΛ : (0 : ℝ) < 2 ^ L := by positivity
  have h3 : (4096 : ℝ) / 2 ^ (3 * L) ≤ 4096 * (1 / 2 ^ L) := by
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) hΛ
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsq : Real.sqrt (32 * C4 / 2 ^ L) ≤ ε / 4 := by
    have h1 : 32 * C4 / 2 ^ L ≤ (ε / 4) ^ 2 := by
      have e1 : 32 * C4 / 2 ^ L = 32 * C4 * (1 / 2 ^ L) := by ring
      rw [e1]
      have h2 : 32 * C4 * (1 / 2 ^ L) ≤ 32 * C4 * (ε ^ 2 / (512 * (C4 + 1))) :=
        mul_le_mul_of_nonneg_left (hv.trans (min_le_right _ _)) (by positivity)
      refine h2.trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ε]
    calc Real.sqrt (32 * C4 / 2 ^ L) ≤ Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ε / 4 := Real.sqrt_sq (by positivity)
  have hd1 : δ ≤ ε / 8204 := min_le_left _ _
  unfold deltaC
  have e2 : (4 * (m : ℝ) ^ c + 2) / 2 ^ L = 4 * ((m : ℝ) ^ c / 2 ^ L) + 2 * (1 / 2 ^ L) := by
    ring
  rw [e2]
  linarith

/-- The counting inequalities of R6c, in powers of two. -/
private theorem count_bounds (m a L : ℕ) (K nV nW : ℝ) (hL : 2 ≤ L) (ham : a + L ^ 4 + L ≤ m)
    (hnV : nV ≤ 2 * K * 2 ^ (a + L ^ 4)) (hnW : nW ≤ 2 ^ a) (hK : 0 ≤ K) :
    2 * (nV + nW) / 2 ^ m ≤ (4 * K + 2) / 2 ^ L ∧
      (2 : ℝ) ^ (m - (a + L)) * nW / 2 ^ m ≤ 1 / 2 ^ L ∧
      ((2 : ℝ) ^ (m - (a + 2 * L))) ^ 2 * nW / (2 ^ (m - (a + L)) * 2 ^ m) ≤
        1 / 2 ^ (3 * L) := by
  have h2L : 2 * L ≤ L ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : (0:ℕ) ≤ 2) hL 3]
  have hpos : ∀ k : ℕ, (0 : ℝ) < 2 ^ k := fun k => by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (hpos _) (hpos _)]
    have e1 : (2 : ℝ) ^ a ≤ 2 ^ (a + L ^ 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (2 : ℝ) ^ (a + L ^ 4) * 2 ^ L ≤ 2 ^ m := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have e3 : nV + nW ≤ (2 * K + 1) * 2 ^ (a + L ^ 4) := by linarith
    calc 2 * (nV + nW) * 2 ^ L ≤ 2 * ((2 * K + 1) * 2 ^ (a + L ^ 4)) * 2 ^ L := by
          gcongr
      _ = (4 * K + 2) * (2 ^ (a + L ^ 4) * 2 ^ L) := by ring
      _ ≤ (4 * K + 2) * 2 ^ m := by gcongr
  · rw [div_le_div_iff₀ (hpos _) (hpos _)]
    calc (2 : ℝ) ^ (m - (a + L)) * nW * 2 ^ L ≤ 2 ^ (m - (a + L)) * 2 ^ a * 2 ^ L := by
          gcongr
      _ = 1 * 2 ^ m := by
          rw [← pow_add, ← pow_add, one_mul]; congr 1; omega
  · rw [div_le_div_iff₀ (by positivity) (hpos _)]
    calc ((2 : ℝ) ^ (m - (a + 2 * L))) ^ 2 * nW * 2 ^ (3 * L)
        ≤ ((2 : ℝ) ^ (m - (a + 2 * L))) ^ 2 * 2 ^ a * 2 ^ (3 * L) := by gcongr
      _ = 1 * (2 ^ (m - (a + L)) * 2 ^ m) := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, one_mul]; congr 1; omega

/-- R6c for one instance and one `(a, r)`. -/
theorem r6c_det (hJ2 : JContraction) (h2 : DH2) (C4 : ℝ) (hDH4 : DH4 C4) (hret : DHret)
    {m c : ℕ} {S : Fin (64 * m) → Pt m} {Y : Pt m → ℕ} {C : Fin (64 * m) → Pt m → Fin (m ^ c)}
    (hC : QueueByStack.Constraints m (m ^ c) S Y C) (hL : 2 ≤ Lp m)
    (a : ℕ) (ha : a ≤ m - Tp m) (r : ℕ) :
    1 - normSq (J Y (labA a) (chi r)) ≤
      deltaC m c C4 + normSq (fun x => chi r x - condExp (labV Y a) (chi r) x) +
        2 * Real.sqrt (normSq (fun x => chi r x - condExp (labV Y a) (chi r) x)) +
        2 * normSq (condExp (labU Y a) (chi r)) := by
  have hY := hC.rank_injective
  have hC4 := hDH4.1
  obtain ⟨hTm, h2L, hT⟩ := Step12.levels hL
  set L := Lp m with hLdef
  have ham : a + L ^ 4 + L ≤ m := by omega
  set f : Pt m → ℂ := chi r with hf
  set g : Pt m → ℂ := condExp (labV Y a) f with hg
  set D : ℝ := normSq (fun x => f x - g x) with hD
  have hD0 : 0 ≤ D := normSq_nonneg _
  have hf1 : normSq f = 1 := normSq_chi r
  -- step 1: compare `J f` with `J g`
  have hJg : normSq (J Y (labA a) g) ≤ 1 := by
    calc normSq (J Y (labA a) g) ≤ normSq g := hJ2 m Y ℕ (labA a) g hY
      _ ≤ normSq f := normSq_condExp_le _ _
      _ = 1 := hf1
  have hdiff : normSq (fun x => J Y (labA a) g x - J Y (labA a) f x) ≤ D := by
    have e1 : (fun x => J Y (labA a) g x - J Y (labA a) f x) =
        J Y (labA a) (fun x => g x - f x) := by
      funext x; rw [J_sub]
    rw [e1]
    refine (hJ2 m Y ℕ (labA a) _ hY).trans (le_of_eq ?_)
    unfold normSq
    congr 1
    apply sum_congr rfl
    intro x _
    rw [norm_sub_rev]
  have hstep1 : normSq (J Y (labA a) g) - 2 * Real.sqrt D ≤ normSq (J Y (labA a) f) := by
    have h := normSq_ge_sub (J Y (labA a) f) (J Y (labA a) g)
    have s1 : Real.sqrt (normSq (J Y (labA a) g)) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hJg
    have s2 : Real.sqrt (normSq fun x => J Y (labA a) g x - J Y (labA a) f x) ≤ Real.sqrt D :=
      Real.sqrt_le_sqrt hdiff
    have s3 := Real.sqrt_nonneg (normSq (J Y (labA a) g))
    have s4 := Real.sqrt_nonneg (normSq fun x => J Y (labA a) g x - J Y (labA a) f x)
    nlinarith
  -- step 2: Pythagoras
  have hpy : 1 = normSq g + D := by
    rw [← hf1]; exact normSq_pyth (labV Y a) f
  -- step 3: norm retention
  have hVU : ∀ x y, labV Y a x = labV Y a y → labU Y a x = labU Y a y := fun x y h =>
    labAY_refine Y a (j := a + 2 * L) (j' := a + L ^ 4) (by omega) (by omega) h
  have hUg : condExp (labU Y a) g = condExp (labU Y a) f :=
    condExp_tower (labU Y a) (labV Y a) hVU f
  have hret' := norm_retain h2 C4 hDH4 hret Y hY (labA a) (labV Y a) (labU Y a)
    (nested_A Y a (a + L ^ 4)) (nested_A Y a (a + 2 * L))
    (2 ^ (m - (a + 2 * L))) (2 ^ (m - (a + L)))
    (by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m - (a + L)) := Nat.pow_le_pow_right (by norm_num) (by omega))
    (by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega))
    (fun x => fibreCard_labAY_le Y hY a (a + 2 * L) x) g
    (fun x => norm_condExp_le _ _ 1 (fun y => le_of_eq (norm_chi_eq r y)) x)
    (fun x y h => condExp_congr _ _ h)
  rw [hUg] at hret'
  -- counting
  have hnV : (((univ.image (labV Y a)).card : ℕ) : ℝ) ≤ 2 * ((m ^ c : ℕ) : ℝ) * 2 ^ (a + L ^ 4) := by
    have := card_image_labAY_le hC a (a + L ^ 4) (by omega) (by omega)
    exact_mod_cast this
  have hnW : (((univ.image (labA (m := m) a)).card : ℕ) : ℝ) ≤ 2 ^ a := by
    have := card_image_labA_le (m := m) a (by omega)
    exact_mod_cast this
  obtain ⟨c1, c2, c3⟩ := count_bounds m a L ((m ^ c : ℕ) : ℝ) _ _ hL ham hnV hnW (by positivity)
  push_cast at hret' c1 c2 c3
  have t2 : Real.sqrt (32 * C4 * 2 ^ (m - (a + L)) * ((univ.image (labA (m := m) a)).card : ℝ) /
      2 ^ m) ≤ Real.sqrt (32 * C4 / 2 ^ L) := by
    apply Real.sqrt_le_sqrt
    calc 32 * C4 * 2 ^ (m - (a + L)) * ((univ.image (labA (m := m) a)).card : ℝ) / 2 ^ m
        = 32 * C4 * (2 ^ (m - (a + L)) * ((univ.image (labA (m := m) a)).card : ℝ) / 2 ^ m) := by
          ring
      _ ≤ 32 * C4 * (1 / 2 ^ L) := mul_le_mul_of_nonneg_left c2 (by positivity)
      _ = 32 * C4 / 2 ^ L := by ring
  have t3 : 4096 * ((2 : ℝ) ^ (m - (a + 2 * L))) ^ 2 * ((univ.image (labA (m := m) a)).card : ℝ) /
      (2 ^ (m - (a + L)) * 2 ^ m) ≤ 4096 / 2 ^ (3 * L) := by
    calc 4096 * ((2 : ℝ) ^ (m - (a + 2 * L))) ^ 2 * ((univ.image (labA (m := m) a)).card : ℝ) /
        (2 ^ (m - (a + L)) * 2 ^ m)
        = 4096 * (((2 : ℝ) ^ (m - (a + 2 * L))) ^ 2 * ((univ.image (labA (m := m) a)).card : ℝ) /
          (2 ^ (m - (a + L)) * 2 ^ m)) := by ring
      _ ≤ 4096 * (1 / 2 ^ (3 * L)) := mul_le_mul_of_nonneg_left c3 (by norm_num)
      _ = 4096 / 2 ^ (3 * L) := by ring
  have hdelta : deltaC m c C4 = (4 * (m : ℝ) ^ c + 2) / 2 ^ L +
      2 * Real.sqrt (32 * C4 / 2 ^ L) + 4096 / 2 ^ (3 * L) := rfl
  linarith


theorem r6c (hT : Toolkit) (h2 : DH2) (C4 : ℝ) (hDH4 : DH4 C4) (hret : DHret) (h3a : R3a)
    (h3b : R3b) : R6c := by
  intro c ε hε
  have hC4 := hDH4.1
  set ε1 : ℝ := min (ε / 4) (ε ^ 2 / 64) with hε1
  have hε1 : 0 < ε1 := lt_min (by positivity) (by positivity)
  obtain ⟨m1, hm1⟩ := deltaC_small c C4 hC4 (ε / 4) (by positivity)
  obtain ⟨m2, hm2⟩ := h3b c ε1 hε1
  obtain ⟨m3, hm3⟩ := h3a c (ε / 8) (by positivity)
  obtain ⟨m4, hm4⟩ := Step12.Lp_ge 2
  refine ⟨max (max m1 m2) (max m3 m4), fun m hm S Y C hC => ?_⟩
  simp only [max_le_iff] at hm
  have hL := hm4 m hm.2.2
  have h1m := Step12.one_le_of_two_le_Lp hL
  have hδ := hm1 m hm.1.1
  have hB := hm2 m hm.1.2 S Y C hC
  have hA := hm3 m hm.2.1 S Y C hC
  simp only at hA hB ⊢
  set φ1 : ℕ → ℕ → ℝ := fun a r => normSq (fun x => chi r x - condExp (labV Y a) (chi r) x)
    with hφ1
  set φ2 : ℕ → ℕ → ℝ := fun a r => normSq (condExp (labU Y a) (chi (m := m) r)) with hφ2
  have hmono := avgAR_mono_on (m := m)
    (φ := fun a r => 1 - normSq (J Y (labA a) (chi r)))
    (ψ := fun a r => (deltaC m c C4 + φ1 a r + 2 * Real.sqrt (φ1 a r)) + 2 * φ2 a r)
    (fun a ha ρ _ => r6c_det hT.1 h2 C4 hDH4 hret hC hL a ha _)
  have e1 : avgAR m (fun a r => (deltaC m c C4 + φ1 a r + 2 * Real.sqrt (φ1 a r)) +
      2 * φ2 a r) = deltaC m c C4 + avgAR m φ1 + 2 * avgAR m (fun a r => Real.sqrt (φ1 a r)) +
        2 * avgAR m φ2 := by
    rw [avgAR_add (fun a r => deltaC m c C4 + φ1 a r + 2 * Real.sqrt (φ1 a r))
        (fun a r => 2 * φ2 a r),
      avgAR_add (fun a r => deltaC m c C4 + φ1 a r) (fun a r => 2 * Real.sqrt (φ1 a r)),
      avgAR_add (fun _ _ => deltaC m c C4) φ1, avgAR_const h1m,
      avgAR_const_mul 2 (fun a r => Real.sqrt (φ1 a r)), avgAR_const_mul 2 φ2]
  have hsq : avgAR m (fun a r => Real.sqrt (φ1 a r)) ≤ ε / 8 := by
    calc avgAR m (fun a r => Real.sqrt (φ1 a r)) ≤ Real.sqrt (avgAR m φ1) :=
          avgAR_sqrt_le h1m φ1 (fun a r => normSq_nonneg _)
      _ ≤ Real.sqrt ((ε / 8) ^ 2) := by
          apply Real.sqrt_le_sqrt
          refine hB.trans ((min_le_right _ _).trans (le_of_eq ?_))
          ring
      _ = ε / 8 := Real.sqrt_sq (by positivity)
  have hB' : avgAR m φ1 ≤ ε / 4 := hB.trans (min_le_left _ _)
  rw [e1] at hmono
  linarith

end S4c3

end

end QueueByStack.Analysis
