import conjectures.queue_by_stack.S3a
import conjectures.queue_by_stack.S3b
import conjectures.queue_by_stack.S3c2

/-!
# Section 3, estimate (5): `E_{a,r,s} ‖E_{U,D_s} f‖² = o(1)`

With `g = E_V f` (a function of `F` bounded by `1`):
`E_{U,D} f = E_{U,D}(f - g) + (E_{U,D} g - E_U g) + E_U f - E_U (f - g)`, so
`‖E_{U,D} f‖² ≤ 4 (2 ‖f - g‖² + ‖E_{U,D} g - E_U g‖² + ‖E_U f‖²)`, and
`‖E_{U,D} g - E_U g‖² ≤ 4 ln 2 · I(D; F | U) ≤ 4 ln 2 · I(D; F | P)`.
-/

namespace QueueByStack.Analysis

open Finset Ent1 Ent2 Ent3 Ent4 Ent5 Ent6 S3Avg S3Lim S3c2

noncomputable section

namespace S5

variable {m : ℕ}

/-- `normSq` is invariant under negation. -/
theorem normSq_neg (g : Pt m → ℂ) : normSq (fun x => -g x) = normSq g := by
  simp [normSq]

/-- The decomposition, for any `g` that is a function of `F` bounded by `1`. -/
theorem normSq_condExp_pr_le {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (U : Pt m → α) (D : Pt m → β) (F : Pt m → γ) (f g : Pt m → ℂ)
    (hg : ∀ x y, F x = F y → g x = g y) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    normSq (condExp (pr U D) f) ≤
      4 * (2 * normSq (fun x => f x - g x) +
        4 * Real.log 2 * (condEnt F U - condEnt F (pr U D)) + normSq (condExp U f)) := by
  have hdec : condExp (pr U D) f = fun x =>
      condExp (pr U D) (fun y => f y - g y) x + (condExp (pr U D) g x - condExp U g x) +
        condExp U f x + -(condExp U (fun y => f y - g y) x) := by
    funext x
    rw [condExp_sub, condExp_sub]; ring
  rw [hdec]
  refine (normSq_add4_le _ _ _ _).trans ?_
  rw [normSq_neg]
  have h1 := normSq_condExp_le (pr U D) (fun y => f y - g y)
  have h2 := normSq_condExp_pr_sub_le U D F g hg hg1
  have h4 := normSq_condExp_le U (fun y => f y - g y)
  linarith

/-- A coarser `(X_a, Y_j)` labelling is a function of a finer one. -/
theorem labAY_of_le (Y : Pt m → ℕ) {a j k : ℕ} (hjk : j ≤ k) (hk : k ≤ m) (x y : Pt m)
    (h : labAY Y a k x = labAY Y a k y) : labAY Y a j x = labAY Y a j y := by
  simp only [labAY, Prod.mk.injEq] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [Yb_eq_div Y hjk hk x, Yb_eq_div Y hjk hk y, h.2]

/-- One scale, one frequency, one residue. -/
theorem normSq_condExp_UD_le {K : ℕ} (Y : Pt m → ℕ) (Cs : Pt m → Fin K) (s : Pt m) (a r : ℕ)
    (hT : a + Tp m ≤ m) (hm : 64 ≤ m) :
    normSq (condExp (labUD Y a s Cs) (chi r)) ≤
      4 * (2 * normSq (fun x => chi r x - condExp (labV Y a) (chi r) x) +
        4 * Real.log 2 * Ipd Y a s Cs + normSq (condExp (labU Y a) (chi r))) := by
  obtain ⟨-, hL2L, h2L4, hL4T, -, -, -⟩ := levels hm
  have hg : ∀ x y, labF Y a x = labF Y a y →
      condExp (labV Y a) (chi r) x = condExp (labV Y a) (chi r) y := by
    intro x y hxy
    exact condExp_eq_of_eq _ _ (labAY_of_le Y (Nat.add_le_add_left hL4T a) hT x y hxy)
  have hg1 : ∀ x, ‖condExp (labV Y a) (chi r) x‖ ≤ 1 :=
    norm_condExp_le _ _ 1 (fun x => (norm_chi r x).le)
  have h := normSq_condExp_pr_le (labU Y a) (labD a s Cs) (labF Y a) (chi r)
    (condExp (labV Y a) (chi r)) hg hg1
  have hch := condEnt_sub_le_of_chain (labP Y a) (labU Y a) (labF Y a) (labD a s Cs)
    (fun x y hxy => labAY_of_le Y (by omega) (by omega) x y hxy)
    (fun x y hxy => labAY_of_le Y (Nat.add_le_add_left (h2L4.trans hL4T) a) hT x y hxy)
  have hI : Ipd Y a s Cs = condEnt (labF Y a) (labP Y a) -
      condEnt (labF Y a) (pr (labP Y a) (labD a s Cs)) := rfl
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hUD : labUD Y a s Cs = pr (labU Y a) (labD a s Cs) := rfl
  rw [hUD]
  refine h.trans ?_
  rw [hI]
  nlinarith

/-- The averaged bound. -/
theorem avg_bound {c : ℕ} {S : Fin (64 * m) → Pt m} {Y : Pt m → ℕ}
    {C : Fin (64 * m) → Pt m → Fin (m ^ c)} (hm : 64 ≤ m)
    (hC : QueueByStack.Constraints m (m ^ c) S Y C) :
    avgAR m (fun a r => avgS fun i => normSq (condExp (labUD Y a (S i) (C i)) (chi r))) ≤
      B5 m c := by
  obtain ⟨hL1, -, -, -, -, -, -⟩ := levels hm
  have hTm := Tp_le hm
  have hm1 : 1 ≤ m := by omega
  set X : ℕ → ℕ → ℝ := fun a r => normSq fun x => chi r x - condExp (labV Y a) (chi r) x
  set Z : ℕ → ℕ → ℝ := fun a r => normSq (condExp (labU Y a) (chi r))
  set H : ℕ → ℝ := fun a => avgS fun i => Ipd Y a (S i) (C i)
  have h1 : avgAR m (fun a r => avgS fun i => normSq (condExp (labUD Y a (S i) (C i)) (chi r))) ≤
      avgAR m (fun a r => 8 * X a r + 16 * Real.log 2 * H a + 4 * Z a r) := by
    refine avgAR_mono fun a ha ρ _ => ?_
    have hT : a + Tp m ≤ m := by omega
    have h2 := avgS_add3 hm1 (8 * X a (a + Lp m ^ 2 + ρ) + 4 * Z a (a + Lp m ^ 2 + ρ))
      (16 * Real.log 2) 0 (fun i => Ipd Y a (S i) (C i)) (fun i => Ipd Y a (S i) (C i))
    have h3 : avgS (fun i => normSq (condExp (labUD Y a (S i) (C i)) (chi (a + Lp m ^ 2 + ρ))))
        ≤ avgS (fun i => (8 * X a (a + Lp m ^ 2 + ρ) + 4 * Z a (a + Lp m ^ 2 + ρ)) +
          16 * Real.log 2 * Ipd Y a (S i) (C i) + 0 * Ipd Y a (S i) (C i)) := by
      refine avgS_mono fun i => ?_
      have := normSq_condExp_UD_le Y (C i) (S i) a (a + Lp m ^ 2 + ρ) hT hm
      simp only [X, Z]
      linarith
    rw [h2] at h3
    simp only [H]
    linarith
  refine h1.trans ?_
  rw [avgAR_add3 hL1]
  have hX := S3b.avg_bound hm hC
  have hZ := S3a.avg_bound hm hC
  have hH := avg_Ipd_le hm hC
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold B5
  have := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 16 * Real.log 2)
  simp only [X, Z, H] at *
  linarith

end S5

open S3Avg S3Lim in
/-- Estimate (5). -/
theorem r5 : R5 := by
  unfold R5
  refine small_of_bound B5 tendsto_B5 fun c => ⟨64, fun m hm S Y C hC => ?_⟩
  exact S5.avg_bound hm hC

end

end QueueByStack.Analysis
