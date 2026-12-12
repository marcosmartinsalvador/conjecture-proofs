import conjectures.queue_by_stack.S3c1
import conjectures.queue_by_stack.S3Lim

/-!
# Section 3, third line of (3), part 2: little information in the split

`Ipd Y a s Cs = I(D_s; F | P) = H(F | P) - H(F | P, D_s)`. For each `s`:
`Ipd ≤ [H(C_s | B_a) - H(C_s | B_{a+T})] + H(X_{a+u} | P) + 2^{-u}` with `B_j = (X_j, Y_j)`;
the bracket telescopes over `a`, the middle term is (4) with `v = L`. Then Pinsker
(`dep_sq_le`) and Jensen give `R3c`.
-/

namespace QueueByStack.Analysis

open Finset Ent1 Ent2 Ent3 Ent4 Ent5 Ent6 S3Avg S3Lim S3c1

noncomputable section

namespace S3c2

variable {m : ℕ}

/-- `I(D_s; F | P)`. -/
def Ipd {K : ℕ} (Y : Pt m → ℕ) (a : ℕ) (s : Pt m) (Cs : Pt m → Fin K) : ℝ :=
  condEnt (labF Y a) (labP Y a) - condEnt (labF Y a) (labPD Y a s Cs)

/-- `B_j = (X_j, Y_j)`. -/
def labB (Y : Pt m → ℕ) (j : ℕ) : Pt m → ℕ × ℕ := pr (Xb j) (Yb Y j)

theorem Ipd_nonneg {K : ℕ} (Y : Pt m → ℕ) (a : ℕ) (s : Pt m) (Cs : Pt m → Fin K) :
    0 ≤ Ipd Y a s Cs := by
  unfold Ipd
  have := condEnt_anti (labF Y a) (labPD Y a s Cs) (labP Y a) fun x y h => by
    simp only [labPD, labAYD, Prod.mk.injEq] at h
    exact h.1
  linarith

/-- `B_j` is a function of `B_k` for `j ≤ k ≤ m`. -/
private theorem labB_of_labB (Y : Pt m → ℕ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ m) (x y : Pt m)
    (h : labB Y k x = labB Y k y) : labB Y j x = labB Y j y := by
  simp only [labB, pr, Prod.mk.injEq] at h ⊢
  rw [Xb_eq_div hjk hk x, Xb_eq_div hjk hk y, Yb_eq_div Y hjk hk x, Yb_eq_div Y hjk hk y,
    h.1, h.2]
  exact ⟨rfl, rfl⟩

/-- The bound for one residue and one scale. -/
theorem Ipd_le {K : ℕ} (Y : Pt m → ℕ) (Cs : Pt m → Fin K) (s : Pt m) {a u : ℕ}
    (hT : a + Tp m ≤ m) (hLT : Lp m ≤ Tp m) (hu : a + u ≤ m) :
    Ipd Y a s Cs ≤
      (condEnt Cs (labB Y a) - condEnt Cs (labB Y (a + Tp m))) +
        condEnt (Xb (a + u)) (labP Y a) + (1 / 2 : ℝ) ^ u := by
  set L := Lp m
  set T := Tp m
  set P := labP Y a
  set F := labF Y a
  set N : Pt m → ℕ := fun y => Xb a (refl s y)
  have hPD : Ipd Y a s Cs = condEnt F P - condEnt F (pr P (pr Cs N)) := rfl
  -- `P` is a function of `F`
  have hFP : ∀ x y, F x = F y → P x = P y := by
    intro x y h
    simp only [F, P, labF, labP, labAY, Prod.mk.injEq] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [Yb_eq_div Y (show a + L ≤ a + T by omega) hT x,
      Yb_eq_div Y (show a + L ≤ a + T by omega) hT y, h.2]
  have hsymm := condEnt_sub_symm F (pr Cs N) P
  have hcongr : condEnt (pr Cs N) (pr P F) = condEnt (pr Cs N) F :=
    condEnt_congr _ _ _ _ (fun _ _ => Iff.rfl) fun x y => by
      constructor
      · intro h; simp only [pr, Prod.mk.injEq] at h; exact h.2
      · intro h; simp only [pr, Prod.mk.injEq]; exact ⟨hFP x y h, h⟩
  have c1 := condEnt_pr Cs N P
  have c2 := condEnt_pr Cs N F
  have n2 := condEnt_nonneg N (pr Cs F)
  -- `H(Cs | P) ≤ H(Cs | B_a)`
  have hPB : condEnt Cs P ≤ condEnt Cs (labB Y a) := condEnt_anti _ _ _ fun x y h => by
    simp only [P, labP, labAY, labB, pr, Prod.mk.injEq] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [Yb_eq_div Y (show a ≤ a + L by omega) (by omega) x,
      Yb_eq_div Y (show a ≤ a + L by omega) (by omega) y, h.2]
  -- `H(Cs | B_{a+T}) ≤ H(Cs | F)`
  have hBF : condEnt Cs (labB Y (a + T)) ≤ condEnt Cs F := condEnt_anti _ _ _ fun x y h => by
    simp only [F, labF, labAY, labB, pr, Prod.mk.injEq] at h ⊢
    refine ⟨?_, h.2⟩
    rw [Xb_eq_div (show a ≤ a + T by omega) hT x, Xb_eq_div (show a ≤ a + T by omega) hT y, h.1]
  have hNP : condEnt N (pr Cs P) ≤ condEnt N P := condEnt_anti _ _ _ fun x y h => by
    simp only [pr, Prod.mk.injEq] at h; exact h.2
  have htri := condEnt_triangle N (Xb (a + u)) P
  have href := condEnt_refl_le hu s
  rw [hPD]
  linarith

/-- The telescoping sum over the scales. -/
theorem sum_condEnt_labB_le {K : ℕ} (Y : Pt m → ℕ) (Cs : Pt m → Fin K) {N T : ℕ}
    (hNT : N + T ≤ m) :
    ∑ a ∈ range (N + 1), (condEnt Cs (labB Y a) - condEnt Cs (labB Y (a + T))) ≤
      (T : ℝ) * Real.logb 2 (K : ℝ) := by
  refine (telescope_le (fun j => condEnt Cs (labB Y j)) N T (fun i _ => condEnt_nonneg _ _)
    fun i hi => condEnt_anti _ _ _ (labB_of_labB Y (Nat.le_succ i) (by omega))).trans ?_
  exact mul_le_mul_of_nonneg_left (condEnt_fin_le _ _) (Nat.cast_nonneg _)

/-- The average of `I(D_s; F | P)` over `a` and `s`. -/
theorem avg_Ipd_le {c : ℕ} {S : Fin (64 * m) → Pt m} {Y : Pt m → ℕ}
    {C : Fin (64 * m) → Pt m → Fin (m ^ c)} (hm : 64 ≤ m)
    (hC : QueueByStack.Constraints m (m ^ c) S Y C) :
    avgA m (fun a => avgS fun i => Ipd Y a (S i) (C i)) ≤ Bc m c := by
  obtain ⟨hL1, -, -, -, -, -, hLT⟩ := levels hm
  have hTm := Tp_le hm
  have huL := uC_lt hm
  set N := m - Tp m with hN
  set u := uC m
  set B : ℝ := (Tp m : ℝ) * Real.logb 2 ((m ^ c : ℕ) : ℝ) +
      (m : ℝ) * (u : ℝ) * k0 (m ^ c) / (((Lp m - u : ℕ) : ℝ) + 1) with hB
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hone : ∀ i, avgA m (fun a => Ipd Y a (S i) (C i)) ≤ Bc m c := by
    intro i
    refine (avgA_le_of_sum_le _ (B + ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ u) ?_).trans_eq ?_
    · have hsum := Finset.sum_le_sum fun a (ha : a ∈ range (N + 1)) =>
        Ipd_le Y (C i) (S i) (a := a) (u := u) (by rw [mem_range] at ha; omega) hLT
          (by rw [mem_range] at ha; omega)
      refine hsum.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, card_range,
        nsmul_eq_mul]
      have h1 := sum_condEnt_labB_le Y (C i) (N := N) (T := Tp m) (by omega)
      have h2 := sum_condEnt_Xb_le hC (N := N) (u := u) (v := Lp m) huL.le (by omega)
      simp only [labP]
      rw [hB]
      linarith
    · rw [Bc, add_div, mul_div_cancel_left₀ _ hN1.ne']
  rw [avgA_avgS_comm]
  refine (avgS_mono hone).trans_eq ?_
  unfold avgS
  rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((64 * m : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- The averaged bound for `dep`. -/
theorem avg_dep_le {c : ℕ} {S : Fin (64 * m) → Pt m} {Y : Pt m → ℕ}
    {C : Fin (64 * m) → Pt m → Fin (m ^ c)} (hm : 64 ≤ m)
    (hC : QueueByStack.Constraints m (m ^ c) S Y C) :
    avgA m (fun a => avgS fun i => dep (labP Y a) (labD a (S i) (C i)) (labF Y a)) ≤
      B3c m c := by
  refine (avgA_avgS_le_sqrt _ fun a i => dep_nonneg _ _ _).trans ?_
  unfold B3c
  apply Real.sqrt_le_sqrt
  have hlin : avgA m (fun a => avgS fun i => 4 * Real.log 2 * Ipd Y a (S i) (C i)) =
      4 * Real.log 2 * avgA m (fun a => avgS fun i => Ipd Y a (S i) (C i)) := by
    unfold avgA avgS
    simp only [← Finset.mul_sum, mul_div_assoc]
  calc avgA m (fun a => avgS fun i =>
          dep (labP Y a) (labD a (S i) (C i)) (labF Y a) ^ 2)
      ≤ avgA m (fun a => avgS fun i => 4 * Real.log 2 * Ipd Y a (S i) (C i)) :=
        avgA_mono fun a _ => avgS_mono fun i => dep_sq_le _ _ _
    _ = 4 * Real.log 2 * avgA m (fun a => avgS fun i => Ipd Y a (S i) (C i)) := hlin
    _ ≤ 4 * Real.log 2 * Bc m c :=
        mul_le_mul_of_nonneg_left (avg_Ipd_le hm hC) (by positivity)

end S3c2

open S3Avg S3Lim in
/-- The third line of (3), in total variation. -/
theorem r3c : R3c := by
  unfold R3c
  refine small_of_bound B3c tendsto_B3c fun c => ⟨64, fun m hm S Y C hC => ?_⟩
  exact S3c2.avg_dep_le hm hC

end

end QueueByStack.Analysis
