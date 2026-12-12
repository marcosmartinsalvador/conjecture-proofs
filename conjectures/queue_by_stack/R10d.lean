import conjectures.queue_by_stack.R10c

/-!
Helper for estimate (10) of the sublist estimates of the written proof: the averages `avgAR`, `avgS`, `avgA` are
linear and monotone, and the pointwise inequality of `R10c` in a linear form.
-/

namespace QueueByStack.Analysis

open Finset

namespace R10d

/-! ### Averages -/

theorem avgS_mono {m : ℕ} {φ ψ : Fin (64 * m) → ℝ} (h : ∀ i, φ i ≤ ψ i) :
    avgS φ ≤ avgS ψ := by
  unfold avgS
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem avgS_add {m : ℕ} (φ ψ : Fin (64 * m) → ℝ) :
    avgS (fun i => φ i + ψ i) = avgS φ + avgS ψ := by
  unfold avgS; rw [Finset.sum_add_distrib, add_div]

theorem avgS_mul {m : ℕ} (c : ℝ) (φ : Fin (64 * m) → ℝ) :
    avgS (fun i => c * φ i) = c * avgS φ := by
  unfold avgS; rw [← Finset.mul_sum, mul_div_assoc]

theorem avgS_const_le {m : ℕ} (c : ℝ) (hc : 0 ≤ c) : avgS (m := m) (fun _ => c) ≤ c := by
  unfold avgS
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (64 * m) with h | h
  · rw [h]; simp [hc]
  · have : (0 : ℝ) < ((64 * m : ℕ) : ℝ) := by exact_mod_cast h
    rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ this.ne']

theorem avgS_nonneg {m : ℕ} {φ : Fin (64 * m) → ℝ} (h : ∀ i, 0 ≤ φ i) : 0 ≤ avgS φ := by
  unfold avgS
  exact div_nonneg (Finset.sum_nonneg fun i _ => h i) (by positivity)

theorem avgAR_mono {m : ℕ} {φ ψ : ℕ → ℕ → ℝ} (h : ∀ a r, φ a r ≤ ψ a r) :
    avgAR m φ ≤ avgAR m ψ := by
  unfold avgAR
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun ρ _ => h _ _) (by positivity)

theorem avgAR_add {m : ℕ} (φ ψ : ℕ → ℕ → ℝ) :
    avgAR m (fun a r => φ a r + ψ a r) = avgAR m φ + avgAR m ψ := by
  unfold avgAR
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib

theorem avgAR_mul {m : ℕ} (c : ℝ) (φ : ℕ → ℕ → ℝ) :
    avgAR m (fun a r => c * φ a r) = c * avgAR m φ := by
  unfold avgAR
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

theorem avgAR_const_le {m : ℕ} (c : ℝ) (hc : 0 ≤ c) : avgAR m (fun _ _ => c) ≤ c := by
  unfold avgAR
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos ((m - Tp m + 1) * Lp m ^ 2) with h | h
  · rw [h]; simp [hc]
  · have : (0 : ℝ) < (((m - Tp m + 1) * Lp m ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    have e : ((m - Tp m + 1 : ℕ) : ℝ) * ((Lp m ^ 2 : ℕ) * c) =
        (((m - Tp m + 1) * Lp m ^ 2 : ℕ) : ℝ) * c := by push_cast; ring
    rw [e, mul_div_assoc, mul_comm, div_mul_cancel₀ _ this.ne']

/-- Averaging over `a, r` a function of `a` alone gives at most its average over `a`. -/
theorem avgAR_le_avgA {m : ℕ} (g : ℕ → ℝ) (hg : ∀ a, 0 ≤ g a) :
    avgAR m (fun a _ => g a) ≤ avgA m g := by
  unfold avgAR avgA
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Lp m) with h | h
  · rw [h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Nat.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, div_zero]
    exact div_nonneg (Finset.sum_nonneg fun a _ => hg a) (by positivity)
  · have hL : (0 : ℝ) < ((Lp m ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos h 2
    apply le_of_eq
    rw [← Finset.mul_sum, Nat.cast_mul, mul_comm (((m - Tp m + 1 : ℕ) : ℝ)),
      mul_div_mul_left _ _ hL.ne']

/-! ### `dep` is nonnegative -/

theorem dep_nonneg {m : ℕ} {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Pt m → α) (D : Pt m → β) (F : Pt m → γ) : 0 ≤ dep P D F := by
  unfold dep; positivity

/-! ### The pointwise inequality in linear form -/

theorem two_sqrt_le' (x δ : ℝ) (hx : 0 ≤ x) (hδ : 0 < δ) :
    2 * Real.sqrt x ≤ δ + (1 / δ) * x := by
  have := R10a.two_sqrt_le x δ hx hδ
  rw [one_div_mul_eq_div]; exact this

theorem linear {m : ℕ} (hJ : JContraction) {K : ℕ} (Y : Pt m → ℕ) (hY : Function.Injective Y)
    (a r : ℕ) (s : Pt m) (Cs : Pt m → Fin K) (C₄ C₉ M δ : ℝ) (hM : 1 ≤ M) (hδ : 0 < δ)
    (hC₉ : 0 ≤ C₉)
    (h4 : normFour (J Y (labA a) (chi r)) ≤ C₄)
    (h9 : ∀ u v : Pt m → ℂ, (∀ x y, labF Y a x = labF Y a y → u x = u y) →
      (∀ x y, labF Y a x = labF Y a y → v x = v y) → (∀ x, ‖u x‖ ≤ 1) → (∀ x, ‖v x‖ ≤ 1) →
      ‖inner v fun x => J Y (labPD Y a s Cs) u x - J Y (labP Y a) u x‖ ≤
        C₉ * Real.sqrt (dep (labP Y a) (labD a s Cs) (labF Y a))) :
    normSq (fun x => J Y (labAD a s Cs) (chi r) x - J Y (labA a) (chi r) x) ≤
      (6 * δ + 4 * (Real.sqrt C₄ / M) + M * C₉ * δ) +
      ((1 - normSq (J Y (labA a) (chi r))) + (1 / δ) * (
        (normSq fun x => J Y (labA a) (chi r) x - J Y (labP Y a) (chi r) x)
        + 2 * (normSq fun x => chi r x - condExp (labV Y a) (chi r) x)
        + 2 * (normSq fun x =>
            J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x))) +
      (1 / δ) * ((normSq fun x => J Y (labAD a s Cs) (chi r) x - J Y (labPD Y a s Cs) (chi r) x)
        + M * C₉ * dep (labP Y a) (labD a s Cs) (labF Y a)) := by
  have hp := R10c.pointwise hJ Y hY a r s Cs C₄ C₉ M hM h4 h9
  set X1 := normSq fun x => J Y (labAD a s Cs) (chi r) x - J Y (labPD Y a s Cs) (chi r) x
  set X2 := normSq fun x => J Y (labA a) (chi r) x - J Y (labP Y a) (chi r) x
  set X3 := normSq fun x => chi r x - condExp (labV Y a) (chi r) x
  set X4 := normSq fun x =>
    J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x
  set dp := dep (labP Y a) (labD a s Cs) (labF Y a)
  have s1 := two_sqrt_le' X1 δ (R10a.normSq_nonneg _) hδ
  have s2 := two_sqrt_le' X2 δ (R10a.normSq_nonneg _) hδ
  have s3 := two_sqrt_le' X3 δ (R10a.normSq_nonneg _) hδ
  have s4 := two_sqrt_le' X4 δ (R10a.normSq_nonneg _) hδ
  have s5 := two_sqrt_le' dp δ (dep_nonneg _ _ _) hδ
  have hMC : 0 ≤ M * C₉ := mul_nonneg (by linarith) hC₉
  have s6 := mul_le_mul_of_nonneg_left s5 hMC
  nlinarith

end R10d

end QueueByStack.Analysis
