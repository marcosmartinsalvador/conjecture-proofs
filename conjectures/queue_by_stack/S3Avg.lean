import conjectures.queue_by_stack.Blueprint

/-!
# Section 3: averages, the parameter `k₀`, and two counting lemmas on arrays

No entropy here. `small_of_bound` turns an explicit bound tending to zero into `Small`;
`array_bound` is the double counting behind (4); `telescope_le` is the telescoping behind the
third line of (3).
-/

namespace QueueByStack.Analysis

open Finset Filter Topology

noncomputable section

namespace S3Avg

/-- `k₀ = log₂ (2K)` of the written proof, estimate (2). -/
def k0 (K : ℕ) : ℝ := Real.logb 2 (2 * (K : ℝ))

/-- An explicit bound `B m c` that tends to zero for each `c` and holds for large `m`
gives `Small`. -/
theorem small_of_bound
    {Q : ∀ m c : ℕ, (Fin (64 * m) → Pt m) → (Pt m → ℕ) → (Fin (64 * m) → Pt m → Fin (m ^ c)) → ℝ}
    (B : ℕ → ℕ → ℝ) (hB : ∀ c, Tendsto (fun m => B m c) atTop (𝓝 0))
    (h : ∀ c, ∃ m₁ : ℕ, ∀ m, m₁ ≤ m → ∀ (S : Fin (64 * m) → Pt m) (Y : Pt m → ℕ)
      (C : Fin (64 * m) → Pt m → Fin (m ^ c)), QueueByStack.Constraints m (m ^ c) S Y C →
        Q m c S Y C ≤ B m c) :
    Small Q := by
  intro c ε hε
  obtain ⟨m₁, hm₁⟩ := h c
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 ((hB c).eventually (gt_mem_nhds hε))
  refine ⟨max m₁ m₂, fun m hm S Y C hC => ?_⟩
  exact le_trans (hm₁ m (le_trans (le_max_left _ _) hm) S Y C hC)
    (le_of_lt (hm₂ m (le_trans (le_max_right _ _) hm)))

/-! ## Averages -/

theorem avgAR_le_of_sum_le {m : ℕ} (hL : 1 ≤ Lp m) (φ : ℕ → ℕ → ℝ) (B : ℝ)
    (h : ∀ a, a ≤ m - Tp m → ∑ ρ ∈ range (Lp m ^ 2), φ a (a + Lp m ^ 2 + ρ) ≤ B) :
    avgAR m φ ≤ B / (Lp m : ℝ) ^ 2 := by
  unfold avgAR
  have hN : (0 : ℝ) < ((m - Tp m + 1 : ℕ) : ℝ) := by positivity
  have hL' : (0 : ℝ) < (Lp m : ℝ) := by exact_mod_cast hL
  have hs : ∑ a ∈ range (m - Tp m + 1), ∑ ρ ∈ range (Lp m ^ 2), φ a (a + Lp m ^ 2 + ρ) ≤
      ∑ a ∈ range (m - Tp m + 1), B :=
    sum_le_sum fun a ha => h a (by simp at ha; omega)
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  rw [div_le_div_iff₀ (by push_cast; positivity) (by positivity)]
  push_cast at hs ⊢
  have := mul_le_mul_of_nonneg_right hs (le_of_lt (pow_pos hL' 2))
  nlinarith

theorem avgAR_le_add {m : ℕ} (hL : 1 ≤ Lp m) (φ : ℕ → ℕ → ℝ) (α β : ℝ) (H : ℕ → ℝ)
    (h : ∀ a, a ≤ m - Tp m → ∀ ρ, ρ < Lp m ^ 2 → φ a (a + Lp m ^ 2 + ρ) ≤ α + β * H a) :
    avgAR m φ ≤ α + β * avgA m H := by
  unfold avgAR avgA
  have hN : (0 : ℝ) < ((m - Tp m + 1 : ℕ) : ℝ) := by positivity
  have hL' : (0 : ℝ) < ((Lp m ^ 2 : ℕ) : ℝ) := by
    have : 0 < Lp m ^ 2 := pow_pos hL 2
    exact_mod_cast this
  have hs : ∑ a ∈ range (m - Tp m + 1), ∑ ρ ∈ range (Lp m ^ 2), φ a (a + Lp m ^ 2 + ρ) ≤
      ∑ a ∈ range (m - Tp m + 1), ((Lp m ^ 2 : ℕ) : ℝ) * (α + β * H a) := by
    refine sum_le_sum fun a ha => ?_
    have h1 : ∑ ρ ∈ range (Lp m ^ 2), φ a (a + Lp m ^ 2 + ρ) ≤
        ∑ ρ ∈ range (Lp m ^ 2), (α + β * H a) :=
      sum_le_sum fun ρ hρ => h a (by simp at ha; omega) ρ (by simpa using hρ)
    refine le_trans h1 (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hs
  rw [div_le_iff₀ (by rw [Nat.cast_mul]; positivity), Nat.cast_mul]
  have e : (α + β * ((∑ a ∈ range (m - Tp m + 1), H a) / ((m - Tp m + 1 : ℕ) : ℝ))) *
      (((m - Tp m + 1 : ℕ) : ℝ) * ((Lp m ^ 2 : ℕ) : ℝ)) =
      ((Lp m ^ 2 : ℕ) : ℝ) * (((m - Tp m + 1 : ℕ) : ℝ) * α +
        β * ∑ a ∈ range (m - Tp m + 1), H a) := by
    field_simp
  rw [e]; exact hs

theorem avgAR_mono {m : ℕ} {φ ψ : ℕ → ℕ → ℝ}
    (h : ∀ a, a ≤ m - Tp m → ∀ ρ, ρ < Lp m ^ 2 → φ a (a + Lp m ^ 2 + ρ) ≤ ψ a (a + Lp m ^ 2 + ρ)) :
    avgAR m φ ≤ avgAR m ψ := by
  unfold avgAR
  exact div_le_div_of_nonneg_right (sum_le_sum fun a ha => sum_le_sum fun ρ hρ =>
    h a (by simp at ha; omega) ρ (by simpa using hρ)) (Nat.cast_nonneg _)

/-- Linearity of `avgAR`, with a middle term that does not depend on `r`. -/
theorem avgAR_add3 {m : ℕ} (hL : 1 ≤ Lp m) (p q w : ℝ) (φ ψ : ℕ → ℕ → ℝ) (H : ℕ → ℝ) :
    avgAR m (fun a r => p * φ a r + q * H a + w * ψ a r) =
      p * avgAR m φ + q * avgA m H + w * avgAR m ψ := by
  unfold avgAR avgA
  have hN : (0 : ℝ) < ((m - Tp m + 1 : ℕ) : ℝ) := by positivity
  have hL' : (0 : ℝ) < ((Lp m ^ 2 : ℕ) : ℝ) := by
    have : 0 < Lp m ^ 2 := pow_pos hL 2
    exact_mod_cast this
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  rw [Nat.cast_mul]
  field_simp

theorem avgA_le_of_sum_le {m : ℕ} (φ : ℕ → ℝ) (B : ℝ)
    (h : ∑ a ∈ range (m - Tp m + 1), φ a ≤ B) :
    avgA m φ ≤ B / ((m - Tp m + 1 : ℕ) : ℝ) := by
  unfold avgA
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem avgA_mono {m : ℕ} {φ ψ : ℕ → ℝ} (h : ∀ a, a ≤ m - Tp m → φ a ≤ ψ a) :
    avgA m φ ≤ avgA m ψ := by
  unfold avgA
  exact div_le_div_of_nonneg_right (sum_le_sum fun a ha => h a (by simp at ha; omega))
    (Nat.cast_nonneg _)

theorem avgS_mono {m : ℕ} {φ ψ : Fin (64 * m) → ℝ} (h : ∀ i, φ i ≤ ψ i) : avgS φ ≤ avgS ψ := by
  unfold avgS
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem avgS_nonneg {m : ℕ} {φ : Fin (64 * m) → ℝ} (h : ∀ i, 0 ≤ φ i) : 0 ≤ avgS φ := by
  unfold avgS
  exact div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

/-- `avgS` of `α + β φ i + γ ψ i`, for `m ≥ 1`. -/
theorem avgS_add3 {m : ℕ} (hm : 1 ≤ m) (α β γ : ℝ) (φ ψ : Fin (64 * m) → ℝ) :
    avgS (fun i => α + β * φ i + γ * ψ i) = α + β * avgS φ + γ * avgS ψ := by
  unfold avgS
  have h0 : (0 : ℝ) < ((64 * m : ℕ) : ℝ) := by
    have : 0 < 64 * m := by omega
    exact_mod_cast this
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Exchange of the scale average and the residue average. -/
theorem avgA_avgS_comm {m : ℕ} (φ : ℕ → Fin (64 * m) → ℝ) :
    avgA m (fun a => avgS (φ a)) = avgS (fun i => avgA m (fun a => φ a i)) := by
  unfold avgA avgS
  rw [← sum_div, ← sum_div, sum_comm, div_div, div_div]
  beta_reduce
  ring

private theorem sq_avg_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) / (s.card : ℝ) := by
  rcases Nat.eq_zero_or_pos s.card with h | h
  · rw [h]; simp
  · have hc : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast h
    have := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
    rw [div_pow, div_le_div_iff₀ (by positivity) hc]
    nlinarith

/-- Jensen: the mean is at most the root mean square. -/
theorem avgA_avgS_le_sqrt {m : ℕ} (φ : ℕ → Fin (64 * m) → ℝ) (hφ : ∀ a i, 0 ≤ φ a i) :
    avgA m (fun a => avgS (φ a)) ≤ Real.sqrt (avgA m (fun a => avgS (fun i => φ a i ^ 2))) := by
  have hS : ∀ a, avgS (φ a) ^ 2 ≤ avgS (fun i => φ a i ^ 2) := by
    intro a
    have := sq_avg_le (univ : Finset (Fin (64 * m))) (φ a)
    rw [card_univ, Fintype.card_fin] at this
    exact this
  have hA := sq_avg_le (range (m - Tp m + 1)) (fun a => avgS (φ a))
  rw [card_range] at hA
  have h0 : 0 ≤ avgA m (fun a => avgS (φ a)) := by
    unfold avgA
    exact div_nonneg (sum_nonneg fun a _ => avgS_nonneg fun i => hφ a i) (Nat.cast_nonneg _)
  apply Real.le_sqrt_of_sq_le
  calc avgA m (fun a => avgS (φ a)) ^ 2
      ≤ avgA m (fun a => avgS (φ a) ^ 2) := by unfold avgA; exact hA
    _ ≤ avgA m (fun a => avgS (fun i => φ a i ^ 2)) := avgA_mono fun a _ => hS a

/-! ## Counting on arrays -/

/-- Antitone on `[0, M]` from one-step decrease. -/
private theorem anti_of_step (f : ℕ → ℝ) (M : ℕ) (h : ∀ i, i + 1 ≤ M → f (i + 1) ≤ f i)
    {t s : ℕ} (hts : t ≤ s) (hs : s ≤ M) : f s ≤ f t := by
  induction s with
  | zero => have : t = 0 := by omega
            subst this; exact le_refl _
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le hts with e | e
    · rw [e]
    · exact le_trans (h s hs) (ih (by omega) (by omega))

/-- The double counting behind (4). Rows `t ↦ e j t` decrease for `t ≤ m`, columns
`∑_{1 ≤ j ≤ t} e j t` are at most `k`. Each `e j (a + v)` with `a < j ≤ a + u` is at most the
average of `e j t` over `j ≤ t ≤ j + v - u`, each `j` occurs for at most `u` values of `a`,
and each cell `(j, t)` with `1 ≤ j ≤ t ≤ m` is used once. -/
theorem array_bound (e : ℕ → ℕ → ℝ) (k : ℝ) {m N u v : ℕ}
    (he : ∀ j t, 0 ≤ e j t)
    (hrow : ∀ j t, t + 1 ≤ m → e j (t + 1) ≤ e j t)
    (hcol : ∀ t, t ≤ m → ∑ j ∈ Ioc 0 t, e j t ≤ k)
    (huv : u ≤ v) (hNv : N + v ≤ m) :
    ∑ a ∈ range (N + 1), ∑ j ∈ Ioc a (a + u), e j (a + v) ≤
      (m : ℝ) * u * k / (((v - u : ℕ) : ℝ) + 1) := by
  set w := v - u with hw
  have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hk : 0 ≤ k := by simpa using hcol 0 (Nat.zero_le _)
  -- the block sums
  set Sb : ℕ → ℝ := fun j => ∑ t ∈ Icc j (j + w), e j t with hSb
  have hSb0 : ∀ j, 0 ≤ Sb j := fun j => sum_nonneg fun t _ => he j t
  -- pointwise bound
  have hpt : ∀ a, a ≤ N → ∀ j ∈ Ioc a (a + u), e j (a + v) ≤ Sb j / ((w : ℝ) + 1) := by
    intro a ha j hj
    rw [mem_Ioc] at hj
    rw [le_div_iff₀ hw1]
    have h1 : ∀ t ∈ Icc j (j + w), e j (a + v) ≤ e j t := by
      intro t ht
      rw [mem_Icc] at ht
      exact anti_of_step (e j) m (fun i hi => hrow j i hi) (by omega) (by omega)
    have h2 := card_nsmul_le_sum (Icc j (j + w)) (e j) (e j (a + v)) h1
    rw [Nat.card_Icc, nsmul_eq_mul] at h2
    have h3 : ((j + w + 1 - j : ℕ) : ℝ) = (w : ℝ) + 1 := by
      rw [show j + w + 1 - j = w + 1 by omega]; push_cast; ring
    rw [h3] at h2
    linarith
  -- step 1
  have step1 : ∑ a ∈ range (N + 1), ∑ j ∈ Ioc a (a + u), e j (a + v) ≤
      (∑ a ∈ range (N + 1), ∑ j ∈ Ioc a (a + u), Sb j) / ((w : ℝ) + 1) := by
    rw [sum_div]
    refine sum_le_sum fun a ha => ?_
    rw [sum_div]
    exact sum_le_sum fun j hj => hpt a (by simp at ha; omega) j hj
  -- step 2: each `j` is counted at most `u` times
  have step2 : ∑ a ∈ range (N + 1), ∑ j ∈ Ioc a (a + u), Sb j ≤
      (u : ℝ) * ∑ j ∈ Ioc 0 (N + u), Sb j := by
    have e1 : ∀ a, ∑ j ∈ Ioc a (a + u), Sb j = ∑ d ∈ range u, Sb (a + 1 + d) := by
      intro a
      rw [← Finset.Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
      congr 1
      simp
    simp only [e1]
    rw [sum_comm]
    have e2 : ∀ d ∈ range u, ∑ a ∈ range (N + 1), Sb (a + 1 + d) ≤ ∑ j ∈ Ioc 0 (N + u), Sb j := by
      intro d hd
      rw [mem_range] at hd
      have : ∑ a ∈ range (N + 1), Sb (a + 1 + d) = ∑ j ∈ Ico (d + 1) (d + 1 + (N + 1)), Sb j := by
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_congr rfl fun a _ => by congr 1; ring
      rw [this]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hSb0 j
      intro j hj
      simp only [mem_Ico, mem_Ioc] at hj ⊢
      omega
    calc ∑ d ∈ range u, ∑ a ∈ range (N + 1), Sb (a + 1 + d)
        ≤ ∑ d ∈ range u, ∑ j ∈ Ioc 0 (N + u), Sb j := sum_le_sum e2
      _ = (u : ℝ) * ∑ j ∈ Ioc 0 (N + u), Sb j := by
        rw [sum_const, card_range, nsmul_eq_mul]
  -- step 3: each cell is used once
  have step3 : ∑ j ∈ Ioc 0 (N + u), Sb j ≤ (m : ℝ) * k := by
    have e3 : ∑ j ∈ Ioc 0 (N + u), Sb j = ∑ t ∈ Ioc 0 (N + u + w),
        ∑ j ∈ (Ioc 0 t).filter (fun j => j ≤ N + u ∧ t ≤ j + w), e j t := by
      simp only [hSb]
      refine sum_comm' fun j t => ?_
      simp only [mem_Ioc, mem_Icc, mem_filter]
      omega
    rw [e3]
    calc ∑ t ∈ Ioc 0 (N + u + w),
          ∑ j ∈ (Ioc 0 t).filter (fun j => j ≤ N + u ∧ t ≤ j + w), e j t
        ≤ ∑ t ∈ Ioc 0 (N + u + w), k := by
          refine sum_le_sum fun t ht => ?_
          rw [mem_Ioc] at ht
          refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun j _ _ => he j t) (hcol t (by omega))
      _ = ((N + u + w : ℕ) : ℝ) * k := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
      _ ≤ (m : ℝ) * k := by
          refine mul_le_mul_of_nonneg_right ?_ hk
          exact_mod_cast (show N + u + w ≤ m by omega)
  calc ∑ a ∈ range (N + 1), ∑ j ∈ Ioc a (a + u), e j (a + v)
      ≤ (∑ a ∈ range (N + 1), ∑ j ∈ Ioc a (a + u), Sb j) / ((w : ℝ) + 1) := step1
    _ ≤ ((u : ℝ) * ((m : ℝ) * k)) / ((w : ℝ) + 1) := by
        refine div_le_div_of_nonneg_right ?_ hw1.le
        exact le_trans step2 (mul_le_mul_of_nonneg_left step3 (Nat.cast_nonneg _))
    _ = (m : ℝ) * u * k / ((w : ℝ) + 1) := by ring

/-- Telescoping a nonnegative nonincreasing sequence with step `T`. -/
theorem telescope_le (g : ℕ → ℝ) (N T : ℕ) (hg0 : ∀ i, i ≤ N + T → 0 ≤ g i)
    (hmono : ∀ i, i + 1 ≤ N + T → g (i + 1) ≤ g i) :
    ∑ a ∈ range (N + 1), (g a - g (a + T)) ≤ T * g 0 := by
  have e1 : ∀ a, g a - g (a + T) = ∑ i ∈ range T, (g (a + i) - g (a + i + 1)) := by
    intro a
    have := sum_range_sub' (fun i => g (a + i)) T
    simp only [add_zero] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by rw [add_assoc]
  simp only [e1]
  rw [sum_comm]
  have e2 : ∀ i, ∑ a ∈ range (N + 1), (g (a + i) - g (a + i + 1)) = g i - g (N + 1 + i) := by
    intro i
    have := sum_range_sub' (fun a => g (a + i)) (N + 1)
    simp only [zero_add] at this
    rw [← this]
    exact sum_congr rfl fun a _ => by ring_nf
  simp only [e2]
  calc ∑ i ∈ range T, (g i - g (N + 1 + i)) ≤ ∑ i ∈ range T, g 0 := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        have h1 := hg0 (N + 1 + i) (by omega)
        have h2 := anti_of_step g (N + T) hmono (Nat.zero_le i) (by omega)
        linarith
    _ = T * g 0 := by rw [sum_const, card_range, nsmul_eq_mul]

end S3Avg

end

end QueueByStack.Analysis
