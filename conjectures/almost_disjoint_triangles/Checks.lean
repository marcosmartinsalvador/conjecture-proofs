import conjectures.almost_disjoint_triangles.Statement

/-! # Small facts that would fail if a definition were wrong

With `T n` the largest size of a family on `n` points, the claim gives `T n / n² → 1/6`. -/

namespace AlmostDisjoint

open Filter Topology

/-- T(n) literally: the largest size of a family on some n points. -/
noncomputable def T (n : ℕ) : ℕ := sSup {k | ∃ V F, V.card = n ∧ IsFamily V F ∧ F.card = k}

/-- The sizes are bounded. -/
theorem bdd (h : Claim) (n : ℕ) : BddAbove {k | ∃ V F, V.card = n ∧ IsFamily V F ∧ F.card = k} := by
  refine ⟨n * (n - 1), ?_⟩
  rintro k ⟨V, F, hV, hF, rfl⟩
  have := (h n).2 V F hV hF
  omega

/-- The claim is about `T n`. -/
theorem bounds (h : Claim) (n : ℕ) : n * (n - 3) ≤ 6 * T n ∧ 6 * T n ≤ n * (n - 1) := by
  obtain ⟨V, F, hV, hF, hc⟩ := (h n).1
  have hmem : F.card ∈ {k | ∃ V F, V.card = n ∧ IsFamily V F ∧ F.card = k} := ⟨V, F, hV, hF, rfl⟩
  constructor
  · have : F.card ≤ T n := le_csSup (bdd h n) hmem
    omega
  · obtain ⟨V', F', hV', hF', hc'⟩ := Nat.sSup_mem ⟨_, hmem⟩ (bdd h n)
    have := (h n).2 V' F' hV' hF'
    unfold T
    rw [← hc']; exact this

/-- The best constant is `1/6`. -/
theorem lim (h : Claim) : Tendsto (fun n : ℕ => (T n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 6)) := by
  have h1 : Tendsto (fun n : ℕ => (1 / 6 : ℝ) - (1 / 2) * (1 / (n : ℝ))) atTop (𝓝 (1 / 6)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    simpa using (tendsto_const_nhds (x := (1 / 6 : ℝ))).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hb := (bounds h n).1
    have hb' : (n : ℝ) * ((n : ℝ) - 3) ≤ 6 * T n := by
      have : ((n * (n - 3) : ℕ) : ℝ) ≤ ((6 * T n : ℕ) : ℝ) := by exact_mod_cast hb
      push_cast [Nat.cast_sub hn] at this; exact this
    have hp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [le_div_iff₀ (by positivity)]
    have : ((1 / 6 : ℝ) - 1 / 2 * (1 / n)) * (n : ℝ) ^ 2 = n * (n - 3) / 6 := by field_simp; ring
    rw [this]; linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hb := (bounds h n).2
    have hb' : 6 * (T n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have : ((6 * T n : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hb
      push_cast [Nat.cast_sub hn] at this; exact this
    have hp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- Two triangles with a common edge are not almost disjoint. -/
theorem edge (s t : Finset Space) (u v : Space) (huv : u ≠ v) (h1 : u ∈ s) (h2 : v ∈ s)
    (h3 : u ∈ t) (h4 : v ∈ t) : ¬ AlmostDisjointPair s t := by
  have hu : u ∈ convexHull ℝ (s : Set Space) ∩ convexHull ℝ (t : Set Space) :=
    ⟨subset_convexHull ℝ _ h1, subset_convexHull ℝ _ h3⟩
  have hv : v ∈ convexHull ℝ (s : Set Space) ∩ convexHull ℝ (t : Set Space) :=
    ⟨subset_convexHull ℝ _ h2, subset_convexHull ℝ _ h4⟩
  rintro (h | ⟨w, -, -, h⟩)
  · rw [h] at hu; exact hu
  · rw [h] at hu hv; exact huv (hu.trans hv.symm)

/-- A corner of one lying on the other, without being a corner of it, is not allowed. -/
theorem touch (s t : Finset Space) (u : Space) (h1 : u ∈ s) (h2 : u ∉ t)
    (h3 : u ∈ convexHull ℝ (t : Set Space)) : ¬ AlmostDisjointPair s t := by
  have hu : u ∈ convexHull ℝ (s : Set Space) ∩ convexHull ℝ (t : Set Space) :=
    ⟨subset_convexHull ℝ _ h1, h3⟩
  rintro (h | ⟨w, -, hw, h⟩)
  · rw [h] at hu; exact hu
  · rw [h] at hu; exact h2 (by rw [show u = w from hu]; exact hw)

end AlmostDisjoint
