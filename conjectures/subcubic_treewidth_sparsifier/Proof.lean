import conjectures.subcubic_treewidth_sparsifier.Widths
import conjectures.subcubic_treewidth_sparsifier.Balance
import conjectures.subcubic_treewidth_sparsifier.Cube
import conjectures.subcubic_treewidth_sparsifier.PathDec

/-! The answer: no bound on the degrees allows linear treewidth or pathwidth sparsifiers. -/

namespace SubcubicTreewidth

open SimpleGraph

/-- The corners of the cube of dimension `s²`; two are joined if they differ in at most `6s`
places. -/
def near (s : ℕ) : SimpleGraph (Fin (s ^ 2) → Bool) where
  Adj x y := x ≠ y ∧ hammingDist x y ≤ 6 * s
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [hammingDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem card_cube (s : ℕ) : Fintype.card (Fin (s ^ 2) → Bool) = 2 ^ s ^ 2 := by simp

/-- The treewidth of `near s` is at least an eighth of the number of its vertices, less one. -/
theorem near_treewidth {s : ℕ} (hs : 1 ≤ s) : 2 ^ s ^ 2 ≤ 8 * (treewidth (near s) + 1) := by
  obtain ⟨T, hT⟩ := treewidth_spec (near s)
  obtain ⟨t, ht⟩ := exists_big_bag T fun A B hAB h => by
    rw [card_cube, ← pow_mul, mul_comm (s ^ 2), pow_mul]
    refine far_sets_small hs A B fun a ha b hb => ?_
    by_contra hcon
    exact h a ha b hb ⟨fun e => Finset.disjoint_left.1 hAB ha (e ▸ hb), not_lt.1 hcon⟩
  rw [card_cube] at ht
  have := hT t
  omega

/-- A subgraph of `near s` with at most `Δ` neighbours at every vertex has small pathwidth. -/
theorem near_sub_pathwidth {s Δ : ℕ} (hs : 1 ≤ s) (H : (near s).Subgraph) (hH : MaxDegreeLE H Δ) :
    s * pathwidth H.coe ≤ 12 * Δ * 2 ^ s ^ 2 := by
  classical
  have h := cube_PD (r := 6 * s) H.Adj (fun v w h => h.symm) (fun v w h => (H.adj_sub h).2) hH
    (s ^ 2) Finset.univ (by simp) (fun _ => false)
  set k := width (6 * s * Δ) (s ^ 2) with hk
  have hu : ∀ v : Fin (s ^ 2) → Bool, v ∈ sub Finset.univ (fun _ => false) := fun v => by
    simp [mem_sub]
  obtain ⟨m, X, -, h1, h2, h3, h4⟩ := h
  have hp : pathwidth H.coe ≤ k - 1 := by
    refine Nat.sInf_le ⟨m, fun i => (X i).subtype (· ∈ H.verts), fun v => ?_, fun v w hvw => ?_,
      fun v i j l hij hjl hi hl => ?_, fun i => ?_⟩
    · obtain ⟨i, hi, hv⟩ := h1 v (hu _)
      exact ⟨⟨i, hi⟩, by simpa using hv⟩
    · obtain ⟨i, hi, hv, hw⟩ := h2 v (hu _) w (hu _) (H.coe_adj _ _ ▸ hvw)
      exact ⟨⟨i, hi⟩, by simpa using hv, by simpa using hw⟩
    · simp only [Finset.mem_subtype] at hi hl ⊢
      exact h3 v i j l hij hjl l.2 hi hl
    · have := h4 i
      have h5 : ((X i).subtype (· ∈ H.verts)).card ≤ (X i).card := by
        rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
      show ((X i).subtype (· ∈ H.verts)).card ≤ k - 1 + 1
      omega
  have hw := width_le (6 * s * Δ) (s ^ 2)
  rw [← hk] at hw
  have h5 : s * (s * pathwidth H.coe) ≤ s * (12 * Δ * 2 ^ s ^ 2) := by
    have h6 := Nat.mul_le_mul_left (s ^ 2) hp
    rw [Nat.mul_sub, mul_one] at h6
    have h7 : 2 * (6 * s * Δ) * 2 ^ s ^ 2 = s * (12 * Δ * 2 ^ s ^ 2) := by ring
    have h8 : s * (s * pathwidth H.coe) = s ^ 2 * pathwidth H.coe := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

theorem big {s : ℕ} (hs : 3 ≤ s) : s ≤ treewidth (near s) := by
  have h1 := near_treewidth (s := s) (by omega)
  have h2 : 8 * (s + 1) ≤ 2 ^ s ^ 2 := by
    have h3 : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
    calc 8 * (s + 1) ≤ 2 ^ 3 * 2 ^ s := by omega
      _ = 2 ^ (3 + s) := by rw [pow_add]
      _ ≤ 2 ^ s ^ 2 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  omega

/-- The two bounds together. -/
theorem near_loss {s Δ : ℕ} (hs : 3 ≤ s) (H : (near s).Subgraph) (hH : MaxDegreeLE H Δ) :
    s * pathwidth H.coe ≤ 192 * Δ * treewidth (near s) := by
  have h1 := near_treewidth (s := s) (by omega)
  have h2 := near_sub_pathwidth (by omega) H hH
  have h3 := big hs
  have h4 : 2 ^ s ^ 2 ≤ 16 * treewidth (near s) := by omega
  calc s * pathwidth H.coe ≤ 12 * Δ * 2 ^ s ^ 2 := h2
    _ ≤ 12 * Δ * (16 * treewidth (near s)) := Nat.mul_le_mul_left _ h4
    _ = _ := by ring

/-- No constant works, for any width between treewidth and pathwidth. -/
theorem no_constant (Δ : ℕ) (c : ℝ) (wG : ℕ → ℕ) (wH : ∀ s, (near s).Subgraph → ℕ)
    (h1 : ∀ s, treewidth (near s) ≤ wG s) (h2 : ∀ s H, wH s H ≤ pathwidth H.coe)
    (h : ∀ s, ∃ H : (near s).Subgraph, MaxDegreeLE H Δ ∧ (wG s : ℝ) ≤ c * wH s H) : False := by
  obtain ⟨M, hM⟩ := exists_nat_gt (|c| * (192 * Δ))
  obtain ⟨H, hH, hle⟩ := h (M + 3)
  have a1 := near_loss (s := M + 3) (by omega) H hH
  have a2 := big (s := M + 3) (by omega)
  have a3 : ((M + 3 : ℕ) : ℝ) * pathwidth H.coe ≤ 192 * Δ * treewidth (near (M + 3)) := by
    exact_mod_cast a1
  have a4 : (0 : ℝ) < treewidth (near (M + 3)) := by
    exact_mod_cast (show 0 < treewidth (near (M + 3)) by omega)
  have a5 : (treewidth (near (M + 3)) : ℝ) ≤ |c| * pathwidth H.coe := by
    calc (treewidth (near (M + 3)) : ℝ) ≤ wG (M + 3) := by exact_mod_cast h1 _
      _ ≤ c * wH _ H := hle
      _ ≤ |c| * wH _ H := mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
      _ ≤ |c| * pathwidth H.coe :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h2 _ H) (abs_nonneg c)
  have a6 : ((M + 3 : ℕ) : ℝ) * treewidth (near (M + 3)) ≤
      |c| * (192 * Δ) * treewidth (near (M + 3)) := by
    calc ((M + 3 : ℕ) : ℝ) * treewidth (near (M + 3))
        ≤ ((M + 3 : ℕ) : ℝ) * (|c| * pathwidth H.coe) :=
          mul_le_mul_of_nonneg_left a5 (Nat.cast_nonneg _)
      _ = |c| * (((M + 3 : ℕ) : ℝ) * pathwidth H.coe) := by ring
      _ ≤ |c| * (192 * Δ * treewidth (near (M + 3))) :=
          mul_le_mul_of_nonneg_left a3 (abs_nonneg c)
      _ = _ := by ring
  have a7 := le_of_mul_le_mul_right a6 a4
  push_cast at a7
  linarith

end SubcubicTreewidth

open SubcubicTreewidth in
theorem result : Claim := by
  intro Δ
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    exact no_constant Δ c (fun s => treewidth (near s)) (fun s H => treewidth H.coe)
      (fun _ => le_refl _) (fun s H => treewidth_le_pathwidth _) fun s => hc _ (near s)
  · rintro ⟨c, hc⟩
    exact no_constant Δ c (fun s => pathwidth (near s)) (fun s H => pathwidth H.coe)
      (fun _ => treewidth_le_pathwidth _) (fun s H => le_refl _) fun s => hc _ (near s)
  · intro N
    refine ⟨_, inferInstance, inferInstance, near (N + 3), ?_, fun H hH => ?_⟩
    · have := big (s := N + 3) (by omega); omega
    · have h1 := near_loss (s := N + 3) (by omega) H hH
      have h2 : √(Real.logb 2 (treewidth (near (N + 3)))) ≤ (N + 3 : ℕ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
        have h3 : (0 : ℝ) < treewidth (near (N + 3)) := by
          have := big (s := N + 3) (by omega)
          exact_mod_cast (show 0 < treewidth (near (N + 3)) by omega)
        rw [Real.logb_le_iff_le_rpow (by norm_num) h3]
        have h4 := treewidth_le_card (near (N + 3))
        rw [card_cube] at h4
        have h5 : treewidth (near (N + 3)) ≤ 2 ^ (N + 3) ^ 2 := h4.trans (Nat.sub_le _ _)
        have h6 : ((2 : ℝ) ^ (((N + 3 : ℕ) : ℝ) ^ 2)) = ((2 ^ (N + 3) ^ 2 : ℕ) : ℝ) := by
          rw [← Nat.cast_pow, Real.rpow_natCast]; push_cast; rfl
        rw [h6]; exact_mod_cast h5
      calc (pathwidth H.coe : ℝ) * √(Real.logb 2 (treewidth (near (N + 3))))
          ≤ pathwidth H.coe * (N + 3 : ℕ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ ≤ 192 * Δ * treewidth (near (N + 3)) := by
          rw [mul_comm]; exact_mod_cast h1
