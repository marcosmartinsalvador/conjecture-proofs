import conjectures.heawood_empire.Loop

/-! Heawood's bound, and what is left: one map for every number of empires. -/

namespace HeawoodEmpire
open Function

theorem Possible.bound {two : Bool} {χ : ℤ} {m n : ℕ} (h : Possible two χ m n) :
    (n : ℤ) * (n - 1) ≤ 6 * (m * n - χ) := by
  classical
  obtain ⟨Φ, hΦ, M, hχ, -, emp, h1, h2⟩ := h
  have : Fintype M.Country := Fintype.ofFinite _
  have hV : Nat.card M.Country ≤ n * m := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := emp) (t := Finset.univ) (by intro x _; simp)]
    refine (Finset.sum_le_card_nsmul _ _ m fun i _ => ?_).trans (by simp)
    refine le_trans (le_of_eq ?_) (h1 i)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hE : 2 * (n * (n - 1)) ≤ Fintype.card Φ := by
    let g : Φ → Fin n × Fin n := fun x => (emp (M.country x), emp (M.country (M.v x)))
    have hg : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        2 ≤ (Finset.univ.filter fun x => g x = p).card := by
      rintro ⟨i, j⟩ hp
      obtain ⟨x, hx, hy⟩ := h2 i j (by simpa using hp)
      have hf : ∀ y, M.country (M.f y) = M.country y := cell_right
      calc 2 = ({x, M.f x} : Finset Φ).card := (Finset.card_pair (M.f_ne x).symm).symm
        _ ≤ _ := Finset.card_le_card (by
          intro y hy'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
          rcases hy' with rfl | rfl <;> simp [g, hx, hy, M.vf_comm, hf])
    calc 2 * (n * (n - 1)) = (Finset.univ : Finset (Fin n)).offDiag.card • 2 := by
          rw [Finset.offDiag_card]; simp [Nat.mul_sub, mul_comm]
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            (Finset.univ.filter fun x => g x = p).card := Finset.card_nsmul_le_sum _ _ _ hg
      _ ≤ ∑ p : Fin n × Fin n, (Finset.univ.filter fun x => g x = p).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = Fintype.card Φ := by
          rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
            (by intro x _; simp)]
  have e1 := M.card_border
  have e2 := M.card_corner_le
  simp only [SurfaceMap.euler] at hχ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_mul, Nat.le_zero] at hV
    push_cast
    omega
  · zify [hn] at hE hV
    push_cast at *
    nlinarith

theorem Possible.lower {χ χ' : ℤ} {m n : ℕ} (h : Possible false χ' m n) (hle : χ ≤ χ') :
    Possible false χ m n := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, χ = χ' - k := ⟨(χ' - χ).toNat, by omega⟩
  clear hle
  induction k with
  | zero => simpa using h
  | succ k ih => have := ih.crosscap; push_cast; rwa [← sub_sub]

/-- Heawood's number is the largest `n` with `n (n - 1) ≤ 6 (m n - χ)`. -/
theorem heawood_spec {χ : ℤ} {m : ℕ} (hm : 2 ≤ m) (hχ : χ ≤ 2) :
    (6 * m ≤ heawood χ m) ∧
    (heawood χ m : ℤ) * (heawood χ m - 1) ≤ 6 * (m * heawood χ m - χ) ∧
    ∀ n : ℕ, (n : ℤ) * (n - 1) ≤ 6 * (m * n - χ) → n ≤ heawood χ m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hχ' : (χ : ℝ) ≤ 2 := by exact_mod_cast hχ
  set D : ℝ := (6 * m + 1 : ℝ) ^ 2 - 24 * χ with hD
  have hD0 : (6 * m - 1 : ℝ) ^ 2 ≤ D := by rw [hD]; nlinarith
  have hDn : 0 ≤ D := (sq_nonneg _).trans hD0
  have hs : √D ^ 2 = D := Real.sq_sqrt hDn
  have hs0 : 0 ≤ √D := Real.sqrt_nonneg _
  have hs1 : (6 * m - 1 : ℝ) ≤ √D := Real.le_sqrt_of_sq_le hD0
  have hH : heawood χ m = ⌊((6 * m + 1 : ℝ) + √D) / 2⌋₊ := rfl
  have hpos : 0 ≤ ((6 * m + 1 : ℝ) + √D) / 2 := by positivity
  have h6 : 6 * m ≤ heawood χ m := by
    rw [hH]; refine Nat.le_floor ?_; push_cast; linarith
  have hle : (heawood χ m : ℝ) ≤ ((6 * m + 1 : ℝ) + √D) / 2 := by
    rw [hH]; exact Nat.floor_le hpos
  have h6' : (6 * m : ℝ) ≤ heawood χ m := by exact_mod_cast h6
  refine ⟨h6, ?_, fun n hn => ?_⟩
  · have : (heawood χ m : ℝ) * (heawood χ m - 1) ≤ 6 * (m * heawood χ m - χ) := by
      nlinarith
    exact_mod_cast this
  · rw [hH]
    refine Nat.le_floor ?_
    have hn' : (n : ℝ) * (n - 1) ≤ 6 * (m * n - χ) := by exact_mod_cast hn
    have : (2 * n - (6 * m + 1) : ℝ) ^ 2 ≤ D := by rw [hD]; nlinarith
    have := Real.abs_le_sqrt this
    have := (abs_le.1 this).2
    linarith

/-- What is left for the one-sided surfaces. -/
theorem oneSided_of_best
    (h0 : ∀ m : ℕ, 2 ≤ m → ∃ two, Possible two 2 m (6 * m))
    (h : ∀ m n : ℕ, 2 ≤ m → 6 * m < n →
      ∃ χ : ℤ, Possible false χ m n ∧ 6 * (m * n - χ) < n * (n - 1) + 6) : OneSidedClaim := by
  intro m k hm hk
  obtain ⟨h1, h2, h3⟩ := heawood_spec (χ := 2 - k) (m := m) hm (by omega)
  refine ⟨?_, fun n hn => h3 n (Possible.bound hn)⟩
  change Possible false (2 - k) m (heawood (2 - k) m)
  rcases h1.eq_or_lt with h1 | h1
  · obtain ⟨two, h⟩ := h0 m hm
    rw [← h1]
    exact h.crosscap.lower (by omega)
  · obtain ⟨χ, hp, hb⟩ := h m _ hm h1
    exact hp.lower (by omega)

end HeawoodEmpire
