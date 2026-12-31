import conjectures.shuffle_sorting.Phase

/-! The number of passes: at most a constant times `d / log d`. -/

namespace ShuffleSort

open Finset ShuffleNet

/-- One more bit, by one merge (this is Batcher's way). -/
lemma srt_succ {d T : ℕ} (h : Srt d T) : Srt (d + 1) (T + 25) := by
  obtain ⟨L1, hL1, hm1⟩ := h
  obtain ⟨L2, hL2, hm2⟩ := merge_real (d + 1) (2 ^ d) (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨θ, h0⟩ := exists_blocks (d + 1) d 1 rfl
  refine ⟨_, ((blocks_real θ (fun _ => True) hL1).comp hL2).pad (by omega), fun x => ?_⟩
  have hs : ∀ c : Fin (2 ^ 1), SOn (blocks θ (fun _ => True) L1 x) (2 ^ d * c) (2 ^ d * c + 2 ^ d) := fun c =>
    blocks_sorted θ (fun _ => True) (fun c => 2 ^ d * (c : ℕ)) (fun c u _ => h0 c u) L1 x (fun c _ => hm1 _) c trivial
  refine hm2 _ (fun i j hij hj => ?_) (fun i j hij hi => ?_)
  · exact hs ⟨0, by norm_num⟩ i j (by simp) hij (by simpa using hj)
  · have hj := j.2
    have hp : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ _ _
    exact hs ⟨1, by norm_num⟩ i j (by simpa using hi) hij (by simp only [mul_one]; omega)

lemma srt_easy : ∀ d : ℕ, Srt d (25 * d)
  | 0 => ⟨_, Real.id 0, fun x i j _ => by
      have h : ∀ i : Fin (2 ^ 0), i = 0 := fun i => Fin.eq_zero i
      rw [h i, h j]⟩
  | d + 1 => srt_succ (srt_easy d)

lemma phase_step (d : ℕ) (hd : 7600 ≤ Nat.log 2 d) : ∃ d' Tc, 15 * d ≤ 16 * d' ∧ 32 * d' ≤ 31 * d ∧ Tc * Nat.log 2 d ≤ 20700 * d ∧
    ∀ T, Srt d' T → Srt d (T + Tc) := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hl := Nat.pow_log_le_self 2 hd0
  obtain ⟨l, hldef⟩ : ∃ l, l = Nat.log 2 d := ⟨_, rfl⟩
  rw [← hldef] at hd hl ⊢
  obtain ⟨β, hβdef⟩ : ∃ β, β = (l - 10) / 150 := ⟨_, rfl⟩
  have hβ : 50 ≤ β := by omega
  have hβl : l ≤ 300 * β := by omega
  have hp : 1024 * 2 ^ (150 * β) ≤ d := by
    calc 1024 * 2 ^ (150 * β) = 2 ^ (10 + 150 * β) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ d := hl
  have hbig : 1000000 * β ≤ d := by
    have h1 : 1024 * 2 ^ β ≤ 2 ^ (150 * β) := by
      calc 1024 * 2 ^ β = 2 ^ (10 + β) := by rw [pow_add]; norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 := Nat.lt_two_pow_self (n := β)
    omega
  obtain ⟨T0, hT0⟩ : ∃ T0, T0 = (d - (d / 1000 + 1)) / β := ⟨_, rfl⟩
  have h1 : β * T0 ≤ d - (d / 1000 + 1) := by rw [hT0]; exact Nat.mul_div_le _ _
  have h2 : d - (d / 1000 + 1) < β * T0 + β := by rw [hT0]; exact Nat.lt_mul_div_succ _ (by omega)
  obtain ⟨K, hK⟩ : ∃ K, K = d - β * T0 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = K / β + 1 := ⟨_, rfl⟩
  have h3 : K < β * κ := by rw [hκ, mul_add, mul_one]; exact Nat.lt_mul_div_succ _ (by omega)
  have h4 : β * κ ≤ K + β := by rw [hκ, mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have h5 : 100 * κ ≤ T0 := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < β by omega)
    rw [mul_left_comm]; omega
  have h6 : 1000 ≤ T0 := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < β by omega)
    omega
  obtain ⟨J, hJ⟩ : ∃ J, J = T0 / 16 := ⟨_, rfl⟩
  have h7 : 16 * (β * J) ≤ β * T0 := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h8 : β * T0 ≤ 17 * (β * J) := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨d - β * J, 68 * T0 + 83, by omega, by omega, ?_, fun T hT => ?_⟩
  · calc (68 * T0 + 83) * l ≤ (69 * T0) * (300 * β) := Nat.mul_le_mul (by omega) hβl
      _ = 20700 * (β * T0) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · refine phase (K := K) (T0 := T0) (J := J) (κ := κ) (i0 := (9 * J + κ) / 4 + 1) hβ ?_ (by omega) (by omega) (by omega) (by omega) h3.le (by omega)
      (by omega) hT
    rw [← pow_mul, mul_comm]; omega

/-- **`d / log d` passes sort `2 ^ d` items.** -/
theorem srt_all (d : ℕ) (hd : 1 ≤ d) : ∃ T, Srt d T ∧ T * Nat.log 2 d ≤ 2000000 * d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  by_cases hl : 7600 ≤ Nat.log 2 d
  · obtain ⟨d', Tc, h1, h2, h3, h4⟩ := phase_step d hl
    obtain ⟨T, hT, hT'⟩ := ih d' (by omega) (by omega)
    refine ⟨T + Tc, h4 T hT, ?_⟩
    have h5 : Nat.log 2 d ≤ Nat.log 2 d' + 1 := by
      have h6 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) d'
      have h7 : d < 2 ^ (Nat.log 2 d' + 1 + 1) := by rw [pow_succ]; omega
      exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) h7)
    have h8 : 64 * T ≤ 2000000 * d' := by
      calc 64 * T ≤ Nat.log 2 d' * T := Nat.mul_le_mul_right _ (by omega)
        _ = T * Nat.log 2 d' := mul_comm _ _
        _ ≤ _ := hT'
    have h9 : T * Nat.log 2 d ≤ T * Nat.log 2 d' + T := by
      calc _ ≤ T * (Nat.log 2 d' + 1) := Nat.mul_le_mul_left _ h5
        _ = _ := by ring
    rw [add_mul]; omega
  · refine ⟨25 * d, srt_easy d, ?_⟩
    calc 25 * d * Nat.log 2 d ≤ 25 * d * 7600 := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by omega

end ShuffleSort
