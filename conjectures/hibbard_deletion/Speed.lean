import conjectures.hibbard_deletion.One

/-! The two estimates for the speed of one walker. -/

namespace HD

open Finset Function

variable {n M : ℕ}

/-! ### Not too fast -/

lemma sum_geom_gap (hM : 0 < M) (hn : 2 ≤ n) {l : ℝ} (hl0 : 0 ≤ l) (hl : l < n - 1) (N : ℕ)
    (hN : N ≤ M + 1) :
    ∑ z ∈ range N, (1 - (z : ℝ) / M) ^ (n - 1) * (1 + l / M) ^ z ≤ (M + n - 1) / (n - 1 - l) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hi : (0 : ℝ) < 1 / M := by positivity
  have hi1 : (1 : ℝ) / M ≤ 1 := by rw [div_le_one hM']; exact hM1
  have h0 : (0 : ℝ) ≤ 1 - 1 / M := by linarith
  set s : ℝ := (M + l) / (M + n - 1) with hs
  have hden : (0 : ℝ) < M + n - 1 := by linarith
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by rw [hs, div_lt_one hden]; linarith
  have h1 : (1 - (1 : ℝ) / M) ^ (n - 1) * (1 + l / M) ≤ s := by
    have h2 : 1 + ((n - 1 : ℕ) : ℝ) * (1 / M) ≤ (1 + 1 / M) ^ (n - 1) :=
      one_add_mul_le_pow (by linarith) _
    have h3 : (1 - (1 : ℝ) / M) ^ (n - 1) * (1 + 1 / M) ^ (n - 1) ≤ 1 := by
      rw [← mul_pow]
      refine pow_le_one₀ (by positivity) ?_
      nlinarith
    have h4 : (1 - (1 : ℝ) / M) ^ (n - 1) * (1 + ((n - 1 : ℕ) : ℝ) * (1 / M)) ≤ 1 :=
      le_trans (by gcongr) h3
    rw [hcast] at h4
    have h5 : (1 - (1 : ℝ) / M) ^ (n - 1) * (M + n - 1) ≤ M := by
      have : 1 + ((n : ℝ) - 1) * (1 / M) = (M + n - 1) / M := by field_simp; ring
      rw [this, ← mul_div_assoc, div_le_one hM'] at h4
      exact h4
    rw [hs, le_div_iff₀ hden]
    have h6 : 1 + l / M = (M + l) / M := by field_simp
    rw [h6]
    calc (1 - (1 : ℝ) / M) ^ (n - 1) * ((M + l) / M) * (M + n - 1)
        = ((1 - (1 : ℝ) / M) ^ (n - 1) * (M + n - 1)) * ((M + l) / M) := by ring
      _ ≤ M * ((M + l) / M) := by gcongr
      _ = M + l := by field_simp
  have h7 : ∀ z ∈ range N, (1 - (z : ℝ) / M) ^ (n - 1) * (1 + l / M) ^ z ≤ s ^ z := by
    intro z hz
    rw [mem_range] at hz
    have hz0 : 0 ≤ 1 - (z : ℝ) / M := by
      rw [sub_nonneg, div_le_one hM']; exact_mod_cast (by omega : z ≤ M)
    have h8 : 1 - (z : ℝ) / M ≤ (1 - 1 / M) ^ z := by
      have := one_add_mul_le_pow (a := -(1 / (M : ℝ))) (by linarith) z
      calc 1 - (z : ℝ) / M = 1 + z * -(1 / (M : ℝ)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    calc _ ≤ ((1 - 1 / (M : ℝ)) ^ z) ^ (n - 1) * (1 + l / M) ^ z := by gcongr
      _ = ((1 - 1 / (M : ℝ)) ^ (n - 1) * (1 + l / M)) ^ z := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm z]
      _ ≤ s ^ z := by gcongr
  calc _ ≤ ∑ z ∈ range N, s ^ z := sum_le_sum h7
    _ ≤ 1 / (1 - s) := by
      rw [geom_sum_eq hs1.ne, le_div_iff₀ (by linarith), div_mul_eq_mul_div,
        div_le_one_of_neg (by linarith)]
      have : 0 ≤ s ^ N := by positivity
      nlinarith
    _ = (M + n - 1) / (n - 1 - l) := by
      have h9 : (n : ℝ) - 1 - l ≠ 0 := by linarith
      have : 1 - s = (n - 1 - l) / (M + n - 1) := by rw [hs]; field_simp; ring
      rw [this, one_div_div]

/-- The walker is not much too fast: exponential moments. -/
theorem fast (hn : 2 ≤ n) {l : ℝ} (hl0 : 0 ≤ l) (hl : l < n - 1) (w : ℕ)
    {A : Fin n → Finset ℕ} {j : Fin n} {x : ℕ} (h : State M A j x) :
    cav A (fun c => val M (hop1 M) (fun y => (1 + l / M) ^ y) w c x) ≤
      (1 + l / M) ^ x * (1 + l / M * ((M + n - 1) / (n - 1 - l)) / n) ^ w := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM' : (0 : ℝ) < M := by exact_mod_cast h.pos
  have hr : 0 ≤ l / (M : ℝ) := by positivity
  have hk : 0 ≤ l / M * ((M + n - 1) / (n - 1 - l)) := by
    have : (0 : ℝ) < n - 1 - l := by linarith
    have : (0 : ℝ) < M + n - 1 := by linarith
    positivity
  set r : ℝ := 1 + l / M with hrdef
  set k : ℝ := l / M * ((M + n - 1) / (n - 1 - l)) with hkdef
  have hr1 : 1 ≤ r := by linarith
  have hrho : 1 ≤ 1 + k / n := by
    have : 0 ≤ k / n := by positivity
    linarith
  induction w generalizing A j x with
  | zero =>
    rw [pow_zero, mul_one]
    refine le_trans (cav_mono fun c _ => ?_) (cav_const h.ne _).le
    unfold val
    split_ifs
    · exact le_rfl
    · positivity
  | succ w ih =>
    set F : ℕ → ℝ := fun y => r ^ y * (1 + k / n) ^ w with hF
    have h1 := step1 h (ψ := fun y => r ^ y) (fun y => by positivity) (F := F) (w := w)
      (fun B k y _ _ hB _ _ _ => ih hB) (fun y _ _ => by positivity)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hrho))
    refine h1.trans ?_
    have h2 : ∑ i ∈ univ.erase j, cav (update A i (Icc 1 M))
        (fun c => val M (hop1 M) (fun y => r ^ y) w c x) ≤ (n - 1) * F x := by
      calc _ ≤ ∑ _i ∈ univ.erase j, F x :=
            sum_le_sum fun i hi => ih (h.refill (ne_of_mem_erase hi))
        _ = _ := by
          rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have h3 : cav A (fun c => F (nxt M c x)) ≤ F x * (1 + k) := by
      rw [cav_nxt h.ne h.le]
      have h4 : ∑ z ∈ range (M + 1 - x), gapP A x z * (F (x + z + 1) - F (x + z)) ≤
          F x * (l / M) * ∑ z ∈ range (M + 1 - x), (1 - (z : ℝ) / M) ^ (n - 1) * r ^ z := by
        rw [mul_sum]
        refine sum_le_sum fun z hz => ?_
        rw [mem_range] at hz
        have h5 := h.gap_le (z := z) (by omega)
        have h6 : F (x + z + 1) - F (x + z) = F x * (l / M) * r ^ z := by
          simp only [hF]
          rw [pow_succ, pow_add]
          have : r - 1 = l / M := by rw [hrdef]; ring
          rw [← this]; ring
        rw [h6]
        have h7 : 0 ≤ F x * (l / M) * r ^ z := by positivity
        calc _ ≤ (1 - (z : ℝ) / M) ^ (n - 1) * (F x * (l / M) * r ^ z) := by gcongr
          _ = _ := by ring
      have h8 := sum_geom_gap h.pos hn hl0 hl (M + 1 - x) (by omega)
      have h9 : 0 ≤ F x * (l / M) := by positivity
      calc _ ≤ F x + F x * (l / M) * ((M + n - 1) / (n - 1 - l)) := by
            have := mul_le_mul_of_nonneg_left h8 h9
            linarith
        _ = _ := by rw [hkdef]; ring
    rw [div_le_iff₀ (by linarith)]
    calc _ ≤ (n - 1) * F x + F x * (1 + k) := add_le_add h2 h3
      _ = _ := by
        have h4 : (1 + k / n) * n = n + k := by field_simp
        simp only [hF]
        rw [pow_succ]
        linear_combination (-(r ^ x * (1 + k / n) ^ w)) * h4

/-! ### Not too slow -/

/-- What is missing in the sets `A k`, in total. -/
def miss (M : ℕ) (A : Fin n → Finset ℕ) (j : Fin n) : ℝ := ∑ k ∈ univ.erase j, ((M : ℝ) - (A k).card)

namespace State

variable {A : Fin n → Finset ℕ} {j : Fin n} {x : ℕ}

lemma miss_nonneg (h : State M A j x) : 0 ≤ miss M A j :=
  sum_nonneg fun k _ => by
    have : ((A k).card : ℝ) ≤ M := by exact_mod_cast h.card_le k
    linarith

lemma miss_refill {i : Fin n} (hi : i ≠ j) :
    miss M (update A i (Icc 1 M)) j = miss M A j - (M - (A i).card) := by
  unfold miss
  have hi' : i ∈ univ.erase j := mem_erase.2 ⟨hi, mem_univ i⟩
  rw [← add_sum_erase _ _ hi', ← add_sum_erase (univ.erase j) (fun k => (M : ℝ) - (A k).card) hi']
  have : ∑ k ∈ (univ.erase j).erase i, ((M : ℝ) - ((update A i (Icc 1 M)) k).card) =
      ∑ k ∈ (univ.erase j).erase i, ((M : ℝ) - (A k).card) :=
    sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
  rw [this]
  simp

lemma miss_hop (h : State M A j x) {k : Fin n} {y : ℕ} (hxy : x ≤ y) (hkj : k ≠ j) :
    miss M (update (hopped A x y k) j (Icc 1 M)) k ≤ miss M A j + (n - 1) * ((y : ℝ) - x) := by
  have hxy' : (0 : ℝ) ≤ (y : ℝ) - x := by
    have : (x : ℝ) ≤ y := by exact_mod_cast hxy
    linarith
  set g : Fin n → ℝ := fun l => if l = j then 0 else (M : ℝ) - (A l).card + ((y : ℝ) - x) with hg
  have hg0 : ∀ l, 0 ≤ g l := by
    intro l
    simp only [hg]
    split_ifs
    · exact le_rfl
    · have : ((A l).card : ℝ) ≤ M := by exact_mod_cast h.card_le l
      linarith
  calc _ ≤ ∑ l ∈ univ.erase k, g l := by
        refine sum_le_sum fun l hl => ?_
        have hl := ne_of_mem_erase hl
        simp only [hg]
        split_ifs with hlj
        · subst hlj; simp
        · have h1 : update (hopped A x y k) j (Icc 1 M) l = A l \ Ioc x y := by
            simp [hopped, hlj, hl]
          have h2 : (A l).card ≤ (A l \ Ioc x y).card + (y - x) := by
            have := card_le_card_sdiff_add_card (s := A l) (t := Ioc x y)
            simpa using this
          have h3 : ((A l).card : ℝ) ≤ (A l \ Ioc x y).card + ((y : ℝ) - x) := by
            rw [← Nat.cast_sub hxy]; exact_mod_cast h2
          rw [h1]
          linarith
    _ ≤ ∑ l, g l := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ => hg0 l
    _ = ∑ l ∈ univ.erase j, g l := by
        rw [← add_sum_erase _ _ (mem_univ j)]; simp [hg]
    _ = ∑ l ∈ univ.erase j, (((M : ℝ) - (A l).card) + ((y : ℝ) - x)) := by
        refine sum_congr rfl fun l hl => ?_
        simp [hg, ne_of_mem_erase hl]
    _ = _ := by
        have : ((n - 1 : ℕ) : ℝ) = n - 1 := by
          rw [Nat.cast_sub (by have := j.pos; omega)]; simp
        rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ j), card_univ,
          Fintype.card_fin, nsmul_eq_mul, this, miss]

lemma sum_gap_le (h : State M A j x) (hn : 2 ≤ n) :
    ∑ z ∈ range (M + 1 - x), gapP A x z ≤ M / n + 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hM' : (0 : ℝ) < M := by exact_mod_cast h.pos
  calc _ ≤ ∑ z ∈ range (M + 1 - x), (1 - (z : ℝ) / M) ^ (n - 1) :=
        sum_le_sum fun z hz => h.gap_le (by rw [mem_range] at hz; omega)
    _ ≤ pw M (n - 1) := by
        refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun z hz _ => ?_
        rw [mem_range] at hz
        refine pow_nonneg ?_ _
        rw [sub_nonneg, div_le_one hM']
        exact_mod_cast (by omega : z ≤ M)
    _ ≤ _ := by
        have := pw_le h.pos (n - 1)
        rw [hcast] at this
        simpa using this

/-- The expected progress at a hop, with a quadratic weight. -/
lemma progress (h : State M A j x) (hn : 2 ≤ n) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ M - x) :
    2 * q * (M / n) - (2 * M ^ 2 / (n * (n + 1)) + 2 * M + M / n + 1) -
      2 * miss M A j * (M / (n * (n - 1)) + 1) ≤
    ∑ z ∈ range (M + 1 - x), gapP A x z * (2 * q - 2 * z - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hcast2 : ((n - 1 - 1 : ℕ) : ℝ) = n - 2 := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; norm_num
  have hM' : (0 : ℝ) < M := by exact_mod_cast h.pos
  set H : ℝ := ∑ k ∈ univ.erase j, ((M : ℝ) - (A k).card) / (A k).card with hH
  have hH0 : 0 ≤ H := sum_nonneg fun k _ => by
    have : ((A k).card : ℝ) ≤ M := by exact_mod_cast h.card_le k
    exact div_nonneg (by linarith) (by positivity)
  have hqH : q * H ≤ miss M A j := by
    rw [hH, mul_sum, miss]
    refine sum_le_sum fun k hk => ?_
    have h1 := h.card_pos k
    have h2 : ((A k).card : ℝ) ≤ M := by exact_mod_cast h.card_le k
    have h3 : (M : ℝ) - x ≤ (A k).card := by
      rw [← Nat.cast_sub h.le]; exact_mod_cast h.le_card (ne_of_mem_erase hk)
    rw [mul_div_assoc', div_le_iff₀ h1, mul_comm]
    gcongr
    linarith
  set p0 : ℕ → ℝ := fun z => (1 - (z : ℝ) / M) ^ (n - 1) with hp0
  set e : ℕ → ℝ := fun z => ((z : ℝ) / M) * (1 - (z : ℝ) / M) ^ (n - 1 - 1) with he
  have hb : ∀ z, z ≤ M → 0 ≤ 1 - (z : ℝ) / M := by
    intro z hz
    rw [sub_nonneg, div_le_one hM']; exact_mod_cast hz
  have he0 : ∀ z, z ≤ M → 0 ≤ e z := fun z hz =>
    mul_nonneg (by positivity) (pow_nonneg (hb z hz) _)
  have h1 : ∀ z ∈ range (M + 1 - x), p0 z * (2 * q - 2 * z - 1) - 2 * (q * H) * e z ≤
      gapP A x z * (2 * q - 2 * z - 1) := by
    intro z hz
    rw [mem_range] at hz
    have h2 := h.gap_le (z := z) (by omega)
    have h3 := h.le_gap (z := z) (by omega)
    have h4 := he0 z (by omega)
    have hz0 : (0 : ℝ) ≤ z := by positivity
    by_cases hD : 0 ≤ 2 * q - 2 * (z : ℝ) - 1
    · have h5 : (p0 z - e z * H) * (2 * q - 2 * z - 1) ≤ gapP A x z * (2 * q - 2 * z - 1) := by
        gcongr
      have h6 : e z * H * (2 * q - 2 * z - 1) ≤ e z * H * (2 * q) := by
        gcongr; linarith
      nlinarith
    · push Not at hD
      have h5 : p0 z * (2 * q - 2 * z - 1) ≤ gapP A x z * (2 * q - 2 * z - 1) :=
        mul_le_mul_of_nonpos_right h2 hD.le
      have h6 : 0 ≤ 2 * (q * H) * e z := by positivity
      linarith
  have h2 : ∑ z ∈ range (M + 1), p0 z * (2 * q - 2 * z - 1) ≤
      ∑ z ∈ range (M + 1 - x), p0 z * (2 * q - 2 * z - 1) := by
    have hsub : range (M + 1 - x) ⊆ range (M + 1) := range_subset_range.2 (by omega)
    rw [← sum_sdiff hsub]
    have : ∑ z ∈ range (M + 1) \ range (M + 1 - x), p0 z * (2 * q - 2 * z - 1) ≤ 0 := by
      refine sum_nonpos fun z hz => ?_
      simp only [mem_sdiff, mem_range, not_lt] at hz
      refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hb z (by omega)) _) ?_
      have h5 : (M : ℝ) + 1 ≤ z + x := by exact_mod_cast (by omega : M + 1 ≤ z + x)
      linarith
    linarith
  have h3 : ∑ z ∈ range (M + 1), p0 z * (2 * q - 2 * z - 1) = 2 * q * pw M (n - 1) -
      pw M (n - 1) - 2 * M * ∑ z ∈ range (M + 1), ((z : ℝ) / M) * (1 - (z : ℝ) / M) ^ (n - 1) := by
    rw [pw, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    simp only [hp0]
    have h4 : (M : ℝ) * (z / M) = z := by field_simp
    linear_combination (2 * (1 - (z : ℝ) / M) ^ (n - 1)) * h4
  have h4 := pw1_le h.pos (n - 1)
  have h5 := pw1_le h.pos (n - 1 - 1)
  have h6 := pw_le h.pos (n - 1)
  have h7 := le_pw h.pos (n - 1)
  rw [hcast] at h4 h6 h7
  rw [hcast2] at h5
  have h8 : ∑ z ∈ range (M + 1 - x), e z ≤ M / (n * (n - 1)) + 1 := by
    calc _ ≤ ∑ z ∈ range (M + 1), e z :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun z hz _ =>
            he0 z (by rw [mem_range] at hz; omega)
      _ ≤ _ := h5
      _ = _ := by congr 2; ring
  have h9 := sum_le_sum h1
  rw [sum_sub_distrib, ← mul_sum] at h9
  have h10 : (n : ℝ) - 1 + 1 = n := by ring
  have h11 : (n : ℝ) - 1 + 2 = n + 1 := by ring
  rw [h10] at h4 h6 h7
  rw [h11] at h4
  have h12 : 2 * (q * H) * ∑ z ∈ range (M + 1 - x), e z ≤
      2 * miss M A j * (M / (n * (n - 1)) + 1) := by
    have : 0 ≤ ∑ z ∈ range (M + 1 - x), e z :=
      sum_nonneg fun z hz => he0 z (by rw [mem_range] at hz; omega)
    have := h.miss_nonneg
    gcongr
  have h13 : 2 * q * (M / n) ≤ 2 * q * pw M (n - 1) := by gcongr
  have h14 : 2 * (M : ℝ) * ∑ z ∈ range (M + 1), ((z : ℝ) / M) * (1 - (z : ℝ) / M) ^ (n - 1) ≤
      2 * M * (M / (n * (n + 1)) + 1) := by gcongr
  have h15 : 2 * (M : ℝ) * (M / (n * (n + 1)) + 1) = 2 * M ^ 2 / (n * (n + 1)) + 2 * M := by ring
  linarith

end State

/-- The weight of what is missing. -/
noncomputable def th (n M : ℕ) : ℝ := 2 * ((M : ℝ) / (n * (n - 1)) + 1)

/-- The loss per update. -/
noncomputable def rh (n M : ℕ) : ℝ :=
  ((2 * (M : ℝ) ^ 2 / (n * (n + 1)) + 2 * M + M / n + 1) + th n M * (n - 1) * (M / n + 1)) / n

lemma th_nonneg (hn : 2 ≤ n) : 0 ≤ th n M := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) < n * (n - 1) := by nlinarith
  unfold th; positivity

lemma rh_nonneg (hn : 2 ≤ n) : 0 ≤ rh n M := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := th_nonneg (M := M) hn
  have : (0 : ℝ) ≤ n - 1 := by linarith
  unfold rh; positivity

lemma sq_step (q z : ℝ) :
    max (q - (z + 1)) 0 ^ 2 - max (q - z) 0 ^ 2 ≤ -(2 * q - 2 * z - 1) := by
  rcases le_total 0 (q - (z + 1)) with h | h
  · rw [max_eq_left h, max_eq_left (by linarith)]; nlinarith
  · rw [max_eq_right h]
    rcases le_total 0 (q - z) with h' | h'
    · rw [max_eq_left h']; nlinarith [sq_nonneg (q - z - 1)]
    · rw [max_eq_right h']; nlinarith

lemma sq_step' (q z : ℝ) : max (q - (z + 1)) 0 ^ 2 - max (q - z) 0 ^ 2 ≤ 0 := by
  have : max (q - (z + 1)) 0 ≤ max (q - z) 0 := max_le_max (by linarith) le_rfl
  have h0 : 0 ≤ max (q - (z + 1)) 0 := le_max_right _ _
  nlinarith

/-- The walker is not much too slow: the square of what is missing to `m`. -/
theorem slow (hn : 2 ≤ n) {m : ℝ} (hm : m ≤ M) (w : ℕ)
    {A : Fin n → Finset ℕ} {j : Fin n} {x : ℕ} (h : State M A j x) :
    cav A (fun c => val M (hop1 M) (fun y => max (m - y) 0 ^ 2) w c x) ≤
      max (m - x - w * (M / n ^ 2)) 0 ^ 2 + th n M * miss M A j + w * rh n M := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast h.pos
  have ht := th_nonneg (M := M) hn
  have hr := rh_nonneg (M := M) hn
  induction w generalizing A j x with
  | zero =>
    have h1 := mul_nonneg ht h.miss_nonneg
    refine le_trans (cav_mono fun c _ => ?_) ((cav_const h.ne (max (m - x) 0 ^ 2)).le.trans ?_)
    · unfold val
      split_ifs
      · exact le_rfl
      · positivity
    · simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero]
      linarith
  | succ w ih =>
    set q : ℝ := m - x - w * (M / n ^ 2) with hq
    set S : ℝ := miss M A j with hS
    have hS0 : 0 ≤ S := h.miss_nonneg
    have hn1 : (0 : ℝ) ≤ n - 1 := by linarith
    set F : ℕ → ℝ := fun y => max (q - ((y : ℝ) - x)) 0 ^ 2 +
      th n M * (S + (n - 1) * ((y : ℝ) - x)) + w * rh n M with hF
    have hF0 : ∀ y, x ≤ y → 0 ≤ F y := by
      intro y hy
      have : (0 : ℝ) ≤ (y : ℝ) - x := by rw [sub_nonneg]; exact_mod_cast hy
      simp only [hF]; positivity
    have h1 := step1 h (ψ := fun y => max (m - y) 0 ^ 2) (fun y => by positivity) (F := F) (w := w)
      (fun B k y hxy _ hB _ hkj hBe => by
        refine (ih hB).trans ?_
        have h2 := h.miss_hop hxy.le hkj
        rw [← hBe] at h2
        have h3 : m - y - w * (M / n ^ 2) = q - ((y : ℝ) - x) := by rw [hq]; ring
        simp only [hF]
        rw [h3]
        gcongr)
      (fun y hy _ => hF0 y hy.le)
      (by
        have h2 : max (m - ((M + 1 : ℕ) : ℝ)) 0 = 0 := max_eq_right (by push_cast; linarith)
        simp only [h2]
        have := hF0 (M + 1) (by have := h.le; omega)
        simpa using this)
    refine h1.trans ?_
    have h2 : ∑ i ∈ univ.erase j, cav (update A i (Icc 1 M))
        (fun c => val M (hop1 M) (fun y => max (m - y) 0 ^ 2) w c x) ≤
          (n - 1) * (max q 0 ^ 2 + th n M * S + w * rh n M) - th n M * S := by
      calc _ ≤ ∑ i ∈ univ.erase j, ((max q 0 ^ 2 + th n M * S + w * rh n M) -
              th n M * ((M : ℝ) - (A i).card)) := by
            refine sum_le_sum fun i hi => ?_
            have h3 := ih (h.refill (ne_of_mem_erase hi))
            rw [State.miss_refill (ne_of_mem_erase hi)] at h3
            linarith
        _ = _ := by
          rw [sum_sub_distrib, ← mul_sum, sum_const, card_erase_of_mem (mem_univ j), card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, hS, miss]
    have h3 : cav A (fun c => F (nxt M c x)) = F x + ∑ z ∈ range (M + 1 - x), gapP A x z *
        (max (q - ((z : ℝ) + 1)) 0 ^ 2 - max (q - z) 0 ^ 2) +
        th n M * (n - 1) * ∑ z ∈ range (M + 1 - x), gapP A x z := by
      rw [cav_nxt h.ne h.le, add_assoc (F x), mul_sum, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      simp only [hF]
      push_cast
      have e1 : q - ((x : ℝ) + z + 1 - x) = q - ((z : ℝ) + 1) := by ring
      have e2 : q - ((x : ℝ) + z - x) = q - z := by ring
      rw [e1, e2]
      ring
    have h4 : F x = max q 0 ^ 2 + th n M * S + w * rh n M := by simp [hF]
    have h5 := h.sum_gap_le hn
    have h6 : th n M * (n - 1) * ∑ z ∈ range (M + 1 - x), gapP A x z ≤
        th n M * (n - 1) * (M / n + 1) := by gcongr
    have h7 : n * rh n M = (2 * (M : ℝ) ^ 2 / (n * (n + 1)) + 2 * M + M / n + 1) +
        th n M * (n - 1) * (M / n + 1) := by unfold rh; field_simp
    have h8 : m - x - ((w + 1 : ℕ) : ℝ) * (M / n ^ 2) = q - M / n ^ 2 := by
      rw [hq]; push_cast; ring
    have hnu : (0 : ℝ) ≤ M / n ^ 2 := by positivity
    rw [h8, div_le_iff₀ hn0]
    push_cast
    rcases le_total 0 q with hq0 | hq0
    · have h9 := h.progress hn hq0 (by
        have : 0 ≤ (w : ℝ) * (M / n ^ 2) := by positivity
        rw [hq]; linarith)
      have h10 : ∑ z ∈ range (M + 1 - x), gapP A x z *
          (max (q - ((z : ℝ) + 1)) 0 ^ 2 - max (q - z) 0 ^ 2) ≤
          -∑ z ∈ range (M + 1 - x), gapP A x z * (2 * q - 2 * z - 1) := by
        rw [← sum_neg_distrib]
        refine sum_le_sum fun z _ => ?_
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (sq_step q z) (gapP_nonneg _ _ _)
      have h11 : 2 * miss M A j * (M / (n * (n - 1)) + 1) = th n M * S := by rw [hS, th]; ring
      have h12 : q ^ 2 - 2 * q * (M / n ^ 2) ≤ max (q - M / n ^ 2) 0 ^ 2 := by
        rcases le_total 0 (q - M / n ^ 2) with h | h
        · rw [max_eq_left h]; nlinarith [sq_nonneg ((M : ℝ) / n ^ 2)]
        · rw [max_eq_right h]; nlinarith
      have h13 : 2 * q * (M / n) = n * (2 * q * (M / n ^ 2)) := by field_simp
      have h14 := mul_le_mul_of_nonneg_left h12 hn0.le
      rw [max_eq_left hq0] at h2 h4
      rw [h11] at h9
      rw [h3, h4]
      generalize max (q - M / n ^ 2) 0 ^ 2 = P at h12 h14 ⊢
      generalize th n M = t at *
      generalize rh n M = r at *
      linarith
    · have h10 : ∑ z ∈ range (M + 1 - x), gapP A x z *
          (max (q - ((z : ℝ) + 1)) 0 ^ 2 - max (q - z) 0 ^ 2) ≤ 0 :=
        sum_nonpos fun z _ => mul_nonpos_of_nonneg_of_nonpos (gapP_nonneg _ _ _) (sq_step' q z)
      have h11 : 0 ≤ 2 * (M : ℝ) ^ 2 / (n * (n + 1)) + 2 * M + M / n + 1 := by positivity
      have h12 : 0 ≤ (n : ℝ) * max (q - M / n ^ 2) 0 ^ 2 := by positivity
      have h13 := mul_nonneg ht hS0
      rw [max_eq_right hq0] at h2 h4
      rw [h3, h4]
      generalize max (q - M / n ^ 2) 0 ^ 2 = P at h12 ⊢
      generalize th n M = t at *
      generalize rh n M = r at *
      linarith

end HD
