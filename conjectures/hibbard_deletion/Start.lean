import conjectures.hibbard_deletion.Speed

/-! One walker that starts at the first key above a level `a`; for `a = 0` it is the smallest key. -/

namespace HD

open Finset Function

variable {n M : ℕ}

/-! ### Starting from the smallest key -/

/-- All keys uniform. -/
def full (n M : ℕ) : Fin n → Finset ℕ := fun _ => Icc 1 M

lemma full_ne (hM : 0 < M) (k : Fin n) : (full n M k).Nonempty := ⟨1, by simp [full]; omega⟩

lemma gapP_full (hM : 0 < M) (a : ℕ) {z : ℕ} (hz : a + z ≤ M) :
    gapP (full n M) a z = (1 - (z : ℝ) / M) ^ n := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  unfold gapP full
  have h1 : Ioc a (a + z) ⊆ Icc 1 M := by
    intro b; simp only [mem_Icc, mem_Ioc]; omega
  rw [prod_const, card_univ, Fintype.card_fin, card_sdiff_of_subset h1]
  simp only [Nat.card_Ioc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  rw [Nat.cast_sub (by omega : z ≤ M), sub_div, div_self hM'.ne']

lemma state_start (hM : 0 < M) (a : ℕ) {k : Fin n} {y : ℕ} (hy : a < y) (hyM : y ≤ M)
    (hne : ∀ l, (hopped (full n M) a y k l).Nonempty) : State M (hopped (full n M) a y k) k y where
  self := by simp [hopped]
  sub l := by
    by_cases hl : l = k
    · subst hl
      simp only [hopped, update_self, singleton_subset_iff, mem_Icc]; omega
    · simp only [hopped, ne_eq, hl, not_false_eq_true, update_of_ne]
      exact sdiff_subset
  up l hl z hz := by
    simp only [hopped, ne_eq, hl, not_false_eq_true, update_of_ne, full, mem_sdiff, mem_Icc,
      mem_Ioc] at hz ⊢
    omega
  ne := hne

/-- The walker starts at the first key above `a`. -/
lemma start1 (hM : 0 < M) {a : ℕ} (ha : a ≤ M) {ψ : ℕ → ℝ} {F : ℕ → ℝ} {w : ℕ}
    (hF : ∀ B k y, a < y → y ≤ M → State M B k y → B = hopped (full n M) a y k →
      cav B (fun c => val M (hop1 M) ψ w c y) ≤ F y)
    (hF0 : ∀ y, a < y → y ≤ M → 0 ≤ F y) (hψ : 0 ≤ ψ (M + 1)) (hE : ψ (M + 1) ≤ F (M + 1)) :
    cav (full n M) (fun c => val M (hop1 M) ψ w c (nxt M c a)) ≤
      cav (full n M) (fun c => F (nxt M c a)) := by
  refine cav_hop (G := fun y c => val M (hop1 M) ψ w c y) ?_ ?_ ?_ hF0 ha
  · intro y k hy hyM _
    by_cases hne : ∀ l, (hopped (full n M) a y k l).Nonempty
    · exact hF _ k y hy hyM (state_start hM a hy hyM hne) rfl
    · push Not at hne
      obtain ⟨l, hl⟩ := hne
      rw [cav_of_empty hl]
      exact hF0 y hy hyM
  · intro c hc _
    refine le_trans ?_ hE
    refine val_le_of_closed hψ (fun y => y = M + 1) (fun s hs => by rw [hs]) ?_ w _ ?_ _ rfl
    · rintro c i _ hc rfl
      have := mem_Icc.1 (hc i)
      simp only [hop1]
      split_ifs <;> omega
    · exact fun k => by rw [Fintype.mem_piFinset] at hc; exact hc k
  · intro y c hc
    exact val_eq_zero hc y

theorem fast0 (hM : 0 < M) (hn : 2 ≤ n) {a : ℕ} (ha : a ≤ M) {l : ℝ} (hl0 : 0 ≤ l) (hl : l < n - 1) (w : ℕ) :
    cav (full n M) (fun c => val M (hop1 M) (fun y => (1 + l / M) ^ y) w c (nxt M c a)) ≤
      (1 + l / M) ^ a * ((1 + l / M * ((M + n - 1) / (n - 1 - l))) *
        (1 + l / M * ((M + n - 1) / (n - 1 - l)) / n) ^ w) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hk : 0 ≤ l / M * ((M + n - 1) / (n - 1 - l)) := by
    have : (0 : ℝ) < n - 1 - l := by linarith
    have : (0 : ℝ) < M + n - 1 := by linarith
    positivity
  set k : ℝ := l / M * ((M + n - 1) / (n - 1 - l)) with hkdef
  set P : ℝ := (1 + k / n) ^ w with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by have : 0 ≤ k / n := by positivity
                                      linarith)
  have hr : 0 ≤ l / (M : ℝ) := by positivity
  refine (start1 hM ha (F := fun y => (1 + l / M) ^ y * P) ?_ ?_ ?_ ?_).trans ?_
  · intro B k y _ _ hB _
    exact fast hn hl0 hl w hB
  · intro y _ _; positivity
  · positivity
  · exact le_mul_of_one_le_right (by positivity) hP1
  · rw [cav_nxt (full_ne hM) ha (fun y => (1 + l / M) ^ y * P)]
    have h4 : ∑ z ∈ range (M + 1 - a), gapP (full n M) a z *
        ((1 + l / M) ^ (a + z + 1) * P - (1 + l / M) ^ (a + z) * P) ≤
          ((1 + l / M) ^ a * (l / M * P)) * ∑ z ∈ range (M + 1 - a), (1 - (z : ℝ) / M) ^ (n - 1) * (1 + l / M) ^ z := by
      rw [mul_sum]
      refine sum_le_sum fun z hz => ?_
      rw [mem_range] at hz
      rw [gapP_full hM a (by omega)]
      have h5 : 0 ≤ 1 - (z : ℝ) / M := by
        rw [sub_nonneg, div_le_one hM']; exact_mod_cast (by omega : z ≤ M)
      have h6 : 1 - (z : ℝ) / M ≤ 1 := by
        have : 0 ≤ (z : ℝ) / M := by positivity
        linarith
      have h7 : (1 - (z : ℝ) / M) ^ n ≤ (1 - (z : ℝ) / M) ^ (n - 1) :=
        pow_le_pow_of_le_one h5 h6 (by omega)
      have h8 : (1 + l / M) ^ (a + z + 1) * P - (1 + l / M) ^ (a + z) * P =
          ((1 + l / M) ^ a * (l / M * P)) * (1 + l / M) ^ z := by rw [pow_succ, pow_add]; ring
      rw [h8]
      have h9 : 0 ≤ ((1 + l / M) ^ a * (l / M * P)) * (1 + l / M) ^ z := by positivity
      calc _ ≤ (1 - (z : ℝ) / M) ^ (n - 1) * (((1 + l / M) ^ a * (l / M * P)) *
            (1 + l / M) ^ z) := by gcongr
        _ = _ := by ring
    have h5 := mul_le_mul_of_nonneg_left (sum_geom_gap hM hn hl0 hl (M + 1 - a) (by omega))
      (by positivity : 0 ≤ (1 + l / M) ^ a * (l / M * P))
    calc _ ≤ (1 + l / M) ^ a * P +
          ((1 + l / M) ^ a * (l / M * P)) * ((M + n - 1) / (n - 1 - l)) := by linarith
      _ = _ := by rw [hkdef]; ring

lemma miss_start (k : Fin n) {y : ℕ} (hyM : y ≤ M) :
    miss M (hopped (full n M) 0 y k) k = (n - 1) * y := by
  have h1 : ∀ l ∈ univ.erase k, (M : ℝ) - (hopped (full n M) 0 y k l).card = y := by
    intro l hl
    have h1 : Icc 1 M \ Ioc 0 y = Ioc y M := by
      ext a; simp only [mem_sdiff, mem_Icc, mem_Ioc]; omega
    have hl := ne_of_mem_erase hl
    simp only [hopped, ne_eq, hl, not_false_eq_true, update_of_ne, full, h1, Nat.card_Ioc]
    rw [Nat.cast_sub hyM]; ring
  have : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by have := k.pos; omega)]; simp
  rw [miss, sum_congr rfl h1, sum_const, card_erase_of_mem (mem_univ k), card_univ,
    Fintype.card_fin, nsmul_eq_mul, this]

theorem slow0 (hM : 0 < M) (hn : 2 ≤ n) {m : ℝ} (hm : m ≤ M) (w : ℕ) :
    cav (full n M) (fun c => val M (hop1 M) (fun y => max (m - y) 0 ^ 2) w c (nxt M c 0)) ≤
      max (m - w * (M / n ^ 2)) 0 ^ 2 + th n M * (n - 1) * (M / n + 1) + w * rh n M := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have ht := th_nonneg (M := M) hn
  have hr := rh_nonneg (M := M) hn
  have hn1 : (0 : ℝ) ≤ n - 1 := by linarith
  set E : ℝ := max (m - w * (M / n ^ 2)) 0 ^ 2 + w * rh n M with hE
  have hE0 : 0 ≤ E := by positivity
  refine (start1 hM (Nat.zero_le M) (F := fun y => E + th n M * (n - 1) * y) ?_ ?_ ?_ ?_).trans ?_
  · intro B k y _ hyM hB hBe
    refine (slow hn hm w hB).trans ?_
    rw [hBe, miss_start k hyM]
    have : max (m - y - w * (M / n ^ 2)) 0 ≤ max (m - w * (M / n ^ 2)) 0 := by
      have : (0 : ℝ) ≤ y := by positivity
      exact max_le_max (by linarith) le_rfl
    have : max (m - y - w * (M / n ^ 2)) 0 ^ 2 ≤ max (m - w * (M / n ^ 2)) 0 ^ 2 := by gcongr
    rw [hE]
    linarith
  · intro y _ _; positivity
  · positivity
  · have h2 : max (m - ((M + 1 : ℕ) : ℝ)) 0 = 0 := max_eq_right (by push_cast; linarith)
    simp only [h2]
    have : 0 ≤ th n M * (n - 1) * ((M + 1 : ℕ) : ℝ) := by positivity
    simpa using add_nonneg hE0 this
  · rw [cav_nxt (full_ne hM) (Nat.zero_le M) (fun y => E + th n M * (n - 1) * y)]
    have h3 : ∑ z ∈ range (M + 1 - 0), gapP (full n M) 0 z *
        ((E + th n M * (n - 1) * ((0 + z + 1 : ℕ) : ℝ)) - (E + th n M * (n - 1) * ((0 + z : ℕ) : ℝ)))
        = th n M * (n - 1) * pw M n := by
      rw [pw, mul_sum, Nat.sub_zero]
      refine sum_congr rfl fun z hz => ?_
      rw [mem_range] at hz
      rw [gapP_full hM 0 (by omega)]
      push_cast; ring
    have h4 : pw M n ≤ M / n + 1 := by
      refine (pw_le hM n).trans ?_
      gcongr
      linarith
    have h5 : th n M * (n - 1) * pw M n ≤ th n M * (n - 1) * (M / n + 1) := by gcongr
    rw [h3]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    linarith

end HD
