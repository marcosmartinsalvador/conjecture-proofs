import conjectures.polyomino_upper_procedure.Cut
import conjectures.polyomino_upper_procedure.Rows

/-! At `1 / θ` the closed twigs have infinite weight. -/

namespace KlarnerRivest
open Filter Topology
open scoped ENNReal

theorem ClF_disj {j k : ℕ} (h : j ≠ k) : Disjoint (ClF j) (ClF k) := by
  rw [Finset.disjoint_left]
  intro X h1 h2
  rw [mem_ClF] at h1 h2
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show j + 1 ≤ k from h); omega
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show k + 1 ≤ j from h); omega

theorem V_cont (k : ℕ) : Continuous (V k) :=
  (ENNReal.continuous_const_mul (by finiteness)).comp
    (continuous_finsetSum _ fun X _ => ENNReal.continuous_pow _)

theorem V_mono (k : ℕ) {y z : ℝ≥0∞} (h : y ≤ z) : V k y ≤ V k z :=
  mul_le_mul_right (Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ zero_le h _) _

theorem V_zero (k : ℕ) : V k 0 = 0 := by
  have : Sg k 0 = 0 := Finset.sum_eq_zero fun X hX =>
    zero_pow (Finset.card_pos.2 (mem_ClF.1 hX).1.nonempty).ne'
  rw [V, this, mul_zero]

/-- The size that is reached again and again. -/
noncomputable def ep : ℝ≥0∞ := 10240⁻¹

theorem ep_small : 1024 * (ep + ep + ep) ^ 2 < ep := by
  have : ep = ENNReal.ofReal (1 / 10240) := by
    rw [ep, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [this, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_pow (by norm_num), show (1024 : ℝ≥0∞) = ENNReal.ofReal 1024 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-- If two neighbours are small at `z`, all later ones are. -/
theorem small {j : ℕ} {z : ℝ≥0∞} (h0 : V j z < ep) (h1 : V (j + 1) z < ep) :
    ∀ n, V (j + n) z < ep ∧ V (j + n + 1) z < ep := by
  intro n
  induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc (zero_le : 0 ≤ z)
      (V_cont (j + n + 2)).continuousOn ⟨by rw [V_zero]; exact zero_le, hc⟩
    have h2 := V_le (j + n) y
    rw [e] at h2
    have h3 : 1024 * (V (j + n) y + V (j + n + 1) y + ep) ^ 2 ≤ 1024 * (ep + ep + ep) ^ 2 :=
      mul_le_mul_right (pow_le_pow_left₀ zero_le (add_le_add (add_le_add
        ((V_mono _ hy.2).trans ih.1.le) ((V_mono _ hy.2).trans ih.2.le)) le_rfl) 2) _
    exact absurd ((h2.trans h3).trans_lt ep_small) (lt_irrefl _)

theorem card_le {X : Finset Cell} (h : Placed X) : X.card ≤ (2 * D X + 1) ^ 2 := by
  have : X ⊆ Finset.Icc (-(D X : ℤ)) (D X) ×ˢ Finset.Icc (-(D X : ℤ)) (D X) := by
    intro c hc
    have h := ds_le hc h.2.1
    simp only [ds, sub_zero] at h
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have h2 := Finset.card_le_card this
  rw [Finset.card_product, Int.card_Icc] at h2
  have : ((D X : ℤ) + 1 - -(D X : ℤ)).toNat = 2 * D X + 1 := by omega
  rw [this] at h2; rw [sq]; exact h2

/-- Then the number of polyominoes grows more slowly than `(1 / z) ^ n`. -/
theorem t_small {j : ℕ} {z : ℝ≥0∞} (h0 : V j z < ep) (h1 : V (j + 1) z < ep) {n : ℕ}
    (hn : (2 * 2 ^ j + 1) ^ 2 < n) : ((t n : ℕ∞) : ℝ≥0∞) * z ^ n < 1 := by
  classical
  have hfin : {X : Finset Cell | Placed X ∧ X.card = n}.Finite := by
    rw [← Set.encard_ne_top_iff]
    exact ((t_le n).trans_lt (by exact_mod_cast ENat.coe_lt_top (5 ^ n))).ne
  set T := hfin.toFinset with hT
  let M := T.sup D
  have hs : ∀ k, j ≤ k → V k z < ep := fun k hk => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; exact (small h0 h1 n).1
  have hsub : T ⊆ (Finset.Ico j (M + 1)).biUnion ClF := by
    intro X hX
    have hX' : Placed X ∧ X.card = n := by simpa [hT] using hX
    have hD : D X ≤ M := Finset.le_sup hX
    have hD1 : 2 ^ j ≤ D X := by
      by_contra hc
      have := card_le hX'.1
      have : (2 * D X + 1) ^ 2 ≤ (2 * 2 ^ j + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hD0 : D X ≠ 0 := by have := Nat.two_pow_pos j; omega
    refine Finset.mem_biUnion.2 ⟨Nat.log 2 (D X), Finset.mem_Ico.2 ⟨?_, ?_⟩, mem_ClF.2 ⟨hX'.1, ?_, ?_⟩⟩
    · exact Nat.le_log_of_pow_le (by norm_num) hD1
    · have := Nat.log_le_self 2 (D X); omega
    · exact Nat.pow_log_le_self 2 hD0
    · exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : ((t n : ℕ∞) : ℝ≥0∞) * z ^ n = ∑ X ∈ T, z ^ X.card := by
    rw [t, hfin.encard_eq_coe_toFinset_card, Finset.sum_congr rfl (g := fun _ => z ^ n) fun X hX => by
      rw [show X.card = n from (hfin.mem_toFinset.1 hX).2], Finset.sum_const, nsmul_eq_mul]
    rfl
  have h3 : ∀ k ∈ Finset.Ico j (M + 1), Sg k z ≤ (2⁻¹) ^ k * ep := by
    intro k hk
    have h := (hs k (Finset.mem_Ico.1 hk).1).le
    calc Sg k z = (2⁻¹) ^ k * (2 ^ k * Sg k z) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, one_mul]
      _ ≤ _ := mul_le_mul_right h _
  calc _ = ∑ X ∈ T, z ^ X.card := h2
    _ ≤ ∑ X ∈ (Finset.Ico j (M + 1)).biUnion ClF, z ^ X.card := Finset.sum_le_sum_of_subset hsub
    _ = ∑ k ∈ Finset.Ico j (M + 1), Sg k z := Finset.sum_biUnion fun a _ b _ h => ClF_disj h
    _ ≤ ∑ k ∈ Finset.Ico j (M + 1), (2⁻¹) ^ k * ep := Finset.sum_le_sum h3
    _ = (∑ k ∈ Finset.Ico j (M + 1), (2⁻¹) ^ k) * ep := by rw [Finset.sum_mul]
    _ ≤ (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) * ep := mul_le_mul_left (ENNReal.sum_le_tsum _) _
    _ = 2 * ep := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    _ < 1 := by
        rw [ep, ← div_eq_mul_inv, ENNReal.div_lt_iff (by simp) (by simp)]; norm_num

/-- At `1 / θ` one of two neighbours is never small. -/
theorem not_small (h1 : θ⁻¹ ≤ 1) (j : ℕ) : ep ≤ V j θ⁻¹ ∨ ep ≤ V (j + 1) θ⁻¹ := by
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  have ht : θ⁻¹ ≠ ⊤ := (h1.trans_lt ENNReal.one_lt_top).ne
  have ev : ∀ᶠ z in 𝓝[>] θ⁻¹, V j z < ep ∧ V (j + 1) z < ep :=
    (((V_cont j).tendsto _).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hc.1)).and
      (((V_cont (j + 1)).tendsto _).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hc.2))
  haveI : (𝓝[>] θ⁻¹).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, ht.lt_top⟩
  obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := (ev.and self_mem_nhdsWithin).exists
  have hz : z⁻¹ < θ := by rw [ENNReal.inv_lt_iff_inv_lt]; exact hz
  have fr := frequently_lt_of_lt_limsup (by isBoundedDefault) hz
  obtain ⟨n, hn, h⟩ := (frequently_atTop.1 fr) ((2 * 2 ^ j + 1) ^ 2 + 1)
  have h2 := t_small hz1 hz2 (n := n) (by omega)
  have h3 := pow_le_pow_left₀ zero_le h.le n
  rw [one_div, ENNReal.rpow_inv_natCast_pow (by omega)] at h3
  have hz0 : z ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz
  rcases eq_or_ne z ⊤ with hzt | hzt
  · have : (1 : ℝ≥0∞) ≤ (t n : ℕ∞) * z ^ n := by
      have hn0 : ((t n : ℕ∞) : ℝ≥0∞) ≠ 0 := by
        intro h0
        rw [h0, ENNReal.zero_rpow_of_pos (by have : 0 < n := by omega
                                             positivity)] at h
        exact not_lt_bot h
      rw [hzt, ENNReal.top_pow (by omega), ENNReal.mul_top hn0]; exact le_top
    exact absurd h2 (not_lt.2 this)
  · have : (1 : ℝ≥0∞) ≤ (t n : ℕ∞) * z ^ n := by
      calc (1 : ℝ≥0∞) = z⁻¹ ^ n * z ^ n := by rw [← mul_pow, ENNReal.inv_mul_cancel hz0 hzt, one_pow]
        _ ≤ _ := mul_le_mul_left h3 _
    exact absurd h2 (not_lt.2 this)

theorem V_sum (h1 : θ⁻¹ ≤ 1) (m : ℕ) : (m : ℝ≥0∞) * ep ≤ ∑ k ∈ Finset.range (2 * m), V k θ⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    push_cast; rw [add_mul, one_mul]
    refine add_le_add ih ?_
    rcases not_small h1 (2 * m) with h | h
    · exact h.trans le_self_add
    · exact h.trans le_add_self

theorem unbounded (h1 : θ⁻¹ ≤ 1) (B : ℝ≥0∞) (hB : B ≠ ⊤) : ∃ N, B ≤ G N θ⁻¹ := by
  classical
  set y := θ⁻¹ with hy
  have hy0 : y ≠ 0 := ENNReal.inv_ne_zero.2 theta_ne_top
  have hep : ep ≠ 0 := ENNReal.inv_ne_zero.2 (by simp)
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt (mul_ne_zero hep (pow_ne_zero 2 hy0))
    (ENNReal.mul_ne_top (show (4 : ℝ≥0∞) ≠ ⊤ by simp) hB)
  let P := (Finset.range (2 * m)).biUnion ClF
  have hP : ∀ X ∈ P, Placed X := fun X hX => by
    obtain ⟨k, -, h⟩ := Finset.mem_biUnion.1 hX; exact (mem_ClF.1 h).1
  refine ⟨P.sup fun X => X.card + 2, ?_⟩
  have h2 := size_le P hP (N := P.sup fun X => X.card + 2) (fun X hX => Finset.le_sup (f := fun X => X.card + 2) hX) y
  have h3 : (∑ k ∈ Finset.range (2 * m), V k y) * y ^ 2 ≤ ∑ X ∈ P, (D X : ℝ≥0∞) * y ^ (X.card + 2) := by
    rw [Finset.sum_biUnion fun a _ b _ h => ClF_disj h, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [V, Sg, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun X hX => ?_
    rw [pow_add, ← mul_assoc]
    refine mul_le_mul_left (mul_le_mul_left ?_ _) _
    exact_mod_cast (mem_ClF.1 hX).2.1
  have h4 : 4 * B ≤ 4 * G (P.sup fun X => X.card + 2) y :=
    calc 4 * B ≤ m * (ep * y ^ 2) := hm.le
      _ = m * ep * y ^ 2 := by ring
      _ ≤ _ := mul_le_mul_left (V_sum h1 m) _
      _ ≤ _ := h3
      _ ≤ _ := h2
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h4

end KlarnerRivest
