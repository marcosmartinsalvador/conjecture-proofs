import conjectures.meir_moser_squares.Potential
import conjectures.meir_moser_squares.Geometry

/-!
The area of the rows is bounded by what they ask for: if every bin of labels is asked for at most `0.992`, the rows
have at most `0.9965` of the area of the squares that remain.
-/

namespace MeirMoser

open Finset

/-- The area of the squares with labels in bin `k`. -/
noncomputable def binArea (k : ℕ) : ℝ := ∑ n ∈ Ico (L k) (L (k + 1)), 1 / (n : ℝ) ^ 2

/-- The area of all the squares from bin `q` on. -/
noncomputable def rest (q : ℕ) : ℝ := Real.pi ^ 2 / 6 - 1 - sqArea (Ico 2 (L q))

theorem binArea_nonneg (k) : 0 ≤ binArea k := sum_nonneg fun _ _ => by positivity

theorem sum_binArea {q K : ℕ} (h : q ≤ K) : ∑ k ∈ Ico q K, binArea k = ∑ n ∈ Ico (L q) (L K), 1 / (n : ℝ) ^ 2 := by
  induction K, h using Nat.le_induction with
  | base => simp
  | succ K h ih => rw [sum_Ico_succ_top h, ih, binArea, sum_Ico_consecutive _ (L_mono h) (L_mono (Nat.le_succ K))]

theorem sum_inv_sq_ge {a c : ℕ} (ha : 1 ≤ a) (h : a ≤ c) : 1 / (a : ℝ) - 1 / c ≤ ∑ n ∈ Ico a c, 1 / (n : ℝ) ^ 2 := by
  induction c, h using Nat.le_induction with
  | base => simp
  | succ c h ih =>
    rw [sum_Ico_succ_top h]
    have hc : (0 : ℝ) < c := by exact_mod_cast ha.trans h
    have : 1 / (c : ℝ) - 1 / (c + 1 : ℕ) ≤ 1 / (c : ℝ) ^ 2 := by
      push_cast
      rw [div_sub_div _ _ hc.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem sum_le_rest {q : ℕ} (hq : 2 ≤ L q) (c : ℕ) : ∑ n ∈ Ico (L q) c, 1 / (n : ℝ) ^ 2 ≤ rest q := by
  have h := hasSum_zeta_two
  have h1 := sum_le_hasSum (range 2 ∪ (Ico 2 (L q) ∪ Ico (L q) c)) (fun n _ => by positivity) h
  have d2 : Disjoint (Ico 2 (L q)) (Ico (L q) c) := Ico_disjoint_Ico_consecutive _ _ _
  have d1 : Disjoint (range 2) (Ico 2 (L q) ∪ Ico (L q) c) := by
    rw [disjoint_left]; intro n h1 h2
    simp only [mem_range, mem_union, mem_Ico] at h1 h2; omega
  rw [sum_union d1, sum_union d2] at h1
  simp only [sum_range_succ, sum_range_zero] at h1
  norm_num at h1
  rw [rest, sqArea]
  simp only [one_div] at h1 ⊢
  linarith

theorem rest_ge {q : ℕ} (hq : 2 ≤ L q) : 1 / (L q : ℝ) ≤ rest q := by
  have h1 : ∀ m : ℕ, 1 / (L q : ℝ) - 1 / ((L q + m : ℕ) : ℝ) ≤ rest q := fun m =>
    (sum_inv_sq_ge (by omega) (by omega)).trans (sum_le_rest hq (L q + m))
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / ε).trans hm
  have h2 := h1 m
  have h3 : 1 / ((L q + m : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ (by push_cast; positivity)]
    rw [div_lt_iff₀ hε] at hm
    push_cast
    have : 0 ≤ (L q : ℝ) := by positivity
    nlinarith
  linarith

/-- The area of one row is at most `1.0045` times the area it asks for. -/
theorem area_row {q K : ℕ} {W H : ℝ} {m : ℕ} (hq4 : 4 ≤ q) (hH : 0 < H) (hj : 32000 ≤ bin H) (hq : q ≤ bin H + 19)
    (hK : 2 * bin H + 40 ≤ K) : W * H ≤ 1.0045 * ∑ k ∈ Ico q K, om q k (W, H, m) * binArea k := by
  set j := bin H with hjd
  have hj' : (32000 : ℝ) ≤ j := by exact_mod_cast hj
  have hHb : H ≤ b j := le_b_bin hH (by omega)
  set l := max H (W - m * H) with hl
  have hl0 : 0 < l := lt_max_of_lt_left hH
  set a := max (j + 4) q with ha
  have ha1 : a ≤ j + 19 := by omega
  have ha2 : j + 4 ≤ a := le_max_left _ _
  have ha3 : q ≤ a := le_max_right _ _
  have hb0 : 0 < b j := b_pos (by omega)
  -- the part from the places
  have p1 : (m : ℝ) * b (j + 20) ^ 2 ≤ ∑ k ∈ Ico q K, load q k H m * binArea k := by
    have hc : 0 < cnt q j := cnt_pos (by omega) (by omega)
    calc (m : ℝ) * b (j + 20) ^ 2 = m / cnt q j * (cnt q j * b (j + 20) ^ 2) := by field_simp
      _ ≤ m / cnt q j * ∑ n ∈ Ico (L a) (L (j + 20)), 1 / (n : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [cnt_eq (by omega), ← Nat.card_Ico, ← nsmul_eq_mul, ← sum_const]
          refine sum_le_sum fun n hn => ?_
          rw [mem_Ico] at hn
          have hn1 : 1 ≤ n := (L_pos (by omega)).trans hn.1
          have := (lt_L (by omega) hn1).1 hn.2
          rw [← one_div_pow]
          exact pow_le_pow_left₀ (b_pos (by omega)).le this.le 2
      _ = ∑ k ∈ Ico a (j + 20), load q k H m * binArea k := by
          rw [← sum_binArea (by omega), mul_sum]
          refine sum_congr rfl fun k hk => ?_
          rw [mem_Ico] at hk
          rw [load, ite_eq_left]
          exact hk
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ha3 (by omega)) fun k _ _ => ?_
          exact mul_nonneg (load_nonneg (by omega)) (binArea_nonneg k)
  have p2 : l * b j ≤ ∑ k ∈ Ico q K, pot k l H * binArea k := by
    have e1 : ∀ k ∈ Ico a K, 2.65 * l * binArea k ≤ pot k l H * binArea k := fun k hk => by
      rw [mem_Ico] at hk
      refine mul_le_mul_of_nonneg_right ?_ (binArea_nonneg k)
      have h1 : b (k - 3) < H := (b_anti (by omega) (by omega : j + 1 ≤ k - 3)).trans_lt (b_bin_lt hH)
      have h2 := (pot_factor (by omega) h1).1
      rw [pot, ite_eq_left h1]
      nlinarith
    have e2 : 1 / (L a : ℝ) - 1 / L K ≤ ∑ k ∈ Ico a K, binArea k := by
      rw [sum_binArea (by omega)]; exact sum_inv_sq_ge (L_pos (by omega)) (L_mono (by omega))
    have e3 : b j ≤ 2.65 * (1 / (L a : ℝ) - 1 / L K) := by
      have h1 : (L a : ℝ) ≤ ((j : ℝ) + 19) ^ 3 / 4096 + 1 := by
        have := L_lt a
        have h3 : ((a : ℕ) : ℝ) ≤ (j : ℝ) + 19 := by exact_mod_cast ha1
        have h4 : (a : ℝ) ^ 3 ≤ ((j : ℝ) + 19) ^ 3 := by gcongr
        linarith
      have h2 : (2 * (j : ℝ)) ^ 3 / 4096 ≤ L K := by
        have := L_ge K
        have h3 : 2 * (j : ℝ) ≤ K := by exact_mod_cast (by omega : 2 * j ≤ K)
        have h4 : (2 * (j : ℝ)) ^ 3 ≤ (K : ℝ) ^ 3 := by gcongr
        linarith
      have h3 : 1 / (L K : ℝ) ≤ 1 / ((2 * (j : ℝ)) ^ 3 / 4096) := by gcongr
      have hLa : (0 : ℝ) < L a := by exact_mod_cast L_pos (by omega)
      have h4 : 1 / (((j : ℝ) + 19) ^ 3 / 4096 + 1) ≤ 1 / (L a : ℝ) := by gcongr
      have h5 : (4096 : ℝ) / j ^ 3 ≤ 2.65 * (1 / (((j : ℝ) + 19) ^ 3 / 4096 + 1) - 1 / ((2 * (j : ℝ)) ^ 3 / 4096)) := by
        have hh : ((j : ℝ) + 19) ^ 3 / 4096 + 1 ≤ 1.1 * (j ^ 3 / 4096) := by nlinarith [sq_nonneg (j : ℝ)]
        have hh2 : 1 / (1.1 * ((j : ℝ) ^ 3 / 4096)) ≤ 1 / (((j : ℝ) + 19) ^ 3 / 4096 + 1) := by gcongr
        have hh3 : 1 / (1.1 * ((j : ℝ) ^ 3 / 4096)) = (1 / 1.1) * (4096 / j ^ 3) := by field_simp
        have hh4 : 1 / ((2 * (j : ℝ)) ^ 3 / 4096) = (1 / 8) * (4096 / j ^ 3) := by field_simp; norm_num
        have hh5 : (0 : ℝ) < 4096 / j ^ 3 := by positivity
        rw [hh3] at hh2; rw [hh4]
        nlinarith
      rw [b]; nlinarith
    calc l * b j ≤ l * (2.65 * ∑ k ∈ Ico a K, binArea k) := by gcongr; linarith
      _ = ∑ k ∈ Ico a K, 2.65 * l * binArea k := by rw [← mul_sum]; ring
      _ ≤ ∑ k ∈ Ico a K, pot k l H * binArea k := sum_le_sum e1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left ha3) fun k hk _ => by
          rw [mem_Ico] at hk
          exact mul_nonneg (pot_nonneg (by omega) hl0.le) (binArea_nonneg k)
  have hr : b j ^ 2 ≤ 1.0045 * b (j + 20) ^ 2 := by
    have h1 : ((j : ℝ) + 20) ^ 3 ≤ 1.002 * j ^ 3 := by nlinarith [sq_nonneg (j : ℝ)]
    have h2 : b j ≤ 1.002 * b (j + 20) := by
      rw [b, b]; push_cast
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc b j ^ 2 ≤ (1.002 * b (j + 20)) ^ 2 := pow_le_pow_left₀ hb0.le h2 2
      _ ≤ _ := by nlinarith [sq_nonneg (b (j + 20))]
  have hW : W ≤ m * H + l := by have := le_max_right H (W - m * H); linarith
  have e : ∑ k ∈ Ico q K, om q k (W, H, m) * binArea k =
      ∑ k ∈ Ico q K, load q k H m * binArea k + ∑ k ∈ Ico q K, pot k l H * binArea k := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [om, add_mul]
  rw [e]
  have h1 : W * H ≤ m * b j ^ 2 + l * b j := by
    calc W * H ≤ (m * H + l) * H := by gcongr
      _ = m * H ^ 2 + l * H := by ring
      _ ≤ _ := by gcongr
  have h2 : (m : ℝ) * b j ^ 2 ≤ 1.0045 * (m * b (j + 20) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ m by positivity); linarith
  have h3 : 0 ≤ l * b j := by positivity
  linarith

/-- The free boxes of the rows. -/
def boxes (R : Multiset Row) : Multiset (ℝ × ℝ) := R.map fun r => (r.1, r.2.1)

@[simp] theorem boxes_add (R R') : boxes (R + R') = boxes R + boxes R' := Multiset.map_add _ _ _

/-- What every row of a state satisfies. -/
def RowOK (q : ℕ) (r : Row) : Prop := 0 < r.2.1 ∧ q ≤ bin r.2.1 + 19 ∧ r.2.2 * r.2.1 ≤ r.1

theorem area_rows {q : ℕ} (hq : 32700 ≤ q) (R : Multiset Row) (hR : ∀ r ∈ R, RowOK q r) (hO : ∀ k, q ≤ k → Om q k R ≤ 0.992) :
    area (boxes R) ≤ 0.9965 * rest q := by
  obtain ⟨K, hK, hKq⟩ : ∃ K, (∀ r ∈ R, 2 * bin r.2.1 + 40 ≤ K) ∧ q ≤ K := by
    refine ⟨(R.map fun r => 2 * bin r.2.1 + 40).sum + q, fun r hr => ?_, by omega⟩
    have := Multiset.single_le_sum (s := R.map fun r => 2 * bin r.2.1 + 40) (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hr)
    omega
  have h1 : area (boxes R) ≤ (R.map fun r => 1.0045 * ∑ k ∈ Ico q K, om q k r * binArea k).sum := by
    rw [area, boxes, Multiset.map_map]
    refine Multiset.sum_map_le_sum_map _ _ fun r hr => ?_
    obtain ⟨a1, a2, -⟩ := hR r hr
    have a4 : 32000 ≤ bin r.2.1 := by omega
    exact area_row (by omega) a1 a4 a2 (hK r hr)
  have h2 : (R.map fun r => 1.0045 * ∑ k ∈ Ico q K, om q k r * binArea k).sum = 1.0045 * ∑ k ∈ Ico q K, Om q k R * binArea k := by
    rw [Multiset.sum_map_mul_left, Multiset.sum_map_sum]
    congr 1
    exact sum_congr rfl fun k _ => by rw [Om, Multiset.sum_map_mul_right]
  have h3 : ∑ k ∈ Ico q K, Om q k R * binArea k ≤ 0.992 * rest q := by
    calc _ ≤ ∑ k ∈ Ico q K, 0.992 * binArea k :=
          sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hO k (mem_Ico.1 hk).1) (binArea_nonneg k)
      _ = 0.992 * ∑ n ∈ Ico (L q) (L K), 1 / (n : ℝ) ^ 2 := by rw [← mul_sum, sum_binArea hKq]
      _ ≤ _ := by
          have hL : 2 ≤ L q := by
            have := L_mono hq; have h : 2 ≤ L 32700 := by norm_num [L]
            omega
          have := sum_le_rest hL (L K)
          linarith
  have h4 : 0 ≤ rest q := by
    have hL : 2 ≤ L q := by
      have := L_mono hq; have h : 2 ≤ L 32700 := by norm_num [L]
      omega
    exact (by positivity : (0 : ℝ) ≤ 1 / L q).trans (rest_ge hL)
  rw [h2] at h1
  linarith

end MeirMoser
