import conjectures.meir_moser_squares.StageRows
import conjectures.meir_moser_squares.Cut

/-!
**One stage.** All the labels of the bins from `q` to `q' - 1` are placed, and the load of the later bins goes up by at most
`stg q q' K`.
-/

namespace MeirMoser

open Finset

/-- The state before the stage that starts with bin `q`: columns of width `v` and heights `Y`, and rows `R`. -/
structure St (q : ℕ) (v : ℝ) (Y : Multiset ℝ) (R : Multiset Row) : Prop where
  v_gt : 75 / (q : ℝ) ^ 2 < v
  v_le : v ≤ 150 / (q : ℝ) ^ 2
  Y_ne : Y ≠ 0
  Y_nonneg : ∀ y ∈ Y, 0 ≤ y
  width : v * Y.card ≤ 1 / 2 ^ 10
  rows : ∀ r ∈ R, RowOK q r
  area_eq : v * Y.sum + area (boxes R) = rest q

/-- The free boxes of a state. -/
def state (v : ℝ) (Y : Multiset ℝ) (R : Multiset Row) : Multiset (ℝ × ℝ) := Y.map (fun y => (v, y)) + boxes R

/-- What one stage adds to the load of bin `K`. -/
noncomputable def stg (q q' K : ℕ) : ℝ :=
  ((K : ℝ) - 4) / 48 * win q q' K + (if K < q' + 15 then 1030000 / (q' : ℝ) ^ 2 else 0) + cutErr q' K + 1 / (q' : ℝ) ^ 2 +
    5.3 * (362 * (1 / (q : ℝ) - 1 / q') + 9.95 / q)

theorem area_map (v : ℝ) (Y : Multiset ℝ) : area (Y.map fun y => (v, y)) = v * Y.sum := by
  rw [area, Multiset.map_map]
  simpa using Multiset.sum_map_mul_left (s := Y) (a := v) (f := fun y => y)

theorem rest_step {q q' : ℕ} (hq : 2 ≤ L q) (h : q ≤ q') : rest q = sqArea (Ico (L q) (L q')) + rest q' := by
  have : sqArea (Ico 2 (L q')) = sqArea (Ico 2 (L q)) + sqArea (Ico (L q) (L q')) := (sum_Ico_consecutive _ hq (L_mono h)).symm
  rw [rest, rest, this]; ring

/-- The long sides of the ends of the strips of one stage. -/
theorem strip_ends {q q' : ℕ} (hq : 2 ^ 15 ≤ q) (hqq : q ≤ q') (hq2 : 25 * q' ≤ 26 * q + 24) {v : ℝ} (h1 : 75 / (q : ℝ) ^ 2 < v) (h2 : v ≤ 150 / (q : ℝ) ^ 2) :
    b (q - 19) < v ∧ (#(Ico (q - 19) (q' - 4)) : ℝ) * (v + b (q - 19)) + b (q - 19) / (v - b (q - 19)) * ∑ n ∈ Ico (L q) (L q'), 1 / (n : ℝ) ≤ 9.95 / q := by
  have hQ : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < q := by linarith
  have hqq' : (q : ℝ) ≤ q' := by exact_mod_cast hqq
  have hq2' : 25 * (q' : ℝ) ≤ 26 * q + 24 := by exact_mod_cast hq2
  set β := b (q - 19) with hβ
  have hβ0 : 0 < β := b_pos (by omega)
  have hβ1 : β ≤ 4104 / (q : ℝ) ^ 3 := by
    rw [hβ, b, Nat.cast_sub (by omega)]; push_cast
    have : (0 : ℝ) < q - 19 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hQ0 2]
  -- everything in units of `1/q`
  obtain ⟨w, hw⟩ : ∃ w : ℝ, v = w * 75 / (q : ℝ) ^ 2 := ⟨v * q ^ 2 / 75, by field_simp⟩
  have hw1 : 1 < w := by
    rw [hw, div_lt_div_iff_of_pos_right (by positivity)] at h1; linarith
  have hw2 : w ≤ 2 := by
    rw [hw, div_le_div_iff_of_pos_right (by positivity)] at h2; linarith
  have c1 : (#(Ico (q - 19) (q' - 4)) : ℝ) ≤ q / 25 + 16 := by
    rw [Nat.card_Ico, show q' - 4 - (q - 19) = q' + 15 - q by omega, Nat.cast_sub (by omega)]
    push_cast; linarith
  have c2 : ∑ n ∈ Ico (L q) (L q'), 1 / (n : ℝ) ≤ 0.125 := by
    have e1 : ∑ n ∈ Ico (L q) (L q'), 1 / (n : ℝ) ≤ ∑ n ∈ Ico (L q) (L q'), b q := sum_le_sum fun n hn => by
      have a1 : 1 ≤ n := (L_pos (by omega)).trans (mem_Ico.1 hn).1
      exact (L_le (by omega) a1).1 (mem_Ico.1 hn).1
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at e1
    refine e1.trans ((mul_le_mul_of_nonneg_right (card_labels hqq).2 (b_pos (by omega)).le).trans ?_)
    have e2 : (q' : ℝ) ≤ 1.04003 * q := by linarith
    have e3 : (q' : ℝ) ^ 3 ≤ (1.04003 * q) ^ 3 := by gcongr
    rw [b, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hQ0 2]
  have c3 : v - β ≥ (w * 75 - 0.1253) / (q : ℝ) ^ 2 := by
    have : 4104 / (q : ℝ) ^ 3 ≤ 0.1253 / (q : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hQ0 2]
    rw [hw, sub_div]; linarith
  have c4 : 0 < (w * 75 - 0.1253) / (q : ℝ) ^ 2 := div_pos (by linarith) (by positivity)
  have hvb : 0 < v - β := lt_of_lt_of_le c4 c3
  refine ⟨by linarith, ?_⟩
  have d1 : β / (v - β) * ∑ n ∈ Ico (L q) (L q'), 1 / (n : ℝ) ≤ 513 / (w * 75 - 0.1253) / q := by
    have : β / (v - β) ≤ 4104 / (q : ℝ) ^ 3 / ((w * 75 - 0.1253) / (q : ℝ) ^ 2) := by gcongr
    calc _ ≤ 4104 / (q : ℝ) ^ 3 / ((w * 75 - 0.1253) / (q : ℝ) ^ 2) * 0.125 :=
          mul_le_mul this c2 (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by
          have : w * 75 - 0.1253 ≠ 0 := by linarith
          field_simp; norm_num
  have d2 : 513 / (w * 75 - 0.1253) ≤ 10.29 - 3.43 * w := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have d3 : (#(Ico (q - 19) (q' - 4)) : ℝ) * (v + β) ≤ (3.04 * w + 0.01) / q := by
    have e1 : v + β ≤ (w * 75 + 0.1253) / (q : ℝ) ^ 2 := by
      have : 4104 / (q : ℝ) ^ 3 ≤ 0.1253 / (q : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hQ0 2]
      rw [hw, add_div]; linarith
    calc _ ≤ ((q : ℝ) / 25 + 16) * ((w * 75 + 0.1253) / (q : ℝ) ^ 2) := mul_le_mul c1 e1 (by linarith) (by positivity)
      _ ≤ _ := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hQ0]
          have : ((q : ℝ) / 25 + 16) * (w * 75 + 0.1253) ≤ (3.04 * w + 0.01) * q := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right this hQ0.le]
  have d4 : 513 / (w * 75 - 0.1253) / q ≤ (10.29 - 3.43 * w) / q := by gcongr
  have d5 : (3.04 * w + 0.01) / q + (10.29 - 3.43 * w) / q ≤ 9.95 / q := by
    rw [← add_div]; gcongr; linarith
  linarith

/-- Halve the columns when they have become too wide. -/
theorem halve_if {q q' : ℕ} (hq : 0 < q) (h26 : 25 * q' ≤ 26 * q + 24) (hq15 : 2 ^ 15 ≤ q) (hqq : q ≤ q') {v : ℝ} (h1 : 75 / (q : ℝ) ^ 2 < v)
    (h2 : v ≤ 150 / (q : ℝ) ^ 2) (Y : Multiset ℝ) (hY : Y ≠ 0) (hY0 : ∀ y ∈ Y, 0 ≤ y) :
    ∃ (v' : ℝ) (Y' : Multiset ℝ), 75 / (q' : ℝ) ^ 2 < v' ∧ v' ≤ 150 / (q' : ℝ) ^ 2 ∧ Y' ≠ 0 ∧ (∀ y ∈ Y', 0 ≤ y) ∧ v' * Y'.card = v * Y.card ∧
      v' * Y'.sum = v * Y.sum ∧ FMove (Y.map fun y => (v, y)) ∅ (Y'.map fun y => (v', y)) := by
  have hQ : (32768 : ℝ) ≤ q := by exact_mod_cast hq15
  have hqq' : (q : ℝ) ≤ q' := by exact_mod_cast hqq
  have hq2' : 25 * (q' : ℝ) ≤ 26 * q + 24 := by exact_mod_cast h26
  have hQ0 : (0 : ℝ) < q := by linarith
  have hQ0' : (0 : ℝ) < q' := by linarith
  by_cases h : v ≤ 150 / (q' : ℝ) ^ 2
  · refine ⟨v, Y, lt_of_le_of_lt ?_ h1, h, hY, hY0, rfl, rfl, FMove.refl _⟩
    gcongr
  · push Not at h
    have hv0 : 0 < v := lt_trans (by positivity) h
    refine ⟨v / 2, Y + Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : 150 / (q' : ℝ) ^ 2 = 2 * (75 / (q' : ℝ) ^ 2) := by ring
      linarith
    · have h3 : 150 / (q : ℝ) ^ 2 ≤ 2 * (150 / (q' : ℝ) ^ 2) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have : (q' : ℝ) ≤ 1.05 * q := by linarith
        have : (q' : ℝ) ^ 2 ≤ (1.05 * q) ^ 2 := by gcongr
        nlinarith [pow_pos hQ0 2]
      linarith
    · intro hc; exact hY (by simpa using hc)
    · intro y hy
      rcases Multiset.mem_add.1 hy with h | h <;> exact hY0 y h
    · rw [Multiset.card_add]; push_cast; ring
    · rw [Multiset.sum_add]; ring
    · have := FMove.halve (v := v / 2) (by positivity) Y
      rwa [mul_div_cancel₀ v (by norm_num : (2 : ℝ) ≠ 0)] at this

/-- **One stage.** -/
theorem stage {q q' : ℕ} (hq : 2 ^ 15 ≤ q) (hqq : q < q') (hq2 : 25 * q' ≤ 26 * q + 24) {v : ℝ} {Y : Multiset ℝ} {R : Multiset Row}
    (hS : St q v Y R) (hO : ∀ K, q ≤ K → K < q' → Om q K R ≤ 0.992) (hB : ∀ K, q' ≤ K → Om q K R + stg q q' K ≤ 0.992) :
    ∃ (v' : ℝ) (Y' : Multiset ℝ) (R' : Multiset Row), St q' v' Y' R' ∧ FMove (state v Y R) (Ico (L q) (L q')) (state v' Y' R') ∧
      ∀ K, q' ≤ K → Om q' K R' ≤ Om q K R + stg q q' K := by
  classical
  have hL2 : 2 ≤ L q := by
    have := L_mono hq; rw [L_start] at this; omega
  have hQ : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hqq' : (q : ℝ) ≤ q' := by exact_mod_cast hqq.le
  have hq2' : 25 * (q' : ℝ) ≤ 26 * q + 24 := by exact_mod_cast hq2
  have hv0 : 0 < v := lt_trans (by positivity) hS.v_gt
  set R1 := R.filter fun r : Row => bin r.2.1 + 4 < q' with hR1
  set R2 := R.filter fun r : Row => ¬ bin r.2.1 + 4 < q' with hR2
  have hR12 : R1 + R2 = R := Multiset.filter_add_not _ _
  let r : R1.ToType → Row := fun x => (x : Row)
  have hrR : ∀ x, r x ∈ R1 := fun x => Multiset.coe_mem
  have hRr : R1 = univ.val.map r := (Multiset.map_univ_coe R1).symm
  have hr1 : ∀ x, RowOK q (r x) := fun x => hS.rows _ (Multiset.mem_filter.1 (hrR x)).1
  have hr2 : ∀ x, bin (r x).2.1 + 4 < q' := fun x => (Multiset.mem_filter.1 (hrR x)).2
  have hOm1 : ∀ K, Om q K R1 = ∑ x, om q K (r x) := fun K => by
    conv_lhs => rw [hRr]
    rw [Om, Multiset.map_map]; rfl
  have homnn : ∀ K, 4 ≤ K → ∀ r ∈ R, 0 ≤ load q K r.2.1 r.2.2 ∧ load q K r.2.1 r.2.2 ≤ om q K r := fun K hK r hr => by
    obtain ⟨a1, a2, -⟩ := hS.rows r hr
    have h1 := load_nonneg (q := q) (k := K) (H := r.2.1) (m := r.2.2) (by omega)
    refine ⟨h1, ?_⟩
    rw [om]
    have := pot_nonneg (s := r.2.1) hK (a1.le.trans (le_max_left _ (r.1 - r.2.2 * r.2.1)))
    linarith
  obtain ⟨D, κ, R', E, d1, d2, d3, d4, d5, d6⟩ := rows_family hq hqq hq2 (fun x => (r x).1) (fun x => (r x).2.1) (fun x => (r x).2.2)
    (fun x => (hr1 x).1) (fun x => (hr1 x).2.1) hr2 (fun x => (hr1 x).2.2) (fun k k1 k2 => by
      have h1 : ∑ x, load q k (r x).2.1 (r x).2.2 ≤ Om q k R1 := by
        rw [hOm1]; exact sum_le_sum fun x _ => (homnn k (by omega) _ (Multiset.mem_filter.1 (hrR x)).1).2
      have h2 : 0 ≤ Om q k R2 := Multiset.sum_nonneg fun y hy => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
        obtain ⟨a1, a2⟩ := homnn k (by omega) r (Multiset.mem_filter.1 hr).1
        linarith
      have h3 := hO k k1 k2
      rw [← hR12, Om_add] at h3
      linarith)
  obtain ⟨hβv, hends⟩ := strip_ends hq hqq.le hq2 hS.v_gt hS.v_le
  have hβ0 : 0 < b (q - 19) := b_pos (by omega)
  obtain ⟨c, Es, s1, s2, s3⟩ := fill_strips (v := v) (β := b (q - 19)) (Ico (q - 19) (q' - 4))
    (fun e he => by obtain ⟨h1, h2⟩ := mem_Ico.1 he; exact ⟨by omega, b_anti (by omega) h1⟩) hβ0.le hβv D κ d2
  have hε : (0 : ℝ) < 1 / (q' : ℝ) ^ 2 := by
    have : (0 : ℝ) < q' := by linarith
    positivity
  -- cut the ends
  have hcutb : ∀ s : ℝ, s ≤ b (q - 19) → 22 / 25 * s ≤ b (q' - 4) := fun s hs => by
    have : 22 / 25 * b (q - 19) ≤ b (q' - 4) := by
      rw [b, b, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (q : ℝ) - 19 := ⟨_, rfl⟩
      have h1 : 0 < (q' : ℝ) - 4 := by linarith
      have h2 : 0 < y := by linarith
      have h3 : (q' : ℝ) - 4 ≤ 1.0406 * y := by linarith
      have h4 : ((q' : ℝ) - 4) ^ 3 ≤ (1.0406 * y) ^ 3 := pow_le_pow_left₀ h1.le h3 3
      rw [← hy, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos h2 3]
    linarith
  obtain ⟨Rc, u1, u2, u3⟩ := cut_ends (q := q') (by omega) (E + Es) (fun e he => by
    rcases Multiset.mem_add.1 he with h | h
    · obtain ⟨a1, a2, a3⟩ := d5 e h; exact ⟨a1, a2, hcutb _ a3⟩
    · obtain ⟨a1, a2, a3⟩ := s2 e h; exact ⟨a1, a2, hcutb _ a3⟩) (ε := 1 / (q' : ℝ) ^ 2) hε
  set Rd := D.val.map (fun n : ℕ => whole (1 / n) (b (κ n) - 1 / n)) with hRd
  have hbRd : boxes Rd = D.val.map fun n : ℕ => (1 / (n : ℝ), b (κ n) - 1 / n) := by simp only [boxes, hRd, Multiset.map_map]; rfl
  set Rn := R2 + (R' + Rd) + Rc with hRn
  -- the load
  have hload : ∀ K, q' ≤ K → Om q' K Rn ≤ Om q K R + stg q q' K := fun K hK => by
    have a1 := d6 K hK
    have a2 : Om q' K Rc ≤ pots K E + pots K Es + cutErr q' K + 1 / (q' : ℝ) ^ 2 := by
      have := u3 K hK
      rw [← pots_add]; exact this
    have a3 : pots K Es ≤ 5.3 * (9.95 / q) := by
      have h1 : pots K Es ≤ (Es.map fun e => 5.3 * e.1).sum :=
        Multiset.sum_map_le_sum_map _ _ fun e he => pot_le (by omega) ((s2 e he).1.trans (s2 e he).2.1)
      rw [Multiset.sum_map_mul_left] at h1
      have h2 : ∑ n ∈ D, 1 / (n : ℝ) ≤ ∑ n ∈ Ico (L q) (L q'), 1 / (n : ℝ) := sum_le_sum_of_subset_of_nonneg d1 fun _ _ _ => by positivity
      have h3 : b (q - 19) / (v - b (q - 19)) * ∑ n ∈ D, 1 / (n : ℝ) ≤ b (q - 19) / (v - b (q - 19)) * ∑ n ∈ Ico (L q) (L q'), 1 / (n : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hβ0.le (by linarith))
      have h4 : (Es.map Prod.fst).sum ≤ 9.95 / q := by linarith
      have h5 : (Es.map fun e => e.1).sum = (Es.map Prod.fst).sum := rfl
      rw [h5] at h1
      linarith
    have a4 : Om q' K R2 = Om q K R2 := by
      rw [Om, Om]
      refine congrArg _ (Multiset.map_congr rfl fun r hr => ?_)
      exact om_shift hqq.le (not_lt.1 (Multiset.mem_filter.1 hr).2)
    have a5 := gmx_sum hq hqq.le
    have a6 : Om q K R = ∑ x, om q K ((r x).1, (r x).2.1, (r x).2.2) + Om q K R2 := by
      conv_lhs => rw [← hR12, Om_add, hOm1]
    rw [hRn, Om_add, Om_add, a4, a6, stg]
    linarith
  have hrows : ∀ r ∈ Rn, RowOK q' r := fun r hr => by
    rcases Multiset.mem_add.1 hr with hr | hr
    · rcases Multiset.mem_add.1 hr with hr | hr
      · obtain ⟨h1, h2⟩ := Multiset.mem_filter.1 hr
        obtain ⟨a1, a2, a3⟩ := hS.rows r h1
        exact ⟨a1, by omega, a3⟩
      · exact d4 r hr
    · exact u2 r hr
  -- the moves
  set hs : Multiset ℝ := ∑ e ∈ Ico (q - 19) (q' - 4), Multiset.replicate (c e) (b e) with hhs
  have hstrips : ∑ e ∈ Ico (q - 19) (q' - 4), Multiset.replicate (c e) (v, b e) = hs.map fun h => (v, h) := by
    have : ∀ S : Multiset ℝ, S.map (fun h => (v, h)) = Multiset.mapAddMonoidHom (fun h : ℝ => (v, h)) S := fun S => rfl
    rw [this, hhs, map_sum]
    exact sum_congr rfl fun e _ => by simp
  have hbR1 : ∑ x, {((r x).1, (r x).2.1)} = boxes R1 := by
    conv_rhs => rw [hRr]
    rw [boxes, Multiset.map_map, map_eq_sum]; rfl
  rw [hbR1] at d3
  rw [hstrips, ← hbRd] at s1
  have hun : Ico (L q) (L q') \ D ∪ D = Ico (L q) (L q') := sdiff_union_of_subset d1
  have m1 : FMove (boxes R1 + hs.map fun h => (v, h)) (Ico (L q) (L q')) (boxes (R' + Rd) + boxes Rc) := by
    have k1 := d3.add s1 sdiff_disjoint
    rw [hun] at k1
    have k2 := u1.frame (boxes (R' + Rd))
    refine (show FMove _ _ _ from ?_)
    have k3 := k1.trans_empty (V := boxes (R' + Rd) + boxes Rc) (by
      convert k2 using 1
      · rw [boxes_add]; ac_rfl
      · rw [add_comm])
    exact k3
  have hrest := rest_step hL2 hqq.le
  have hL2' : 2 ≤ L q' := hL2.trans (L_mono hqq.le)
  have harea := area_rows (q := q') (by omega) Rn hrows fun K hK => (hload K hK).trans (hB K hK)
  have hsum : v * (Y.sum - hs.sum) = rest q' - area (boxes Rn) := by
    have h1 := m1.move.1
    have h2 := hS.area_eq
    rw [area_add, area_map, area_add] at h1
    rw [← hR12, boxes_add, area_add] at h2
    rw [hRn, boxes_add, boxes_add, area_add, area_add, mul_sub]
    linarith
  have hcol : hs.sum + Y.card * b (q - 19) ≤ Y.sum := by
    have h1 := rest_ge hL2'
    have h2 : b (q - 19) / 2 ^ 10 ≤ 0.0035 * (1 / (L q' : ℝ)) := by
      have h3 : (L q' : ℝ) ≤ (q' : ℝ) ^ 3 / 4096 + 1 := (L_lt q').le
      have h4 : (0 : ℝ) < L q' := by exact_mod_cast (by omega : 0 < L q')
      have h5 : (q' : ℝ) ≤ 1.041 * q := by linarith
      have h6 : (q' : ℝ) ^ 3 ≤ (1.041 * q) ^ 3 := by gcongr
      rw [b, Nat.cast_sub (by omega)]; push_cast
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (q : ℝ) - 19 := ⟨_, rfl⟩
      have hy0 : 0 < y := by linarith
      have h7 : (q : ℝ) ≤ 1.001 * y := by linarith
      have h8 : (1.041 * (q : ℝ)) ^ 3 ≤ (1.041 * (1.001 * y)) ^ 3 := by gcongr
      have h9 : (L q' : ℝ) ≤ 1.15 * y ^ 3 / 4096 := by
        have : (1 : ℝ) ≤ 0.001 * y ^ 3 / 4096 := by nlinarith [pow_pos hy0 2, mul_pos hy0 hy0]
        nlinarith [pow_pos hy0 3]
      rw [← hy, div_div, mul_one_div, div_le_div_iff₀ (by positivity) h4]
      nlinarith
    have h3 : v * (Y.card * b (q - 19)) ≤ b (q - 19) / 2 ^ 10 := by
      have := mul_le_mul_of_nonneg_right hS.width hβ0.le
      calc _ = v * Y.card * b (q - 19) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have h4 : v * (Y.card * b (q - 19)) ≤ v * (Y.sum - hs.sum) := by rw [hsum]; linarith
    have := le_of_mul_le_mul_left h4 hv0
    linarith
  obtain ⟨Y2, y1, y2, y3, y4⟩ := FMove.columns (v := v) (t := b (q - 19)) hs (fun h hh => by
    obtain ⟨e, he, h1⟩ := Multiset.mem_sum.1 hh
    rw [Multiset.eq_of_mem_replicate h1]
    obtain ⟨h2, h3⟩ := mem_Ico.1 he
    exact ⟨(b_pos (by omega)).le, b_anti (by omega) h2⟩) Y hS.Y_nonneg hS.Y_ne hcol
  have hY2 : Y2 ≠ 0 := fun hc => by
    rw [hc, Multiset.card_zero] at y1
    exact hS.Y_ne (Multiset.card_eq_zero.1 y1.symm)
  obtain ⟨v', Y3, z1, z2, z3, z4, z5, z6, z7⟩ := halve_if (by omega) hq2 hq hqq.le hS.v_gt hS.v_le Y2 hY2 y2
  refine ⟨v', Y3, Rn, ⟨z1, z2, z3, z4, by rw [z5, y1]; exact hS.width, hrows, by rw [z6, y3, hsum]; ring⟩, ?_, hload⟩
  have t1 := y4.frame (boxes R)
  have t2 := m1.frame (Y2.map (fun y => (v, y)) + boxes R2)
  have t3 := z7.frame (boxes Rn)
  have t4 := t1.empty_trans (T := Y2.map (fun y => (v, y)) + hs.map (fun h => (v, h)) + boxes R) (V := Y2.map (fun y => (v, y)) + boxes Rn) (by
    convert t2 using 1
    · rw [← hR12, boxes_add]; ac_rfl
    · rw [hRn, boxes_add, boxes_add]; ac_rfl)
  have t5 := t4.trans_empty t3
  rw [hun] at t5
  exact t5

end MeirMoser
