import conjectures.meir_moser_squares.Round
import conjectures.meir_moser_squares.Fills
import conjectures.meir_moser_squares.Area
import conjectures.meir_moser_squares.Theta

/-!
One stage, the rows: small facts about the new gaps, and the change of the load of one old row.
-/

namespace MeirMoser

open Finset

/-- A bound for the height of the gap next to the label `n`. -/
noncomputable def gmx (n : ℕ) : ℝ := 245760 / ((bin (1 / (n : ℝ)) : ℝ) - 19) ^ 4

theorem gmx_sum {q q' : ℕ} (hq : 2 ^ 15 ≤ q) (hqq : q ≤ q') :
    ∑ n ∈ Ico (L q) (L q'), gmx n ≤ 181 * (1 / (q : ℝ) - 1 / q') := by
  rw [sum_bins hqq]
  have h1 : ∀ k ∈ Ico q q', ∑ n ∈ Ico (L k) (L (k + 1)), gmx n ≤ 181 * (1 / (k : ℝ) - 1 / (k + 1 : ℕ)) := fun k hk => by
    obtain ⟨k1, -⟩ := mem_Ico.1 hk
    have hk' : (32768 : ℝ) ≤ k := by exact_mod_cast hq.trans k1
    have e : ∀ n ∈ Ico (L k) (L (k + 1)), gmx n = 245760 / ((k : ℝ) - 19) ^ 4 := fun n hn => by
      obtain ⟨a1, a2⟩ := mem_Ico.1 hn
      rw [gmx, bin_label (by omega) a1 a2]
    rw [sum_congr rfl e, sum_const, Nat.card_Ico, nsmul_eq_mul]
    have h2 := (card_labels (Nat.le_succ k)).2
    push_cast at h2
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (k : ℝ) - 19 := ⟨_, rfl⟩
    have hy0 : 32000 ≤ y := by linarith
    have hy1 : 0 < y := by linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have h3 : 1 / (k : ℝ) - 1 / (k + 1 : ℕ) = 1 / (k * (k + 1)) := by push_cast; field_simp; ring
    rw [h3, ← hy]
    have h4 : (((k : ℝ) + 1) ^ 3 - k ^ 3) / 4096 + 1 ≤ 181 / 245760 * (y ^ 4 / (k * (k + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity), show (k : ℝ) = y + 19 by linarith]
      nlinarith [pow_pos hy1 2, pow_pos hy1 3, mul_pos (pow_pos hy1 3) (by linarith : 0 < y - 31000), mul_pos (pow_pos hy1 2) (by linarith : 0 < y - 31000), mul_pos hy1 (by linarith : 0 < y - 31000)]
    calc ((L (k + 1) - L k : ℕ) : ℝ) * (245760 / y ^ 4) ≤ 181 / 245760 * (y ^ 4 / (k * (k + 1))) * (245760 / y ^ 4) :=
          mul_le_mul_of_nonneg_right (h2.trans h4) (by positivity)
      _ = _ := by field_simp
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [← mul_sum]
  congr 1
  clear h1
  induction q', hqq using Nat.le_induction with
  | base => simp
  | succ K h ih => rw [sum_Ico_succ_top h, ih]; ring

/-- Facts about one new gap of height `g` next to the label `n`. -/
theorem new_gap {q q' : ℕ} (hq : 2 ^ 15 ≤ q) (hq2 : 25 * q' ≤ 26 * q + 24) {n : ℕ} {g : ℝ} (hg : 0 < g) (hn : n ∈ Ico (L q) (L q')) (h : g ≤ gmx n) :
    RowOK q' (whole (1 / n) g) ∧ ∀ K, 4 ≤ K → om q' K (whole (1 / n) g) ≤ wd K g n * (((K : ℝ) - 4) / 48) + 5.3 * gmx n := by
  obtain ⟨k1, k2, k3, k4⟩ := (groups hq).1 n hn
  have hbn := bin_label (by omega) k3 k4
  set k := (gr n).1
  have hb : g ≤ b (q' - 4) := by
    refine h.trans ?_
    rw [gmx, hbn, b, Nat.cast_sub (by omega)]
    have hk' : (32768 : ℝ) ≤ k := by exact_mod_cast hq.trans k1
    have h1 : 25 * (q' : ℝ) ≤ 26 * k + 24 := by exact_mod_cast (hq2.trans (by omega : 26 * q + 24 ≤ 26 * k + 24))
    have h2 : (k : ℝ) < q' := by exact_mod_cast k2
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (k : ℝ) - 19 := ⟨_, rfl⟩
    have hy0 : 32000 ≤ y := by linarith
    have h3 : (q' : ℝ) - 4 ≤ 1.1 * y := by linarith
    have h4 : 0 < (q' : ℝ) - 4 := by linarith
    have h5 : ((q' : ℝ) - 4) ^ 3 ≤ (1.1 * y) ^ 3 := pow_le_pow_left₀ h4.le h3 3
    push_cast
    rw [← hy, div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : 0 < y ^ 3 := by positivity
    nlinarith
  have hbg := (le_bin hg (by omega)).2 hb
  have hw : (0 : ℝ) ≤ 1 / n := by positivity
  refine ⟨⟨hg, by simp only [whole]; omega, whole_ok hw hg⟩, fun K hK => ?_⟩
  refine (om_whole hK hw hg (by omega) (by omega)).trans ?_
  refine add_le_add (le_of_eq ?_) ((pot_le hK hg.le).trans (by linarith))
  unfold wd
  split_ifs <;> ring

/-- One old row after the stage: it has got the labels of `F`. -/
theorem old_row {K : ℕ} {W H : ℝ} {m : ℕ} (hK : 4 ≤ K) (F : Finset ℕ) (hF : #F ≤ m) (hFn : ∀ n ∈ F, 1 / (n : ℝ) ≤ H)
    (hW : m * H ≤ W) :
    ((m - #F : ℕ) : ℝ) * H ≤ W - ∑ n ∈ F, 1 / (n : ℝ) ∧
    pot K (max H (W - ∑ n ∈ F, 1 / (n : ℝ) - ((m - #F : ℕ) : ℝ) * H)) H ≤ pot K (max H (W - m * H)) H + 5.3 * ∑ n ∈ F, (H - 1 / (n : ℝ)) := by
  have h1 : ∑ n ∈ F, (H - 1 / (n : ℝ)) = #F * H - ∑ n ∈ F, 1 / (n : ℝ) := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have h2 : 0 ≤ ∑ n ∈ F, (H - 1 / (n : ℝ)) := sum_nonneg fun n hn => sub_nonneg.2 (hFn n hn)
  rw [Nat.cast_sub hF]
  refine ⟨by nlinarith, ?_⟩
  have h3 : max H (W - ∑ n ∈ F, 1 / (n : ℝ) - ((m : ℝ) - #F) * H) ≤ max H (W - m * H) + ∑ n ∈ F, (H - 1 / (n : ℝ)) := by
    refine max_le ?_ ?_
    · linarith [le_max_left H (W - m * H)]
    · have := le_max_right H (W - m * H)
      rw [h1]; linarith
  refine (pot_mono_left hK h3).trans ?_
  rw [pot_add]
  linarith [pot_le (s := H) hK h2]

theorem om_shift {q q' K : ℕ} (hqq : q ≤ q') {r : Row} (h : q' ≤ bin r.2.1 + 4) : om q' K r = om q K r := by
  rw [om, om, load, load, cnt, cnt, max_eq_left h, max_eq_left (hqq.trans h)]

end MeirMoser
