import conjectures.meir_moser_squares.Bins

/-!
The load of the rows. A row `(W, H, m)` still waits for `m` squares. If `H` is in bin `j`, each of them is asked for
uniformly among the labels of the bins from `max (j+4) q` to `j + 19`. `om q k` is what the row asks from a label of bin
`k`, with a term `pot` for everything that will be made from its free end.
-/

namespace MeirMoser

open Finset

/-- A row: width, height, number of squares still to come. -/
abbrev Row := ℝ × ℝ × ℕ

/-- What a free end with long side `l` and short side `s` can ask from the labels of bin `k`. -/
noncomputable def pot (k : ℕ) (l s : ℝ) : ℝ := if b (k - 3) < s then 5.3 * l * (1 - b (k - 3) / (2 * s)) else 0

/-- The number of labels that a row in bin `j` can take from bin `q` on. -/
noncomputable def cnt (q j : ℕ) : ℝ := (L (j + 20) : ℝ) - L (max (j + 4) q)

/-- What `m` places in a row of height `H` ask from a label of bin `k`. -/
noncomputable def load (q k : ℕ) (H : ℝ) (m : ℕ) : ℝ :=
  if max (bin H + 4) q ≤ k ∧ k < bin H + 20 then m / cnt q (bin H) else 0

noncomputable def om (q k : ℕ) (r : Row) : ℝ := load q k r.2.1 r.2.2 + pot k (max r.2.1 (r.1 - r.2.2 * r.2.1)) r.2.1

noncomputable def Om (q k : ℕ) (R : Multiset Row) : ℝ := (R.map (om q k)).sum

@[simp] theorem Om_add (q k R R') : Om q k (R + R') = Om q k R + Om q k R' := by simp [Om]
@[simp] theorem Om_zero (q k) : Om q k 0 = 0 := by simp [Om]

section pot
variable {k : ℕ} {l l' s s' : ℝ}

theorem pot_factor (hk : 4 ≤ k) (h : b (k - 3) < s) : 1 / 2 ≤ 1 - b (k - 3) / (2 * s) ∧ 1 - b (k - 3) / (2 * s) ≤ 1 := by
  have h0 := b_pos (show 1 ≤ k - 3 by omega)
  have hs : 0 < s := h0.trans h
  have h1 : b (k - 3) / (2 * s) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : 0 ≤ b (k - 3) / (2 * s) := by positivity
  constructor <;> linarith

theorem pot_nonneg (hk : 4 ≤ k) (hl : 0 ≤ l) : 0 ≤ pot k l s := by
  unfold pot; split_ifs with h
  · have := (pot_factor hk h).1; nlinarith [mul_nonneg hl (by linarith : (0 : ℝ) ≤ 1 - b (k - 3) / (2 * s))]
  · exact le_rfl

theorem pot_add : pot k (l + l') s = pot k l s + pot k l' s := by
  unfold pot; split_ifs <;> ring

theorem pot_le (hk : 4 ≤ k) (hl : 0 ≤ l) : pot k l s ≤ 5.3 * l := by
  unfold pot; split_ifs with h
  · have := (pot_factor hk h).2; nlinarith
  · linarith

theorem pot_mono_left (hk : 4 ≤ k) (h : l ≤ l') : pot k l s ≤ pot k l' s := by
  have := pot_nonneg (s := s) hk (sub_nonneg.2 h)
  have h2 := pot_add (k := k) (l := l) (l' := l' - l) (s := s)
  rw [add_sub_cancel] at h2; linarith

theorem pot_mono_right (hk : 4 ≤ k) (hl : 0 ≤ l) (h : s ≤ s') : pot k l s ≤ pot k l s' := by
  have h0 := b_pos (show 1 ≤ k - 3 by omega)
  by_cases h1 : b (k - 3) < s
  · have hs : 0 < s := h0.trans h1
    have : b (k - 3) / (2 * s') ≤ b (k - 3) / (2 * s) := by gcongr
    simp only [pot, h1, h1.trans_le h, ite_true]
    have := mul_le_mul_of_nonneg_left this hl
    nlinarith
  · rw [pot, ite_eq_right h1]; exact pot_nonneg hk hl

end pot

/-- A row in bin `j ≥ q - 4` can take about `48 j² / 4096` labels. -/
theorem cnt_ge {q j : ℕ} (h : q ≤ j + 4) : (48 * (j : ℝ) ^ 2 + 1152 * j + 7936) / 4096 - 1 ≤ cnt q j := by
  have h1 := L_ge (j + 20)
  have h2 := L_lt (j + 4)
  rw [cnt, max_eq_left h]
  push_cast at h1 h2
  nlinarith

theorem cnt_eq {q j : ℕ} (h : max (j + 4) q ≤ j + 20) : cnt q j = ((L (j + 20) - L (max (j + 4) q) : ℕ) : ℝ) := by
  rw [cnt, Nat.cast_sub (L_mono h)]

theorem cnt_pos {q j : ℕ} (hj : 1000 ≤ j) (h : q < j + 20) : 0 < cnt q j := by
  have h1 := L_ge (j + 20)
  have h2 := L_lt (max (j + 4) q)
  have h3 : ((max (j + 4) q : ℕ) : ℝ) ≤ (j : ℝ) + 19 := by
    have : max (j + 4) q ≤ j + 19 := by omega
    exact_mod_cast this
  have h4 : ((max (j + 4) q : ℕ) : ℝ) ^ 3 ≤ ((j : ℝ) + 19) ^ 3 := by gcongr
  have h5 : (1000 : ℝ) ≤ j := by exact_mod_cast hj
  rw [cnt]
  push_cast at h1 h2 h4
  nlinarith

theorem load_nonneg {q k : ℕ} {H : ℝ} {m : ℕ} (hj : 1000 ≤ bin H) : 0 ≤ load q k H m := by
  unfold load; split_ifs with h
  · exact div_nonneg (by positivity) (cnt_pos hj (by omega)).le
  · exact le_rfl

/-- A whole row asks at most `W (k - 4) / 48` from a label of bin `k`. -/
theorem load_le {q k : ℕ} {W H : ℝ} {m : ℕ} (hk4 : 4 ≤ k) (hH : 0 < H) (hj : 1000 ≤ bin H) (hq : q ≤ bin H + 4) (hW : 0 ≤ W) (hm : m * H ≤ W) :
    load q k H m ≤ if b (k - 3) < H ∧ H ≤ b (k - 19) then W * ((k : ℝ) - 4) / 48 else 0 := by
  unfold load
  split_ifs with h1 h2 h2
  · set j := bin H with hjd
    have h3 := b_bin_lt hH
    have hc := cnt_ge hq
    have h5 : (1000 : ℝ) ≤ j := by exact_mod_cast hj
    have hk : (j : ℝ) + 4 ≤ k := by exact_mod_cast (le_max_left _ _).trans h1.1
    have hcp : 0 < cnt q j := cnt_pos hj (by omega)
    rw [← hjd, b] at h3
    push_cast at h3
    rw [div_lt_iff₀ (by positivity)] at h3
    have hm1 : (m : ℝ) ≤ W / H := by rwa [le_div_iff₀ hH]
    have key : 48 * ((j : ℝ) + 1) ^ 3 ≤ j * (4096 * cnt q j) := by nlinarith
    have h6 : (m : ℝ) * 4096 ≤ W * ((j : ℝ) + 1) ^ 3 := by nlinarith [show (0 : ℝ) < ((j : ℝ) + 1) ^ 3 by positivity, show (0 : ℝ) ≤ m by positivity]
    have h7 : W * (48 * ((j : ℝ) + 1) ^ 3) ≤ W * (j * (4096 * cnt q j)) := mul_le_mul_of_nonneg_left key hW
    have h8 : W * (j * cnt q j) ≤ W * (((k : ℝ) - 4) * cnt q j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hcp.le) hW
    rw [div_le_div_iff₀ hcp (by norm_num)]
    nlinarith
  · exfalso; apply h2
    have a1 : bin H < k - 3 := by omega
    exact ⟨(bin_lt hH (by omega)).1 a1, (le_bin hH (by omega)).1 (by omega)⟩
  · have hk : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have : 0 ≤ (k : ℝ) - 4 := by linarith
    positivity
  · exact le_rfl

end MeirMoser
