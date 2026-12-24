import conjectures.hibbard_deletion.Two

/-! Two walkers: how fast they meet. -/

namespace HD

open Finset Function

variable {n M : ℕ}

/-- The chance that the slots other than `j` and `k` miss `z` places, if all of them could be hit. -/
noncomputable def miss2 (A : Fin n → Finset ℕ) (j k : Fin n) (z : ℕ) : ℝ :=
  ∏ l ∈ (univ.erase j).erase k, ((((A l).card - z : ℕ) : ℝ) / (A l).card)

lemma miss2_nonneg (A : Fin n → Finset ℕ) (j k : Fin n) (z : ℕ) : 0 ≤ miss2 A j k z :=
  prod_nonneg fun _ _ => by positivity

namespace Pair

variable {A : Fin n → Finset ℕ} {j k : Fin n} {x y : ℕ}

lemma card_rest (h : Pair M A j k x y) : ((univ.erase j).erase k).card = n - 2 := by
  rw [card_erase_of_mem (mem_erase.2 ⟨h.jk.symm, mem_univ k⟩), card_erase_of_mem (mem_univ j),
    card_univ, Fintype.card_fin, Nat.sub_sub]

lemma two_le (h : Pair M A j k x y) : 2 ≤ n := by
  have h1 := h.jk
  have h2 := j.2
  have h3 := k.2
  by_contra h4
  exact h1 (Fin.ext (by omega))

lemma gap_split (h : Pair M A j k x y) (a z : ℕ) (hx : x ∉ Ioc a (a + z)) (hy : y ∉ Ioc a (a + z)) :
    gapP A a z = ∏ l ∈ (univ.erase j).erase k, (((A l \ Ioc a (a + z)).card : ℝ) / (A l).card) := by
  rw [gapP, ← mul_prod_erase _ _ (mem_univ j),
    ← mul_prod_erase _ _ (mem_erase.2 ⟨h.jk.symm, mem_univ k⟩), h.sj, h.sk,
    sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hx),
    sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hy)]
  simp

lemma gapX (h : Pair M A j k x y) {z : ℕ} (hz : x + z < y) : miss2 A j k z ≤ gapP A x z := by
  rw [h.gap_split x z (by simp) (by simp only [mem_Ioc]; omega), miss2]
  refine prod_le_prod₀ (fun l _ => by positivity) fun l _ => ?_
  gcongr
  have := card_le_card_sdiff_add_card (s := A l) (t := Ioc x (x + z))
  simp only [Nat.card_Ioc, Nat.add_sub_cancel_left] at this
  omega

lemma gapY (h : Pair M A j k x y) {z : ℕ} (hz : y + z ≤ M) : gapP A y z = miss2 A j k z := by
  have hxy := h.lt
  rw [h.gap_split y z (by simp only [mem_Ioc]; omega) (by simp), miss2]
  refine prod_congr rfl fun l hl => ?_
  have hlk := ne_of_mem_erase hl
  have hlj := ne_of_mem_erase (mem_of_mem_erase hl)
  rw [card_sdiff_of_subset]
  · simp
  · exact fun a ha => h.up l hlj hlk (by rw [mem_Ioc] at ha ⊢; omega)

lemma tail (h : Pair M A j k x y) (f s : ℕ) (hs : s + 1 ≤ M) :
    miss2 A j k (f + 1 + s) ≤ miss2 A j k f * (1 - ((s + 1 : ℕ) : ℝ) / M) ^ (n - 2) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast h.pos
  rw [← h.card_rest, ← prod_const, miss2, miss2, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun l _ => by positivity) fun l _ => ?_
  rw [div_mul_eq_mul_div]
  gcongr
  have h1 : (A l).card ≤ M := by simpa using card_le_card (h.sub l)
  have h2 : (A l).card - (f + 1 + s) = ((A l).card - f) - (s + 1) := by omega
  rw [h2]
  have h3 : (A l).card - f ≤ M := by omega
  generalize (A l).card - f = b at h3 ⊢
  have h3' : (b : ℝ) ≤ M := by exact_mod_cast h3
  have hs' : ((s + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hs
  rcases le_total (s + 1) b with h4 | h4
  · rw [Nat.cast_sub h4]
    have h5 : (b : ℝ) * (((s + 1 : ℕ) : ℝ) / M) ≤ ((s + 1 : ℕ) : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hM', mul_comm]; gcongr
    linarith
  · rw [Nat.sub_eq_zero_of_le h4, Nat.cast_zero]
    have : 0 ≤ 1 - ((s + 1 : ℕ) : ℝ) / M := by rw [sub_nonneg, div_le_one hM']; exact hs'
    positivity

/-- On average the distance does not grow. -/
lemma drift (h : Pair M A j k x y) :
    ∑ z ∈ range (M - y), gapP A y z ≤ ∑ z ∈ range (y - x), gapP A x z +
      (M : ℝ) / (n - 1) * gapP A x (y - x - 1) := by
  have hxy := h.lt
  have hyM := h.hy
  have hn := h.two_le
  have hM' : (0 : ℝ) < M := by exact_mod_cast h.pos
  have h1 : ∑ z ∈ range (M - y), gapP A y z ≤ ∑ z ∈ range (y - x + M), miss2 A j k z := by
    rw [sum_congr rfl fun z hz => h.gapY (by rw [mem_range] at hz; omega)]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun z _ _ => miss2_nonneg _ _ _ _
  refine h1.trans ?_
  rw [sum_range_add]
  refine add_le_add (sum_le_sum fun z hz => h.gapX (by rw [mem_range] at hz; omega)) ?_
  have h2 : ∀ s ∈ range M, miss2 A j k (y - x + s) ≤
      miss2 A j k (y - x - 1) * (1 - ((s + 1 : ℕ) : ℝ) / M) ^ (n - 2) := by
    intro s hs
    rw [mem_range] at hs
    have := h.tail (y - x - 1) s (by omega)
    rwa [show y - x - 1 + 1 + s = y - x + s by omega] at this
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum, mul_comm]
  have h3 := pw_le' h.pos (n - 2)
  have h4 : ((n - 2 : ℕ) : ℝ) + 1 = n - 1 := by rw [Nat.cast_sub hn]; push_cast; ring
  rw [h4] at h3
  have h5 := h.gapX (z := y - x - 1) (by omega)
  have h6 : 0 ≤ (M : ℝ) / (n - 1) := le_trans (sum_nonneg fun z hz => by
    rw [mem_range] at hz
    refine pow_nonneg ?_ _
    rw [sub_nonneg, div_le_one hM']
    exact_mod_cast (by omega : z + 1 ≤ M)) h3
  exact mul_le_mul h3 h5 (miss2_nonneg _ _ _ _) h6

/-- A jump over `z` places is likely when `z` is small. -/
lemma half (h : Pair M A j k x y) {z : ℕ} (hz : 8 * n * z ≤ M) (hzy : x + z < y)
    (hy : 4 * y ≤ 3 * M) : 1 / 2 ≤ gapP A x z := by
  refine le_trans ?_ (h.gapX hzy)
  have hM := h.pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hn := h.two_le
  have hc : ∀ l ∈ (univ.erase j).erase k, (M : ℝ) / 4 ≤ (A l).card := by
    intro l hl
    have hlk := ne_of_mem_erase hl
    have hlj := ne_of_mem_erase (mem_of_mem_erase hl)
    have h1 : M - y ≤ (A l).card := by simpa using card_le_card (h.up l hlj hlk)
    have h2 : M ≤ 4 * (A l).card := by omega
    have : (M : ℝ) ≤ 4 * (A l).card := by exact_mod_cast h2
    linarith
  have hz4 : (z : ℝ) ≤ M / 4 := by
    have h1 : 4 * z ≤ M := by nlinarith
    have : (4 : ℝ) * z ≤ M := by exact_mod_cast h1
    linarith
  have h1 := prod_sub_ge ((univ.erase j).erase k) (zero_le_one' ℝ)
    (fun l => (z : ℝ) / (A l).card) (fun l _ => by positivity) (fun l hl => by
      have := hc l hl
      rw [div_le_one (by linarith)]; linarith)
  rw [one_pow, one_pow, one_mul] at h1
  have h2 : ∑ l ∈ (univ.erase j).erase k, (z : ℝ) / (A l).card ≤ 1 / 2 := by
    calc _ ≤ ∑ _l ∈ (univ.erase j).erase k, (z : ℝ) / (M / 4) :=
          sum_le_sum fun l hl => by
            have := hc l hl
            gcongr
      _ = ((n - 2 : ℕ) : ℝ) * ((z : ℝ) / (M / 4)) := by
          rw [sum_const, h.card_rest, nsmul_eq_mul]
      _ ≤ n * ((z : ℝ) / (M / 4)) := by gcongr; omega
      _ ≤ 1 / 2 := by
          have : (8 : ℝ) * n * z ≤ M := by exact_mod_cast hz
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith
  have h3 : ∏ l ∈ (univ.erase j).erase k, (1 - (z : ℝ) / (A l).card) ≤ miss2 A j k z := by
    refine prod_le_prod₀ (fun l hl => ?_) fun l hl => ?_
    · have := hc l hl
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have h4 := hc l hl
      have h5 : (0 : ℝ) < (A l).card := by linarith
      rw [← div_self h5.ne', ← sub_div]
      gcongr
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : (A l).card ≤ (A l).card - z + z)
  linarith

end Pair

/-! ### The potential -/

/-- `t (4 h - t)` up to `2 h`, then constant. -/
noncomputable def cap (h t : ℝ) : ℝ := 4 * h ^ 2 - max (2 * h - t) 0 ^ 2

lemma cap_nonneg {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) : 0 ≤ cap h t := by
  have h1 : max (2 * h - t) 0 ≤ 2 * h := max_le (by linarith) (by linarith)
  have h2 : 0 ≤ max (2 * h - t) 0 := le_max_right _ _
  unfold cap; nlinarith

lemma cap_le {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) : cap h t ≤ 4 * h * t := by
  unfold cap
  rcases le_total 0 (2 * h - t) with h1 | h1
  · rw [max_eq_left h1]; nlinarith [sq_nonneg t]
  · rw [max_eq_right h1]; nlinarith

lemma cap_up {h t d : ℝ} (ht : t ≤ 2 * h) (hd : 0 ≤ d) :
    cap h (t + d) ≤ cap h t + (4 * h - 2 * t) * d := by
  unfold cap
  rw [max_eq_left (by linarith : 0 ≤ 2 * h - t)]
  rcases le_total 0 (2 * h - (t + d)) with h1 | h1
  · rw [max_eq_left h1]; nlinarith [sq_nonneg d]
  · rw [max_eq_right h1]; nlinarith

lemma cap_down {h t d : ℝ} (ht : t ≤ 2 * h) (hd : 0 ≤ d) :
    cap h (t - d) = cap h t - (4 * h - 2 * t) * d - d ^ 2 := by
  unfold cap
  rw [max_eq_left (by linarith : 0 ≤ 2 * h - t), max_eq_left (by linarith : 0 ≤ 2 * h - (t - d))]
  ring

/-- The bound after `w` updates, at distance `t`. -/
noncomputable def pot (h l W : ℝ) (w : ℕ) (t : ℝ) : ℝ := t / h + l * cap h t + (1 - w / W)

section

variable {h l W : ℝ} {w : ℕ}

lemma pot_nonneg (hh : 0 < h) (hl : 0 ≤ l) (hw : (w : ℝ) / W ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ pot h l W w t := by
  have := cap_nonneg hh.le ht
  have : 0 ≤ 1 - (w : ℝ) / W := by linarith
  unfold pot; positivity

lemma pot_up (hl : 0 ≤ l) {t d : ℝ} (ht : t ≤ 2 * h) (hd : 0 ≤ d) :
    pot h l W w (t + d) ≤ pot h l W w t + (1 / h + l * (4 * h - 2 * t)) * d := by
  have := mul_le_mul_of_nonneg_left (cap_up ht hd) hl
  unfold pot
  have e : (t + d) / h = t / h + 1 / h * d := by ring
  rw [e]; linarith

lemma pot_down {t d : ℝ} (ht : t ≤ 2 * h) (hd : 0 ≤ d) :
    pot h l W w (t - d) = pot h l W w t - (1 / h + l * (4 * h - 2 * t)) * d - l * d ^ 2 := by
  unfold pot
  rw [cap_down ht hd]
  ring

end

end HD
