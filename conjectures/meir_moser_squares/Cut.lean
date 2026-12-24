import conjectures.meir_moser_squares.Theta
import conjectures.meir_moser_squares.Assign
import conjectures.meir_moser_squares.Area
import conjectures.meir_moser_squares.Frame

/-!
Cutting all the free ends at once into new rows, so that the load of no bin goes up by more than a small error.
-/

namespace MeirMoser

open Finset

/-- Cut the ends in parts that are at most twice as wide as they are high. -/
theorem parts (E : Multiset (ℝ × ℝ)) (hE : ∀ e ∈ E, 0 ≤ e.2 ∧ e.2 ≤ e.1) :
    ∃ F : Multiset (ℝ × ℝ), FMove E ∅ F ∧ (∀ f ∈ F, 0 < f.2 ∧ f.2 ≤ f.1 ∧ f.1 ≤ 2 * f.2 ∧ ∃ e ∈ E, f.2 = e.2) ∧
      ∀ k, 4 ≤ k → (F.map fun f => pot k f.1 f.2).sum ≤ (E.map fun e => pot k e.1 e.2).sum := by
  induction E using Multiset.induction_on with
  | empty => exact ⟨0, FMove.refl 0, by simp, by simp⟩
  | cons e E ih =>
    obtain ⟨F, h1, h2, h3⟩ := ih fun x hx => hE x (Multiset.mem_cons_of_mem hx)
    obtain ⟨l, s⟩ := e
    obtain ⟨hs, hsl⟩ := hE (l, s) (Multiset.mem_cons_self _ _)
    simp only at hs hsl
    rcases hs.eq_or_lt with h0 | h0
    · subst h0
      refine ⟨F, ?_, fun f hf => ?_, fun k hk => ?_⟩
      · have := (FMove.drop (w := l) (h := 0) (mul_zero l)).add h1 (disjoint_empty_left _)
        simpa using this
      · obtain ⟨a1, a2, a3, x, hx, a4⟩ := h2 f hf
        exact ⟨a1, a2, a3, x, Multiset.mem_cons_of_mem hx, a4⟩
      · rw [Multiset.map_cons, Multiset.sum_cons]
        have := pot_nonneg (k := k) (l := l) (s := 0) hk hsl
        have := h3 k hk
        simp only at *; linarith
    · obtain ⟨n, hn⟩ : ∃ n, ⌊l / s⌋₊ = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.2 (by rwa [le_div_iff₀ h0, one_mul])).ne'
      have b1 := Nat.floor_le (div_nonneg (hs.trans hsl) h0.le)
      have b2 := Nat.lt_floor_add_one (l / s)
      rw [hn] at b1 b2
      rw [le_div_iff₀ h0] at b1
      rw [div_lt_iff₀ h0] at b2
      have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hp1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      set w := l / ((n + 1 : ℕ) : ℝ) with hw
      have hwl : ((n + 1 : ℕ) : ℝ) * w = l := by rw [hw]; field_simp
      have hw1 : s ≤ w := by rw [hw, le_div_iff₀ hp]; linarith
      have hw2 : w ≤ 2 * s := by rw [hw, div_le_iff₀ hp]; nlinarith
      refine ⟨Multiset.replicate (n + 1) (w, s) + F, ?_, fun f hf => ?_, fun k hk => ?_⟩
      · have := (FMove.split_fst n (w := w) (h := s) (h0.le.trans hw1)).add h1 (disjoint_empty_left _)
        rw [hwl] at this
        simpa using this
      · rcases Multiset.mem_add.1 hf with h | h
        · rw [Multiset.eq_of_mem_replicate h]
          exact ⟨h0, hw1, hw2, (l, s), Multiset.mem_cons_self _ _, rfl⟩
        · obtain ⟨a1, a2, a3, x, hx, a4⟩ := h2 f h
          exact ⟨a1, a2, a3, x, Multiset.mem_cons_of_mem hx, a4⟩
      · rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate]
        have e : (n + 1) • pot k w s = pot k l s := by
          rw [nsmul_eq_mul, ← hwl]; unfold pot; split_ifs <;> ring
        simp only [e]
        have := h3 k hk
        linarith

/-- The three numbers that a new row adds to the bin of its height: places, height, one. -/
noncomputable def crd (w h : ℝ) (i : ℕ × Fin 3) : ℝ :=
  if bin h = i.1 then ![(⌊w / h⌋₊ : ℝ) / 17, h / b i.1, 1] i.2 else 0

theorem crd_abs {w h : ℝ} (hh : 0 < h) (hw : 0 ≤ w) (hj : 1 ≤ bin h) (hwh : w ≤ 17 * h) (u : Finset (ℕ × Fin 3)) :
    ∑ i ∈ u, |crd w h i| ≤ 3 := by
  have h1 : ∑ i ∈ u, |crd w h i| ≤ ∑ i ∈ {bin h} ×ˢ (univ : Finset (Fin 3)), |crd w h i| := by
    rw [← sum_filter_of_ne (p := fun i : ℕ × Fin 3 => bin h = i.1) (fun i _ hi => by
      by_contra hc; exact hi (by rw [crd, ite_eq_right hc, abs_zero]))]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => abs_nonneg _
    simp only [mem_product, mem_singleton, mem_univ, and_true]
    exact (mem_filter.1 hi).2.symm
  refine h1.trans ?_
  have hb := b_pos hj
  have h2 : (⌊w / h⌋₊ : ℝ) / 17 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    exact (Nat.floor_le (by positivity)).trans ((div_le_iff₀ hh).2 hwh)
  have h3 : h / b (bin h) ≤ 1 := (div_le_one hb).2 (le_b_bin hh hj)
  have h4 : 0 ≤ h / b (bin h) := by positivity
  rw [sum_product, sum_singleton, Fin.sum_univ_three]
  simp only [crd, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, abs_one]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg h4]
  linarith

/-- The weights that give the load of bin `k` from the three numbers of each bin. -/
noncomputable def wt (q k : ℕ) (i : ℕ × Fin 3) : ℝ :=
  ![if i.1 + 4 ≤ k ∧ k < i.1 + 20 then 17 / cnt q i.1 else 0, 5.3 * b i.1, -(5.3 * (b (k - 3) / 2))] i.2

theorem om_eq {q k : ℕ} {w h : ℝ} (hh : 0 < h) (hq : 1000 ≤ q) (hk : q ≤ k) (hj : q ≤ bin h + 4) :
    om q k (whole w h) = ∑ i ∈ Ico (q - 4) (k - 3) ×ˢ (univ : Finset (Fin 3)), wt q k i * crd w h i := by
  have h0 : max h (w - ⌊w / h⌋₊ * h) = h := by
    have := Nat.lt_floor_add_one (w / h)
    rw [div_lt_iff₀ hh] at this
    exact max_eq_left (by linarith)
  have hb := b_pos (show 1 ≤ bin h by omega)
  have hx := b_pos (show 1 ≤ k - 3 by omega)
  rw [sum_product]
  by_cases hc : bin h < k - 3
  · rw [sum_eq_single (bin h)]
    · rw [Fin.sum_univ_three]
      have h1 : b (k - 3) < h := (bin_lt hh (by omega)).1 hc
      simp only [om, whole, h0, pot, h1, ite_true, load, wt, crd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, max_eq_left hj]
      split_ifs <;> field_simp <;> ring
    · intro e _ he
      refine sum_eq_zero fun i _ => ?_
      rw [crd, ite_eq_right (fun h => he h.symm), mul_zero]
    · intro h; exact absurd (mem_Ico.2 ⟨by omega, hc⟩) h
  · have h1 : ¬ b (k - 3) < h := fun h => hc ((bin_lt hh (by omega)).2 h)
    rw [sum_eq_zero]
    · simp only [om, whole, h0, pot, h1, ite_false, load, add_zero]
      exact ite_eq_right (by omega)
    · intro e he
      refine sum_eq_zero fun i _ => ?_
      rw [mem_Ico] at he
      rw [crd, ite_eq_right (by simp only; omega), mul_zero]

/-- The error made in one round of cutting. -/
noncomputable def cutErr (q k : ℕ) : ℝ := 280000 / (q * k) + 164000 / q ^ 2

theorem wt_sum {q k : ℕ} (hq : 32768 ≤ q) (hk : q ≤ k) :
    12 * ∑ i ∈ Ico (q - 4) (k - 3) ×ˢ (univ : Finset (Fin 3)), |wt q k i| ≤ cutErr q k := by
  have hq' : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (q : ℝ) ≤ k := by exact_mod_cast hk
  have hq0 : (0 : ℝ) < q := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hx := b_pos (show 1 ≤ k - 3 by omega)
  have e1 : ∑ i ∈ Ico (q - 4) (k - 3) ×ˢ (univ : Finset (Fin 3)), |wt q k i| =
      ∑ e ∈ Ico (q - 4) (k - 3), |if e + 4 ≤ k ∧ k < e + 20 then 17 / cnt q e else 0| +
        5.3 * ∑ e ∈ Ico (q - 4) (k - 3), (b e + b (k - 3) / 2) := by
    rw [sum_product, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    have := b_pos (show 1 ≤ e by rw [mem_Ico] at he; omega)
    rw [Fin.sum_univ_three]
    simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [abs_neg, abs_of_pos (by positivity : 0 < 5.3 * b e), abs_of_pos (by positivity : 0 < 5.3 * (b (k - 3) / 2))]
    ring
  have e2 : ∑ e ∈ Ico (q - 4) (k - 3), |if e + 4 ≤ k ∧ k < e + 20 then 17 / cnt q e else 0| ≤ 16 * (1455 / (k : ℝ) ^ 2) := by
    have h1 : ∀ e ∈ Ico (q - 4) (k - 3), |if e + 4 ≤ k ∧ k < e + 20 then 17 / cnt q e else 0| ≤
        if k < e + 20 then 1455 / (k : ℝ) ^ 2 else 0 := fun e he => by
      rw [mem_Ico] at he
      by_cases hc : k < e + 20
      · rw [ite_eq_left hc, ite_eq_left ⟨by omega, hc⟩]
        have h2 := cnt_ge (q := q) (j := e) (by omega)
        have h3 : (k : ℝ) - 8 ≤ e + 11 := by
          have : (k : ℝ) + 1 ≤ e + 20 := by exact_mod_cast hc
          linarith
        have h4 : ((k : ℝ) - 8) ^ 2 ≤ (e + 11) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
        have h5 : 48 * ((k : ℝ) - 8) ^ 2 / 4096 ≤ cnt q e := by nlinarith
        have h6 : 17 * (k : ℝ) ^ 2 ≤ 1455 * (48 * ((k : ℝ) - 8) ^ 2 / 4096) := by nlinarith
        have h8 : (0 : ℝ) < ((k : ℝ) - 8) ^ 2 := pow_pos (by linarith) 2
        have h7 : 0 < cnt q e := by linarith
        rw [abs_of_pos (by positivity), div_le_div_iff₀ h7 (by positivity)]
        nlinarith
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2), abs_zero]
    refine (sum_le_sum h1).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 : #{e ∈ Ico (q - 4) (k - 3) | k < e + 20} ≤ 16 := by
      have : ({e ∈ Ico (q - 4) (k - 3) | k < e + 20}) ⊆ Ico (k - 19) (k - 3) := fun e he => by
        simp only [mem_filter, mem_Ico] at he ⊢; omega
      refine (card_le_card this).trans ?_
      rw [Nat.card_Ico]; omega
    have h3 : (#{e ∈ Ico (q - 4) (k - 3) | k < e + 20} : ℝ) ≤ 16 := by exact_mod_cast h2
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have e3 : ∀ a m : ℕ, 2 ≤ a → a ≤ m → ∑ e ∈ Ico a m, b e ≤ 2048 / ((a : ℝ) - 1) ^ 2 - 2048 / ((m : ℝ) - 1) ^ 2 := by
    intro a m ha ham
    induction m, ham using Nat.le_induction with
    | base => simp
    | succ m h ih =>
      rw [sum_Ico_succ_top h]
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (m : ℝ) - 1 := ⟨_, rfl⟩
      have hy1 : 1 ≤ y := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast ha.trans h
        linarith
      have h1 : b m ≤ 2048 / ((m : ℝ) - 1) ^ 2 - 2048 / (((m + 1 : ℕ) : ℝ) - 1) ^ 2 := by
        push_cast
        rw [b, show (m : ℝ) + 1 - 1 = y + 1 by linarith, ← hy, show (m : ℝ) = y + 1 by linarith,
          div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ (y + 1) ^ 2 * (3 * y + 1) := by positivity
        nlinarith
      linarith
  have e4 : ∑ e ∈ Ico (q - 4) (k - 3), (b e + b (k - 3) / 2) ≤ 2560 / ((q : ℝ) - 5) ^ 2 := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico]
    have h1 := e3 (q - 4) (k - 3) (by omega) (by omega)
    have c1 : ((q - 4 : ℕ) : ℝ) = (q : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
    have c2 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [c1, c2, show (q : ℝ) - 4 - 1 = q - 5 by ring] at h1
    have h2 : (0 : ℝ) ≤ 2048 / ((k : ℝ) - 3 - 1) ^ 2 := by positivity
    have h3 : ((k - 3 - (q - 4) : ℕ) : ℝ) * (b (k - 3) / 2) ≤ 512 / ((q : ℝ) - 5) ^ 2 := by
      rw [Nat.cast_sub (by omega), c1, c2, b, c2]
      obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (k : ℝ) - 3 := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (q : ℝ) - 5 := ⟨_, rfl⟩
      have ha0 : 1 ≤ a := by linarith
      have ham : a ≤ m := by linarith
      have ha1 : 0 < a := by linarith
      have hm0 : 0 < m := by linarith
      rw [← hm, ← ha, show (q : ℝ) - 4 = a + 1 by linarith, div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : (m - (a + 1)) * (4 * a) ≤ m ^ 2 := by nlinarith [sq_nonneg (m - 2 * a)]
      have h6 : (m - (a + 1)) * (4 * a) * a ≤ m ^ 2 * m := by
        calc _ ≤ m ^ 2 * a := mul_le_mul_of_nonneg_right h5 (by linarith)
          _ ≤ _ := by gcongr
      nlinarith
    have h4 : 2560 / ((q : ℝ) - 5) ^ 2 = 2048 / ((q : ℝ) - 5) ^ 2 + 512 / ((q : ℝ) - 5) ^ 2 := by ring
    linarith
  have e5 : 2560 / ((q : ℝ) - 5) ^ 2 ≤ 2568 / (q : ℝ) ^ 2 := by
    have : (0 : ℝ) < q - 5 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e6 : 1 / (k : ℝ) ^ 2 ≤ 1 / (q * k) := by
    rw [pow_two]; gcongr
  have e7 : 16 * (1455 / (k : ℝ) ^ 2) = 23280 * (1 / (k : ℝ) ^ 2) := by ring
  have e8 : 280000 / ((q : ℝ) * k) = 280000 * (1 / (q * k)) := by ring
  have e9 : 2568 / (q : ℝ) ^ 2 = 2568 * (1 / (q : ℝ) ^ 2) := by ring
  have e10 : 164000 / (q : ℝ) ^ 2 = 164000 * (1 / (q : ℝ) ^ 2) := by ring
  have e11 : (0 : ℝ) < 1 / (q : ℝ) ^ 2 := by positivity
  have e12 : (0 : ℝ) < 1 / (q * k) := by positivity
  rw [e1, cutErr, e8, e10]
  rw [e7] at e2; rw [e9] at e5
  linarith

/-- **Cutting the ends.** -/
theorem cut_ends {q : ℕ} (hq : 32768 ≤ q) (E : Multiset (ℝ × ℝ))
    (hE : ∀ e ∈ E, 0 ≤ e.2 ∧ e.2 ≤ e.1 ∧ 22 / 25 * e.2 ≤ b (q - 4)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Multiset Row, FMove E ∅ (boxes R) ∧ (∀ r ∈ R, RowOK q r) ∧
      ∀ k, q ≤ k → Om q k R ≤ (E.map fun e => pot k e.1 e.2).sum + cutErr q k + ε := by
  classical
  obtain ⟨F, m1, hF, hpot⟩ := parts E fun e he => ⟨(hE e he).1, (hE e he).2.1⟩
  let g : F.ToType → ℝ × ℝ := fun x => (x : ℝ × ℝ)
  have hg : ∀ x, g x ∈ F := fun x => Multiset.coe_mem
  have hFg : F = univ.val.map g := (Multiset.map_univ_coe F).symm
  have hgp : ∀ x, 0 < (g x).2 ∧ (g x).2 ≤ (g x).1 ∧ (g x).1 ≤ 2 * (g x).2 ∧ 22 / 25 * (g x).2 ≤ b (q - 4) := fun x => by
    obtain ⟨a1, a2, a3, e, he, a4⟩ := hF _ (hg x)
    exact ⟨a1, a2, a3, by rw [a4]; exact (hE e he).2.2⟩
  -- a bin below which nothing is made
  obtain ⟨K, hK, hK30⟩ : ∃ K, (∀ x, b (K - 18) < 3 / 25 * (g x).2) ∧ 30 ≤ K := by
    have h : ∀ x, ∃ j, b (j + 1) < 3 / 25 * (g x).2 := fun x => exists_b_lt (by have := (hgp x).1; positivity)
    choose j hj using h
    refine ⟨∑ x, j x + 30, fun x => ?_, by omega⟩
    have := single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (mem_univ x)
    exact (b_anti (by omega) (by omega)).trans_lt (hj x)
  obtain ⟨N, hN, hN4⟩ : ∃ N : ℕ, (∑ x, (g x).1) * K / 24 ≤ N * ε ∧ 4 ≤ N := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((∑ x, (g x).1) * K / 24 / ε)
    refine ⟨N + 4, ?_, by omega⟩
    rw [div_le_iff₀ hε] at hN
    push_cast; nlinarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let C : ℕ × Fin 3 → F.ToType → Fin N → ℝ := fun i x o =>
    crd (g x).1 (th N o * (g x).2) i + crd (g x).1 ((1 - th N o) * (g x).2) i
  have hth : ∀ (x) (o : Fin N), (0 < th N o * (g x).2 ∧ q ≤ bin (th N o * (g x).2) + 4 ∧ (g x).1 ≤ 17 * (th N o * (g x).2)) ∧
      (0 < (1 - th N o) * (g x).2 ∧ q ≤ bin ((1 - th N o) * (g x).2) + 4 ∧ (g x).1 ≤ 17 * ((1 - th N o) * (g x).2)) := by
    intro x o
    obtain ⟨a1, a2, a3, a4⟩ := hgp x
    have key : ∀ y : ℝ, 3 / 25 < y → y < 22 / 25 → 0 < y * (g x).2 ∧ q ≤ bin (y * (g x).2) + 4 ∧ (g x).1 ≤ 17 * (y * (g x).2) := by
      intro y y1 y2
      have h0 : 0 < y * (g x).2 := by have : 0 < y := by linarith
                                      positivity
      have h1 := (le_bin h0 (show 1 ≤ q - 4 by omega)).2 ((mul_le_mul_of_nonneg_right y2.le a1.le).trans a4)
      have h2 := mul_le_mul_of_nonneg_right y1.le a1.le
      exact ⟨h0, by omega, by linarith⟩
    have h := th_mem o.2
    exact ⟨key _ h.1 h.2, key _ (by linarith [h.2]) (by linarith [h.1])⟩
  have hw0 : ∀ x, 0 ≤ (g x).1 := fun x => (hgp x).1.le.trans (hgp x).2.1
  obtain ⟨f, -, hf⟩ := choice (fun (_ : F.ToType) (_ : Fin N) => 1 / (N : ℝ)) (fun _ _ => by positivity)
    (fun _ => by simp; field_simp) C 6 (by norm_num) (fun x o u => by
      obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6⟩ := hth x o
      calc ∑ i ∈ u, |C i x o| ≤ ∑ i ∈ u, (|crd (g x).1 (th N o * (g x).2) i| + |crd (g x).1 ((1 - th N o) * (g x).2) i|) :=
            sum_le_sum fun i _ => abs_add_le _ _
        _ ≤ 6 := by
            rw [sum_add_distrib]
            have h1 := crd_abs a1 (hw0 x) (by omega) a3 u
            have h2 := crd_abs a4 (hw0 x) (by omega) a6 u
            linarith)
  let new : F.ToType → Fin N → Multiset Row := fun x o => {whole (g x).1 (th N o * (g x).2), whole (g x).1 ((1 - th N o) * (g x).2)}
  have hnew : ∀ k x o, Om q k (new x o) = om q k (whole (g x).1 (th N o * (g x).2)) + om q k (whole (g x).1 ((1 - th N o) * (g x).2)) :=
    fun k x o => by simp [Om, new]
  refine ⟨∑ x, new x (f x), ?_, fun r hr => ?_, fun k hk => ?_⟩
  · refine m1.trans_empty ?_
    have h1 : FMove (∑ x, {g x}) ((univ : Finset F.ToType).biUnion fun _ => ∅) (∑ x, boxes (new x (f x))) := by
      refine FMove.sum _ _ _ _ (fun x _ => ?_) (fun _ _ _ _ _ => disjoint_empty_left _)
      obtain ⟨⟨a1, -, -⟩, a4, -, -⟩ := hth x (f x)
      have := FMove.cut_snd (w := (g x).1) a1.le a4.le
      rw [← add_mul, add_sub_cancel, one_mul] at this
      simpa [boxes, new, whole] using this
    have h2 : (∑ x, {g x} : Multiset (ℝ × ℝ)) = F := by
      conv_rhs => rw [hFg]
      rw [Finset.sum, ← Multiset.sum_map_singleton (univ.val.map g), Multiset.map_map]; rfl
    have h3 : boxes (∑ x, new x (f x)) = ∑ x, boxes (new x (f x)) := map_sum (Multiset.mapAddMonoidHom _) _ _
    have h4 : ((univ : Finset F.ToType).biUnion fun _ => (∅ : Finset ℕ)) = ∅ := by ext; simp
    rw [h2, h4] at h1; rw [h3]
    exact h1
  · obtain ⟨x, -, hx⟩ := Multiset.mem_sum.1 hr
    obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6⟩ := hth x (f x)
    simp only [new, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨a1, by simp only [whole]; omega, whole_ok (hw0 x) a1⟩
    · exact ⟨a4, by simp only [whole]; omega, whole_ok (hw0 x) a4⟩
  · have h1 : Om q k (∑ x, new x (f x)) = ∑ x, Om q k (new x (f x)) := by
      have : ∀ R, Om q k R = (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (om q k))) R := fun R => rfl
      simp only [this, map_sum]
    set I := Ico (q - 4) (k - 3) ×ˢ (univ : Finset (Fin 3)) with hI
    have h2 : ∀ x (o : Fin N), Om q k (new x o) = ∑ i ∈ I, wt q k i * C i x o := fun x o => by
      obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6⟩ := hth x o
      rw [hnew, om_eq a1 (by omega) hk a2, om_eq a4 (by omega) hk a5, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => (mul_add _ _ _).symm
    have h3 : ∑ x, Om q k (new x (f x)) - ∑ x, ∑ o, Om q k (new x o) * (1 / N) ≤ cutErr q k := by
      have e1 : ∑ x, Om q k (new x (f x)) - ∑ x, ∑ o, Om q k (new x o) * (1 / N) =
          ∑ i ∈ I, wt q k i * (∑ x, C i x (f x) - ∑ x, ∑ o, C i x o * (1 / N)) := by
        simp only [h2, mul_sub, sum_sub_distrib, mul_sum, sum_mul]
        congr 1
        · exact sum_comm
        · rw [sum_congr rfl (fun x _ => sum_comm), sum_comm]
          exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun o _ => mul_assoc _ _ _
      rw [e1]
      refine le_trans ?_ (wt_sum hq hk)
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      calc _ ≤ |wt q k i * (∑ x, C i x (f x) - ∑ x, ∑ o, C i x o * (1 / N))| := le_abs_self _
        _ = |wt q k i| * |∑ x, C i x (f x) - ∑ x, ∑ o, C i x o * (1 / N)| := abs_mul _ _
        _ ≤ |wt q k i| * (2 * 6) := mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
        _ = _ := by ring
    have h4 : ∑ x, ∑ o, Om q k (new x o) * (1 / N) ≤ ∑ x, (pot k (g x).1 (g x).2 + (g x).1 * K / 24 / N) := by
      refine sum_le_sum fun x _ => ?_
      obtain ⟨a1, a2, a3, a4⟩ := hgp x
      have := theta_avg (q := q) (by omega) hk hN4 a1 a2 a4 K (hK x) hK30
      rw [← sum_mul, mul_one_div, div_le_iff₀ hN0]
      simp only [hnew]
      rw [Fin.sum_univ_eq_sum_range (fun o => om q k (whole (g x).1 (th N o * (g x).2)) + om q k (whole (g x).1 ((1 - th N o) * (g x).2)))]
      refine this.trans_eq ?_
      field_simp
    have h5 : ∑ x, pot k (g x).1 (g x).2 = (F.map fun f => pot k f.1 f.2).sum := by
      conv_rhs => rw [hFg, Multiset.map_map]
      rfl
    have h6 : ∑ x, (g x).1 * K / 24 / N ≤ ε := by
      rw [← sum_div, ← sum_div, ← sum_mul, div_le_iff₀ hN0]; linarith
    rw [sum_add_distrib, h5] at h4
    rw [h1]
    have := hpot k (by omega)
    linarith

end MeirMoser
