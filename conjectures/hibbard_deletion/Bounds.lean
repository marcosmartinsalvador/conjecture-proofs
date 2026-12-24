import conjectures.hibbard_deletion.Meet2
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The estimates for the walkers, as chances. -/

namespace HD

open Finset Function

variable {n M : ℕ}

lemma val_mono {S : Type*} {hop : (Fin n → ℕ) → Fin n → S → S} {ψ φ : S → ℝ}
    (h : ∀ s, ψ s ≤ φ s) (w : ℕ) (c : Fin n → ℕ) (s : S) :
    val M hop ψ w c s ≤ val M hop φ w c s := by
  induction w generalizing c s with
  | zero => unfold val; split_ifs; exacts [h s, le_rfl]
  | succ w ih =>
    unfold val
    split_ifs
    · gcongr; exact ih _ _
    · exact le_rfl

lemma val_const_mul {S : Type*} {hop : (Fin n → ℕ) → Fin n → S → S} (ψ : S → ℝ) (a : ℝ)
    (w : ℕ) (c : Fin n → ℕ) (s : S) :
    val M hop (fun s => a * ψ s) w c s = a * val M hop ψ w c s := by
  induction w generalizing c s with
  | zero => unfold val; split_ifs <;> simp
  | succ w ih =>
    unfold val
    split_ifs
    · simp only [ih, ← mul_sum, mul_div_assoc]
    · simp

/-! ### Two walkers from the two smallest keys -/

lemma meet_num (hM : 16 * n ≤ M) {B : ℕ} (hB : 4 * B ≤ 3 * M) {w : ℕ} (hw : 0 < w)
    {A : Fin n → Finset ℕ} {j k : Fin n} {x y : ℕ} (hP : Pair M A j k x y) :
    cav A (fun c => val M (hop2 M) (apart B) w c (x, y)) ≤
      2049 * √((n : ℝ) ^ 3 / w) / M * ((y : ℝ) - x + M / (n - 1)) := by
  have hn2 := hP.two_le
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hP.pos
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hxy : (x : ℝ) < y := by exact_mod_cast hP.lt
  set r : ℝ := √((n : ℝ) ^ 3 / w) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : r ^ 2 = (n : ℝ) ^ 3 / w := Real.sq_sqrt (by positivity)
  set z0 : ℕ := M / (8 * n) with hz0
  have h1 : 8 * n * z0 ≤ M := Nat.mul_div_le M (8 * n)
  have h2 : (M : ℝ) ≤ 16 * n * z0 := by
    have h3 : M < 8 * n * (z0 + 1) := by
      rw [hz0]; exact Nat.lt_mul_div_succ M (by omega)
    have h4 : 1 ≤ z0 := by
      rw [hz0, Nat.le_div_iff_mul_le (by omega)]; omega
    have : M ≤ 16 * n * z0 := by nlinarith
    exact_mod_cast this
  have hz : (0 : ℝ) < z0 := by
    by_contra h3
    have : (z0 : ℝ) = 0 := le_antisymm (not_lt.1 h3) (by positivity)
    rw [this] at h2; linarith
  set l : ℝ := 2 * n / (w * z0 ^ 2) with hl
  have hl0 : 0 ≤ l := by positivity
  have h3 := meet_pot hB (h := M / r) (l := l) (W := w) (by positivity) hl0 hw' h1
    (le_of_eq (by rw [hl]; field_simp)) w le_rfl hP
  have hd : (0 : ℝ) ≤ M / (n - 1) := div_nonneg hM'.le (by linarith)
  set f : ℝ := (y : ℝ) - x + M / (n - 1) with hf
  have hf0 : 0 ≤ f := by linarith
  refine h3.trans ?_
  have h4 := mul_le_mul_of_nonneg_left (cap_le (h := M / r) (by positivity) hf0) hl0
  have h5 : l * (4 * (M / r)) ≤ 2048 * r / M := by
    rw [hl, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hM']
    have h6 : (M : ℝ) ^ 2 ≤ 256 * n ^ 2 * z0 ^ 2 := by
      calc (M : ℝ) ^ 2 ≤ (16 * n * z0) ^ 2 := by gcongr
        _ = _ := by ring
    have h7 : r ^ 2 * w = (n : ℝ) ^ 3 := by rw [hr2]; field_simp
    have h8 : 2 * (n : ℝ) * (4 * (M / r)) * M = 8 * n * M ^ 2 / r := by ring
    rw [h8, div_le_iff₀ hr0]
    calc (8 * n * M ^ 2 : ℝ) ≤ 8 * n * (256 * n ^ 2 * z0 ^ 2) := by gcongr
      _ = 2048 * (n : ℝ) ^ 3 * (z0 : ℝ) ^ 2 := by ring
      _ = _ := by rw [← h7]; ring
  have h6 := mul_le_mul_of_nonneg_right h5 hf0
  unfold pot
  rw [div_self hw'.ne', sub_self, add_zero]
  calc f / (M / r) + l * cap (M / r) f ≤ r / M * f + 2048 * r / M * f := by
        have : f / (M / r) = r / M * f := by field_simp
        rw [this]
        have : l * (4 * (M / r) * f) = l * (4 * (M / r)) * f := by ring
        linarith
    _ = _ := by ring

lemma nxt_top {c : Fin n → ℕ} (hc : ∀ k, c k ≤ M) {x : ℕ} (hx : M ≤ x) : nxt M c x = M + 1 := by
  refine le_antisymm nxt_le ?_
  refine lt_nxt.2 ⟨le_rfl, fun k hk => ?_⟩
  have := hc k
  omega

/-- The second walker starts at the next key. -/
lemma meet_state (hM : 16 * n ≤ M) {B : ℕ} (hB : 4 * B ≤ 3 * M) {w : ℕ} (hw : 0 < w)
    (hn : 2 ≤ n) {K : ℝ} (hK : K = 2049 * √((n : ℝ) ^ 3 / w) / M) {A : Fin n → Finset ℕ}
    {j : Fin n} {x : ℕ} (hS : State M A j x) :
    cav A (fun c => val M (hop2 M) (apart B) w c (x, nxt M c x)) ≤
      K * (M / (n - 1) + (M / n + 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hxM := hS.le
  have hM' : (0 : ℝ) < M := by exact_mod_cast hS.pos
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hd : (0 : ℝ) ≤ M / (n - 1) := div_nonneg hM'.le (by linarith)
  have h2 : cav A (fun c => val M (hop2 M) (apart B) w c (x, nxt M c x)) ≤
      cav A (fun c => (fun y : ℕ => K * |(y : ℝ) - x| + K * (M / (n - 1))) (nxt M c x)) := by
    refine cav_hop (G := fun y c => val M (hop2 M) (apart B) w c (x, y))
      (F := fun y : ℕ => K * |(y : ℝ) - x| + K * (M / (n - 1))) ?_ ?_ ?_
      (fun _ _ _ => by positivity) hxM
    · intro y k hxy hyM hk
      by_cases hne2 : ∀ l, (hopped A x y k l).Nonempty
      swap
      · push Not at hne2
        obtain ⟨l, hl⟩ := hne2
        rw [cav_of_empty hl]; positivity
      have hkj : k ≠ j := by
        rintro rfl
        rw [hS.self, mem_singleton] at hk; omega
      have hP : Pair M (hopped A x y k) j k x y := by
        refine ⟨hkj.symm, hxy, ?_, by simp [hopped], ?_, ?_, hne2⟩
        · rw [hopped, update_of_ne hkj.symm, hS.self]
          ext a; simp only [mem_sdiff, mem_singleton, mem_Ioc]; omega
        · intro l
          by_cases hl : l = k
          · subst hl
            simp only [hopped, update_self, singleton_subset_iff]
            exact hS.sub _ hk
          · simp only [hopped, ne_eq, hl, not_false_eq_true, update_of_ne]
            exact sdiff_subset.trans (hS.sub l)
        · intro l hlj hlk b hb
          rw [mem_Ioc] at hb
          simp only [hopped, ne_eq, hlk, not_false_eq_true, update_of_ne, mem_sdiff, mem_Ioc]
          exact ⟨hS.up l hlj (by rw [mem_Ioc]; omega), by omega⟩
      refine (meet_num hM hB hw hP).trans (le_of_eq ?_)
      have : (0 : ℝ) ≤ (y : ℝ) - x := by rw [sub_nonneg]; exact_mod_cast hxy.le
      rw [abs_of_nonneg this, hK]; ring
    · intro c hc _
      have h0 : val M (hop2 M) (apart B) w c (x, M + 1) = 0 := by
        refine val_apart w ?_ (Or.inr (by simp only; omega))
        rw [Fintype.mem_piFinset] at hc
        exact fun a => hS.sub a (hc a)
      rw [h0]; positivity
    · intro y c hc
      exact val_eq_zero hc _
  refine h2.trans ?_
  rw [cav_nxt hS.ne hxM (fun y : ℕ => K * |(y : ℝ) - x| + K * (M / (n - 1)))]
  have h3 : ∑ z ∈ range (M + 1 - x), gapP A x z *
      ((K * |((x + z + 1 : ℕ) : ℝ) - x| + K * (M / (n - 1))) -
        (K * |((x + z : ℕ) : ℝ) - x| + K * (M / (n - 1)))) =
      K * ∑ z ∈ range (M + 1 - x), gapP A x z := by
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have e1 : ((x + z + 1 : ℕ) : ℝ) - x = z + 1 := by push_cast; ring
    have e2 : ((x + z : ℕ) : ℝ) - x = z := by push_cast; ring
    rw [e1, e2, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    ring
  have h4 := mul_le_mul_of_nonneg_left (hS.sum_gap_le hn) hK0
  rw [h3]
  simp only [sub_self, abs_zero, mul_zero, zero_add]
  linarith

/-- Two walkers from the first two keys above a level. -/
theorem meet0 (hn : 2 ≤ n) (hM : 16 * n ≤ M) {a : ℕ} (ha : a ≤ M) {B : ℕ} (hB : 4 * B ≤ 3 * M) {w : ℕ} (hw : 0 < w) :
    cav (full n M) (fun c => val M (hop2 M) (apart B) w c (nxt M c a, nxt M c (nxt M c a))) ≤
      8196 * √((n : ℝ) / w) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM0 : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hMn : (16 : ℝ) * n ≤ M := by exact_mod_cast hM
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨K, hK⟩ : ∃ K, K = 2049 * √((n : ℝ) ^ 3 / w) / M := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hd : (0 : ℝ) ≤ M / (n - 1) := div_nonneg hM'.le (by linarith)
  have hE0 : 0 ≤ K * (M / (n - 1) + (M / n + 1)) := by positivity
  have h1 : cav (full n M) (fun c => val M (hop2 M) (apart B) w c
      (nxt M c a, nxt M c (nxt M c a))) ≤
        cav (full n M) (fun _ => K * (M / (n - 1) + (M / n + 1))) := by
    refine cav_hop (G := fun x c => val M (hop2 M) (apart B) w c (x, nxt M c x))
      (F := fun _ => K * (M / (n - 1) + (M / n + 1))) ?_ ?_ ?_ (fun _ _ _ => hE0) ha
    · intro x j hx hxM _
      by_cases hne : ∀ l, (hopped (full n M) a x j l).Nonempty
      · exact meet_state hM hB hw hn hK (state_start hM0 a hx hxM hne)
      · push Not at hne
        obtain ⟨l, hl⟩ := hne
        rw [cav_of_empty hl]; exact hE0
    · intro c hc hx
      rw [Fintype.mem_piFinset] at hc
      have hc' : ∀ k, c k ∈ Icc 1 M := hc
      have h0 : val M (hop2 M) (apart B) w c (M + 1, nxt M c (M + 1)) = 0 :=
        val_apart w hc' (Or.inl (nxt_top (fun k => (mem_Icc.1 (hc' k)).2) (by omega)).symm)
      exact h0.le.trans hE0
    · intro y c hc
      exact val_eq_zero hc _
  refine h1.trans ((cav_const (full_ne hM0) _).le.trans ?_)
  have h2 : M / ((n : ℝ) - 1) + (M / n + 1) ≤ 4 * (M / n) := by
    have h3 : (M : ℝ) / (n - 1) ≤ 2 * (M / n) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) hn0]; nlinarith
    have h4 : (1 : ℝ) ≤ M / n := by rw [one_le_div hn0]; linarith
    linarith
  have h3 : √((n : ℝ) ^ 3 / w) = n * √((n : ℝ) / w) := by
    have : (n : ℝ) ^ 3 / w = n ^ 2 * (n / w) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le]
  calc _ ≤ K * (4 * (M / n)) := by gcongr
    _ = _ := by rw [hK, h3]; field_simp; norm_num

/-! ### One walker from the smallest key -/

lemma th_le (hn : 2 ≤ n) (hM : n ^ 2 ≤ M) : th n M ≤ 6 * (M / n ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM' : (n : ℝ) ^ 2 ≤ M := by exact_mod_cast hM
  have hn0 : (0 : ℝ) < n := by linarith
  have h0 : (0 : ℝ) ≤ M := by positivity
  have h1 : (M : ℝ) / (n * (n - 1)) ≤ 2 * (M / n ^ 2) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by nlinarith) (by positivity)]
    have : (0 : ℝ) ≤ M * n * (n - 2) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : (1 : ℝ) ≤ M / n ^ 2 := by rw [one_le_div (by positivity)]; exact hM'
  unfold th; linarith

lemma slow_num (hn : 2 ≤ n) (hM : n ^ 2 ≤ M) {w : ℕ} (hw : w ≤ n ^ 2) :
    th n M * (n - 1) * (M / n + 1) + w * rh n M ≤ 30 * M ^ 2 / n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM' : (n : ℝ) ^ 2 ≤ M := by exact_mod_cast hM
  have hn0 : (0 : ℝ) < n := by linarith
  have hM0 : (0 : ℝ) < M := by nlinarith
  have hw' : (w : ℝ) ≤ n ^ 2 := by exact_mod_cast hw
  set u : ℝ := M / n with hu
  have hun : n * u = M := by rw [hu]; field_simp
  have hnu : (n : ℝ) ≤ u := by rw [hu, le_div_iff₀ hn0]; nlinarith
  have hu0 : 0 < u := by linarith
  have ht0 := th_nonneg (M := M) hn
  have ht : th n M * n ≤ 6 * u := by
    have h1 := mul_le_mul_of_nonneg_right (th_le hn hM) hn0.le
    have : 6 * ((M : ℝ) / n ^ 2) * n = 6 * u := by rw [hu]; field_simp
    linarith
  have h1 : th n M * (n - 1) * (u + 1) ≤ 12 * u ^ 2 := by
    calc _ ≤ th n M * n * (u + u) := by gcongr <;> linarith
      _ ≤ 6 * u * (u + u) := by gcongr
      _ = _ := by ring
  have h2 : 2 * (M : ℝ) ^ 2 / (n * (n + 1)) ≤ 2 * u ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← hun]
    have : 0 ≤ u ^ 2 * n := by positivity
    nlinarith
  have h3 : 2 * (M : ℝ) ≤ 2 * u ^ 2 := by rw [← hun]; nlinarith
  have h4 : u ≤ u ^ 2 := by nlinarith
  have h5 : (1 : ℝ) ≤ u ^ 2 := by nlinarith
  have h6 : n * rh n M ≤ 18 * u ^ 2 := by
    have : n * rh n M = (2 * (M : ℝ) ^ 2 / (n * (n + 1)) + 2 * M + M / n + 1) +
        th n M * (n - 1) * (M / n + 1) := by unfold rh; field_simp
    rw [this, ← hu]; linarith
  have h7 := rh_nonneg (M := M) hn
  have h8 : (w : ℝ) * rh n M ≤ n * (18 * u ^ 2) := by
    calc _ ≤ (n : ℝ) ^ 2 * rh n M := by gcongr
      _ = n * (n * rh n M) := by ring
      _ ≤ _ := by gcongr
  have h9 : 30 * (M : ℝ) ^ 2 / n = 30 * n * u ^ 2 := by
    rw [← hun]; field_simp
  rw [h9]
  have h10 : 0 ≤ u ^ 2 := by positivity
  nlinarith

/-- The walker is rarely far behind. -/
theorem slowP (hn : 2 ≤ n) (hM : n ^ 2 ≤ M) {w : ℕ} (hw : w ≤ n ^ 2) {a d : ℝ} (hd : 0 < d)
    (ha : a + d ≤ w * (M / n ^ 2)) :
    cav (full n M) (fun c => val M (hop1 M) (fun y : ℕ => if (y : ℝ) ≤ a then 1 else 0) w c
      (nxt M c 0)) ≤ 30 * M ^ 2 / (n * d ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hw' : (w : ℝ) ≤ n ^ 2 := by exact_mod_cast hw
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  set m : ℝ := w * (M / n ^ 2) with hm
  have hmM : m ≤ M := by
    have : (n : ℝ) ^ 2 * (M / n ^ 2) = M := by field_simp
    calc m ≤ (n : ℝ) ^ 2 * (M / n ^ 2) := by rw [hm]; gcongr
      _ = M := this
  have h1 := slow0 hM0 hn hmM w
  rw [← hm, sub_self, max_self] at h1
  have h2 := slow_num hn hM hw
  have h3 : ∀ y : ℕ, (if (y : ℝ) ≤ a then (1 : ℝ) else 0) ≤
      (1 / d ^ 2) * max (m - y) 0 ^ 2 := by
    intro y
    split_ifs with hy
    · have h4 : d ≤ max (m - y) 0 := le_trans (by linarith) (le_max_left _ _)
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
      gcongr
    · positivity
  calc _ ≤ cav (full n M) (fun c => (1 / d ^ 2) *
          val M (hop1 M) (fun y : ℕ => max (m - y) 0 ^ 2) w c (nxt M c 0)) := by
        refine cav_mono fun c _ => ?_
        rw [← val_const_mul]
        exact val_mono h3 w c _
    _ ≤ (1 / d ^ 2) * (30 * M ^ 2 / n) := by
        rw [cav_const_mul]
        gcongr
        linarith
    _ = _ := by field_simp

lemma exp_sub_sq_le {t : ℝ} (ht : 0 ≤ t) : Real.exp (t - t ^ 2) ≤ 1 + t := by
  have h1 := Real.add_one_le_exp (-(t - t ^ 2))
  have h2 : 0 < 1 - t + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have h3 : Real.exp (t - t ^ 2) * Real.exp (-(t - t ^ 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (t - t ^ 2)
  have h5 : Real.exp (t - t ^ 2) * (1 - t + t ^ 2) ≤ 1 := by
    calc _ ≤ Real.exp (t - t ^ 2) * Real.exp (-(t - t ^ 2)) := by gcongr; linarith
      _ = 1 := h3
  have h6 : (1 + t) * (1 - t + t ^ 2) = 1 + t ^ 3 := by ring
  have h7 : 0 ≤ t ^ 3 := by positivity
  by_contra h8
  push Not at h8
  have := mul_lt_mul_of_pos_right h8 h2
  linarith

/-- The walker is rarely far ahead. -/
theorem fastE (hn : 16 ≤ n) (hM : n ^ 2 ≤ M) {a : ℕ} (ha : a ≤ M) {w : ℕ} (hw : w ≤ n ^ 2)
    {b : ℕ} {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hb : (w / (n : ℝ) ^ 2 + d) * M ≤ b) :
    cav (full n M) (fun c => val M (hop1 M) (fun y : ℕ => if a + b ≤ y then 1 else 0) w c
      (nxt M c a)) ≤ Real.exp (5 - d * √n) := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM' : (n : ℝ) ^ 2 ≤ M := by exact_mod_cast hM
  have hw' : (w : ℝ) ≤ n ^ 2 := by exact_mod_cast hw
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  set l : ℝ := √n with hl
  have hl2 : l ^ 2 = n := Real.sq_sqrt hn0.le
  have hl4 : 4 ≤ l := by rw [hl]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hln : 4 * l ≤ n := by nlinarith
  have hl1 : l < n - 1 := by linarith
  set k : ℝ := l / M * ((M + n - 1) / (n - 1 - l)) with hk
  have hden : (0 : ℝ) < n - 1 - l := by linarith
  have hk0 : 0 ≤ k := by
    have : (0 : ℝ) < M + n - 1 := by linarith
    positivity
  have hkn : k * n ≤ l + 3 := by
    have h1 : k = l * (M + n - 1) / (M * (n - 1 - l)) := by rw [hk]; field_simp
    rw [h1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2 : l * (M + n - 1) * n ≤ l * (M * (1 + 1 / n)) * n := by
      gcongr
      have : (M : ℝ) * (1 + 1 / n) = M + M / n := by ring
      rw [this]
      have : (n : ℝ) ≤ M / n := by rw [le_div_iff₀ hn0]; nlinarith
      linarith
    have h3 : l * (M * (1 + 1 / n)) * n = M * (l * (n + 1)) := by field_simp
    have h4 : l * (n + 1) ≤ (l + 3) * (n - 1 - l) := by nlinarith
    calc _ ≤ _ := h2
      _ = M * (l * (n + 1)) := h3
      _ ≤ M * ((l + 3) * (n - 1 - l)) := by gcongr
      _ = _ := by ring
  have hk1 : k ≤ 1 := by
    have : k * n ≤ 1 * n := by linarith
    exact le_of_mul_le_mul_right this hn0
  set μ : ℝ := w / (n : ℝ) ^ 2 with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one (by positivity)]; exact hw'
  have hup : (1 + k) * (1 + k / n) ^ w ≤ Real.exp (μ * l + 4) := by
    have h1 : 1 + k ≤ Real.exp k := by have := Real.add_one_le_exp k; linarith
    have h2 : (1 + k / n) ^ w ≤ Real.exp (w * (k / n)) := by
      rw [Real.exp_nat_mul]
      gcongr
      have := Real.add_one_le_exp (k / n); linarith
    have h3 : (w : ℝ) * (k / n) = μ * (k * n) := by rw [hμ]; field_simp
    calc _ ≤ Real.exp k * Real.exp (w * (k / n)) := by gcongr
      _ = Real.exp (k + μ * (k * n)) := by rw [← Real.exp_add, h3]
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have : μ * (k * n) ≤ μ * (l + 3) := by gcongr
        nlinarith
  set t : ℝ := l / M with ht
  have ht0 : 0 ≤ t := by positivity
  have hlow : Real.exp ((μ + d) * l - 1) ≤ (1 + t) ^ b := by
    have h1 : Real.exp (b * (t - t ^ 2)) ≤ (1 + t) ^ b := by
      rw [Real.exp_nat_mul]
      gcongr
      exact exp_sub_sq_le ht0
    refine le_trans ?_ h1
    gcongr
    have htM : t * M = l := by rw [ht]; field_simp
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hM0']; nlinarith
    have h2 : 0 ≤ t - t ^ 2 := by nlinarith
    have h3 : (μ + d) * M * (t - t ^ 2) ≤ b * (t - t ^ 2) := by gcongr
    have h4 : (μ + d) * M * (t - t ^ 2) = (μ + d) * l - (μ + d) * (l * t) := by
      rw [← htM]; ring
    have h5 : l * t ≤ 1 / 2 := by
      have : l * t = n / M := by rw [ht, mul_div_assoc', ← pow_two, hl2]
      rw [this, div_le_iff₀ hM0']; nlinarith
    have h6 : (μ + d) * (l * t) ≤ 2 * (1 / 2) := by gcongr; linarith
    linarith
  have hpos : (0 : ℝ) < (1 + t) ^ (a + b) := by positivity
  have hpos1 : (0 : ℝ) < (1 + t) ^ a := by positivity
  have h3 : ∀ y : ℕ, (if a + b ≤ y then (1 : ℝ) else 0) ≤ (1 / (1 + t) ^ (a + b)) * (1 + t) ^ y := by
    intro y
    split_ifs with hy
    · rw [one_div, inv_mul_eq_div, one_le_div hpos]
      exact pow_le_pow_right₀ (by linarith) hy
    · positivity
  have h1 := fast0 hM0 (by omega : 2 ≤ n) ha (by linarith : 0 ≤ l) hl1 w
  calc _ ≤ cav (full n M) (fun c => (1 / (1 + t) ^ (a + b)) *
          val M (hop1 M) (fun y : ℕ => (1 + t) ^ y) w c (nxt M c a)) := by
        refine cav_mono fun c _ => ?_
        rw [← val_const_mul]
        exact val_mono h3 w c _
    _ ≤ (1 / (1 + t) ^ (a + b)) * ((1 + t) ^ a * Real.exp (μ * l + 4)) := by
        rw [cav_const_mul]
        gcongr
        refine h1.trans ?_
        gcongr
    _ = (1 / (1 + t) ^ b) * Real.exp (μ * l + 4) := by rw [pow_add]; field_simp
    _ ≤ (1 / Real.exp ((μ + d) * l - 1)) * Real.exp (μ * l + 4) := by gcongr
    _ = _ := by
        rw [one_div, ← Real.exp_neg, ← Real.exp_add]
        congr 1; ring

lemma exp_neg_le {u : ℝ} (hu : 0 < u) : Real.exp (5 - u) ≤ 500 / u ^ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hu.le
  have h2 : Real.exp 5 ≤ 243 := by
    have h3 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    rw [h3]
    calc _ ≤ (3 : ℝ) ^ 5 := by gcongr
      _ = 243 := by norm_num
  rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have h5 : u ^ 2 / 2 ≤ Real.exp u := by linarith
  have h6 : 0 ≤ u ^ 2 := by positivity
  nlinarith

theorem fastP (hn : 16 ≤ n) (hM : n ^ 2 ≤ M) {a : ℕ} (ha : a ≤ M) {w : ℕ} (hw : w ≤ n ^ 2)
    {b : ℕ} {d : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hb : (w / (n : ℝ) ^ 2 + d) * M ≤ b) :
    cav (full n M) (fun c => val M (hop1 M) (fun y : ℕ => if a + b ≤ y then 1 else 0) w c
      (nxt M c a)) ≤ 500 / (n * d ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine (fastE hn hM ha hw hd.le hd1 hb).trans ?_
  refine (exp_neg_le (by positivity)).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt hn0.le, mul_comm]

end HD
