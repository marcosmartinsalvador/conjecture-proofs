import Mathlib

/-! The noise: the law `exp (-|v| / m) / Z` on the circle `ZMod N`, where `|v|` is the distance to 0. -/

namespace WallLower

open Finset

noncomputable section

variable {N : ℕ} [NeZero N]

/-- distance to 0 on the circle -/
def nm (v : ZMod N) : ℕ := v.valMinAbs.natAbs

lemma nm_neg (v : ZMod N) : nm (-v) = nm v := ZMod.natAbs_valMinAbs_neg v

lemma nm_zero : nm (0 : ZMod N) = 0 := by simp [nm]

lemma nm_add (v w : ZMod N) : nm (v + w) ≤ nm v + nm w := by
  unfold nm; exact (ZMod.natAbs_valMinAbs_add_le v w).trans (Int.natAbs_add_le _ _)

lemma nm_cast (j : ℕ) : nm (j : ZMod N) ≤ j := by
  unfold nm
  have h := ZMod.valMinAbs_natAbs_eq_min (j : ZMod N)
  rw [h, ZMod.val_natCast]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

/-- every point is plus or minus its distance to 0 -/
lemma eq_nm (v : ZMod N) : v = (nm v : ZMod N) ∨ v = -(nm v : ZMod N) := by
  have h : ((v.valMinAbs : ℤ) : ZMod N) = v := ZMod.coe_valMinAbs v
  unfold nm
  rcases Int.natAbs_eq v.valMinAbs with h1 | h1
  · left
    conv_lhs => rw [← h, h1]
    rw [Int.cast_natCast]
  · right
    conv_lhs => rw [← h, h1]
    rw [Int.cast_neg, Int.cast_natCast]

lemma nm_lt (v : ZMod N) : nm v < N := by
  unfold nm
  rw [ZMod.valMinAbs_natAbs_eq_min]
  exact lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt v)

/-- a sum over the circle, by distance -/
lemma sum_nm_le (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) :
    ∑ v : ZMod N, F (nm v) ≤ 2 * ∑ j ∈ range N, F j := by
  classical
  have h1 : ∑ v : ZMod N, F (nm v)
      = ∑ j ∈ range N, ∑ v ∈ univ.filter (fun v : ZMod N => nm v = j), F (nm v) :=
    (sum_fiberwise_of_maps_to (fun v _ => mem_range.2 (nm_lt v)) _).symm
  rw [h1, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h2 : ∑ v ∈ univ.filter (fun v : ZMod N => nm v = j), F (nm v)
      = #(univ.filter (fun v : ZMod N => nm v = j)) * F j := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (hF j)
  have h3 : univ.filter (fun v : ZMod N => nm v = j) ⊆ {(j : ZMod N), -(j : ZMod N)} := by
    intro v hv
    have h4 := (mem_filter.1 hv).2
    have := eq_nm v
    rw [h4] at this
    simpa using this
  have h4 := (card_le_card h3).trans card_le_two
  exact_mod_cast h4

/-- unnormalised weight -/
def ew (m : ℝ) (v : ZMod N) : ℝ := Real.exp (-(nm v / m))

lemma ew_pos (m : ℝ) (v : ZMod N) : 0 < ew m v := Real.exp_pos _

variable (N) in
def ZZ (m : ℝ) : ℝ := ∑ v : ZMod N, ew m v

lemma ZZ_pos (m : ℝ) : 0 < ZZ N m := sum_pos (fun v _ => ew_pos m v) univ_nonempty

/-- the law -/
def pw (m : ℝ) (v : ZMod N) : ℝ := ew m v / ZZ N m

lemma pw_pos (m : ℝ) (v : ZMod N) : 0 < pw m v := div_pos (ew_pos _ _) (ZZ_pos _)

lemma pw_sum (m : ℝ) : ∑ v : ZMod N, pw m v = 1 := by
  unfold pw; rw [← sum_div]; exact div_self (ZZ_pos m).ne'

lemma pw_neg (m : ℝ) (v : ZMod N) : pw m (-v) = pw m v := by unfold pw ew; rw [nm_neg]

/-- a geometric sum -/
lemma geom_le {m : ℝ} (hm : 0 < m) (n : ℕ) : ∑ j ∈ range n, Real.exp (-(j / m)) ≤ m + 1 := by
  set r := Real.exp (-(1 / m)) with hr
  have h0 : 0 < 1 / m := by positivity
  have hr1 : r < 1 := by rw [hr]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hr0 : 0 < r := Real.exp_pos _
  have e : ∀ j : ℕ, Real.exp (-(j / m)) = r ^ j := by
    intro j; rw [hr, ← Real.exp_nat_mul]; congr 1; ring
  simp_rw [e]
  have h1 := geom_sum_eq hr1.ne n
  have h2 : ∑ i ∈ range n, r ^ i ≤ 1 / (1 - r) := by
    rw [h1, ← neg_div_neg_eq]
    refine div_le_div_of_nonneg_right ?_ (by linarith) |>.trans (le_of_eq ?_) (b := 1 / (-(r - 1)))
    · have := pow_nonneg hr0.le n; linarith
    · congr 1; ring
  refine h2.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h3 : r * (1 + 1 / m) ≤ 1 := by
    have h4 := Real.add_one_le_exp (1 / m)
    have h5 : r * Real.exp (1 / m) = 1 := by rw [hr, ← Real.exp_add]; simp
    nlinarith
  have h6 : r * (m + 1) ≤ m := by
    have : r * (m + 1) = m * (r * (1 + 1 / m)) := by field_simp
    rw [this]; nlinarith
  linarith

lemma ZZ_le {m : ℝ} (hm : 0 < m) : ZZ N m ≤ 2 * (m + 1) := by
  refine (sum_nm_le (fun j => Real.exp (-(j / m))) fun j => (Real.exp_pos _).le).trans ?_
  have := geom_le hm N
  linarith

/-- the law is spread over about `m` points -/
lemma le_ZZ {m : ℕ} (hm : 0 < m) (hN : m ≤ N) : (m : ℝ) / 3 ≤ ZZ N m := by
  classical
  have h1 : ∑ j ∈ range m, (1 / 3 : ℝ) ≤ ∑ j ∈ range m, ew (m : ℝ) (j : ZMod N) := by
    refine sum_le_sum fun j hj => ?_
    have h2 : (nm (j : ZMod N) : ℝ) / m ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hm)]
      exact_mod_cast (nm_cast j).trans (mem_range.1 hj).le
    have h3 : Real.exp (-1) ≤ ew (m : ℝ) (j : ZMod N) := Real.exp_le_exp.2 (by linarith)
    have h4 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by have := Real.exp_one_lt_d9; linarith)
    linarith
  have h5 : ∑ j ∈ range m, ew (m : ℝ) (j : ZMod N) ≤ ZZ N m := by
    have hinj : Set.InjOn (fun j : ℕ => (j : ZMod N)) (range m : Finset ℕ) := by
      intro a ha b hb hab
      have ha := mem_range.1 (mem_coe.1 ha)
      have hb := mem_range.1 (mem_coe.1 hb)
      have := (ZMod.natCast_eq_natCast_iff' a b N).1 hab
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rw [← sum_image (f := fun v => ew (m : ℝ) v) hinj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => (ew_pos _ v).le
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  linarith

/-- average distance to 0 -/
lemma mean_nm {m : ℕ} (hm : 0 < m) (hN : m ≤ N) : ∑ v : ZMod N, pw (m : ℝ) v * nm v ≤ 36 * m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∀ v : ZMod N, ew (m : ℝ) v * nm v ≤ 2 * m * Real.exp (-((nm v : ℝ) / (2 * m))) := by
    intro v
    set x : ℝ := nm v / (2 * m) with hx
    have h2 : ew (m : ℝ) v = Real.exp (-x) * Real.exp (-x) := by
      unfold ew; rw [← Real.exp_add]; congr 1; rw [hx]; field_simp; ring
    have h3 : (nm v : ℝ) = 2 * m * x := by rw [hx]; field_simp
    have h4 : x * Real.exp (-x) ≤ 1 := by
      have := Real.add_one_le_exp x
      have h5 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-x)]
    rw [h2]
    have h6 := Real.exp_pos (-x)
    calc Real.exp (-x) * Real.exp (-x) * (nm v : ℝ)
        = 2 * m * (Real.exp (-x) * (x * Real.exp (-x))) := by rw [h3]; ring
      _ ≤ 2 * m * (Real.exp (-x) * 1) := by gcongr
      _ = _ := by ring
  have h2 : ∑ v : ZMod N, ew (m : ℝ) v * nm v ≤ 2 * m * (2 * (2 * m + 1)) := by
    refine (sum_le_sum fun v _ => h1 v).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ZZ_le (N := N) (m := 2 * m) (by positivity)) (by positivity)
  have h3 := le_ZZ (N := N) hm hN
  have h4 : ∑ v : ZMod N, pw (m : ℝ) v * nm v = (∑ v : ZMod N, ew (m : ℝ) v * nm v) / ZZ N m := by
    unfold pw; rw [sum_div]; exact sum_congr rfl fun v _ => by ring
  rw [h4, div_le_iff₀ (ZZ_pos _)]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine h2.trans ?_
  nlinarith

/-- second differences of the distance -/
lemma nm_second (v d : ZMod N) : (nm (v + d) : ℝ) + nm (v - d) - 2 * nm v
    ≤ if nm v < nm d then 2 * (nm d : ℝ) else 0 := by
  have h1 : nm (v + d) ≤ nm v + nm d := nm_add v d
  have h2 : nm (v - d) ≤ nm v + nm d := by rw [sub_eq_add_neg, ← nm_neg d]; exact nm_add v (-d)
  split_ifs with h
  · have h1' : (nm (v + d) : ℝ) ≤ nm v + nm d := by exact_mod_cast h1
    have h2' : (nm (v - d) : ℝ) ≤ nm v + nm d := by exact_mod_cast h2
    linarith
  · push_neg at h
    have key : nm (v + d) ≤ nm v - nm d ∨ nm (v - d) ≤ nm v - nm d := by
      have e : ((nm v - nm d : ℕ) : ZMod N) = (nm v : ZMod N) - (nm d : ZMod N) := Nat.cast_sub h
      have h3 := nm_cast (N := N) (nm v - nm d)
      rw [e] at h3
      have h4 : nm (-((nm v : ZMod N) - (nm d : ZMod N))) ≤ nm v - nm d := by rwa [nm_neg]
      rcases eq_nm v with a | a <;> rcases eq_nm d with b | b
      · right; convert h3 using 2; linear_combination a - b
      · left; convert h3 using 2; linear_combination a + b
      · left; convert h4 using 2; linear_combination a + b
      · right; convert h4 using 2; linear_combination a - b
    rcases key with h5 | h5
    · have : nm (v + d) + nm (v - d) ≤ 2 * nm v := by omega
      have : (nm (v + d) : ℝ) + nm (v - d) ≤ 2 * nm v := by exact_mod_cast this
      linarith
    · have : nm (v + d) + nm (v - d) ≤ 2 * nm v := by omega
      have : (nm (v + d) : ℝ) + nm (v - d) ≤ 2 * nm v := by exact_mod_cast this
      linarith

/-- a shift by at most 2 can hardly be seen -/
lemma pw_kl {m : ℕ} (hm : 0 < m) (hN : m ≤ N) (d : ZMod N) (hd : nm d ≤ 2) :
    ∑ v : ZMod N, pw (m : ℝ) v * (Real.log (pw (m : ℝ) v) - Real.log (pw (m : ℝ) (v + d)))
      ≤ 24 / (m : ℝ) ^ 2 := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hZ := ZZ_pos (N := N) (m : ℝ)
  have e1 : ∀ v : ZMod N, Real.log (pw (m : ℝ) v) - Real.log (pw (m : ℝ) (v + d))
      = ((nm (v + d) : ℝ) - nm v) / m := by
    intro v
    unfold pw ew
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne',
      Real.log_exp, Real.log_exp]
    ring
  have e2 : ∑ v : ZMod N, pw (m : ℝ) v * (nm (v + d) : ℝ)
      = ∑ v : ZMod N, pw (m : ℝ) v * (nm (v - d) : ℝ) := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
    refine sum_congr rfl fun v _ => ?_
    simp only [Equiv.neg_apply]
    rw [pw_neg, ← nm_neg (v - d)]
    congr 3; abel
  have e3 : ∑ v : ZMod N, pw (m : ℝ) v * (Real.log (pw (m : ℝ) v) - Real.log (pw (m : ℝ) (v + d)))
      = 1 / (2 * m) * ∑ v : ZMod N, pw (m : ℝ) v *
        ((nm (v + d) : ℝ) + nm (v - d) - 2 * nm v) := by
    have : ∑ v : ZMod N, pw (m : ℝ) v * ((nm (v + d) : ℝ) + nm (v - d) - 2 * nm v)
        = 2 * ∑ v : ZMod N, pw (m : ℝ) v * ((nm (v + d) : ℝ) - nm v) := by
      have h1 : ∀ v : ZMod N, pw (m : ℝ) v * ((nm (v + d) : ℝ) + nm (v - d) - 2 * nm v)
          = pw (m : ℝ) v * (nm (v + d) : ℝ) + pw (m : ℝ) v * (nm (v - d) : ℝ)
            - 2 * (pw (m : ℝ) v * nm v) := fun v => by ring
      simp_rw [h1, mul_sub, sum_sub_distrib, sum_add_distrib]
      rw [← e2, ← mul_sum]; ring
    rw [this, mul_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [e1]; field_simp
  have h2 : ∑ v : ZMod N, pw (m : ℝ) v * ((nm (v + d) : ℝ) + nm (v - d) - 2 * nm v)
      ≤ 16 / ZZ N m := by
    have h3 : ∀ v : ZMod N, pw (m : ℝ) v * ((nm (v + d) : ℝ) + nm (v - d) - 2 * nm v)
        ≤ if nm v < 2 then 4 / ZZ N m else 0 := by
      intro v
      have h4 : pw (m : ℝ) v ≤ 1 / ZZ N m := by
        unfold pw ew
        refine div_le_div_of_nonneg_right ?_ hZ.le
        rw [Real.exp_le_one_iff]
        have : (0 : ℝ) ≤ nm v / m := by positivity
        linarith
      have h5 := pw_pos (m : ℝ) v
      have h6 := nm_second v d
      have h7 : (nm d : ℝ) ≤ 2 := by exact_mod_cast hd
      by_cases h8 : nm v < 2
      · rw [if_pos h8]
        have h9 : (nm (v + d) : ℝ) + nm (v - d) - 2 * nm v ≤ 4 := by
          refine h6.trans ?_; split_ifs <;> linarith
        calc _ ≤ pw (m : ℝ) v * 4 := mul_le_mul_of_nonneg_left h9 h5.le
          _ ≤ 1 / ZZ N m * 4 := by linarith
          _ = _ := by ring
      · rw [if_neg h8]
        rw [if_neg (by omega)] at h6
        exact mul_nonpos_of_nonneg_of_nonpos h5.le h6
    refine (sum_le_sum fun v _ => h3 v).trans ?_
    have h4 := sum_nm_le (N := N) (fun j => if j < 2 then 4 / ZZ N m else 0)
      fun j => by split_ifs <;> positivity
    refine h4.trans ?_
    have h5 : ∑ j ∈ range N, (if j < 2 then 4 / ZZ N m else 0)
        ≤ ∑ j ∈ range 2, 4 / ZZ N m := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => by positivity
      exact mem_range.2 (mem_filter.1 hj).2
    rw [sum_const, card_range, nsmul_eq_mul] at h5
    calc _ ≤ 2 * ((2 : ℕ) * (4 / ZZ N m)) := by linarith
      _ = _ := by push_cast; ring
  rw [e3]
  have h3 := le_ZZ (N := N) hm hN
  calc _ ≤ 1 / (2 * m) * (16 / ZZ N m) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 1 / (2 * m) * (16 / (m / 3)) := by gcongr
    _ = _ := by field_simp; norm_num

/-- chance that `ζ + y` lies in the first half of the circle -/
def GG (M : ℕ) (m : ℝ) (y : ZMod N) : ℝ := ∑ ζ : ZMod N, pw m ζ * if (ζ + y).val < M then 1 else 0

lemma GG_eq {M : ℕ} (hM : M ≤ N) (m : ℝ) (y : ZMod N) :
    GG M m y = ∑ j ∈ range M, pw m ((j : ZMod N) - y) := by
  have h1 : GG M m y = ∑ u : ZMod N, pw m (u - y) * if u.val < M then 1 else 0 := by
    unfold GG
    rw [← Equiv.sum_comp (Equiv.addRight y) fun u => pw m (u - y) * if u.val < M then 1 else 0]
    exact sum_congr rfl fun ζ _ => by
      simp only [Equiv.coe_addRight, add_sub_cancel_right]; rfl
  rw [h1]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  symm
  refine sum_nbij (fun j => (j : ZMod N)) ?_ ?_ ?_ fun j _ => rfl
  · intro j hj
    have := mem_range.1 hj
    simp only [mem_filter, mem_univ, true_and]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact this
  · intro a ha b hb hab
    have ha := mem_range.1 (mem_coe.1 ha)
    have hb := mem_range.1 (mem_coe.1 hb)
    have := (ZMod.natCast_eq_natCast_iff' a b N).1 hab
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · intro u hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu
    exact ⟨u.val, by simpa using hu, by simp⟩

lemma GG_diff {M : ℕ} (hM : M ≤ N) (m : ℝ) (y : ZMod N) :
    GG M m (y + 1) - GG M m y = pw m (y + 1) - pw m ((M : ZMod N) - (y + 1)) := by
  rw [GG_eq hM, GG_eq hM, ← sum_sub_distrib]
  have h1 : ∀ j ∈ range M, pw m ((j : ZMod N) - (y + 1)) - pw m ((j : ZMod N) - y)
      = pw m ((j : ZMod N) - (y + 1)) - pw m (((j + 1 : ℕ) : ZMod N) - (y + 1)) := by
    intro j _; congr 2; push_cast; ring
  rw [sum_congr rfl h1, sum_range_sub' fun j => pw m ((j : ZMod N) - (y + 1))]
  congr 1
  rw [Nat.cast_zero, zero_sub, pw_neg]

lemma nm_half {M : ℕ} (hN : N = 2 * M) : nm (M : ZMod N) = M := by
  have hM : 0 < M := by have := NeZero.pos N; omega
  unfold nm
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

/-- the bad side is there a little more often, where `y` is not too large -/
lemma GG_gain {M m : ℕ} (hN : N = 2 * M) (hm : 0 < m) (hM : 4 * m ≤ M) (y : ZMod N) :
    1 / 5 / ZZ N m - (if m < nm (y + 1) then 6 / 5 / ZZ N m else 0)
      ≤ GG M (m : ℝ) (y + 1) - GG M (m : ℝ) y := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hZ := ZZ_pos (N := N) (m : ℝ)
  rw [GG_diff (by omega)]
  have h1 : ∀ v : ZMod N, pw (m : ℝ) v ≤ 1 / ZZ N m := by
    intro v
    unfold pw ew
    refine div_le_div_of_nonneg_right ?_ hZ.le
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ nm v / m := by positivity
    linarith
  split_ifs with h
  · have h2 := pw_pos (m : ℝ) (y + 1)
    have h3 := h1 ((M : ZMod N) - (y + 1))
    have : 1 / 5 / ZZ N m - 6 / 5 / ZZ N m = - (1 / ZZ N m) := by ring
    linarith
  · push_neg at h
    have h2 : 3 * m ≤ nm ((M : ZMod N) - (y + 1)) := by
      have h3 := nm_add ((M : ZMod N) - (y + 1)) (y + 1)
      rw [sub_add_cancel, nm_half hN] at h3
      omega
    have h3 : 1 / 3 / ZZ N m ≤ pw (m : ℝ) (y + 1) := by
      unfold pw ew
      refine div_le_div_of_nonneg_right ?_ hZ.le
      have h4 : (nm (y + 1) : ℝ) / m ≤ 1 := by
        rw [div_le_one hm']; exact_mod_cast h
      have h5 : Real.exp (-1) ≤ Real.exp (-((nm (y + 1) : ℝ) / m)) :=
        Real.exp_le_exp.2 (by linarith)
      have h6 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) (by have := Real.exp_one_lt_d9; linarith)
      linarith
    have h4 : pw (m : ℝ) ((M : ZMod N) - (y + 1)) ≤ 1 / 8 / ZZ N m := by
      unfold pw ew
      refine div_le_div_of_nonneg_right ?_ hZ.le
      have h5 : (3 : ℝ) ≤ (nm ((M : ZMod N) - (y + 1)) : ℝ) / m := by
        rw [le_div_iff₀ hm']; exact_mod_cast h2
      have h6 : Real.exp (-((nm ((M : ZMod N) - (y + 1)) : ℝ) / m)) ≤ Real.exp (-3) :=
        Real.exp_le_exp.2 (by linarith)
      have h7 : Real.exp (-3) ≤ 1 / 8 := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        have h8 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        have h9 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h9]
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ _ := by gcongr
      linarith
    have h5 : (0 : ℝ) < 1 / ZZ N m := by positivity
    have e1 : 1 / 3 / ZZ N m - 1 / 8 / ZZ N m = 5 / 24 * (1 / ZZ N m) := by ring
    have e2 : 1 / 5 / ZZ N m = 1 / 5 * (1 / ZZ N m) := by ring
    rw [sub_zero, e2]
    linarith

lemma GG_nonneg (M : ℕ) (m : ℝ) (y : ZMod N) : 0 ≤ GG M m y :=
  sum_nonneg fun ζ _ => mul_nonneg (pw_pos m ζ).le (by split_ifs <;> norm_num)

lemma GG_le_one (M : ℕ) (m : ℝ) (y : ZMod N) : GG M m y ≤ 1 := by
  rw [← pw_sum (N := N) m]
  refine sum_le_sum fun ζ _ => ?_
  have := (pw_pos m ζ).le
  split_ifs <;> linarith

end

end WallLower
