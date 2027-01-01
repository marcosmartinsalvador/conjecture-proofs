import conjectures.preemptive_acyclic_job_shop.Dens

/-!
# The vector of a segment is short

A segment is a stretch of a job. It has few operations of each class, and meets a machine only once.
-/

namespace JobShop

open Finset

variable {O M : Type} [Fintype O] [DecidableEq M]

/-- The part of the density that comes from one operation. -/
noncomputable def share (cls : O → ℕ) (n : ℕ) (A : O → ℤ) (o : O) (x : ℤ) : ℝ :=
  (32 : ℝ) ^ cls o * (tent (32 ^ n) (x - A o) : ℝ) / ((32 : ℝ) ^ n) ^ 2

theorem dens_eq_share (cls : O → ℕ) (mach : O → M) (n : ℕ) (A : O → ℤ) (m : M) (i : ℕ) (x : ℤ) :
    dens cls mach n A m i x = ∑ o ∈ ops cls mach m i, share cls n A o x := by
  unfold dens share
  refine sum_congr rfl fun o ho => ?_
  rw [ops, mem_filter] at ho
  rw [ho.2.2]

omit [Fintype O] in
theorem share_nonneg (cls : O → ℕ) (n : ℕ) (A : O → ℤ) (o : O) (x : ℤ) : 0 ≤ share cls n A o x := by
  have : (0 : ℝ) ≤ (tent (32 ^ n) (x - A o) : ℝ) := by exact_mod_cast tent_nonneg _ _
  unfold share; positivity

omit [Fintype O] in
theorem share_le (cls : O → ℕ) (n : ℕ) (A : O → ℤ) (o : O) (x : ℤ) :
    share cls n A o x ≤ 32 ^ cls o / 32 ^ n := by
  have h : (tent (32 ^ n) (x - A o) : ℝ) ≤ 32 ^ n := by
    exact_mod_cast tent_le (by positivity : (0 : ℤ) ≤ 32 ^ n) (x - A o)
  unfold share
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 32 ^ cls o * 32 ^ n)
  nlinarith

/-- Few multiples of `g` lie in a short interval. -/
theorem card_multiples (T : Finset ℤ) (g : ℤ) (hg : 0 < g) (B : ℤ) (N : ℕ)
    (h : ∀ y ∈ T, 0 ≤ g * y - B ∧ g * y - B < g * N) : T.card ≤ N + 1 := by
  have h1 : T ⊆ Icc (B / g) (B / g + N) := by
    intro y hy
    obtain ⟨h2, h3⟩ := h y hy
    have h4 := Int.mul_ediv_self_le (x := B) (k := g) hg.ne'
    have h5 := Int.lt_mul_ediv_self_add (x := B) (k := g) hg
    rw [mem_Icc]
    constructor
    · have : g * (B / g) < g * (y + 1) := by linarith [mul_add g y 1]
      have := lt_of_mul_lt_mul_left this hg.le
      omega
    · have : g * y < g * (B / g + N + 1) := by linarith [mul_add g (B / g + N) 1, mul_add g (B / g) N]
      have := lt_of_mul_lt_mul_left this hg.le
      omega
  have h6 := card_le_card h1
  rw [Int.card_Icc] at h6
  omega

variable {Sg : Type} [DecidableEq Sg]

/-- What a segment contributes at the grid points, scaled so that a fixed error is allowed. -/
noncomputable def segVec (cls : O → ℕ) (mach : O → M) (seg : O → Sg) (n : ℕ) (B : O → ℤ) (s : Sg)
    (x : M × ℕ × ℤ) : ℝ :=
  if x.2.1 + 18 ≤ n then
    2 ^ (n + 1 - x.2.1) * ∑ o ∈ (ops cls mach x.1 x.2.1).filter (seg · = s),
      share cls n B o (2 ^ (4 * (n + 1) + x.2.1) * x.2.2)
  else 0

omit [Fintype O] in
/-- One operation contributes at most this much. -/
theorem one_op_le (cls : O → ℕ) (n : ℕ) (B : O → ℤ) (o : O) (m : M) (ho : cls o + 18 ≤ n)
    (F : Finset (M × ℕ × ℤ)) :
    ∑ x ∈ F, (if x.1 = m ∧ x.2.1 = cls o then
      (2 ^ (n + 1 - cls o) * share cls n B o (2 ^ (4 * (n + 1) + cls o) * x.2.2)) ^ 2 else 0) ≤
      2048 * (1 / 128 : ℝ) ^ (n + 1 - cls o) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, n + 1 = cls o + k := ⟨n + 1 - cls o, by omega⟩
  have hk' : n + 1 - cls o = k := by omega
  rw [hk']
  set g : ℤ := 2 ^ (4 * (n + 1) + cls o) with hg
  have hgk : g * (2 : ℤ) ^ k = 32 * 32 ^ n := by
    rw [hg, ← pow_add, ← pow_succ', show 4 * (n + 1) + cls o + k = 5 * (n + 1) by omega, pow_mul]
    norm_num
  set T := F.filter fun x => (x.1 = m ∧ x.2.1 = cls o) ∧ 0 ≤ g * x.2.2 - B o ∧
    g * x.2.2 - B o < 2 * 32 ^ n with hT
  have h1 : T.card ≤ 2 ^ k + 1 := by
    have h2 : (T.image fun x => x.2.2).card = T.card := by
      apply card_image_of_injOn
      intro x hx y hy hxy
      simp only [hT, coe_filter, Set.mem_ofPred_eq] at hx hy
      exact Prod.ext (hx.2.1.1.trans hy.2.1.1.symm) (Prod.ext (hx.2.1.2.trans hy.2.1.2.symm) hxy)
    rw [← h2]
    refine card_multiples _ g (by positivity) (B o) (2 ^ k) ?_
    intro y hy
    rw [mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hT, mem_filter] at hx
    refine ⟨hx.2.2.1, lt_of_lt_of_le hx.2.2.2 ?_⟩
    push_cast
    rw [hgk]
    have : (0 : ℤ) < 32 ^ n := by positivity
    linarith
  have h3 : ∀ x ∈ F, (if x.1 = m ∧ x.2.1 = cls o then
      (2 ^ k * share cls n B o (g * x.2.2)) ^ 2 else 0) ≤
      if x ∈ T then (2 ^ k * ((32 : ℝ) ^ cls o / 32 ^ n)) ^ 2 else 0 := by
    intro x hx
    by_cases hxT : x ∈ T
    · rw [ite_eq_left hxT, ite_eq_left (by rw [hT, mem_filter] at hxT; exact hxT.2.1)]
      have := share_nonneg cls n B o (g * x.2.2)
      have := share_le cls n B o (g * x.2.2)
      gcongr
    · rw [ite_eq_right hxT]
      split_ifs with hc
      · have : share cls n B o (g * x.2.2) = 0 := by
          unfold share
          rw [tent_zero]
          · simp
          · by_contra hcon
            push Not at hcon
            exact hxT (by rw [hT, mem_filter]; exact ⟨hx, hc, hcon.1, hcon.2⟩)
        rw [this]; simp
      · exact le_rfl
  refine (sum_le_sum h3).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h4 : ((F.filter fun x => x ∈ T).card : ℝ) ≤ 2 * 2 ^ k := by
    have h5 : (F.filter fun x => x ∈ T).card ≤ T.card :=
      card_le_card fun x hx => (mem_filter.1 hx).2
    have h6 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : (F.filter fun x => x ∈ T).card ≤ 2 * 2 ^ k := by omega
    exact_mod_cast this
  have h7 : (32 : ℝ) ^ cls o / 32 ^ n = 32 * (1 / 32) ^ k := by
    have : (32 : ℝ) ^ n * 32 = 32 ^ cls o * 32 ^ k := by rw [← pow_succ, hk, pow_add]
    rw [div_eq_iff (by positivity), one_div, inv_pow]
    field_simp
    linarith
  rw [h7]
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
  have h8 : ((1 : ℝ) / 128) ^ k = 2 ^ k * (2 ^ k) ^ 2 * ((1 / 32) ^ k) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul, ← mul_pow, ← mul_pow]; norm_num
  rw [h8]; ring

end JobShop
