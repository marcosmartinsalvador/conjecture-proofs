import conjectures.preemptive_acyclic_job_shop.Vector

/-!
# One step: the next digit of every delay

The digits of level `n + 1` can be chosen, for all segments at once, so that no density grows by more
than `7154 / 2 ^ (n + 1 - i)`.
-/

namespace JobShop

open Finset

variable {O M : Type} [Fintype O] [DecidableEq M]
variable {Sg : Type} [DecidableEq Sg]

theorem geom_half (N : ℕ) : ∑ i ∈ range N, (1 / 2 : ℝ) ^ (N + 18 - i) ≤ (1 / 2) ^ 18 := by
  have h : ∑ i ∈ range N, (1 / 2 : ℝ) ^ (N + 18 - i) = (1 / 2) ^ 18 * (1 - (1 / 2) ^ N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ']
      have : ∀ i ∈ range N, (1 / 2 : ℝ) ^ (N + 1 + 18 - (i + 1)) = (1 / 2) ^ (N + 18 - i) := by
        intro i _; congr 1; omega
      rw [sum_congr rfl this, ih, Nat.sub_zero, pow_add, pow_add]
      ring
  rw [h]
  have : (0 : ℝ) < (1 / 2) ^ N := by positivity
  nlinarith [show (0 : ℝ) < (1 / 2) ^ 18 by positivity]

/-- The vector of a segment has length at most one. -/
theorem segVec_norm (cls : O → ℕ) (mach : O → M) (seg : O → Sg) (n : ℕ) (B : O → ℤ) (s : Sg)
    (h1 : ∀ o o', seg o = seg o' → mach o = mach o' → o = o')
    (h2 : ∀ i, i + 18 ≤ n → (univ.filter fun o => seg o = s ∧ cls o = i).card ≤ 64 ^ (n + 1 - i))
    (F : Finset (M × ℕ × ℤ)) :
    ∑ x ∈ F, segVec cls mach seg n B s x ^ 2 ≤ 1 := by
  classical
  set E := univ.filter fun o => seg o = s ∧ cls o + 18 ≤ n with hE
  have h3 : ∀ x ∈ F, segVec cls mach seg n B s x ^ 2 ≤ ∑ o ∈ E, (if x.1 = mach o ∧ x.2.1 = cls o then
      (2 ^ (n + 1 - cls o) * share cls n B o (2 ^ (4 * (n + 1) + cls o) * x.2.2)) ^ 2 else 0) := by
    rintro ⟨m, i, y⟩ _
    have hnn : ∀ o ∈ E, 0 ≤ (if m = mach o ∧ i = cls o then
      (2 ^ (n + 1 - cls o) * share cls n B o (2 ^ (4 * (n + 1) + cls o) * y)) ^ 2 else 0) := by
      intro o _; split_ifs <;> positivity
    unfold segVec
    simp only
    by_cases hi : i + 18 ≤ n
    · rw [ite_eq_left hi]
      rcases ((ops cls mach m i).filter (seg · = s)).eq_empty_or_nonempty with he | ⟨o, ho⟩
      · rw [he]; simp only [sum_empty, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sum_nonneg hnn
      · have ho' := ho
        rw [mem_filter, ops, mem_filter] at ho'
        obtain ⟨⟨_, hm, hc⟩, hs⟩ := ho'
        have h4 : (ops cls mach m i).filter (seg · = s) = {o} := by
          rw [eq_singleton_iff_unique_mem]
          refine ⟨ho, fun o' ho' => ?_⟩
          rw [mem_filter, ops, mem_filter] at ho'
          exact h1 _ _ (ho'.2.trans hs.symm) (ho'.1.2.1.trans hm.symm)
        rw [h4, sum_singleton]
        have h5 : o ∈ E := by rw [hE, mem_filter]; exact ⟨mem_univ _, hs, by rw [hc]; exact hi⟩
        refine le_trans (le_of_eq ?_) (single_le_sum hnn h5)
        rw [ite_eq_left ⟨hm.symm, hc.symm⟩, hc]
    · rw [ite_eq_right hi]
      simpa using sum_nonneg hnn
  refine (sum_le_sum h3).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun o ho => one_op_le cls n B o (mach o) (mem_filter.1 ho).2.2 F).trans ?_
  have h6 : ∑ o ∈ E, 2048 * (1 / 128 : ℝ) ^ (n + 1 - cls o) =
      ∑ i ∈ range (n - 17), ∑ o ∈ E.filter (cls · = i), 2048 * (1 / 128 : ℝ) ^ (n + 1 - cls o) := by
    refine (sum_fiberwise_of_maps_to (fun o ho => ?_) _).symm
    have := (mem_filter.1 ho).2.2
    rw [mem_range]; omega
  rw [h6]
  have h7 : ∀ i ∈ range (n - 17), ∑ o ∈ E.filter (cls · = i), 2048 * (1 / 128 : ℝ) ^ (n + 1 - cls o) ≤
      2048 * (1 / 2) ^ (n - 17 + 18 - i) := by
    intro i hi
    rw [mem_range] at hi
    have h8 : ∀ o ∈ E.filter (cls · = i), 2048 * (1 / 128 : ℝ) ^ (n + 1 - cls o) =
        2048 * (1 / 128 : ℝ) ^ (n + 1 - i) := by
      intro o ho; rw [(mem_filter.1 ho).2]
    rw [sum_congr rfl h8, sum_const, nsmul_eq_mul]
    have h9 : ((E.filter (cls · = i)).card : ℝ) ≤ 64 ^ (n + 1 - i) := by
      have h10 : E.filter (cls · = i) ⊆ univ.filter fun o => seg o = s ∧ cls o = i := by
        intro o ho
        rw [mem_filter, hE, mem_filter] at ho
        rw [mem_filter]; exact ⟨mem_univ _, ho.1.2.1, ho.2⟩
      exact_mod_cast (card_le_card h10).trans (h2 i (by omega))
    refine (mul_le_mul_of_nonneg_right h9 (by positivity)).trans (le_of_eq ?_)
    rw [show n - 17 + 18 - i = n + 1 - i by omega, mul_left_comm, ← mul_pow]
    norm_num
  refine (sum_le_sum h7).trans ?_
  rw [← mul_sum]
  have := geom_half (n - 17)
  norm_num at this ⊢
  linarith

/-- The contributions of all segments give the density. -/
theorem sum_segVec [Fintype Sg] (cls : O → ℕ) (mach : O → M) (seg : O → Sg) (n : ℕ) (A : O → ℤ)
    (e : Sg → ℤ) (m : M) (i : ℕ) (y : ℤ) (hi : i + 18 ≤ n) :
    ∑ s, segVec cls mach seg n (fun o => A o + e s * 32 ^ n) s (m, i, y) =
      2 ^ (n + 1 - i) * dens cls mach n (fun o => A o + e (seg o) * 32 ^ n) m i
        (2 ^ (4 * (n + 1) + i) * y) := by
  rw [dens_eq_share, ← sum_fiberwise (ops cls mach m i) seg, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  unfold segVec
  simp only
  rw [ite_eq_left hi]
  congr 1
  refine sum_congr rfl fun o ho => ?_
  rw [(mem_filter.1 ho).2.symm]
  rfl

/-- The density does not change much between two grid points. -/
theorem dens_between (cls : O → ℕ) (mach : O → M) (n : ℕ) (A : O → ℤ) (e : O → ℤ)
    (he : ∀ o, 0 ≤ e o ∧ e o ≤ 62) (m : M) (i : ℕ) (hi : i ≤ n)
    (hQ : ∀ x, dens cls mach (n + 1) A m i x ≤ 1) (x x' : ℤ) (h1 : x' ≤ x)
    (h2 : x < x' + 2 ^ (4 * (n + 1) + i)) :
    dens cls mach n (fun o => A o + e o * 32 ^ n) m i x ≤
      dens cls mach n (fun o => A o + e o * 32 ^ n) m i x' + 6144 / 2 ^ (n + 1 - i) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, n + 1 = i + k := ⟨n + 1 - i, by omega⟩
  have hk' : n + 1 - i = k := by omega
  rw [hk']
  set g : ℤ := 2 ^ (4 * (n + 1) + i) with hg
  have hgk : g * (2 : ℤ) ^ k = 32 * 32 ^ n := by
    rw [hg, ← pow_add, ← pow_succ', show 4 * (n + 1) + i + k = 5 * (n + 1) by omega, pow_mul]
    norm_num
  have hg0 : 0 < g := by positivity
  have hgL : g ≤ 32 * 32 ^ n := by
    rw [← hgk]; exact le_mul_of_one_le_right hg0.le (one_le_pow₀ (by norm_num))
  set P := (ops cls mach m i).filter fun o =>
    x' - 64 * 32 ^ n ≤ A o ∧ A o < x' - 64 * 32 ^ n + ((3 : ℕ) : ℤ) * 32 ^ (n + 1) with hP
  have hmass := mass_le_mul cls mach (Nat.succ_pos n) hQ (x' - 64 * 32 ^ n) 3
  rw [← hP] at hmass
  have h3 : ∀ o ∈ ops cls mach m i, share cls n (fun o => A o + e o * 32 ^ n) o x ≤
      share cls n (fun o => A o + e o * 32 ^ n) o x' +
      if o ∈ P then (32 : ℝ) ^ i * g / (32 ^ n) ^ 2 else 0 := by
    intro o ho
    have hc : cls o = i := by rw [ops, mem_filter] at ho; exact ho.2.2
    by_cases hoP : o ∈ P
    · rw [ite_eq_left hoP]
      unfold share
      rw [hc, ← add_div, ← mul_add]
      have h4 : tent (32 ^ n) (x - (A o + e o * 32 ^ n)) ≤
          tent (32 ^ n) (x' - (A o + e o * 32 ^ n)) + g := by
        have := (abs_le.1 (tent_lip (32 ^ n) (x - (A o + e o * 32 ^ n)) (x' - (A o + e o * 32 ^ n)))).2
        rw [abs_of_nonneg (by linarith)] at this
        linarith
      have h5 : (tent (32 ^ n) (x - (A o + e o * 32 ^ n)) : ℝ) ≤
          tent (32 ^ n) (x' - (A o + e o * 32 ^ n)) + g := by exact_mod_cast h4
      gcongr
    · rw [ite_eq_right hoP, add_zero]
      have h6 : tent (32 ^ n) (x - (A o + e o * 32 ^ n)) = 0 := by
        apply tent_zero
        by_contra hcon
        push Not at hcon
        apply hoP
        rw [hP, mem_filter]
        have hL : (0 : ℤ) < 32 ^ n := by positivity
        have h7 := mul_le_mul_of_nonneg_right (he o).2 hL.le
        have h8 := mul_nonneg (he o).1 hL.le
        rw [pow_succ]
        push_cast
        exact ⟨ho, by linarith [hcon.2], by linarith [hcon.1]⟩
      have h7 : share cls n (fun o => A o + e o * 32 ^ n) o x = 0 := by unfold share; rw [h6]; simp
      rw [h7]; exact share_nonneg _ _ _ _ _
  rw [dens_eq_share, dens_eq_share]
  refine (sum_le_sum h3).trans ?_
  rw [sum_add_distrib]
  gcongr
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h9 : ((ops cls mach m i).filter (· ∈ P)) = P := by
    ext o; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
  rw [h9]
  have hgr : (g : ℝ) * 2 ^ k = 32 * 32 ^ n := by exact_mod_cast hgk
  have hgr0 : (0 : ℝ) < g := by exact_mod_cast hg0
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_succ] at hmass
  push_cast at hmass
  calc (P.card : ℝ) * (32 ^ i * g) * 2 ^ k = (P.card * 32 ^ i) * (g * 2 ^ k) := by ring
    _ ≤ (3 * (2 * (32 ^ n * 32) * 1)) * (g * 2 ^ k) :=
        mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = 6144 * (32 ^ n) ^ 2 := by rw [hgr]; ring

/-- One step of the choice of the delays. -/
theorem step [Fintype Sg] (cls : O → ℕ) (mach : O → M) (seg : O → Sg) (n : ℕ) (A : O → ℤ)
    (h1 : ∀ o o', seg o = seg o' → mach o = mach o' → o = o')
    (h2 : ∀ s i, i + 18 ≤ n → (univ.filter fun o => seg o = s ∧ cls o = i).card ≤ 64 ^ (n + 1 - i))
    (Q : M → ℕ → ℝ) (hQ1 : ∀ m i, i + 18 ≤ n → Q m i ≤ 1)
    (hQ : ∀ m i, i + 18 ≤ n → ∀ x, dens cls mach (n + 1) A m i x ≤ Q m i) :
    ∃ d : Sg → ℕ, (∀ s, d s ≤ 62) ∧ ∀ m i, i + 18 ≤ n → ∀ x,
      dens cls mach n (fun o => A o + (d (seg o) : ℤ) * 32 ^ n) m i x ≤ Q m i + 7154 / 2 ^ (n + 1 - i) := by
  have hcard : Fintype.card (Fin 32 × Fin 32) = 2 ^ 10 := by simp
  obtain ⟨c, hc⟩ := choose_options 10 hcard
    (fun (s : Sg) (ω : Fin 32 × Fin 32) (x : M × ℕ × ℤ) =>
      segVec cls mach seg n (fun o => A o + ((ω.1.1 + ω.2.1 : ℕ) : ℤ) * 32 ^ n) s x)
    (fun s ω F => segVec_norm cls mach seg n _ s h1 (h2 s) F)
  refine ⟨fun s => (c s).1.1 + (c s).2.1, fun s => ?_, ?_⟩
  · have := (c s).1.2; have := (c s).2.2; simp only; omega
  intro m i hi x
  set g : ℤ := 2 ^ (4 * (n + 1) + i) with hg
  have hg0 : 0 < g := by positivity
  have h3 := hc (m, i, x / g)
  rw [sum_segVec cls mach seg n A (fun s => (((c s).1.1 + (c s).2.1 : ℕ) : ℤ)) m i _ hi] at h3
  have h4 : ∑ s : Sg, (∑ ω : Fin 32 × Fin 32, segVec cls mach seg n
      (fun o => A o + ((ω.1.1 + ω.2.1 : ℕ) : ℤ) * 32 ^ n) s (m, i, x / g)) / 2 ^ 10 =
      2 ^ (n + 1 - i) * dens cls mach (n + 1) A m i (g * (x / g)) := by
    rw [← sum_div, sum_comm, dens_avg, Fintype.sum_prod_type]
    have h5 : ∀ a b : ℕ, ∑ s : Sg, segVec cls mach seg n
        (fun o => A o + ((a + b : ℕ) : ℤ) * 32 ^ n) s (m, i, x / g) =
        2 ^ (n + 1 - i) * dens cls mach n (fun o => A o + ((a + b : ℕ) : ℤ) * 32 ^ n) m i (g * (x / g)) :=
      fun a b => sum_segVec cls mach seg n A (fun _ => ((a + b : ℕ) : ℤ)) m i _ hi
    simp only [h5]
    rw [mul_div_assoc', mul_sum, Finset.sum_range]
    norm_num
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range, mul_sum]
  rw [h4, ← hg, ← mul_sub, abs_mul, abs_of_pos (by positivity)] at h3
  have h6 : dens cls mach n (fun o => A o + (((c (seg o)).1.1 + (c (seg o)).2.1 : ℕ) : ℤ) * 32 ^ n) m i
      (g * (x / g)) ≤ Q m i + 1010 / 2 ^ (n + 1 - i) := by
    have h7 := hQ m i hi (g * (x / g))
    rw [mul_comm, ← le_div_iff₀ (by positivity)] at h3
    have h8 := (abs_le.1 h3).2
    norm_num at h8
    push_cast
    linarith
  have h9 := dens_between cls mach n A (fun o => (((c (seg o)).1.1 + (c (seg o)).2.1 : ℕ) : ℤ))
    (fun o => by have := (c (seg o)).1.2; have := (c (seg o)).2.2; omega) m i (by omega)
    (fun y => (hQ m i hi y).trans (hQ1 m i hi)) x (g * (x / g)) (Int.mul_ediv_self_le hg0.ne')
    (Int.lt_mul_ediv_self_add hg0)
  refine h9.trans ?_
  rw [show (7154 : ℝ) = 1010 + 6144 by norm_num, add_div]
  linarith

end JobShop
