import conjectures.angular_resolution.Family
import conjectures.angular_resolution.CountSum

/-!
The probabilities of the unwanted patterns among random coarse places.
-/

open Finset Function

namespace AngRes

universe u

variable {N : ℕ} {δ γ : ℝ}

/-- The sum of the weights, up to a factor `N`. -/
noncomputable def SS (N : ℕ) (δ : ℝ) : ℝ := 1 + 34 / δ * (1 + Real.log N)

theorem SS_nonneg (hδ0 : 0 < δ) : 0 ≤ SS N δ := by
  unfold SS
  have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  positivity

theorem wt_symm (k k' : Fin N) : wt δ k k' = wt δ k' k := by
  unfold wt
  by_cases h : k = k'
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), abs_sub_comm]

/-- Sum over the places of `b`. -/
theorem sum_b (hγ : 0 < γ) (hδ0 : 0 ≤ δ) (hδ : 384 * δ ≤ γ ^ 2) (a c : Fin N × Fin N)
    (w : Fin N → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ∑ ω : Fin N × Fin N, I (Act δ γ a ω c) * w ω.2 ≤ 17 * ∑ k, w k := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  change ∑ i : Fin N, I (Act δ γ a (i, k) c) * w k ≤ 17 * w k
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw k)
  unfold I
  rw [Finset.sum_boole]
  exact count_b hγ hδ0 hδ a c k _ (fun i hi => (Finset.mem_filter.1 hi).2)

theorem sum_b_one (hγ : 0 < γ) (hδ0 : 0 ≤ δ) (hδ : 384 * δ ≤ γ ^ 2) (a c : Fin N × Fin N) :
    ∑ ω : Fin N × Fin N, I (Act δ γ a ω c) ≤ 17 * N := by
  have := sum_b hγ hδ0 hδ a c (fun _ => 1) (fun _ => by norm_num)
  simpa using this

/-- Sum over the places of `c`. -/
theorem sum_c (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ) (hδ : 384 * δ ≤ γ ^ 2)
    (a b : Fin N × Fin N) :
    ∑ ω : Fin N × Fin N, I (Act δ γ a b ω) ≤ N * (N * wt δ a.2 b.2) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ k ∈ (univ : Finset (Fin N)), ∑ i : Fin N, I (Act δ γ a b (i, k)) ≤
      N * wt δ a.2 b.2 := by
    intro k _
    unfold I
    rw [Finset.sum_boole]
    exact count_c hγ hγ1 hδ0 hδ a b k _ (fun i hi => (Finset.mem_filter.1 hi).2)
  refine (Finset.sum_le_sum this).trans ?_
  simp

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem card_places : (Fintype.card (Fin N × Fin N) : ℝ) = N * N := by simp

/-- Two far points for one pair. -/
theorem prob_two_far [NeZero N] (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ)
    (hδ : 384 * δ ≤ γ ^ 2)
    {a b c c' : V} (hab : a ≠ b) (hbc : b ≠ c) (hac' : a ≠ c') (hbc' : b ≠ c') (hcc' : c ≠ c') :
    ∑ f : V → Fin N × Fin N, I (Act δ γ (f a) (f b) (f c) ∧ Act δ γ (f a) (f b) (f c'))
      ≤ 17 * SS N δ / N ^ 2 * Fintype.card (V → Fin N × Fin N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine (sum_le_step c' _ (fun f => I (Act δ γ (f a) (f b) (f c)) * wt δ (f a).2 (f b).2)
    ?_).trans ?_
  · intro f
    simp only [I_and, update_self, update_of_ne hac', update_of_ne hbc', update_of_ne hcc']
    rw [← Finset.mul_sum, card_places]
    have := mul_le_mul_of_nonneg_left (sum_c hγ hγ1 hδ0 hδ (f a) (f b))
      (I_nonneg (Act δ γ (f a) (f b) (f c)))
    linarith
  · refine (sum_le_step b _ (fun _ => 17 * SS N δ / N ^ 2) ?_).trans ?_
    · intro f
      simp only [update_self, update_of_ne hab, update_of_ne hbc.symm]
      rw [card_places]
      refine (sum_b hγ hδ0.le hδ (f a) (f c) (fun k => wt δ (f a).2 k)
        (fun k => wt_nonneg hδ0.le _ _)).trans ?_
      have h1 := sum_wt hδ0 (f a).2
      have h2 : (N : ℝ) * N * (17 * SS N δ / N ^ 2) = 17 * SS N δ := by field_simp
      rw [h2]; unfold SS; linarith
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

/-- Two pairs with a common point and one far point. -/
theorem prob_two_pairs [NeZero N] (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ : 384 * δ ≤ γ ^ 2)
    {a b b' c : V} (hab : a ≠ b) (hbc : b ≠ c) (hab' : a ≠ b') (hb'c : b' ≠ c) (hbb' : b ≠ b') :
    ∑ f : V → Fin N × Fin N, I (Act δ γ (f a) (f b) (f c) ∧ Act δ γ (f a) (f b') (f c))
      ≤ (17 / N) ^ 2 * Fintype.card (V → Fin N × Fin N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine (sum_le_step b' _ (fun f => I (Act δ γ (f a) (f b) (f c)) * (17 / N)) ?_).trans ?_
  · intro f
    simp only [I_and, update_self, update_of_ne hab', update_of_ne hb'c.symm, update_of_ne hbb']
    rw [← Finset.mul_sum, card_places]
    have := mul_le_mul_of_nonneg_left (sum_b_one hγ hδ0.le hδ (f a) (f c))
      (I_nonneg (Act δ γ (f a) (f b) (f c)))
    refine this.trans (le_of_eq ?_)
    field_simp
  · refine (sum_le_step b _ (fun _ => (17 / N) ^ 2) ?_).trans ?_
    · intro f
      simp only [update_self, update_of_ne hab, update_of_ne hbc.symm]
      rw [card_places, ← Finset.sum_mul]
      have := mul_le_mul_of_nonneg_right (sum_b_one hγ hδ0.le hδ (f a) (f c))
        (by positivity : (0 : ℝ) ≤ 17 / N)
      refine this.trans (le_of_eq ?_)
      field_simp
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

/-- A triangle of close pairs, with three different far points. -/
theorem prob_triangle [NeZero N] (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ)
    (hδ : 384 * δ ≤ γ ^ 2)
    {p q r x y z : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z) (hqx : q ≠ x) (hqy : q ≠ y)
    (hqz : q ≠ z) (hrx : r ≠ x) (hry : r ≠ y) (hrz : r ≠ z) :
    ∑ f : V → Fin N × Fin N, I ((Act δ γ (f q) (f p) (f x) ∧ Act δ γ (f q) (f r) (f y)) ∧
        Act δ γ (f p) (f r) (f z))
      ≤ 17 / N * (17 * SS N δ / N ^ 2) * Fintype.card (V → Fin N × Fin N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine (sum_le_step z _ (fun f => I (Act δ γ (f q) (f p) (f x)) * I (Act δ γ (f q) (f r) (f y)) *
    wt δ (f p).2 (f r).2) ?_).trans ?_
  · intro f
    simp only [I_and, update_self, update_of_ne hpz, update_of_ne hqz, update_of_ne hrz,
      update_of_ne hxz, update_of_ne hyz]
    rw [← Finset.mul_sum, card_places]
    have := mul_le_mul_of_nonneg_left (sum_c hγ hγ1 hδ0 hδ (f p) (f r))
      (mul_nonneg (I_nonneg (Act δ γ (f q) (f p) (f x))) (I_nonneg (Act δ γ (f q) (f r) (f y))))
    linarith
  refine (sum_le_step p _ (fun f => I (Act δ γ (f q) (f r) (f y)) * (17 * SS N δ / N ^ 2))
    ?_).trans ?_
  · intro f
    simp only [update_self, update_of_ne hpq.symm, update_of_ne hpr.symm, update_of_ne hpx.symm,
      update_of_ne hpy.symm]
    have e : ∀ ω : Fin N × Fin N, I (Act δ γ (f q) ω (f x)) * I (Act δ γ (f q) (f r) (f y)) *
        wt δ ω.2 (f r).2 = I (Act δ γ (f q) (f r) (f y)) *
          (I (Act δ γ (f q) ω (f x)) * wt δ (f r).2 ω.2) := by
      intro ω; rw [wt_symm]; ring
    simp only [e]
    rw [← Finset.mul_sum, card_places]
    have h0 := sum_b hγ hδ0.le hδ (f q) (f x) (fun k => wt δ (f r).2 k)
        (fun k => wt_nonneg hδ0.le _ _)
    have h1 := sum_wt hδ0 (f r).2
    have h3 : ∑ ω : Fin N × Fin N, I (Act δ γ (f q) ω (f x)) * wt δ (f r).2 ω.2 ≤ 17 * SS N δ := by
      refine h0.trans ?_; unfold SS; linarith
    refine (mul_le_mul_of_nonneg_left h3 (I_nonneg _)).trans (le_of_eq ?_)
    field_simp
  · refine (sum_le_step r _ (fun _ => 17 / N * (17 * SS N δ / N ^ 2)) ?_).trans ?_
    · intro f
      simp only [update_self, update_of_ne hqr, update_of_ne hry.symm]
      rw [card_places, ← Finset.sum_mul]
      have h0 : 0 ≤ SS N δ := SS_nonneg hδ0
      have := mul_le_mul_of_nonneg_right (sum_b_one hγ hδ0.le hδ (f q) (f y))
        (by positivity : (0 : ℝ) ≤ 17 * SS N δ / N ^ 2)
      refine this.trans (le_of_eq ?_)
      field_simp
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

/-- The bound for a flat triangle of near points. -/
noncomputable def P1 (N : ℕ) (δ γ : ℝ) : ℝ :=
  (48 * γ ^ 2 / δ + 3 * γ + 18) / N * ((2 * γ * N + 1) / N)

theorem prob_near [NeZero N] (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ : 384 * δ ≤ γ ^ 2)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∑ f : V → Fin N × Fin N, I (Near δ γ (f a) (f b) (f c))
      ≤ P1 N δ γ * Fintype.card (V → Fin N × Fin N) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine (sum_le_step b _ (fun f => I (|tt (f c) - tt (f a)| < γ) *
    ((48 * γ ^ 2 / δ + 3 * γ + 18) / N)) ?_).trans ?_
  · intro f
    simp only [update_self, update_of_ne hab, update_of_ne hbc.symm]
    rw [card_places]
    by_cases h : |tt (f c) - tt (f a)| < γ
    · have h1 := count_near_b hγ hδ0 hδ (f a) (f c)
      rw [I_true h]
      unfold I
      rw [Finset.sum_boole]
      refine h1.trans (le_of_eq ?_)
      field_simp
    · rw [I_false h]
      refine le_of_eq_of_le (Finset.sum_eq_zero fun ω _ => I_false fun h' => h h'.1) ?_
      simp
  · refine (sum_le_step c _ (fun _ => P1 N δ γ) ?_).trans ?_
    · intro f
      simp only [update_self, update_of_ne hac]
      rw [card_places, ← Finset.sum_mul]
      have h1 : ∑ ω : Fin N × Fin N, I (|tt ω - tt (f a)| < γ) ≤ N * (2 * γ * N + 1) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have h2 : ∀ k ∈ (univ : Finset (Fin N)),
            ∑ i : Fin N, I (|tt (i, k) - tt (f a)| < γ) ≤ 2 * γ * N + 1 := by
          intro k _
          unfold I
          rw [Finset.sum_boole]
          refine card_le_of_diff _ (by positivity) ?_
          intro i hi j hj
          simp only [mem_filter, mem_univ, true_and] at hi hj
          rw [tt_diff, div_lt_iff₀ hN] at hi hj
          have e : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) =
            (((i : ℕ) : ℝ) - (((f a).1 : ℕ) : ℝ)) - (((j : ℕ) : ℝ) - (((f a).1 : ℕ) : ℝ)) := by
              ring
          rw [e]
          have hi' : |((i : ℕ) : ℝ) - (((f a).1 : ℕ) : ℝ)| < γ * N := hi
          have hj' : |((j : ℕ) : ℝ) - (((f a).1 : ℕ) : ℝ)| < γ * N := hj
          exact (abs_sub _ _).trans (by linarith)
        refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_right h1
        (by positivity : (0 : ℝ) ≤ (48 * γ ^ 2 / δ + 3 * γ + 18) / N)
      refine this.trans (le_of_eq ?_)
      unfold P1; field_simp
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

/-- Many close partners of one point, with far points outside. -/
theorem prob_star [NeZero N] (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ : 384 * δ ≤ γ ^ 2)
    (v : V) (S : Finset (V × V))
    (h1 : ∀ p ∈ S, p.1 ≠ v) (h2 : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1)
    (h3 : ∀ p ∈ S, ∀ q ∈ S, p.1 ≠ q.2) :
    ∑ f : V → Fin N × Fin N, I (∀ p ∈ S, Act δ γ (f v) (f p.1) (f p.2))
      ≤ (17 / N) ^ #S * Fintype.card (V → Fin N × Fin N) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  induction S using Finset.induction_on with
  | empty =>
    simp [I]
  | insert p S hp iS =>
    have iS' := iS (fun q hq => h1 q (mem_insert_of_mem hq))
      (fun q hq r hr => h2 q (mem_insert_of_mem hq) r (mem_insert_of_mem hr))
      (fun q hq r hr => h3 q (mem_insert_of_mem hq) r (mem_insert_of_mem hr))
    have hpS := mem_insert_self p S
    have hpv := h1 p hpS
    refine (sum_le_step p.1 _ (fun f => I (∀ q ∈ S, Act δ γ (f v) (f q.1) (f q.2)) * (17 / N))
      ?_).trans ?_
    · intro f
      have e : ∀ ω : Fin N × Fin N, I (∀ q ∈ insert p S, Act δ γ (update f p.1 ω v)
          (update f p.1 ω q.1) (update f p.1 ω q.2)) =
          I (∀ q ∈ S, Act δ γ (f v) (f q.1) (f q.2)) * I (Act δ γ (f v) ω (f p.2)) := by
        intro ω
        rw [← I_and]
        refine I_congr ?_
        rw [Finset.forall_mem_insert, and_comm, update_self, update_of_ne hpv.symm,
          update_of_ne (h3 p hpS p hpS).symm]
        refine and_congr ?_ Iff.rfl
        refine forall₂_congr fun q hq => ?_
        have hqp : q ≠ p := fun h => hp (h ▸ hq)
        rw [update_of_ne (h2 q (mem_insert_of_mem hq) p hpS hqp),
          update_of_ne (h3 p hpS q (mem_insert_of_mem hq)).symm]
      simp only [e]
      rw [← Finset.mul_sum, card_places]
      refine (mul_le_mul_of_nonneg_left (sum_b_one hγ hδ0.le hδ (f v) (f p.2))
        (I_nonneg _)).trans (le_of_eq ?_)
      field_simp
    · rw [← Finset.sum_mul, card_insert_of_notMem hp, pow_succ]
      refine (mul_le_mul_of_nonneg_right iS' (by positivity)).trans (le_of_eq ?_)
      ring

end AngRes
