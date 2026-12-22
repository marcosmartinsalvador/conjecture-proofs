import conjectures.online_chains.Real

/-! Lemma 1, end of the proof. -/

namespace OnlineChains
open Finset Topology
open scoped Classical

variable {n : ℕ}

/-- The payoff. -/
noncomputable def pay (y : ℝ × Mat n × Mat n) (x : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  (∑ l, ∑ m, y.2.1 l m / ∑ t, x l m t) + ∑ m, ∑ t, y.2.2 m t / ∑ l, x l m t

theorem pay_convex {G₁ G₂ : Rel n} {c : Mat n} (h1 : IsCore G₁) (h2 : IsCore G₂)
    {y : ℝ × Mat n × Mat n} (hy : y ∈ Adv G₁ G₂) : ConvexOn ℝ (Routings G₁ G₂ c) (pay y) := by
  refine ⟨Routings.convex _ _ _, fun x hx x' hx' a b ha hb hab => ?_⟩
  have n1 : ∀ l m, 0 ≤ y.2.1 l m := fun l m => hy.1.1.2.1 l m
  have n2 : ∀ l m, 0 ≤ y.2.2 l m := fun l m => hy.1.1.2.2 l m
  have k1 : ∀ l m, y.2.1 l m / ∑ t, (a • x + b • x') l m t ≤
      a * (y.2.1 l m / ∑ t, x l m t) + b * (y.2.1 l m / ∑ t, x' l m t) := by
    intro l m
    by_cases h : G₁ l m
    · have := inv_convex (Routings.pos₁ hx h2 h) (Routings.pos₁ hx' h2 h) ha hb hab (n1 l m)
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using this
    · simp [hy.2.1 l m h]
  have k2 : ∀ m t, y.2.2 m t / ∑ l, (a • x + b • x') l m t ≤
      a * (y.2.2 m t / ∑ l, x l m t) + b * (y.2.2 m t / ∑ l, x' l m t) := by
    intro m t
    by_cases h : G₂ m t
    · have := inv_convex (Routings.pos₂ hx h1 h) (Routings.pos₂ hx' h1 h) ha hb hab (n2 m t)
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using this
    · simp [hy.2.2.1 m t h]
  have s1 := Finset.sum_le_sum fun l (_ : l ∈ univ) => Finset.sum_le_sum fun m (_ : m ∈ univ) => k1 l m
  have s2 := Finset.sum_le_sum fun l (_ : l ∈ univ) => Finset.sum_le_sum fun m (_ : m ∈ univ) => k2 l m
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s1 s2
  simp only [pay, smul_eq_mul]
  linarith

theorem eval_continuous (l m t : Fin n) :
    Continuous fun x : Fin n → Fin n → Fin n → ℝ => x l m t :=
  (continuous_apply t).comp ((continuous_apply m).comp (continuous_apply l))

theorem sum₁_continuous (l m : Fin n) :
    Continuous fun x : Fin n → Fin n → Fin n → ℝ => ∑ t, x l m t :=
  continuous_finsetSum _ fun t _ => eval_continuous l m t

theorem sum₂_continuous (m t : Fin n) :
    Continuous fun x : Fin n → Fin n → Fin n → ℝ => ∑ l, x l m t :=
  continuous_finsetSum _ fun l _ => eval_continuous l m t

theorem pay_continuous_x {G₁ G₂ : Rel n} {c : Mat n} (h1 : IsCore G₁) (h2 : IsCore G₂)
    {y : ℝ × Mat n × Mat n} (hy : y ∈ Adv G₁ G₂) : ContinuousOn (pay y) (Routings G₁ G₂ c) := by
  have k1 : ContinuousOn (fun x : Fin n → Fin n → Fin n → ℝ =>
      ∑ l, ∑ m, y.2.1 l m / ∑ t, x l m t) (Routings G₁ G₂ c) := by
    refine continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun m _ => ?_
    by_cases h : G₁ l m
    · exact ContinuousOn.div continuousOn_const (sum₁_continuous l m).continuousOn
        fun x hx => (Routings.pos₁ hx h2 h).ne'
    · simp only [hy.2.1 l m h, zero_div]; exact continuousOn_const
  have k2 : ContinuousOn (fun x : Fin n → Fin n → Fin n → ℝ =>
      ∑ m, ∑ t, y.2.2 m t / ∑ l, x l m t) (Routings G₁ G₂ c) := by
    refine continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun m _ => ?_
    by_cases h : G₂ l m
    · exact ContinuousOn.div continuousOn_const (sum₂_continuous l m).continuousOn
        fun x hx => (Routings.pos₂ hx h1 h).ne'
    · simp only [hy.2.2.1 l m h, zero_div]; exact continuousOn_const
  exact k1.add k2

theorem smoothed {G : Rel n} {X U : Mat n} {s z : ℝ} (hz : 0 < z) (hs : 0 ≤ s) (hU : DS G U)
    (hX0 : ∀ a b, 0 ≤ X a b) (hX : ∀ a b, ¬ G a b → X a b = 0) (hr : ∀ a, ∑ b, X a b = s)
    (hc : ∀ b, ∑ a, X a b = s) : DS G (fun a b => (X a b + z * U a b) / (s + z)) := by
  have : 0 < s + z := by linarith
  refine ⟨fun a b => ?_, fun a b h => ?_, fun a => ?_, fun a => ?_⟩
  · exact div_nonneg (add_nonneg (hX0 _ _) (mul_nonneg hz.le (hU.nonneg _ _))) this.le
  · rw [hX _ _ h, hU.supp _ _ h]; simp
  · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hr, hU.row, mul_one,
      div_self this.ne']
  · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hc, hU.col, mul_one,
      div_self this.ne']

/-- **Lemma 1.** -/
theorem divisible {G₁ G₂ H : Rel n} (h1 : IsCore G₁) (h2 : IsCore G₂)
    (hc : ∀ l m t, G₁ l m → G₂ m t → H l t) {c : Mat n} {M : ℝ} (hV : Val H c M)
    (hcn : ∀ l t, 0 ≤ c l t) {ε : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    ∃ x ∈ Routings G₁ G₂ c, Val G₁ (fun l m => ∑ t, x l m t) (M - ε) ∧
      Val G₂ (fun m t => ∑ l, x l m t) (M - ε) := by
  have hM := hV.Mpos
  have hMε : 0 < M - ε := sub_pos.2 hεM
  have hδ : 0 < 1 / (M - ε) - 1 / M := sub_pos.2 (one_div_lt_one_div_of_lt hMε (by linarith))
  obtain ⟨σ₁, hσ₁⟩ := h1.pm
  obtain ⟨U₁, hU₁, hU₁'⟩ := h1.exists_full
  obtain ⟨U₂, hU₂, hU₂'⟩ := h2.exists_full
  have ds_le : ∀ {G : Rel n} {D : Mat n}, DS G D → ∀ a b, D a b ≤ 1 := by
    intro G D hD a b
    rw [← hD.row a]
    exact Finset.single_le_sum (f := D a) (fun b _ => hD.nonneg a b) (Finset.mem_univ b)
  have in1 : ∀ {D : Mat n}, DS G₁ D → ((1, D, 0) : ℝ × Mat n × Mat n) ∈ Adv G₁ G₂ := by
    intro D hD
    refine ⟨⟨⟨zero_le_one, hD.nonneg, le_rfl⟩, ⟨le_rfl, ds_le hD, fun _ _ => zero_le_one⟩⟩,
      hD.supp, fun _ _ _ => rfl, hD.row, hD.col, fun _ => by simp, fun _ => by simp⟩
  have in2 : ∀ {D : Mat n}, DS G₂ D → ((0, 0, D) : ℝ × Mat n × Mat n) ∈ Adv G₁ G₂ := by
    intro D hD
    refine ⟨⟨⟨le_rfl, le_rfl, hD.nonneg⟩, ⟨zero_le_one, fun _ _ => zero_le_one, ds_le hD⟩⟩,
      fun _ _ _ => rfl, hD.supp, fun _ => by simp, fun _ => by simp, fun l => by simpa using hD.row l,
      fun l => by simpa using hD.col l⟩
  obtain ⟨x, hx, hxy⟩ := minimax_le (Y := Adv G₁ G₂) (X := Routings G₁ G₂ c)
    ⟨_, in1 hU₁⟩ (Adv.compact _ _) (Adv.convex _ _) (Routings.convex _ _ _) pay
    (fun x hx => by unfold pay; fun_prop)
    (fun x hx => ⟨Adv.convex _ _, fun y _ y' _ a b _ _ _ => le_of_eq (by
      simp only [pay, smul_eq_mul, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
        Pi.add_apply, Pi.smul_apply, add_div, Finset.sum_add_distrib, mul_add, Finset.mul_sum,
        mul_div_assoc]
      ring)⟩)
    (fun y hy => pay_continuous_x h1 h2 hy) (fun y hy => pay_convex h1 h2 hy) (1 / M)
    (by
      intro y hy δ hδ
      obtain ⟨⟨⟨s0, n1, n2⟩, ⟨s1, -, -⟩⟩, p1, p2, r1, c1, r2, c2⟩ := hy
      set z := δ * M / 2 with hz
      have hz0 : 0 < z := by positivity
      have hs0 : (0:ℝ) ≤ y.1 := s0
      have hs1 : y.1 ≤ 1 := s1
      have d1 := smoothed hz0 hs0 hU₁ (fun a b => n1 a b) p1 r1 c1
      have d2 := smoothed hz0 (sub_nonneg.2 hs1) hU₂ (fun a b => n2 a b) p2 r2 c2
      have a1 : 0 < y.1 + z := by linarith
      have a2 : 0 < 1 - y.1 + z := by linarith
      obtain ⟨x, hx, e1, e2⟩ := explicit hc hV hcn d1 d2
        (fun l m h => div_pos (add_pos_of_nonneg_of_pos (n1 l m) (mul_pos hz0 (hU₁' _ _ h))) a1)
        (fun l m h => div_pos (add_pos_of_nonneg_of_pos (n2 l m) (mul_pos hz0 (hU₂' _ _ h))) a2)
      refine ⟨x, hx, ?_⟩
      have b1 : (∑ l, ∑ m, y.2.1 l m / ∑ t, x l m t) ≤ (y.1 + z) * (1 / M) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left e1 a1.le)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [← mul_div_assoc, mul_div_cancel₀ _ a1.ne']
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
          (mul_nonneg hz0.le (hU₁.nonneg _ _))) (Finset.sum_nonneg fun t _ => Routings.nonneg hx _ _ _)
      have b2 : (∑ l, ∑ m, y.2.2 l m / ∑ t, x t l m) ≤ (1 - y.1 + z) * (1 / M) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left e2 a2.le)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [← mul_div_assoc, mul_div_cancel₀ _ a2.ne']
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
          (mul_nonneg hz0.le (hU₂.nonneg _ _))) (Finset.sum_nonneg fun t _ => Routings.nonneg hx _ _ _)
      have : (y.1 + z) * (1 / M) + (1 - y.1 + z) * (1 / M) = 1 / M + δ := by
        rw [hz]; field_simp; ring
      unfold pay
      linarith) hδ
  refine ⟨x, hx, ⟨fun l m h => Routings.pos₁ hx h2 h, hMε, fun D hD => ?_⟩,
    ⟨fun l m h => Routings.pos₂ hx h1 h, hMε, fun D hD => ?_⟩⟩
  · have := hxy _ (in1 hD)
    simpa [pay] using this
  · have := hxy _ (in2 hD)
    simpa [pay] using this

end OnlineChains
