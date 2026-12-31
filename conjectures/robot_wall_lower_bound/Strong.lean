import conjectures.robot_wall_lower_bound.Core

/-! The stronger robot: it knows the whole of every box that it has touched, and follows any path. -/

namespace WallLower

open RobotWall Set MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-! ### The path until the wall -/

section Stop

variable (n : ℝ) (b : ℝ≥0)

/-- the time when the walk is stopped: at the wall, or at time `b` -/
def stp (γ : ℝ≥0 → ℂ) : ℝ≥0 := sInf ({t | n ≤ (γ t).re} ∪ {b})

/-- the path until then, for all real times -/
def stopped (γ : ℝ≥0 → ℂ) (t : ℝ) : ℂ := γ (min t.toNNReal (stp n b γ))

variable {n b} {γ γ' : ℝ≥0 → ℂ}

lemma stp_le : stp n b γ ≤ b := csInf_le (OrderBot.bddBelow _) (Or.inr rfl)

lemma stp_le_of {t : ℝ≥0} (h : n ≤ (γ t).re) : stp n b γ ≤ t := csInf_le (OrderBot.bddBelow _) (Or.inl h)

lemma stp_mem (h : Continuous γ) : n ≤ (γ (stp n b γ)).re ∨ stp n b γ = b := by
  have h1 : IsClosed ({t | n ≤ (γ t).re} ∪ {b}) :=
    (isClosed_le continuous_const (Complex.continuous_re.comp h)).union isClosed_singleton
  exact h1.csInf_mem ⟨b, Or.inr rfl⟩ (OrderBot.bddBelow _)

lemma stp_arrival : ((stp n b γ : ℝ≥0) : ℝ≥0∞) ≤ arrival γ n :=
  le_iInf₂ fun t ht => by exact_mod_cast stp_le_of ht

lemma stp_agree (h : Continuous γ) (h' : Continuous γ') {r s : ℝ≥0} (hr : ∀ s ≤ r, γ s = γ' s) (hs : s ≤ r) :
    min s (stp n b γ) = min s (stp n b γ') := by
  have key : ∀ {γ γ' : ℝ≥0 → ℂ}, Continuous γ' → (∀ s ≤ r, γ s = γ' s) →
      min s (stp n b γ) ≤ min s (stp n b γ') := by
    intro γ γ' h' hr
    refine le_min (min_le_left _ _) ?_
    rcases le_total s (stp n b γ') with h1 | h1
    · exact (min_le_left _ _).trans h1
    · refine (min_le_right _ _).trans ?_
      rcases stp_mem (n := n) (b := b) h' with h2 | h2
      · refine stp_le_of ?_
        rw [hr _ (h1.trans hs)]; exact h2
      · rw [h2]; exact stp_le
  exact le_antisymm (key h' hr) (key h fun s hs => (hr s hs).symm)

end Stop

namespace Geo

variable {g : Geo}

lemma stopped_pth (W : Walk) (B : ℤ → Str → Bool) (n : ℝ) (b : ℝ≥0) (h1 : (b : ℝ) < 2 * g.Z)
    (h2 : (b : ℝ) < g.G) : g.Pth B (stopped n b (W.path (g.scn B))) := by
  have hn : ∀ t, ‖stopped n b (W.path (g.scn B)) t‖ ≤ b := by
    intro t
    have h3 := (W.speed (g.scn B)).dist_le_mul (min t.toNNReal (stp n b (W.path (g.scn B)))) 0
    rw [W.start, dist_zero_right, NNReal.coe_one, one_mul, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      NNReal.abs_eq] at h3
    refine h3.trans ?_
    exact_mod_cast (min_le_right _ _).trans stp_le
  refine ⟨?_, fun s t => ?_, fun t => W.free _ _, fun t => ?_, fun t => ?_⟩
  · unfold stopped; simp [W.start]
  · have h3 := (W.speed (g.scn B)).dist_le_mul (min s.toNNReal (stp n b (W.path (g.scn B))))
      (min t.toNNReal (stp n b (W.path (g.scn B))))
    rw [NNReal.coe_one, one_mul, dist_eq_norm, NNReal.dist_eq] at h3
    refine h3.trans ?_
    push_cast
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), Real.coe_toNNReal', Real.coe_toNNReal']
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  · exact ((Complex.abs_re_le_norm _).trans (hn t)).trans_lt h1
  · exact ((Complex.abs_im_le_norm _).trans (hn t)).trans_lt h2

/-- a path that does not come to a place where the scenes differ touches the same boxes in both -/
lemma touched_eq {B B' : ℤ → Str → Bool} {γ : ℝ≥0 → ℂ} {t : ℝ≥0} (h : ∀ s ≤ t, γ s ∉ g.Df B B') :
    (g.scn B).touched γ t = (g.scn B').touched γ t := by
  have key : ∀ {B B' : ℤ → Str → Bool}, (∀ s ≤ t, γ s ∉ g.Df B B') →
      (g.scn B).touched γ t ⊆ (g.scn B').touched γ t := by
    rintro B B' h O ⟨⟨i, hi, rfl⟩, s, hs, h1⟩
    refine ⟨?_, s, hs, h1⟩
    cases i with
    | slot z a =>
      by_cases hB : B' z a = true
      · exact ⟨.slot z a, ⟨hB, hi.2⟩, rfl⟩
      · refine absurd ?_ (h s hs)
        unfold Df
        refine mem_biUnion (x := (z, a)) ⟨⟨⟨hi.2.2.1, hi.2.2.2⟩, hi.2.1⟩, ?_⟩ ?_
        · intro h4; exact hB (h4.symm.trans hi.1)
        · obtain ⟨h5, h6, h7, h8⟩ := h1
          simp only [box] at h5 h6 h7 h8
          exact ⟨hi.2.1, ⟨h5, by linarith⟩, h7, h8⟩
    | gap m j a => exact ⟨.gap m j a, hi, rfl⟩
    | below m => exact ⟨.below m, hi, rfl⟩
    | above m => exact ⟨.above m, hi, rfl⟩
  exact Subset.antisymm (key h) (key fun s hs => by rw [Df_symm]; exact h s hs)

lemma stopped_agree (W : Walk) (B B' : ℤ → Str → Bool) (n : ℝ) (b : ℝ≥0) (t : ℝ) (h0t : 0 ≤ t) :
    (∀ s ≤ t, stopped n b (W.path (g.scn B)) s = stopped n b (W.path (g.scn B')) s) ∨
      ∃ r, 0 ≤ r ∧ r ≤ t ∧
        (∀ s ≤ r, stopped n b (W.path (g.scn B)) s = stopped n b (W.path (g.scn B')) s) ∧
        ∃ z a, B z a ≠ B' z a ∧ g.Cb z a (stopped n b (W.path (g.scn B)) r) := by
  set γ := W.path (g.scn B) with hγ
  set γ' := W.path (g.scn B') with hγ'
  have hc : Continuous γ := (W.speed _).continuous
  have hc' : Continuous γ' := (W.speed _).continuous
  have hst : ∀ r : ℝ≥0, (∀ s ≤ r, γ s = γ' s) → ∀ s : ℝ, s.toNNReal ≤ r →
      stopped n b γ s = stopped n b γ' s := by
    intro r hr s hs
    unfold stopped
    rw [← stp_agree hc hc' hr hs]
    exact hr _ ((min_le_left _ _).trans hs)
  by_cases h : ∃ s ≤ min t.toNNReal (stp n b γ), γ s ∈ g.Df B B'
  · -- the first time
    set A : Set ℝ≥0 := {s | γ s ∈ g.Df B B'} with hA
    have hAc : IsClosed A := (Df_closed B B').preimage hc
    obtain ⟨s₀, h1, h2⟩ := h
    have hr : sInf A ∈ A := hAc.csInf_mem ⟨s₀, h2⟩ (OrderBot.bddBelow _)
    have hr1 : sInf A ≤ min t.toNNReal (stp n b γ) := (csInf_le (OrderBot.bddBelow A) (show s₀ ∈ A from h2)).trans h1
    have hbef : ∀ s < sInf A, γ s = γ' s := by
      intro s hs
      refine W.online _ _ s (touched_eq fun u hu hu' => ?_) s le_rfl
      exact absurd (csInf_le (OrderBot.bddBelow A) (show u ∈ A from hu')) (not_le.2 (hu.trans_lt hs))
    have hag : ∀ s ≤ sInf A, γ s = γ' s := by
      intro s hs
      rcases hs.eq_or_lt with h3 | h3
      · rcases (zero_le : 0 ≤ s).eq_or_lt with h4 | h4
        · rw [← h4, hγ, hγ', W.start, W.start]
        · have h5 : EqOn γ γ' (closure (Iio s)) :=
            EqOn.closure (fun u hu => hbef u (h3 ▸ hu)) hc hc'
          refine h5 ?_
          rw [closure_Iio' (a := s) ⟨(0 : ℝ≥0), h4⟩]; exact (le_rfl : s ≤ s)
      · exact hbef s h3
    have e : ((sInf A : ℝ≥0) : ℝ).toNNReal = sInf A := Real.toNNReal_coe
    refine Or.inr ⟨(sInf A : ℝ≥0), NNReal.coe_nonneg _, ?_, fun s hs => hst _ hag s ?_, ?_⟩
    · exact (Real.le_toNNReal_iff_coe_le h0t).1 (hr1.trans (min_le_left _ _))
    · exact Real.toNNReal_le_iff_le_coe.2 hs
    · unfold stopped
      rw [e, min_eq_left (hr1.trans (min_le_right _ _))]
      have h4 : γ (sInf A) ∈ g.Df B B' := hr
      unfold Df at h4
      simp only [mem_iUnion] at h4
      obtain ⟨x, hx, h6⟩ := h4
      exact ⟨x.1, x.2, hx.2, h6⟩
  · push_neg at h
    refine Or.inl fun s hs => ?_
    have hag : ∀ s ≤ min t.toNNReal (stp n b γ), γ s = γ' s := fun s hs =>
      W.online _ _ s (touched_eq fun u hu => h u (hu.trans hs)) s le_rfl
    have hs' : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hs
    rcases le_total t.toNNReal (stp n b γ) with h3 | h3
    · rw [min_eq_left h3] at hag
      exact hst _ hag s hs'
    · rw [min_eq_right h3] at hag
      have h4 : stp n b γ ≤ stp n b γ' := by
        have := stp_agree (n := n) (b := b) hc hc' hag le_rfl
        rw [min_self] at this
        exact this.le.trans (min_le_right _ _)
      have h5 : stp n b γ' ≤ stp n b γ := by
        rcases stp_mem (n := n) (b := b) hc with h6 | h6
        · exact stp_le_of (by rw [← hag _ le_rfl]; exact h6)
        · rw [h6]; exact stp_le
      unfold stopped
      rw [le_antisymm h5 h4]
      exact hag _ (min_le_right _ _)

end Geo

variable {T N k m m' M : ℕ} [NeZero T] [NeZero N]

/-- **For fixed coins**: what the walk needs on average over the family. -/
theorem family (F : Fit T N k m m' M) (L : ℕ) (n : ℝ) (hn : 1 ≤ n) (h3 : 3 * (T : ℝ) ^ L ≤ n) (N₀ : ℕ)
    (hN₀ : 2 * (n * (4 * RR T N M m m' L)) ≤ N₀) (W : Walk) :
    ENNReal.ofReal (n * RR T N M m m' L) ≤ 2 * ∑ ω, ENNReal.ofReal (wgt (LL T N M m m') L ω)
      * arrival (W.path ((geo F L n hn N₀).scn (hh (LL T N M m m') L ω))) n := by
  classical
  have hT : (1 : ℝ) ≤ (T : ℝ) ^ L :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne T))
  have hRR := RR_nonneg (T := T) (N := N) (M := M) (m := m) (m' := m') L
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  set b : ℝ≥0 := (N₀ : ℝ≥0) / 2 with hb
  have hbr : (b : ℝ) = N₀ / 2 := by rw [hb]; push_cast; rfl
  set g := geo F L n hn N₀ with hg
  let B : Cnt (LL T N M m m') L → ℤ → Str → Bool := fun ω => hh (LL T N M m m') L ω
  let w : Cnt (LL T N M m m') L → ℝ := wgt (LL T N M m m') L
  have hw0 : ∀ ω, 0 ≤ w ω := wgt_nonneg _ L
  let γ : Cnt (LL T N M m m') L → ℝ → ℂ := fun ω => stopped n b (W.path (g.scn (B ω)))
  let c : Cnt (LL T N M m m') L → ℝ≥0 := fun ω => stp n b (W.path (g.scn (B ω)))
  have hZ : (b : ℝ) < 2 * g.Z := by
    have : ((g.Z : ℕ) : ℝ) = N₀ + 1 := by change ((N₀ + 1 : ℕ) : ℝ) = _; push_cast; rfl
    rw [this, hbr]; linarith
  have hG : (b : ℝ) < g.G := by change (b : ℝ) < (N₀ : ℝ) / 2 + 1; rw [hbr]; linarith
  have hγ : ∀ ω, g.Pth (B ω) (γ ω) := fun ω => Geo.stopped_pth W (B ω) n b hZ hG
  have hlow := disc_lower F N₀ L (fun ω => g.wlk (γ ω)) (fun ω => (hγ ω).wlk_good)
    (Geo.wlk_na hγ fun ω ω' t ht => Geo.stopped_agree W (B ω) (B ω') n b t ht)
    (fun ω => by rw [(hγ ω).wlk_zero]) (fun ω i => (hγ ω).wlk_upr i)
  have hγc : ∀ ω, γ ω (c ω) = W.path (g.scn (B ω)) (c ω) := by
    intro ω; simp only [γ, stopped, Real.toNNReal_coe, c, min_self]
  have hone : ∀ ω, n * ((∑ i ∈ Finset.range N₀, (cstB (1 / 3) (B ω) (g.wlk (γ ω)) i
        + ∑ l ∈ Finset.range L, cstV T (DD T N M m m') l (g.wlk (γ ω)) i))
      + if ∃ i ≤ N₀, (g.wlk (γ ω) i).1 = (T : ℤ) ^ L then 0 else 4 * RR T N M m m' L) ≤ 2 * c ω := by
    intro ω
    have h0 : (0 : ℝ) ≤ c ω := NNReal.coe_nonneg _
    have hcb : (c ω : ℝ) ≤ b := by exact_mod_cast (stp_le : c ω ≤ b)
    have h1 := (hγ ω).cost_le (T := T) (D := DD T N M m m') DD_nonneg
      (fun l => by
        change 2 * n * _ + 2 * n ≤ n * (2 * DD T N M m m' l + 3)
        nlinarith)
      h0 (fun t ht => by
        rw [hγc]
        simp only [γ, stopped]
        rw [min_eq_right]
        exact (Real.le_toNNReal_iff_coe_le (h0.trans ht)).2 ht) N₀
    rw [mul_add]
    refine le_trans (add_le_add h1 le_rfl) ?_
    by_cases h5 : ∃ i ≤ N₀, (g.wlk (γ ω) i).1 = (T : ℤ) ^ L
    · rw [if_pos h5]; linarith
    · rw [if_neg h5]
      rcases stp_mem (n := n) (b := b) (W.speed (g.scn (B ω))).continuous with h6 | h6
      · refine absurd (Geo.visit (hγ ω) h0 (n := n) ?_ (by positivity) (by push_cast; linarith) ?_) h5
        · rw [hγc]; exact h6
        · rw [← hbr]; exact hcb
      · have h7 : (c ω : ℝ) = N₀ / 2 := by rw [← hbr]; exact_mod_cast h6
        rw [h7]; linarith
  have hsum : n * RR T N M m m' L ≤ 2 * ∑ ω, w ω * c ω := by
    refine (mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ n)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have := mul_le_mul_of_nonneg_left (hone ω) (hw0 ω)
    calc _ = w ω * (n * ((∑ i ∈ Finset.range N₀, (cstB (1 / 3) (B ω) (g.wlk (γ ω)) i
        + ∑ l ∈ Finset.range L, cstV T (DD T N M m m') l (g.wlk (γ ω)) i))
      + if ∃ i ≤ N₀, (g.wlk (γ ω) i).1 = (T : ℤ) ^ L then 0 else 4 * RR T N M m m' L)) := by
          simp only [w, B]; ring
      _ ≤ w ω * (2 * c ω) := this
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg fun ω _ => mul_nonneg (hw0 ω) (NNReal.coe_nonneg _)]
  gcongr with ω
  rw [ENNReal.ofReal_mul (hw0 ω), ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right stp_arrival _

theorem strong (F : Fit T N k m m' M) (L : ℕ) (n : ℝ) (h3 : 3 * (T : ℝ) ^ L ≤ n)
    (hcc : ∀ l < L, 8 * DD T N M m m' l + AA T N M m m' * cc T N M m m' l ≤ cc T N M m m' (l + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r * (4 * cc T N M m m' L) ≤ RR T N M m m' L) : ¬ ReachableByAny n r := by
  classical
  rintro ⟨Ω, _, P, _, W, hmeas, hR⟩
  have hT : (1 : ℝ) ≤ (T : ℝ) ^ L :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne T))
  have hn : 1 ≤ n := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * (n * (4 * RR T N M m m' L)))
  set g := geo F L n hn N₀ with hg
  let B : Cnt (LL T N M m m') L → ℤ → Str → Bool := fun ω => hh (LL T N M m m') L ω
  let w : Cnt (LL T N M m m') L → ℝ := wgt (LL T N M m m') L
  have hw0 : ∀ ω, 0 ≤ w ω := wgt_nonneg _ L
  have hw1 : ∑ ω, w ω = 1 := wgt_sum _ L
  let ρ : Cnt (LL T N M m m') L → ℝ := fun ω => rt (fun l => 2 * DD T N M m m' l) L ω
  have hc2 : 2 ≤ cc T N M m m' L := cc_ge F L
  have hρ : ∑ ω, w ω * ρ ω ≤ cc T N M m m' L :=
    rt_avg _ L (cc T N M m m') (by simp [cc]) (fun l hl => by have := hcc l hl; linarith) L le_rfl
  have hρ0 : ∀ ω, 0 ≤ r * (n + n * ρ ω) := fun ω =>
    mul_nonneg hr0.le (best F L n hn N₀ h3 ω).1
  have hE : ∀ ω, ∫⁻ q, arrival ((W q).path (g.scn (B ω))) n ∂P ≤ ENNReal.ofReal (r * (n + n * ρ ω)) := by
    intro ω
    obtain ⟨h0, γ, h1, h2⟩ := best F L n hn N₀ h3 ω
    refine (hR (g.scn (B ω)) (pt n 0) rfl γ h1).trans ?_
    rw [ENNReal.ofReal_mul hr0.le]
    exact mul_le_mul_right h2 _
  have h1 : ENNReal.ofReal (n * RR T N M m m' L)
      ≤ ENNReal.ofReal (2 * ∑ ω, w ω * (r * (n + n * ρ ω))) := by
    calc ENNReal.ofReal (n * RR T N M m m' L)
        = ∫⁻ _, ENNReal.ofReal (n * RR T N M m m' L) ∂P := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ q, 2 * ∑ ω, ENNReal.ofReal (w ω) * arrival ((W q).path (g.scn (B ω))) n ∂P :=
          lintegral_mono fun q => family F L n hn h3 N₀ hN₀ (W q)
      _ = 2 * ∑ ω, ENNReal.ofReal (w ω) * ∫⁻ q, arrival ((W q).path (g.scn (B ω))) n ∂P := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun ω _ => (hmeas _).const_mul _),
            lintegral_finsetSum _ fun ω _ => (hmeas _).const_mul _]
          congr 1
          exact Finset.sum_congr rfl fun ω _ => lintegral_const_mul _ (hmeas _)
      _ ≤ 2 * ∑ ω, ENNReal.ofReal (w ω) * ENNReal.ofReal (r * (n + n * ρ ω)) := by
          gcongr with ω; exact hE ω
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_sum_of_nonneg fun ω _ => mul_nonneg (hw0 ω) (hρ0 ω)]
          congr 1
          exact Finset.sum_congr rfl fun ω _ => (ENNReal.ofReal_mul (hw0 ω)).symm
  have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (hρ0 ω)))).1 h1
  have hup2 : ∑ ω, w ω * (r * (n + n * ρ ω)) ≤ r * (n + n * cc T N M m m' L) := by
    have h1 : ∑ ω, w ω * (r * (n + n * ρ ω)) = r * (n * ∑ ω, w ω + n * ∑ ω, w ω * ρ ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [h1, hw1, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ hr0.le
    have := mul_le_mul_of_nonneg_left hρ (by linarith : 0 ≤ n)
    linarith
  have h8 := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ n)
  have h9 : 0 < r * n := by positivity
  have h10 : r * n * 2 ≤ r * n * cc T N M m m' L := mul_le_mul_of_nonneg_left hc2 h9.le
  nlinarith

end

end WallLower
