import conjectures.robot_wall_lower_bound.Cut
import conjectures.robot_wall_lower_bound.Good
import conjectures.robot_wall_lower_bound.Derand
import conjectures.robot_wall_lower_bound.Asym

/-! All parts together, for one distance `n` and one ratio `r`. -/

namespace WallLower

open RobotWall Set
open scoped ENNReal

noncomputable section

variable {T N k m m' M : ℕ} [NeZero T] [NeZero N]

lemma BB_32 (F : Fit T N k m m' M) : 32 ≤ BB T N M m m' := by
  have h1 := AA_ge (T := T) (N := N) (M := M) (m := m) (m' := m')
  have h2 := F.hz
  have : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  unfold BB; linarith

lemma DD_ge (F : Fit T N k m m' M) (l : ℕ) : 21 ≤ DD T N M m m' l := by
  have h1 : 1 ≤ BB T N M m m' ^ l := one_le_pow₀ (by linarith [BB_32 F])
  unfold DD RR; linarith

lemma DD_succ (F : Fit T N k m m' M) (l : ℕ) : 32 * DD T N M m m' l ≤ DD T N M m m' (l + 1) := by
  have h1 := BB_32 F
  have h2 := DD_nonneg (T := T) (N := N) (M := M) (m := m) (m' := m') l
  have h3 : DD T N M m m' (l + 1) = BB T N M m m' * DD T N M m m' l := by
    unfold DD RR; rw [pow_succ]; ring
  rw [h3]; exact mul_le_mul_of_nonneg_right h1 h2

lemma cc_ge (F : Fit T N k m m' M) (L : ℕ) : 2 ≤ cc T N M m m' L := by
  have h1 := AA_ge (T := T) (N := N) (M := M) (m := m) (m' := m')
  have h2 := F.hz
  have h4 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have h5 : 1 ≤ (AA T N M m m' + T / ZZ N m' / 320) ^ L := one_le_pow₀ (by linarith)
  unfold cc; linarith

/-- the drawing -/
def geo (F : Fit T N k m m' M) (L : ℕ) (n : ℝ) (hn : 1 ≤ n) (N₀ : ℕ) : Geo where
  L := L
  V := n
  E l := n * (2 * DD T N M m m' l + 3)
  G := N₀ / 2 + 1
  Z := N₀ + 1
  hV := hn
  hG := by have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _; linarith
  hE l := by have := DD_ge F l; nlinarith

lemma geo_H (F : Fit T N k m m' M) (L : ℕ) (n : ℝ) (hn : 1 ≤ n) (N₀ : ℕ) (l : ℕ) :
    (geo F L n hn N₀).H l ≤ n * DD T N M m m' l := by
  induction l with
  | zero =>
    have := DD_ge F 0
    simp only [Geo.H, geo]; nlinarith
  | succ l ih =>
    have h1 := DD_ge F l
    have h2 := DD_succ F l
    have h3 : (geo F L n hn N₀).H (l + 1)
      = 2 * (geo F L n hn N₀).H l + n * (2 * DD T N M m m' l + 3) := rfl
    rw [h3]
    have h4 : n * (4 * DD T N M m m' l + 3) ≤ n * DD T N M m m' (l + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

lemma geo_S (F : Fit T N k m m' M) (L : ℕ) (n : ℝ) (hn : 1 ≤ n) (N₀ : ℕ) (l : ℕ) :
    (geo F L n hn N₀).S l ≤ 4 * n * DD T N M m m' l := by
  have h1 := DD_ge F l
  have h2 := geo_H F L n hn N₀ l
  have h3 : (geo F L n hn N₀).S l
      = (geo F L n hn N₀).H l + n * (2 * DD T N M m m' l + 3) := rfl
  rw [h3]
  have h4 : n * 3 ≤ n * DD T N M m m' l := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- **The best route** is short. -/
lemma best (F : Fit T N k m m' M) (L : ℕ) (n : ℝ) (hn : 1 ≤ n) (N₀ : ℕ) (h3 : 3 * (T : ℝ) ^ L ≤ n)
    (ω : Cnt (LL T N M m m') L) :
    Rch ((geo F L n hn N₀).scn (hh (LL T N M m m') L ω)) 0 (pt n 0)
      (n + n * rt (fun l => 2 * DD T N M m m' l) L ω) := by
  set g := geo F L n hn N₀ with hg
  have hT : (1 : ℝ) ≤ (T : ℝ) ^ L :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne T))
  have hqq : ((qq T L : ℤ) : ℝ) = (T : ℝ) ^ L := by rw [qq_eq]; push_cast; rfl
  have h1 := Geo.route (g := g) (B := hh (LL T N M m m') L ω) (D := DD T N M m m')
    (fun l _ => geo_S F L n hn N₀ l) L le_rfl ω 0 (fun _ => false) Geo.Pth.W_zero (fun _ _ => rfl)
    (fun z b hz => by
      unfold hh
      rw [if_pos]
      obtain ⟨h4, h5⟩ := hz
      exact ⟨by simpa [root] using h4, by rw [h5]; funext j; simp [root, upr_apply]⟩)
  have h2 := Geo.run_open (g := g) (B := hh (LL T N M m m') L ω) (a := fun _ => false) Geo.Pth.W_zero
    (x₁ := 2 * (((0 + 1) * qq T L : ℤ) : ℝ)) (x₂ := n) (by push_cast [hqq]; linarith) (by
      intro z h4 _
      have h6 : qq T L < z + 1 := by
        have : ((qq T L : ℤ) : ℝ) < ((z + 1 : ℤ) : ℝ) := by push_cast at h4 ⊢; linarith
        exact_mod_cast this
      unfold hh
      rw [if_neg]
      rintro ⟨h7, _⟩
      have h7' : z / qq T L = 0 := h7
      rw [Int.ediv_eq_iff_of_pos (qq_pos L)] at h7'
      omega)
  have h4 := h1.trans h2
  rw [Geo.Pth.bot_zero] at h4
  have e : pt (2 * ((0 * qq T L : ℤ) : ℝ)) 0 = 0 := by apply Complex.ext <;> simp [pt]
  rw [e] at h4
  refine h4.mono (le_of_eq ?_)
  have : g.V = n := rfl
  rw [this]; push_cast; ring

theorem core (F : Fit T N k m m' M) (L : ℕ) (n : ℝ) (h3 : 3 * (T : ℝ) ^ L ≤ n)
    (hcc : ∀ l < L, 8 * DD T N M m m' l + AA T N M m m' * cc T N M m m' l ≤ cc T N M m m' (l + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r * (4 * cc T N M m m' L) ≤ RR T N M m m' L) : ¬ Reachable n r := by
  classical
  rintro ⟨R, hR⟩
  have hT : (1 : ℝ) ≤ (T : ℝ) ^ L :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne T))
  have hn : 1 ≤ n := by linarith
  have hRR := RR_nonneg (T := T) (N := N) (M := M) (m := m) (m' := m') L
  set Q : ℝ := n * (4 * RR T N M m m' L) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * Q)
  set b : ℝ := (N₀ : ℝ) / 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have hQb : Q ≤ b := by rw [hb]; linarith
  set g := geo F L n hn N₀ with hg
  have hgV : g.V = n := rfl
  have hgL : g.L = L := rfl
  let B : Cnt (LL T N M m m') L → ℤ → Str → Bool := fun ω => hh (LL T N M m m') L ω
  let w : Cnt (LL T N M m m') L → ℝ := wgt (LL T N M m m') L
  have hw0 : ∀ ω, 0 ≤ w ω := wgt_nonneg _ L
  have hw1 : ∑ ω, w ω = 1 := wgt_sum _ L
  let ρ : Cnt (LL T N M m m') L → ℝ := fun ω => rt (fun l => 2 * DD T N M m m' l) L ω
  have hc2 : 2 ≤ cc T N M m m' L := cc_ge F L
  have hρ : ∑ ω, w ω * ρ ω ≤ cc T N M m m' L :=
    rt_avg _ L (cc T N M m m') (by simp [cc]) (fun l hl => by have := hcc l hl; linarith) L le_rfl
  -- what the robot is supposed to do
  have hE : ∀ ω, R.expectedLength (g.scn (B ω)) n ≤ ENNReal.ofReal (r * (n + n * ρ ω)) := by
    intro ω
    obtain ⟨h0, γ, h1, h2⟩ := best F L n hn N₀ h3 ω
    refine ((hR (g.scn (B ω))).2 (pt n 0) rfl γ h1).trans ?_
    rw [ENNReal.ofReal_mul hr0.le]
    exact mul_le_mul_right h2 _
  set δ : ℝ := r * n / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨k, tb, htb⟩ := table R n (fun ω => g.scn (B ω)) (fun ω => ENNReal.ofReal (w ω))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => hw0 ω, hw1, ENNReal.ofReal_one])
    (fun ω => (hR _).1) (Q := ENNReal.ofReal Q) (δ := ENNReal.ofReal δ) ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.2 hδ0)
  let c : Cnt (LL T N M m m') L → Config R.Memory := fun ω => runD (g.scn (B ω)) n tb (ini R.start) k
  let f : Cnt (LL T N M m m') L → ℝ := fun ω => (c ω).length + if n ≤ (c ω).pos.re then 0 else Q
  have hlen : ∀ ω, 0 ≤ (c ω).length := fun ω => (run_inv (S := g.scn (B ω)) n tb R.start k).1
  have hf0 : ∀ ω, 0 ≤ f ω := by
    intro ω; have := hlen ω; simp only [f]; split_ifs <;> linarith
  have hρ0 : ∀ ω, 0 ≤ r * (n + n * ρ ω) := fun ω =>
    mul_nonneg hr0.le (best F L n hn N₀ h3 ω).1
  -- its average in real numbers
  have hup : ∑ ω, w ω * f ω ≤ ∑ ω, w ω * (r * (n + n * ρ ω)) + δ := by
    have h1 : ENNReal.ofReal (∑ ω, w ω * f ω) ≤
        ENNReal.ofReal (∑ ω, w ω * (r * (n + n * ρ ω)) + δ) := by
      rw [ENNReal.ofReal_add (Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (hρ0 ω)) hδ0.le,
        ENNReal.ofReal_sum_of_nonneg fun ω _ => mul_nonneg (hw0 ω) (hf0 ω),
        ENNReal.ofReal_sum_of_nonneg fun ω _ => mul_nonneg (hw0 ω) (hρ0 ω)]
      refine le_trans (le_of_eq ?_) (htb.trans (add_le_add_left ?_ _))
      · refine Finset.sum_congr rfl fun ω _ => ?_
        rw [ENNReal.ofReal_mul (hw0 ω)]
        congr 1
        simp only [f, fine]
        rw [ENNReal.ofReal_add (hlen ω) (by split_ifs <;> linarith)]
        congr 1
        by_cases h : n ≤ (c ω).pos.re
        · rw [if_pos h, if_pos h, ENNReal.ofReal_zero]
        · rw [if_neg h, if_neg h]
      · refine Finset.sum_le_sum fun ω _ => ?_
        rw [ENNReal.ofReal_mul (hw0 ω)]
        exact mul_le_mul_right (hE ω) _
    refine (ENNReal.ofReal_le_ofReal_iff ?_).1 h1
    exact add_nonneg (Finset.sum_nonneg fun ω _ => mul_nonneg (hw0 ω) (hρ0 ω)) hδ0.le
  have hup2 : ∑ ω, w ω * (r * (n + n * ρ ω)) ≤ r * (n + n * cc T N M m m' L) := by
    have h1 : ∑ ω, w ω * (r * (n + n * ρ ω)) = r * (n * ∑ ω, w ω + n * ∑ ω, w ω * ρ ω) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [h1, hw1, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ hr0.le
    have := mul_le_mul_of_nonneg_left hρ (by linarith : 0 ≤ n)
    linarith
  -- its paths
  let γ : Cnt (LL T N M m m') L → ℝ → ℂ := fun ω => cut (g.scn (B ω)) n tb R.start k b
  have hZ : b < 2 * g.Z := by
    have : ((g.Z : ℕ) : ℝ) = N₀ + 1 := by change ((N₀ + 1 : ℕ) : ℝ) = _; push_cast; rfl
    rw [this, hb]
    have : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    linarith
  have hG : b < g.G := by change b < (N₀ : ℝ) / 2 + 1; rw [hb]; linarith
  have hγ : ∀ ω, g.Pth (B ω) (γ ω) := fun ω => Geo.cut_pth (B ω) n tb R.start k hb0 hZ hG
  have hlow := disc_lower F N₀ L (fun ω => g.wlk (γ ω)) (fun ω => (hγ ω).wlk_good)
    (Geo.wlk_na hγ fun ω ω' t _ => Geo.cut_agree (B ω) (B ω') n tb R.start k b t)
    (fun ω => by rw [(hγ ω).wlk_zero]) (fun ω i => (hγ ω).wlk_upr i)
  -- what it pays in one scene
  have hone : ∀ ω, n * ((∑ i ∈ Finset.range N₀, (cstB (1 / 3) (B ω) (g.wlk (γ ω)) i
        + ∑ l ∈ Finset.range L, cstV T (DD T N M m m') l (g.wlk (γ ω)) i))
      + if ∃ i ≤ N₀, (g.wlk (γ ω) i).1 = (T : ℤ) ^ L then 0 else 4 * RR T N M m m' L) ≤ 2 * f ω := by
    intro ω
    have h1 := (hγ ω).cost_le (T := T) (D := DD T N M m m') DD_nonneg
      (fun l => by
        change 2 * n * _ + 2 * n ≤ n * (2 * DD T N M m m' l + 3)
        nlinarith)
      (le_min (hlen ω) hb0) (fun t ht => cut_rest _ n tb R.start k t ht) N₀
    have h2 : min (c ω).length b ≤ (c ω).length := min_le_left _ _
    have h4 := hlen ω
    rw [mul_add]
    refine le_trans (add_le_add (h1.trans h2) le_rfl) ?_
    by_cases h5 : ∃ i ≤ N₀, (g.wlk (γ ω) i).1 = (T : ℤ) ^ L
    · rw [if_pos h5]
      have := hf0 ω
      simp only [f] at this ⊢
      split_ifs at this ⊢ <;> linarith
    · rw [if_neg h5, ← hQ]
      simp only [f]
      split_ifs with h6
      · have h7 : b < (c ω).length := by
          by_contra h7
          push_neg at h7
          refine h5 (Geo.visit (hγ ω) h4 (n := n) ?_ (by positivity) (by push_cast; linarith) h7)
          rw [show γ ω (c ω).length = (c ω).pos from cut_end _ n tb R.start k h7]
          exact h6
        linarith
      · linarith
  have hsum : n * RR T N M m m' L ≤ 2 * ∑ ω, w ω * f ω := by
    refine (mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ n)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    have := mul_le_mul_of_nonneg_left (hone ω) (hw0 ω)
    calc _ = w ω * (n * ((∑ i ∈ Finset.range N₀, (cstB (1 / 3) (B ω) (g.wlk (γ ω)) i
        + ∑ l ∈ Finset.range L, cstV T (DD T N M m m') l (g.wlk (γ ω)) i))
      + if ∃ i ≤ N₀, (g.wlk (γ ω) i).1 = (T : ℤ) ^ L then 0 else 4 * RR T N M m m' L)) := by
          simp only [w, B]; ring
      _ ≤ w ω * (2 * f ω) := this
      _ = _ := by ring
  have h8 := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ n)
  have h9 : 0 < r * n := by positivity
  have h10 : r * n * 2 ≤ r * n * cc T N M m m' L := mul_le_mul_of_nonneg_left hc2 h9.le
  nlinarith

end

end WallLower
