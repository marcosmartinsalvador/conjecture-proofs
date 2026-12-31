import conjectures.robot_wall_lower_bound.Charge
import conjectures.robot_wall_lower_bound.Top4

/-! All levels together: the cost of every walk, and the average cost of a good route. -/

namespace WallLower

open Finset

noncomputable section

/-- the numbers of one level fit together -/
structure Fit (T N : ℕ) [NeZero N] (k m m' M : ℕ) : Prop where
  hT : T = 2 ^ k
  hk : 1 ≤ k
  hN : N = 2 * M
  hm : 24 ≤ m
  hmm : 8000 * (k + 1) * m ≤ m'
  hM : 4 * m' ≤ M
  hq : 16 * ((T : ℝ) * k) ≤ ZZ N m' * (m : ℝ) ^ 2
  hz : 5120 ≤ (T : ℝ) / ZZ N m'

variable {T N : ℕ} [NeZero N] {k m m' M : ℕ}

/-- growth of the cost per level -/
def BB (T N : ℕ) [NeZero N] (M m m' : ℕ) : ℝ := AA T N M m m' + T / ZZ N m' / 160

/-- cost of a copy of level `l`; the two sides of the next level are 64 times that apart -/
def RR (T N : ℕ) [NeZero N] (M m m' : ℕ) (l : ℕ) : ℝ := 1 / 3 * BB T N M m m' ^ l

def DD (T N : ℕ) [NeZero N] (M m m' : ℕ) (l : ℕ) : ℝ := 64 * RR T N M m m' l

lemma BB_ge : (T : ℝ) / 4 ≤ BB T N M m m' := by
  have h1 := AA_ge (T := T) (N := N) (M := M) (m := m) (m' := m')
  have h2 := ZZ_pos (N := N) (m' : ℝ)
  have : 0 ≤ (T : ℝ) / ZZ N m' / 160 := by positivity
  unfold BB; linarith

lemma BB_nonneg : 0 ≤ BB T N M m m' := le_trans (by positivity) BB_ge

lemma RR_nonneg (l : ℕ) : 0 ≤ RR T N M m m' l :=
  mul_nonneg (by norm_num) (pow_nonneg BB_nonneg l)

lemma DD_nonneg (l : ℕ) : 0 ≤ DD T N M m m' l := mul_nonneg (by norm_num) (RR_nonneg l)

theorem tower [NeZero T] (F : Fit T N k m m' M) (n : ℕ) (l : ℕ) :
    ∃ M₁, 0 ≤ M₁ ∧ M₁ ≤ 4 * RR T N M m m' l ∧
      Clm (LL T N M m m') n (1 / 3) (DD T N M m m') l (RR T N M m m' l) M₁ := by
  induction l with
  | zero =>
    refine ⟨1 / 3, by norm_num, by norm_num [RR], ?_⟩
    have := clm_zero (LL T N M m m') n (1 / 3) (DD T N M m m')
    simpa [RR] using this
  | succ l ih =>
    obtain ⟨M₁, h1, h2, h3⟩ := ih
    have hR := RR_nonneg (T := T) (N := N) (M := M) (m := m) (m' := m') l
    have hB := BB_ge (T := T) (N := N) (M := M) (m := m) (m' := m')
    refine ⟨T * RR T N M m m' l, by positivity, ?_, clm_succ hR h1 ?_ ?_ h3⟩
    · have : RR T N M m m' (l + 1) = RR T N M m m' l * BB T N M m m' := by
        unfold RR; rw [pow_succ]; ring
      rw [this]; nlinarith
    · unfold DD; linarith
    · refine top_ineq F.hT F.hk F.hN F.hm F.hmm F.hM F.hq hR (by unfold DD; linarith) ?_
      have : RR T N M m m' (l + 1) = RR T N M m m' l * BB T N M m m' := by
        unfold RR; rw [pow_succ]; ring
      rw [this]
      unfold DD BB
      have h4 := F.hz
      nlinarith

/-- the whole scene is one copy -/
def root : Str × ℤ := (fun _ => false, 0)

open Classical in
/-- where the pairs of boxes are -/
def hh [NeZero T] (Λ : TopLaw T) (L : ℕ) (ω : Cnt Λ L) (z : ℤ) (a : Str) : Bool :=
  if Ein T L root z a then blk Λ L ω z a else false

open Classical in
/-- **The discrete lower bound.** Every walk that knows only what it has seen, and that starts at
the corridor 0, costs at least `RR L` on average, where not coming to the end counts `4 * RR L`. -/
theorem disc_lower [NeZero T] (F : Fit T N k m m' M) (n L : ℕ)
    (P : Cnt (LL T N M m m') L → ℕ → ℤ × Str)
    (hP : ∀ ω, GoodP T (P ω)) (hna : NA (hh (LL T N M m m') L) P)
    (h0 : ∀ ω, (P ω 0).1 = 0) (hs : ∀ ω i, upr L (P ω i).2 = fun _ => false) :
    RR T N M m m' L ≤ ∑ ω, wgt (LL T N M m m') L ω *
      ((∑ i ∈ range n, (cstB (1 / 3) (hh (LL T N M m m') L ω) (P ω) i
        + ∑ l ∈ range L, cstV T (DD T N M m m') l (P ω) i))
      + if ∃ i ≤ n, (P ω i).1 = (T : ℤ) ^ L then 0 else 4 * RR T N M m m' L) := by
  obtain ⟨M₁, h1, h2, h3⟩ := tower F n L
  have hop : ∀ ω, opn1 (qq T L) (pl L (P ω)) root 0 := by
    intro ω
    refine ⟨⟨?_, Or.inl ?_⟩, fun j hj => by omega⟩
    · rw [pl_apply]; exact hs ω 0
    · rw [pl_apply]; simp [h0 ω, root]
  have h4 := h3 root (hh (LL T N M m m') L) P hP hna
    (fun ω z a hz => by unfold hh; rw [if_pos hz])
    (fun ω ω' z a hz => by unfold hh; rw [if_neg hz, if_neg hz])
    (fun ω => ⟨0, Nat.zero_le _, hop ω⟩)
  refine h4.trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (wgt_nonneg _ _ _))
  refine add_le_add ?_ ?_
  · have h5 := charge (Λ := LL T N M m m') (n := n) (R₀ := 1 / 3) (D := DD T N M m m')
      (by norm_num) DD_nonneg (hP ω) (hh (LL T N M m m') L ω) L {root} (fun _ => ω)
      (fun c hc z a hz => by
        rw [mem_singleton] at hc; subst hc
        unfold hh; rw [if_pos hz])
    rwa [sum_singleton] at h5
  · by_cases h5 : ∃ i ≤ n, (P ω i).1 = (T : ℤ) ^ L
    · rw [if_pos h5]
      obtain ⟨i, hi, h6⟩ := h5
      rw [if_pos]
      have hq := qq_pos (T := T) L
      refine ⟨0, i, Nat.zero_le _, hi, hop ω, fun j _ _ => ?_, ⟨?_, Or.inr ?_⟩, ?_⟩
      · rw [pl_apply]; exact hs ω j
      · rw [pl_apply]; exact hs ω i
      · rw [pl_apply]; simp [h6, root, qq_eq]
      · rw [pl_apply, pl_apply]
        simp only [h0 ω, h6, ← qq_eq]
        exact hq.ne'
    · rw [if_neg h5]
      split_ifs
      · exact h1.trans h2
      · exact h2

/-- length of the good route, without the horizontal parts -/
def rt (D : ℕ → ℝ) : (l : ℕ) → Cnt (LL T N M m m') l → ℝ
  | 0, _ => 2
  | l + 1, ω => 4 * D l + ∑ t : Fin T,
      if (LL T N M m m').on ω.1 t (!ω.1.1) = true then rt D l (ω.2 (t, !ω.1.1)) else 0

/-- its average -/
theorem rt_avg (D : ℕ → ℝ) (L : ℕ) (c : ℕ → ℝ) (h0 : 2 ≤ c 0)
    (hc : ∀ l < L, 4 * D l + AA T N M m m' * c l ≤ c (l + 1)) (l : ℕ) (hl : l ≤ L) :
    ∑ ω, wgt (LL T N M m m') l ω * rt D l ω ≤ c l := by
  induction l with
  | zero =>
    have h1 := wgt_sum (LL T N M m m') 0
    simp only [rt]
    rw [← sum_mul, h1]; linarith
  | succ l ih =>
    have ih := ih (by omega)
    refine le_trans ?_ (hc l (by omega))
    rw [sum_cnt_succ]
    have h1 : ∀ (B : Fin T × Bool) (f : Cnt (LL T N M m m') l → ℝ),
        ∑ u, wt (fun _ : Fin T × Bool => wgt (LL T N M m m') l) u * f (u B)
          = ∑ v, wgt (LL T N M m m') l v * f v := by
      intro B f
      have := resample (P := fun _ : Fin T × Bool => wgt (LL T N M m m') l)
        (fun _ => wgt_sum _ l) B (fun _ v => f v) (fun _ _ _ => rfl)
      rw [this, ← sum_mul, sum_wt (fun _ => wgt_sum _ l), one_mul]
    have hW : ∑ u, wt (fun _ : Fin T × Bool => wgt (LL T N M m m') l) u = 1 :=
      sum_wt (fun _ => wgt_sum _ l)
    have h2 : ∀ θ : Tht T N, ∑ u : Fin T × Bool → Cnt (LL T N M m m') l,
        wgt (LL T N M m m') (l + 1) (mkC (Λ := LL T N M m m') θ u)
          * rt D (l + 1) (mkC (Λ := LL T N M m m') θ u)
        ≤ ww m m' θ * (4 * D l + c l * ∑ t, b2r (onn M θ t (!θ.1))) := by
      intro θ
      have e1 : ∀ u : Fin T × Bool → Cnt (LL T N M m m') l,
          wgt (LL T N M m m') (l + 1) (mkC (Λ := LL T N M m m') θ u)
            * rt D (l + 1) (mkC (Λ := LL T N M m m') θ u)
          = ww m m' θ * (wt (fun _ : Fin T × Bool => wgt (LL T N M m m') l) u * (4 * D l)
            + ∑ t : Fin T, b2r (onn M θ t (!θ.1)) *
              (wt (fun _ : Fin T × Bool => wgt (LL T N M m m') l) u * rt D l (u (t, !θ.1)))) := by
        intro u
        have e2 : rt D (l + 1) (mkC (Λ := LL T N M m m') θ u) = 4 * D l + ∑ t : Fin T,
          if onn M θ t (!θ.1) = true then rt D l (u (t, !θ.1)) else 0 := rfl
        have e3 : wgt (LL T N M m m') (l + 1) (mkC (Λ := LL T N M m m') θ u)
          = ww m m' θ * wt (fun _ : Fin T × Bool => wgt (LL T N M m m') l) u := rfl
        rw [e2, e3, mul_assoc, mul_add, mul_sum]
        congr 3
        funext t
        unfold b2r; split_ifs <;> ring
      simp_rw [e1]
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (ww_nonneg _ _ _)
      rw [sum_add_distrib, ← sum_mul, hW, one_mul, sum_comm]
      refine add_le_add le_rfl ?_
      rw [mul_sum]
      refine sum_le_sum fun t _ => ?_
      rw [← mul_sum, h1 (t, !θ.1) (rt D l), mul_comm]
      exact mul_le_mul_of_nonneg_right ih (b2r_nonneg _)
    refine (sum_le_sum fun θ _ => h2 θ).trans ?_
    have h3 : ∑ θ : Tht T N, ww m m' θ * (4 * D l + c l * ∑ t, b2r (onn M θ t (!θ.1)))
        = 4 * D l + c l * AA T N M m m' := by
      have h4 : Ex m m' (fun θ : Tht T N => 4 * D l + c l * ∑ t, b2r (onn M θ t (!θ.1)))
          = 4 * D l + c l * AA T N M m m' := by
        rw [Ex_add (fun _ => 4 * D l), Ex_const, Ex_mul, AA_good]
      exact h4
    exact (h3.le).trans (by linarith)

end

end WallLower
