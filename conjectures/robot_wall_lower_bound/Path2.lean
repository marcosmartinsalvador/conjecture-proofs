import conjectures.robot_wall_lower_bound.Path1
import conjectures.robot_wall_lower_bound.Charge

/-! From a path to a walk on the grid: after `i` half units of time, the place that was visited last. -/

namespace WallLower

open RobotWall Set

noncomputable section

namespace Geo

variable {g : Geo} {B : ℤ → Str → Bool} {γ : ℝ → ℂ}

variable (g γ) in
/-- at time `t` the place visited last is `N`, visited at time `s` -/
def Lst (t : ℝ) (N : ℤ × Str) (s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ t ∧ g.Nd N.1 N.2 (γ s) ∧
    ∀ s', s < s' → s' ≤ t → ∀ M : ℤ × Str, g.Nd M.1 M.2 (γ s') → M = N

lemma Nd.eq {N M : ℤ × Str} {p q : ℂ} (h : g.Nd N.1 N.2 p) (h' : g.Nd M.1 M.2 q)
    (hpq : ‖p - q‖ < 1) : M = N := Prod.ext (h.sep h' hpq).1 (h.sep h' hpq).2

lemma Lst.unique {t s s' : ℝ} {N N' : ℤ × Str} (h : g.Lst γ t N s) (h' : g.Lst γ t N' s') :
    N = N' := by
  rcases lt_trichotomy s s' with h1 | h1 | h1
  · exact (h.2.2.2 s' h1 h'.2.1 _ h'.2.2.1).symm
  · subst h1; exact h'.2.2.1.eq h.2.2.1 (by simp)
  · exact h'.2.2.2 s h1 h.2.1 _ h.2.2.1

lemma Lst.congr {γ' : ℝ → ℂ} {t s : ℝ} {N : ℤ × Str} (h : g.Lst γ t N s)
    (he : ∀ s ≤ t, γ s = γ' s) : g.Lst γ' t N s := by
  refine ⟨h.1, h.2.1, he s h.2.1 ▸ h.2.2.1, fun s' h1 h2 M h3 => h.2.2.2 s' h1 h2 M ?_⟩
  rw [he s' h2]; exact h3

open Classical in
variable (g γ) in
/-- the walk on the grid -/
def wlk (i : ℕ) : ℤ × Str :=
  if h : ∃ N, ∃ s, g.Lst γ ((i : ℝ) / 2) N s then h.choose else (0, fun _ => false)

namespace Pth

variable (h : g.Pth B γ)
include h

lemma close {s t : ℝ} (hst : |s - t| < 1) : ‖γ s - γ t‖ < 1 := (h.lip s t).trans_lt hst

lemma lst_start : g.Lst γ 0 (0, fun _ => false) 0 := by
  have := g.hV
  refine ⟨le_rfl, le_rfl, ⟨W_zero, ?_, ?_⟩, fun s' h1 h2 => by linarith⟩
  · rw [h.zero]; simp
  · rw [h.zero]; unfold wd; rw [bot_zero]; constructor <;> simp <;> linarith

lemma lst_step {t t' s : ℝ} {N : ℤ × Str} (hN : g.Lst γ t N s) (h1 : t ≤ t') (h2 : t' ≤ t + 1 / 2) :
    ∃ N' s', g.Lst γ t' N' s' := by
  by_cases h3 : ∃ s' M, t < s' ∧ s' ≤ t' ∧ g.Nd (M : ℤ × Str).1 M.2 (γ s')
  · obtain ⟨s', M, h4, h5, h6⟩ := h3
    refine ⟨M, s', by linarith [hN.1, hN.2.1], h5, h6, fun r h7 h8 M' h9 => ?_⟩
    exact h6.eq h9 (h.close (by rw [abs_lt]; constructor <;> linarith))
  · push_neg at h3
    refine ⟨N, s, hN.1, hN.2.1.trans h1, hN.2.2.1, fun r h7 h8 M' h9 => ?_⟩
    by_cases h10 : r ≤ t
    · exact hN.2.2.2 r h7 h10 M' h9
    · exact absurd h9 (h3 r M' (not_le.1 h10) h8)

lemma lst_exists (i : ℕ) : ∃ N, ∃ s, g.Lst γ ((i : ℝ) / 2) N s := by
  induction i with
  | zero => exact ⟨_, 0, by simpa using h.lst_start⟩
  | succ i ih =>
    obtain ⟨N, s, h1⟩ := ih
    obtain ⟨N', s', h2⟩ := h.lst_step h1 (t' := ((i + 1 : ℕ) : ℝ) / 2) (by push_cast; linarith)
      (by push_cast; linarith)
    exact ⟨N', s', h2⟩

lemma wlk_spec (i : ℕ) : ∃ s, g.Lst γ ((i : ℝ) / 2) (g.wlk γ i) s := by
  unfold wlk
  rw [dif_pos (h.lst_exists i)]
  exact (h.lst_exists i).choose_spec

lemma wlk_eq {i : ℕ} {N : ℤ × Str} {s : ℝ} (hN : g.Lst γ ((i : ℝ) / 2) N s) : g.wlk γ i = N := by
  obtain ⟨s', h1⟩ := h.wlk_spec i
  exact h1.unique hN

lemma wlk_zero : g.wlk γ 0 = (0, fun _ => false) := by
  refine h.wlk_eq (s := 0) ?_
  simpa using h.lst_start

lemma wlk_W (i : ℕ) : g.W (g.wlk γ i).2 := by
  obtain ⟨s, h1⟩ := h.wlk_spec i
  exact h1.2.2.1.1

lemma nd_closed (N : ℤ × Str) : IsClosed {t | g.Nd N.1 N.2 (γ t)} := by
  unfold Nd wd
  simp only [Set.setOf_and]
  exact isClosed_const.inter
    (((isClosed_le continuous_const h.contre).inter (isClosed_le h.contre continuous_const)).inter
      ((isClosed_le continuous_const h.contim).inter (isClosed_le h.contim continuous_const)))

/-- the last visit of `N` and the first visit of the next place -/
lemma trans_exists {t t' s r : ℝ} {N N' : ℤ × Str} (hN : g.Lst γ t N s) (h1 : t ≤ t')
    (h2 : t' ≤ t + 1 / 2) (hN' : g.Lst γ t' N' r) (hne : N ≠ N') :
    ∃ u u', s ≤ u ∧ u < u' ∧ g.Nd N.1 N.2 (γ u) ∧ (∀ x ∈ Ioo u u', ∀ z a, ¬ g.Nd z a (γ x)) ∧
      g.Lst γ t' N' u' := by
  have hs := hN.2.1
  have hr : t < r := by
    by_contra h3
    push_neg at h3
    rcases lt_trichotomy s r with h4 | h4 | h4
    · exact hne (hN.2.2.2 r h4 h3 _ hN'.2.2.1).symm
    · subst h4; exact hne (hN'.2.2.1.eq hN.2.2.1 (by simp))
    · exact hne (hN'.2.2.2 s h4 (hs.trans h1) _ hN.2.2.1)
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := (isCompact_Icc.inter_right (h.nd_closed N)).exists_isGreatest
    (⟨s, ⟨le_rfl, by linarith⟩, hN.2.2.1⟩ : (Icc s r ∩ {t | g.Nd N.1 N.2 (γ t)}).Nonempty)
  have hu2' : g.Nd N.1 N.2 (γ u) := hu2
  obtain ⟨u', ⟨hv1, hv2⟩, hv3⟩ := (isCompact_Icc.inter_right (h.nd_closed N')).exists_isLeast
    (⟨r, ⟨hu1.2, le_rfl⟩, hN'.2.2.1⟩ : (Icc u r ∩ {t | g.Nd N'.1 N'.2 (γ t)}).Nonempty)
  have hv2' : g.Nd N'.1 N'.2 (γ u') := hv2
  have huu : u < u' := by
    refine lt_of_le_of_ne hv1.1 ?_
    rintro rfl
    exact hne (hv2'.eq hu2' (by simp))
  have htu : t < u' := by
    by_contra h3
    push_neg at h3
    exact hne (hN.2.2.2 u' (by linarith [hu1.1]) h3 _ hv2').symm
  have hr2 := hN'.2.1
  refine ⟨u, u', hu1.1, huu, hu2', fun x hx z a hz => ?_, by linarith [hN.1, hu1.1], by linarith [hv1.2],
    hv2', fun s' h3 h4 M h5 => ?_⟩
  · by_cases h3 : x ≤ t
    · have h4 := hN.2.2.2 x (by linarith [hu1.1, hx.1]) h3 (z, a) hz
      have := hu3 ⟨⟨by linarith [hu1.1, hx.1], by linarith [hv1.2, hx.2]⟩, by rw [← h4]; exact hz⟩
      linarith [hx.1]
    · push_neg at h3
      have h4 : (z, a) = N' := Nd.eq (N := N') (M := (z, a)) hN'.2.2.1 hz
        (h.close (by rw [abs_lt]; constructor <;> linarith [hv1.2, hx.2]))
      have := hv3 ⟨⟨hx.1.le, by linarith [hv1.2, hx.2]⟩, by rw [← h4]; exact hz⟩
      linarith [hx.2]
  · exact hv2'.eq h5 (h.close (by rw [abs_lt]; constructor <;> linarith))

/-- one half unit of time -/
lemma step_cases {i : ℕ} {s : ℝ} (hs : g.Lst γ ((i : ℝ) / 2) (g.wlk γ i) s) :
    (g.wlk γ (i + 1) = g.wlk γ i ∧ g.Lst γ (((i + 1 : ℕ) : ℝ) / 2) (g.wlk γ (i + 1)) s) ∨
    ∃ u u', s ≤ u ∧ u < u' ∧ g.Nd (g.wlk γ i).1 (g.wlk γ i).2 (γ u) ∧
      (∀ x ∈ Ioo u u', ∀ z a, ¬ g.Nd z a (γ x)) ∧
      g.Lst γ (((i + 1 : ℕ) : ℝ) / 2) (g.wlk γ (i + 1)) u' ∧ g.wlk γ i ≠ g.wlk γ (i + 1) := by
  obtain ⟨r, hr⟩ := h.wlk_spec (i + 1)
  have e1 : (i : ℝ) / 2 ≤ ((i + 1 : ℕ) : ℝ) / 2 := by push_cast; linarith
  have e2 : ((i + 1 : ℕ) : ℝ) / 2 ≤ (i : ℝ) / 2 + 1 / 2 := by push_cast; linarith
  by_cases hne : g.wlk γ i = g.wlk γ (i + 1)
  · refine Or.inl ⟨hne.symm, ?_⟩
    rw [← hne] at hr ⊢
    refine ⟨hs.1, hs.2.1.trans e1, hs.2.2.1, fun s' h1 h2 M h3 => ?_⟩
    by_cases h4 : s' ≤ (i : ℝ) / 2
    · exact hs.2.2.2 s' h1 h4 M h3
    · rcases lt_trichotomy r s' with h5 | h5 | h5
      · exact hr.2.2.2 s' h5 h2 M h3
      · subst h5; exact hr.2.2.1.eq h3 (by simp)
      · exact hr.2.2.1.eq h3 (h.close (by rw [abs_lt]; constructor <;> linarith [hr.2.1]))
  · obtain ⟨u, u', h1, h2, h3, h4, h5⟩ := h.trans_exists hs e1 e2 hr hne
    exact Or.inr ⟨u, u', h1, h2, h3, h4, h5, hne⟩

lemma wlk_step (i : ℕ) : |(g.wlk γ (i + 1)).1 - (g.wlk γ i).1| ≤ 1 := by
  obtain ⟨s, hs⟩ := h.wlk_spec i
  rcases h.step_cases hs with ⟨h1, _⟩ | ⟨u, u', _, h2, h3, h4, h5, _⟩
  · rw [h1]; simp
  · exact h.near h2.le h4 h3 h5.2.2.1

lemma wlk_good {T : ℕ} [NeZero T] : GoodP T (g.wlk γ) := by
  intro l
  refine ⟨qq_pos l, fun i => ?_⟩
  rw [pl_apply, pl_apply]
  exact h.wlk_step i

lemma wlk_upr (i : ℕ) : upr g.L (g.wlk γ i).2 = fun _ => false := by
  funext j
  rw [upr_apply]
  exact h.wlk_W i _ (Nat.le_add_right _ _)

omit h in
lemma upr_eq_iff (l : ℕ) (a b : Str) : upr l a = upr l b ↔ ∀ j, l ≤ j → a j = b j := by
  constructor
  · intro h j hj
    have := congrFun h (j - l)
    rw [upr_apply, upr_apply] at this
    rwa [show l + (j - l) = j by omega] at this
  · intro h
    funext j
    rw [upr_apply, upr_apply]
    exact h _ (by omega)

omit h in
/-- all levels together: only the highest level at which the strips differ costs something -/
lemma sum_cstV {T : ℕ} {D : ℕ → ℝ} (n : ℕ) {p : ℕ → ℤ × Str} {i k : ℕ} (hD : ∀ l, 0 ≤ D l)
    (h1 : (p i).2 k ≠ (p (i + 1)).2 k) (h2 : ∀ j, k < j → (p i).2 j = (p (i + 1)).2 j) :
    ∑ l ∈ Finset.range n, cstV T D l p i ≤ D k := by
  classical
  have h3 : ∀ l, l ≠ k → cstV T D l p i = 0 := by
    intro l hl
    unfold cstV
    refine if_neg ?_
    rintro ⟨h4, h5⟩
    simp only [pl_apply] at h4 h5
    rw [upr_eq_iff] at h4
    rw [upr_apply, upr_apply, add_zero] at h5
    rcases lt_or_gt_of_ne hl with h6 | h6
    · exact h1 (h4 k h6)
    · exact h5 (h2 l h6)
  have h4 : cstV T D k p i ≤ D k := by
    unfold cstV; split_ifs <;> [exact le_rfl; exact hD k]
  by_cases hk : k ∈ Finset.range n
  · rw [Finset.sum_eq_single_of_mem k hk fun l _ hl => h3 l hl]; exact h4
  · rw [Finset.sum_eq_zero fun l hl => h3 l (by rintro rfl; exact hk hl)]; exact hD k

omit h in
lemma sum_cstV_zero {T : ℕ} {D : ℕ → ℝ} (n : ℕ) {p : ℕ → ℤ × Str} {i : ℕ}
    (h1 : (p i).2 = (p (i + 1)).2) : ∑ l ∈ Finset.range n, cstV T D l p i = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  unfold cstV
  refine if_neg ?_
  rintro ⟨_, h5⟩
  simp only [pl_apply] at h5
  rw [h1] at h5
  exact h5 rfl

/-- **The cost of the walk is at most the length of the path.** `len` is the time after which the path rests. -/
theorem cost_le {T : ℕ} {D : ℕ → ℝ} (hD : ∀ l, 0 ≤ D l) (hE : ∀ l, 2 * g.V * D l + 2 * g.V ≤ g.E l)
    {len : ℝ} (h0 : 0 ≤ len) (hlen : ∀ t, len ≤ t → γ t = γ len) (n : ℕ) :
    g.V * ∑ i ∈ Finset.range n, (cstB (1 / 3) B (g.wlk γ) i
      + ∑ l ∈ Finset.range g.L, cstV T D l (g.wlk γ) i) ≤ len := by
  classical
  have hV := g.hV
  have main : ∃ s, g.Lst γ ((n : ℝ) / 2) (g.wlk γ n) s ∧ s ≤ len ∧
      2 * g.V * ∑ i ∈ Finset.range n, ∑ l ∈ Finset.range g.L, cstV T D l (g.wlk γ) i ≤ s ∧
      ∃ σ, 0 ≤ σ ∧ σ ≤ s ∧ 3 * g.V * ∑ i ∈ Finset.range n, cstB (1 / 3) B (g.wlk γ) i ≤ σ ∧
        (σ = 0 ∨ ∃ w b, Ev g γ w b σ ∧ ∃ j < n, Crosses (g.wlk γ) j w b) := by
    induction n with
    | zero =>
      refine ⟨0, ?_, h0, by simp, 0, le_rfl, le_rfl, by simp, Or.inl rfl⟩
      rw [h.wlk_zero]; simpa using h.lst_start
    | succ n ih =>
      obtain ⟨s, h1, h2, h3, σ, h4, h5, h6, h7⟩ := ih
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h7' : σ = 0 ∨ ∃ w b, Ev g γ w b σ ∧ ∃ j < n + 1, Crosses (g.wlk γ) j w b := by
        rcases h7 with h7 | ⟨w, b, h7, j, h8, h9⟩
        · exact Or.inl h7
        · exact Or.inr ⟨w, b, h7, j, by omega, h9⟩
      rcases h.step_cases h1 with ⟨h8, h9⟩ | ⟨u, u', h8, h9, h10, h11, h12, hne⟩
      · refine ⟨s, h9, h2, ?_, σ, h4, h5, ?_, h7'⟩
        · rw [sum_cstV_zero g.L (by rw [h8]), add_zero]; exact h3
        · have : cstB (1 / 3) B (g.wlk γ) n = 0 := by
            unfold cstB
            refine if_neg ?_
            rintro ⟨z, a, ⟨_, _, h13⟩, _⟩
            rw [h8] at h13
            omega
          rw [this, add_zero]; exact h6
      · have hNd' := h12.2.2.1
        refine ⟨u', h12, ?_, ?_, ?_⟩
        · -- the new place is visited before the path rests
          by_contra h13
          push_neg at h13
          have h14 := hlen u' h13.le
          by_cases h15 : len ≤ u
          · -- both visits would be at the same point
            have h16 := hlen u h15
            exact hne (hNd'.eq h10 (by rw [h14, h16]; simp))
          · exact h11 len ⟨not_le.1 h15, h13⟩ _ _ (h14 ▸ hNd')
        · have h13 : 2 * g.V * ∑ l ∈ Finset.range g.L, cstV T D l (g.wlk γ) n ≤ u' - u := by
            by_cases h14 : (g.wlk γ n).2 = (g.wlk γ (n + 1)).2
            · rw [sum_cstV_zero g.L h14]; linarith
            · obtain ⟨k, h15, h16⟩ := exists_top (h.wlk_W n) (h.wlk_W (n + 1)) h14
              have h17 := sum_cstV (T := T) g.L hD h15 h16
              have h18 := dist_strip (h.wlk_W n) (h.wlk_W (n + 1)) h15 h16
              have h19 := h.im_lip u u'
              rw [abs_sub_comm u u', abs_of_nonneg (by linarith : 0 ≤ u' - u)] at h19
              have h20 := hE k
              obtain ⟨a1, a2⟩ := h10.2.2
              obtain ⟨b1, b2⟩ := hNd'.2.2
              have h21 : g.E k - 2 * g.V ≤ |(γ u).im - (γ u').im| := by
                rcases le_abs.1 h18 with h | h
                · exact le_abs.2 (Or.inl (by linarith))
                · exact le_abs.2 (Or.inr (by linarith))
              have h22 := mul_le_mul_of_nonneg_left h17 (by linarith : 0 ≤ 2 * g.V)
              linarith
          rw [mul_add]; linarith
        · by_cases h13 : FstB B (g.wlk γ) n
          · obtain ⟨w, b, ⟨c1, c2, c3⟩, c4, c5⟩ := h13
            rw [c1] at h10
            rw [c2] at hNd'
            obtain ⟨τ, h14, h15⟩ := h.event h9 h11 h10 hNd' c3 c4
            refine ⟨τ, by linarith [h1.1, h14.1], h14.2.le, ?_,
              Or.inr ⟨w, b, h15, n, by omega, c1, c2, c3⟩⟩
            have h16 : σ + g.V ≤ τ := by
              rcases h7 with h7 | ⟨w', b', h7, j, h17, h18⟩
              · rw [h7, zero_add]; exact h.ev_start (by linarith [h1.1, h14.1]) h15
              · refine h.ev_dist (by linarith [h14.1]) h7 h15 ?_
                rintro ⟨rfl, rfl⟩
                exact c5 j h17 h18
            have h17 : cstB (1 / 3) B (g.wlk γ) n = 1 / 3 :=
              if_pos ⟨w, b, ⟨c1, c2, c3⟩, c4, c5⟩
            rw [h17, mul_add]
            linarith
          · refine ⟨σ, h4, by linarith, ?_, h7'⟩
            have h17 : cstB (1 / 3) B (g.wlk γ) n = 0 := if_neg h13
            rw [h17, add_zero]; exact h6
  obtain ⟨s, _, h2, h3, σ, h4, h5, h6, _⟩ := main
  rw [Finset.sum_add_distrib, mul_add]
  nlinarith

/-- a place that is visited in time is on the walk -/
lemma wlk_visit {t : ℝ} (h0 : 0 ≤ t) {n : ℕ} (hn : t ≤ (n : ℝ) / 2) {z : ℤ} {a : Str}
    (hz : g.Nd z a (γ t)) : ∃ i ≤ n, g.wlk γ i = (z, a) := by
  have h1 := Nat.le_ceil (2 * t)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ 2 * t by linarith)
  refine ⟨⌈2 * t⌉₊, Nat.ceil_le.2 (by linarith), ?_⟩
  refine h.wlk_eq (s := t) ⟨h0, by linarith, hz, fun s' h3 h4 M h5 => ?_⟩
  exact Nd.eq (N := (z, a)) hz h5 (h.close (by rw [abs_lt]; constructor <;> linarith))

/-- when the path touches the place of a box, then the place visited last is next to it -/
lemma slot {t s : ℝ} {N : ℤ × Str} (hN : g.Lst γ t N s) {z : ℤ} {a : Str} (hc : g.Cb z a (γ t)) :
    N.2 = a ∧ (N.1 = z ∨ N.1 = z + 1) := by
  have side : ∀ x, s ≤ x → x ≤ t → g.Cb z a (γ x) → ¬ g.Sl z a (γ x) →
      N.2 = a ∧ (N.1 = z ∨ N.1 = z + 1) := by
    intro x h1 h2 h3 h4
    have key : ∀ M : ℤ × Str, g.Nd M.1 M.2 (γ x) → M = N := by
      intro M hM
      rcases h1.eq_or_lt with h5 | h5
      · subst h5; exact hN.2.2.1.eq hM (by simp)
      · exact hN.2.2.2 x h5 h2 M hM
    by_cases h5 : (γ x).re = 2 * z + 1
    · have := key (z, a) ⟨h3.1, ⟨by linarith, h5.le⟩, h3.2.2⟩
      rw [← this]; exact ⟨rfl, Or.inl rfl⟩
    · by_cases h6 : (γ x).re = 2 * z + 2
      · have := key (z + 1, a) ⟨h3.1, ⟨by push_cast; linarith, by push_cast; linarith⟩, h3.2.2⟩
        rw [← this]; exact ⟨rfl, Or.inr rfl⟩
      · exact absurd ⟨h3.1, ⟨lt_of_le_of_ne h3.2.1.1 (Ne.symm h5), lt_of_le_of_ne h3.2.1.2 h6⟩,
          h3.2.2⟩ h4
  by_cases h1 : g.Sl z a (γ t)
  · obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := (isCompact_Icc.inter_right (h.nd_closed N)).exists_isGreatest
      (⟨s, ⟨le_rfl, hN.2.1⟩, hN.2.2.1⟩ : (Icc s t ∩ {t | g.Nd N.1 N.2 (γ t)}).Nonempty)
    have hu2' : g.Nd N.1 N.2 (γ u) := hu2
    have hnot : ¬ g.Sl z a (γ u) := by
      rintro ⟨_, ⟨h2, h3⟩, _⟩
      obtain ⟨h4, h5⟩ := hu2'.2.1
      have h6 : (z : ℝ) < N.1 := by linarith
      have h7 : (N.1 : ℝ) < z + 1 := by linarith
      have h8 : z < N.1 := by exact_mod_cast h6
      have h9 : N.1 < z + 1 := by exact_mod_cast h7
      omega
    have hut : u < t := by
      refine lt_of_le_of_ne hu1.2 ?_
      rintro rfl
      exact hnot h1
    have h2 := h.stay (I := Ioc u t) isPreconnected_Ioc (fun x hx w b hw => by
      have h3 := hN.2.2.2 x (by linarith [hu1.1, hx.1]) hx.2 (w, b) hw
      have := hu3 ⟨⟨by linarith [hu1.1, hx.1], hx.2⟩, by rw [← h3]; exact hw⟩
      linarith [hx.1]) ⟨hut, le_rfl⟩ h1
    have h3 := h.closed_slab hut (fun x hx => h2 x ⟨hx.1, hx.2.le⟩) u ⟨le_rfl, hut.le⟩
    exact side u hu1.1 hu1.2 h3 hnot
  · exact side t hN.2.1 le_rfl hc h1

omit h in
lemma wlk_congr {B' : ℤ → Str → Bool} {γ' : ℝ → ℂ} (h : g.Pth B γ) (h' : g.Pth B' γ') {i : ℕ}
    (he : ∀ s ≤ (i : ℝ) / 2, γ s = γ' s) : g.wlk γ i = g.wlk γ' i := by
  obtain ⟨s, hs⟩ := h.wlk_spec i
  exact (h'.wlk_eq (hs.congr he)).symm

end Pth

/-- **What the path has not touched has no influence on the walk.** -/
theorem wlk_na {Ω : Type*} {B : Ω → ℤ → Str → Bool} {γ : Ω → ℝ → ℂ} (h : ∀ ω, g.Pth (B ω) (γ ω))
    (ht : ∀ ω ω' t, 0 ≤ t → (∀ s ≤ t, γ ω s = γ ω' s) ∨ ∃ r, 0 ≤ r ∧ r ≤ t ∧
      (∀ s ≤ r, γ ω s = γ ω' s) ∧ ∃ z a, B ω z a ≠ B ω' z a ∧ g.Cb z a (γ ω r)) :
    NA B fun ω => g.wlk (γ ω) := by
  intro ω ω' i hag j hj
  dsimp only at hag ⊢
  have hij : (j : ℝ) / 2 ≤ (i : ℝ) / 2 := by
    have : (j : ℝ) ≤ i := by exact_mod_cast hj
    linarith
  rcases ht ω ω' ((i : ℝ) / 2) (by positivity) with h1 | ⟨r, h1, h2, h3, z, a, h4, h5⟩
  · exact Pth.wlk_congr (h ω) (h ω') fun s hs => h1 s (hs.trans hij)
  -- the half unit of time in which the box is touched
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, (k : ℝ) / 2 ≤ r ∧ r < ((k + 1 : ℕ) : ℝ) / 2 := by
    refine ⟨⌊2 * r⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (show 0 ≤ 2 * r by linarith); linarith
    · have := Nat.lt_floor_add_one (2 * r); push_cast; linarith
  have hki : k ≤ i := by
    have : (k : ℝ) ≤ i := by linarith
    exact_mod_cast this
  -- a place next to a box that is different cannot be on the walk before the end
  have bad : ∀ N : ℤ × Str, (N.2 = a ∧ (N.1 = z ∨ N.1 = z + 1)) → ∀ k' < i, g.wlk (γ ω) k' ≠ N := by
    rintro N ⟨h6, h7⟩ k' hk' h8
    refine h4 ?_
    have h9 := hag k' hk' z (by rw [h8]; omega)
    rwa [h8, h6] at h9
  obtain ⟨s₀, h6⟩ := (h ω).wlk_spec k
  obtain ⟨N, s, h7⟩ := (h ω).lst_step h6 hk1 (by push_cast at hk2; linarith)
  have h8 := (h ω).slot h7 h5
  by_cases hs : s ≤ (k : ℝ) / 2
  · -- the place was visited before
    have h9 : g.wlk (γ ω) k = N := (h ω).wlk_eq (s := s)
      ⟨h7.1, hs, h7.2.2.1, fun s' a1 a2 M a3 => h7.2.2.2 s' a1 (a2.trans hk1) M a3⟩
    rcases hki.lt_or_eq with h10 | h10
    · exact absurd h9 (bad N h8 k h10)
    · subst h10
      exact Pth.wlk_congr (h ω) (h ω') fun s hs' => h3 s (by linarith)
  · push_neg at hs
    by_cases hjk : j ≤ k
    · have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      exact Pth.wlk_congr (h ω) (h ω') fun s hs' => h3 s (by linarith)
    · have key : ∀ (ω₁ : Ω), (∀ s ≤ r, γ ω s = γ ω₁ s) → g.wlk (γ ω₁) (k + 1) = N := by
        intro ω₁ he
        have h9 := h7.congr he
        refine (h ω₁).wlk_eq (s := s) ⟨h9.1, h7.2.1.trans hk2.le, h9.2.2.1, fun s' a1 a2 M a3 => ?_⟩
        refine h9.2.2.1.eq a3 ((h ω₁).close ?_)
        push_cast at a2
        rw [abs_lt]; constructor <;> linarith
      have h9 := key ω fun _ _ => rfl
      have h10 := key ω' h3
      by_cases h11 : k + 1 < i
      · exact absurd h9 (bad N h8 (k + 1) h11)
      · have : j = k + 1 := by omega
        rw [this, h9, h10]

end Geo

end

end WallLower
