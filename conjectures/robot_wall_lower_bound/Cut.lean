import conjectures.robot_wall_lower_bound.Path2
import conjectures.robot_wall_lower_bound.Runs

/-! The path of a robot, cut off after the length `b`, is a path in the drawing; and two scenes
cannot be told apart before the path touches a place where they differ. -/

namespace WallLower

open RobotWall Set

noncomputable section

section

variable {M : Type} (S : Scene) (n : ℝ) (tb : ℕ → M → Act M) (m₀ : M) (k : ℕ) (b : ℝ)

/-- the path up to the length `b` -/
def cut (t : ℝ) : ℂ := pth S n tb (ini m₀) k (min t b)

lemma pth_norm (t : ℝ) : ‖pth S n tb (ini m₀) k t‖ ≤ max 0 t := by
  obtain ⟨_, _, h3, _, h5⟩ := run_inv (S := S) n tb m₀ k
  rcases le_total t 0 with h | h
  · rw [h3 t h, norm_zero]; exact le_max_left _ _
  · have := h5 0 t h
    rw [h3 0 le_rfl, zero_sub, norm_neg, sub_zero] at this
    exact this.trans (le_max_right _ _)

variable {b}

lemma cut_zero (hb : 0 ≤ b) : cut S n tb m₀ k b 0 = 0 := by
  obtain ⟨_, _, h3, _, _⟩ := run_inv (S := S) n tb m₀ k
  exact h3 _ (min_le_left _ _)

lemma cut_norm (hb : 0 ≤ b) (t : ℝ) : ‖cut S n tb m₀ k b t‖ ≤ b :=
  (pth_norm S n tb m₀ k _).trans (max_le hb (min_le_right _ _))

lemma cut_lip (s t : ℝ) : ‖cut S n tb m₀ k b s - cut S n tb m₀ k b t‖ ≤ |s - t| := by
  obtain ⟨_, _, _, _, h5⟩ := run_inv (S := S) n tb m₀ k
  have key : ∀ s t, s ≤ t → ‖cut S n tb m₀ k b s - cut S n tb m₀ k b t‖ ≤ t - s := by
    intro s t h
    refine (h5 _ _ (min_le_min_right b h)).trans ?_
    rcases le_total t b with h1 | h1
    · rw [min_eq_left h1, min_eq_left (h.trans h1)]
    · rw [min_eq_right h1]
      rcases le_total s b with h2 | h2
      · rw [min_eq_left h2]; linarith
      · rw [min_eq_right h2]; linarith
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key s t h
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.2 h)]; exact key t s h

/-- it rests at the end -/
lemma cut_rest (t : ℝ) (ht : min (runD S n tb (ini m₀) k).length b ≤ t) :
    cut S n tb m₀ k b t = cut S n tb m₀ k b (min (runD S n tb (ini m₀) k).length b) := by
  obtain ⟨_, h2, _, _, _⟩ := run_inv (S := S) n tb m₀ k
  unfold cut
  rcases le_total (runD S n tb (ini m₀) k).length b with h | h
  · rw [min_eq_left h] at ht ⊢
    rw [h2 _ (le_min ht h), h2 _ (le_min le_rfl h)]
  · rw [min_eq_right h] at ht ⊢
    rw [min_eq_right ht, min_self]

lemma cut_end (h : (runD S n tb (ini m₀) k).length ≤ b) :
    cut S n tb m₀ k b (runD S n tb (ini m₀) k).length = (runD S n tb (ini m₀) k).pos := by
  obtain ⟨_, h2, _, _, _⟩ := run_inv (S := S) n tb m₀ k
  unfold cut
  rw [min_eq_left h]; exact h2 _ le_rfl

end

namespace Geo

variable {g : Geo}

lemma cut_pth (B : ℤ → Str → Bool) {M : Type} (n : ℝ) (tb : ℕ → M → Act M) (m₀ : M) (k : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (h1 : b < 2 * g.Z) (h2 : b < g.G) : g.Pth B (cut (g.scn B) n tb m₀ k b) where
  zero := cut_zero _ n tb m₀ k hb
  lip := cut_lip _ n tb m₀ k
  free t := (run_inv (S := g.scn B) n tb m₀ k).2.2.2.1 _
  re_bd t := ((Complex.abs_re_le_norm _).trans (cut_norm _ n tb m₀ k hb t)).trans_lt h1
  im_bd t := ((Complex.abs_im_le_norm _).trans (cut_norm _ n tb m₀ k hb t)).trans_lt h2

variable (g) in
/-- where two patterns differ -/
def Df (B B' : ℤ → Str → Bool) : Set ℂ :=
  ⋃ x ∈ (Ico (-(g.Z : ℤ)) g.Z ×ˢ {a | g.W a}) ∩ {x | B x.1 x.2 ≠ B' x.1 x.2}, {p | g.Cb x.1 x.2 p}

lemma Df_closed (B B' : ℤ → Str → Bool) : IsClosed (g.Df B B') := by
  refine Set.Finite.isClosed_biUnion (((Set.finite_Ico _ _).prod g.W_finite).subset inter_subset_left)
    fun x _ => ?_
  unfold Cb wd
  simp only [Set.setOf_and]
  exact isClosed_const.inter
    (((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))

lemma Df_symm (B B' : ℤ → Str → Bool) : g.Df B B' = g.Df B' B := by
  unfold Df; simp only [ne_comm]

lemma Df_free' {B B' : ℤ → Str → Bool} {p : ℂ} (hp : p ∉ g.Df B B') (h : p ∈ (g.scn B).free) :
    p ∈ (g.scn B').free := by
  rw [mem_free] at h ⊢
  intro i hi h1 h2 h3
  cases i with
  | slot z a =>
    by_cases hB : B z a = true
    · exact h (.slot z a) ⟨hB, hi.2⟩ h1 h2 h3
    · refine hp ?_
      unfold Df
      refine mem_biUnion (x := (z, a)) ⟨⟨⟨hi.2.2.1, hi.2.2.2⟩, hi.2.1⟩, ?_⟩ ?_
      · intro h4; exact hB (h4.trans hi.1)
      · simp only [col] at h1 h2
        push_cast at h1 h2
        exact ⟨hi.2.1, ⟨h1.le, by linarith⟩, h3.1.le, h3.2.le⟩
  | gap m j a => exact h (.gap m j a) hi h1 h2 h3
  | below m => exact h (.below m) hi h1 h2 h3
  | above m => exact h (.above m) hi h1 h2 h3

lemma Df_free {B B' : ℤ → Str → Bool} (p : ℂ) (hp : p ∉ g.Df B B') :
    p ∈ (g.scn B).free ↔ p ∈ (g.scn B').free :=
  ⟨Df_free' hp, Df_free' (by rwa [Df_symm])⟩

/-- before the first place where they differ, the two paths are the same -/
lemma cut_agree (B B' : ℤ → Str → Bool) {M : Type} (n : ℝ) (tb : ℕ → M → Act M) (m₀ : M) (k : ℕ)
    (b t : ℝ) :
    (∀ s ≤ t, cut (g.scn B) n tb m₀ k b s = cut (g.scn B') n tb m₀ k b s) ∨
      ∃ r, 0 ≤ r ∧ r ≤ t ∧ (∀ s ≤ r, cut (g.scn B) n tb m₀ k b s = cut (g.scn B') n tb m₀ k b s) ∧
        ∃ z a, B z a ≠ B' z a ∧ g.Cb z a (cut (g.scn B) n tb m₀ k b r) := by
  unfold cut
  rcases run_agree (S := g.scn B) (S' := g.scn B') n tb m₀ (Df_closed B B') Df_free k with
    ⟨_, h⟩ | ⟨r, h0, _, _, h3, h4⟩
  · exact Or.inl fun s _ => congrFun h _
  · by_cases h5 : r ≤ min t b
    · refine Or.inr ⟨r, h0, h5.trans (min_le_left _ _), fun s hs => h3 _ ((min_le_left _ _).trans hs), ?_⟩
      rw [min_eq_left (h5.trans (min_le_right _ _))]
      unfold Df at h4
      simp only [mem_iUnion] at h4
      obtain ⟨x, hx, h6⟩ := h4
      exact ⟨x.1, x.2, hx.2, h6⟩
    · push_neg at h5
      exact Or.inl fun s hs => h3 _ ((min_le_min_right b hs).trans h5.le)

/-- a path that comes to the wall comes to the corridor `q` -/
lemma visit {B : ℤ → Str → Bool} {γ : ℝ → ℂ} (h : g.Pth B γ) {len : ℝ} (h0 : 0 ≤ len) {n : ℝ}
    (hn : n ≤ (γ len).re) {q : ℤ} (hq : 0 ≤ q) (hqn : 2 * (q : ℝ) + 1 ≤ n) {N : ℕ} (hN : len ≤ N / 2) :
    ∃ i ≤ N, (g.wlk γ i).1 = q := by
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (2 * (q : ℝ) + 1 / 2) ∈ Icc (γ 0).re (γ len).re := by
    rw [h.zero, Complex.zero_re]; constructor <;> linarith
  obtain ⟨t, ⟨ht0, ht1⟩, ht2⟩ := intermediate_value_Icc h0 h.contre.continuousOn h1
  have ht3 : (γ t).re = 2 * (q : ℝ) + 1 / 2 := ht2
  obtain ⟨a, ha⟩ := h.ndA t q (by rw [ht3]; linarith) (by rw [ht3]; linarith)
  obtain ⟨i, hi, h2⟩ := h.wlk_visit (n := N) ht0 (ht1.trans hN) ha
  exact ⟨i, hi, by rw [h2]⟩

end Geo

end

end WallLower
