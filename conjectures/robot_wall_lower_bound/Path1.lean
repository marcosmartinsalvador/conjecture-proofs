import conjectures.robot_wall_lower_bound.Boxes

/-! Continuous paths in the scene: places on the grid, and what lies between two of them. -/

namespace WallLower

open RobotWall Set

noncomputable section

namespace Geo

variable {g : Geo} {B : ℤ → Str → Bool} {γ : ℝ → ℂ}

variable (g) in
/-- heights of the strip `a`, the wide form -/
def wd (a : Str) (y : ℝ) : Prop := g.bot a - g.V ≤ y ∧ y ≤ g.bot a + 2 * g.V

variable (g) in
/-- the place `(z, a)` of the grid -/
def Nd (z : ℤ) (a : Str) (p : ℂ) : Prop := g.W a ∧ (2 * z ≤ p.re ∧ p.re ≤ 2 * z + 1) ∧ g.wd a p.im

variable (g) in
/-- the open place between `(z, a)` and `(z + 1, a)` -/
def Sl (z : ℤ) (a : Str) (p : ℂ) : Prop :=
  g.W a ∧ (2 * z + 1 < p.re ∧ p.re < 2 * z + 2) ∧ g.wd a p.im

variable (g) in
/-- the same with its edges: here the box is, if there is one -/
def Cb (z : ℤ) (a : Str) (p : ℂ) : Prop :=
  g.W a ∧ (2 * z + 1 ≤ p.re ∧ p.re ≤ 2 * z + 2) ∧ g.wd a p.im

lemma wd_eq {a b : Str} (ha : g.W a) (hb : g.W b) {y y' : ℝ} (h : g.wd a y) (h' : g.wd b y')
    (hy : |y - y'| < 1) : a = b := by
  by_contra hne
  have h1 := dist_strip' ha hb hne
  have h2 := g.hV
  obtain ⟨h3, h4⟩ := abs_lt.1 hy
  obtain ⟨h5, h6⟩ := h
  obtain ⟨h7, h8⟩ := h'
  rcases le_abs.1 h1 with h | h <;> linarith

lemma re_le_norm' (p q : ℂ) : |p.re - q.re| ≤ ‖p - q‖ := by
  rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _

lemma im_le_norm' (p q : ℂ) : |p.im - q.im| ≤ ‖p - q‖ := by
  rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _

/-- different places are at least 1 apart -/
lemma Nd.sep {z z' : ℤ} {a a' : Str} {p q : ℂ} (h : g.Nd z a p) (h' : g.Nd z' a' q)
    (hpq : ‖p - q‖ < 1) : z' = z ∧ a' = a := by
  have h1 := (re_le_norm' p q).trans_lt hpq
  have h2 := (im_le_norm' p q).trans_lt hpq
  refine ⟨?_, (wd_eq h.1 h'.1 h.2.2 h'.2.2 h2).symm⟩
  obtain ⟨h3, h4⟩ := abs_lt.1 h1
  obtain ⟨h5, h6⟩ := h.2.1
  obtain ⟨h7, h8⟩ := h'.2.1
  have h9 : (z : ℝ) < z' + 1 := by linarith
  have h10 : (z' : ℝ) < z + 1 := by linarith
  have h11 : z < z' + 1 := by exact_mod_cast h9
  have h12 : z' < z + 1 := by exact_mod_cast h10
  omega

lemma Nd.uniq {z z' : ℤ} {a a' : Str} {p : ℂ} (h : g.Nd z a p) (h' : g.Nd z' a' p) :
    z' = z ∧ a' = a := h.sep h' (by simp)

variable (g B γ) in
/-- a path through the scene, by its length, that stays in the part of the plane that is filled -/
structure Pth : Prop where
  zero : γ 0 = 0
  lip : ∀ s t, ‖γ s - γ t‖ ≤ |s - t|
  free : ∀ t, γ t ∈ (g.scn B).free
  re_bd : ∀ t, |(γ t).re| < 2 * g.Z
  im_bd : ∀ t, |(γ t).im| < g.G

namespace Pth

variable (h : g.Pth B γ)
include h

lemma cont : Continuous γ := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun s t => ?_)
  rw [dist_eq_norm, Real.dist_eq]; simpa using h.lip s t

lemma contre : Continuous fun t => (γ t).re := Complex.continuous_re.comp h.cont
lemma contim : Continuous fun t => (γ t).im := Complex.continuous_im.comp h.cont

lemma im_lip (s t : ℝ) : |(γ s).im - (γ t).im| ≤ |s - t| := (im_le_norm' _ _).trans (h.lip s t)

lemma colA (t : ℝ) (z : ℤ) (h1 : 2 * (z : ℝ) < (γ t).re) (h2 : (γ t).re < 2 * z + 1) :
    ∃ a, g.W a ∧ g.bot a ≤ (γ t).im ∧ (γ t).im ≤ g.bot a + g.V := by
  have h3 := abs_lt.1 (h.re_bd t)
  have h4 := abs_lt.1 (h.im_bd t)
  have h5 : -(2 * g.Z : ℤ) ≤ 2 * z := by
    have : (-(2 * g.Z) : ℝ) < 2 * z + 1 := by linarith
    have : (-(2 * g.Z) : ℤ) < 2 * z + 1 := by exact_mod_cast this
    omega
  have h6 : 2 * z < 2 * g.Z := by
    have : (2 * z : ℝ) < 2 * g.Z := by linarith
    exact_mod_cast this
  obtain ⟨a, ha, h7, _⟩ := g.cover (h.free t) (2 * z) (by push_cast; exact h1) (by push_cast; exact h2)
    h5 h6 h4.1 h4.2
  rw [ex_even] at h7
  exact ⟨a, ha, by linarith [h7.1], by linarith [h7.2]⟩

lemma ndA (t : ℝ) (z : ℤ) (h1 : 2 * (z : ℝ) < (γ t).re) (h2 : (γ t).re < 2 * z + 1) :
    ∃ a, g.Nd z a (γ t) := by
  obtain ⟨a, ha, h3, h4⟩ := h.colA t z h1 h2
  have := g.hV
  exact ⟨a, ha, ⟨h1.le, h2.le⟩, by linarith, by linarith⟩

lemma colB (t : ℝ) (z : ℤ) (h1 : 2 * (z : ℝ) + 1 < (γ t).re) (h2 : (γ t).re < 2 * z + 2) :
    ∃ a, g.Sl z a (γ t) ∧
      (B z a = true → (γ t).im = g.bot a - g.V ∨ (γ t).im = g.bot a + 2 * g.V) := by
  have h3 := abs_lt.1 (h.re_bd t)
  have h4 := abs_lt.1 (h.im_bd t)
  have h5 : -(2 * g.Z : ℤ) ≤ 2 * z + 1 := by
    have : (-(2 * g.Z) : ℝ) < 2 * z + 2 := by linarith
    have : (-(2 * g.Z) : ℤ) < 2 * z + 2 := by exact_mod_cast this
    omega
  have h6 : 2 * z + 1 < 2 * g.Z := by
    have : (2 * z + 1 : ℝ) < 2 * g.Z := by linarith
    exact_mod_cast this
  obtain ⟨a, ha, h7, h8⟩ := g.cover (h.free t) (2 * z + 1) (by push_cast; exact h1)
    (by push_cast; linarith) h5 h6 h4.1 h4.2
  rw [ex_odd] at h7
  exact ⟨a, ⟨ha, ⟨h1, h2⟩, h7.1, by linarith [h7.2]⟩, h8 z rfl⟩

/-- without passing a place of the grid, the path stays where it is -/
lemma stay {I : Set ℝ} (hI : IsPreconnected I) (hn : ∀ t ∈ I, ∀ z a, ¬ g.Nd z a (γ t))
    {t₀ : ℝ} (h0 : t₀ ∈ I) {w : ℤ} {c : Str} (hs : g.Sl w c (γ t₀)) : ∀ t ∈ I, g.Sl w c (γ t) := by
  have hV := g.hV
  let U : Set ℂ := {p | 2 * (w : ℝ) + 1 < p.re ∧ p.re < 2 * w + 2 ∧ g.bot c - g.V - 1 < p.im ∧
    p.im < g.bot c + 2 * g.V + 1}
  let K : Set ℂ := {p | 2 * (w : ℝ) + 1 ≤ p.re ∧ p.re ≤ 2 * w + 2 ∧ g.bot c - g.V ≤ p.im ∧
    p.im ≤ g.bot c + 2 * g.V}
  have hU : IsOpen U := by
    simp only [U, Set.setOf_and]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hK : IsClosed K := by
    simp only [K, Set.setOf_and]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  have hKU : ∀ t ∈ I, γ t ∈ K → g.Sl w c (γ t) := by
    intro t ht ⟨h1, h2, h3, h4⟩
    refine ⟨hs.1, ⟨lt_of_le_of_ne h1 fun h5 => ?_, lt_of_le_of_ne h2 fun h5 => ?_⟩, h3, h4⟩
    · exact hn t ht w c ⟨hs.1, ⟨by linarith, h5.symm.le⟩, h3, h4⟩
    · refine hn t ht (w + 1) c ⟨hs.1, ⟨?_, ?_⟩, h3, h4⟩ <;> push_cast <;> linarith
  have hpre := hI.image γ h.cont.continuousOn
  by_contra hcon
  push_neg at hcon
  obtain ⟨t₁, ht₁, h1⟩ := hcon
  have h2 : γ t₁ ∈ Kᶜ := fun h3 => h1 (hKU t₁ ht₁ h3)
  obtain ⟨p, ⟨t, ht, rfl⟩, h3, h4⟩ := hpre U Kᶜ hU hK.isOpen_compl
    (by
      rintro _ ⟨t, ht, rfl⟩
      by_cases h5 : γ t ∈ K
      · obtain ⟨_, ⟨h6, h7⟩, h8, h9⟩ := hKU t ht h5
        exact Or.inl ⟨h6, h7, by linarith, by linarith⟩
      · exact Or.inr h5)
    ⟨γ t₀, ⟨t₀, h0, rfl⟩, hs.2.1.1, hs.2.1.2, by linarith [hs.2.2.1], by linarith [hs.2.2.2]⟩
    ⟨γ t₁, ⟨t₁, ht₁, rfl⟩, h2⟩
  obtain ⟨h5, h6, h7, h8⟩ := h3
  obtain ⟨b, hb, _⟩ := h.colB t w h5 h6
  have h9 : b = c := by
    by_contra hne
    have h10 := dist_strip' hb.1 hs.1 hne
    obtain ⟨h11, h12⟩ := hb.2.2
    rcases le_abs.1 h10 with h | h <;> linarith
  subst h9
  exact h4 ⟨h5.le, h6.le, hb.2.2.1, hb.2.2.2⟩

/-- limits -/
lemma closed_slab {u u' : ℝ} (huu : u < u') {w : ℤ} {c : Str}
    (hs : ∀ t ∈ Ioo u u', g.Sl w c (γ t)) : ∀ t ∈ Icc u u', g.Cb w c (γ t) := by
  have hc : IsClosed {t | (2 * (w : ℝ) + 1 ≤ (γ t).re ∧ (γ t).re ≤ 2 * w + 2) ∧
      (g.bot c - g.V ≤ (γ t).im ∧ (γ t).im ≤ g.bot c + 2 * g.V)} :=
    ((isClosed_le continuous_const h.contre).inter (isClosed_le h.contre continuous_const)).inter
      ((isClosed_le continuous_const h.contim).inter (isClosed_le h.contim continuous_const))
  have h1 := closure_minimal (s := Ioo u u') (fun t ht => by
    obtain ⟨_, h2, h3⟩ := hs t ht
    exact ⟨⟨h2.1.le, h2.2.le⟩, h3⟩) hc
  rw [closure_Ioo huu.ne] at h1
  intro t ht
  have hW : g.W c := (hs ((u + u') / 2) ⟨by linarith, by linarith⟩).1
  exact ⟨hW, (h1 ht).1, (h1 ht).2⟩

lemma ivt {u u' : ℝ} (huu : u ≤ u') {x : ℝ}
    (hx : (γ u).re < x ∧ x < (γ u').re ∨ (γ u').re < x ∧ x < (γ u).re) :
    ∃ t ∈ Ioo u u', (γ t).re = x := by
  rcases hx with hx | hx
  · exact intermediate_value_Ioo huu h.contre.continuousOn hx
  · exact intermediate_value_Ioo' huu h.contre.continuousOn hx

/-- between two places that are visited one after the other: at most one step -/
lemma near {u u' : ℝ} (huu : u ≤ u') (hn : ∀ t ∈ Ioo u u', ∀ z a, ¬ g.Nd z a (γ t))
    {z z' : ℤ} {a a' : Str} (h1 : g.Nd z a (γ u)) (h2 : g.Nd z' a' (γ u')) : |z' - z| ≤ 1 := by
  obtain ⟨h3, h4⟩ := h1.2.1
  obtain ⟨h5, h6⟩ := h2.2.1
  by_contra h7
  rcases lt_abs.1 (not_le.1 h7) with h8 | h8
  · have h9 : (z : ℝ) + 2 ≤ z' := by exact_mod_cast (by omega : z + 2 ≤ z')
    obtain ⟨t, ht, h10⟩ := h.ivt huu (x := 2 * z + 5 / 2) (Or.inl ⟨by linarith, by linarith⟩)
    obtain ⟨c, hc⟩ := h.ndA t (z + 1) (by push_cast; linarith) (by push_cast; linarith)
    exact hn t ht _ _ hc
  · have h9 : (z' : ℝ) + 2 ≤ z := by exact_mod_cast (by omega : z' + 2 ≤ z)
    obtain ⟨t, ht, h10⟩ := h.ivt huu (x := 2 * z' + 5 / 2) (Or.inr ⟨by linarith, by linarith⟩)
    obtain ⟨c, hc⟩ := h.ndA t (z' + 1) (by push_cast; linarith) (by push_cast; linarith)
    exact hn t ht _ _ hc

omit h in
variable (g γ) in
/-- at time `t` the path passes the box at `(w, a)`, above or below it -/
def Ev (w : ℤ) (a : Str) (t : ℝ) : Prop :=
  g.W a ∧ (γ t).re = 2 * w + 3 / 2 ∧ ((γ t).im = g.bot a - g.V ∨ (γ t).im = g.bot a + 2 * g.V)

/-- a step along a strip, where there is a box -/
lemma event {u u' : ℝ} (huu : u < u') (hn : ∀ t ∈ Ioo u u', ∀ z a, ¬ g.Nd z a (γ t))
    {z z' w : ℤ} {a : Str} (h1 : g.Nd z a (γ u)) (h2 : g.Nd z' a (γ u'))
    (hw : z = w ∧ z' = w + 1 ∨ z = w + 1 ∧ z' = w) (hB : B w a = true) :
    ∃ t ∈ Ioo u u', Ev g γ w a t := by
  obtain ⟨h3, h4⟩ := h1.2.1
  obtain ⟨h5, h6⟩ := h2.2.1
  obtain ⟨t, ht, h7⟩ := h.ivt huu.le (x := 2 * w + 3 / 2) (by
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; push_cast at h5; constructor <;> linarith
    · right; push_cast at h3; constructor <;> linarith)
  obtain ⟨c, hc, h8⟩ := h.colB t w (by linarith) (by linarith)
  have h9 := h.closed_slab huu (h.stay isPreconnected_Ioo hn ht hc) u ⟨le_rfl, huu.le⟩
  have h10 : a = c := wd_eq h1.1 hc.1 h1.2.2 h9.2.2 (by simp)
  subst h10
  exact ⟨t, ht, h1.1, h7, h8 hB⟩

/-- passing two different boxes takes a way of length `V` in between -/
lemma ev_dist {w w' : ℤ} {b b' : Str} {t t' : ℝ} (htt : t ≤ t') (h1 : Ev g γ w b t)
    (h2 : Ev g γ w' b' t') (hne : ¬ (w = w' ∧ b = b')) : t + g.V ≤ t' := by
  have hV := g.hV
  have key : g.V ≤ |(γ t).im - (γ t').im| → t + g.V ≤ t' := by
    intro h3
    have h4 := h3.trans (h.im_lip t t')
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h4
    linarith
  by_cases hb : b = b'
  · subst hb
    have hww : w ≠ w' := fun h3 => hne ⟨h3, rfl⟩
    obtain ⟨s, hs, v, h3, h4⟩ : ∃ s ∈ Ioo t t', ∃ v : ℤ, 2 * (v : ℝ) < (γ s).re ∧
        (γ s).re < 2 * v + 1 := by
      rcases lt_or_gt_of_ne hww with h3 | h3
      · have h4 : (w : ℝ) + 1 ≤ w' := by exact_mod_cast h3
        obtain ⟨s, hs, h5⟩ := h.ivt htt (x := 2 * w' + 1 / 2)
          (Or.inl ⟨by rw [h1.2.1]; linarith, by rw [h2.2.1]; linarith⟩)
        exact ⟨s, hs, w', by linarith, by linarith⟩
      · have h4 : (w' : ℝ) + 1 ≤ w := by exact_mod_cast h3
        obtain ⟨s, hs, h5⟩ := h.ivt htt (x := 2 * w + 1 / 2)
          (Or.inr ⟨by rw [h2.2.1]; linarith, by rw [h1.2.1]; linarith⟩)
        exact ⟨s, hs, w, by linarith, by linarith⟩
    obtain ⟨c, hc, h5, h6⟩ := h.colA s v h3 h4
    have h7 : g.V ≤ |(γ t).im - (γ s).im| := by
      by_cases hcb : c = b
      · subst hcb
        rcases h1.2.2 with h8 | h8
        · rw [h8]; exact le_abs.2 (Or.inr (by linarith))
        · rw [h8]; exact le_abs.2 (Or.inl (by linarith))
      · have h9 := dist_strip' hc h1.1 hcb
        have h10 : g.bot b - g.V ≤ (γ t).im ∧ (γ t).im ≤ g.bot b + 2 * g.V := by
          rcases h1.2.2 with h8 | h8 <;> rw [h8] <;> constructor <;> linarith
        rcases le_abs.1 h9 with h11 | h11
        · exact le_abs.2 (Or.inr (by linarith [h10.2]))
        · exact le_abs.2 (Or.inl (by linarith [h10.1]))
    have h8 := h7.trans (h.im_lip t s)
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.1])] at h8
    linarith [hs.2]
  · refine key ?_
    have h9 := dist_strip' h1.1 h2.1 hb
    have h10 : g.bot b - g.V ≤ (γ t).im ∧ (γ t).im ≤ g.bot b + 2 * g.V := by
      rcases h1.2.2 with h8 | h8 <;> rw [h8] <;> constructor <;> linarith
    have h11 : g.bot b' - g.V ≤ (γ t').im ∧ (γ t').im ≤ g.bot b' + 2 * g.V := by
      rcases h2.2.2 with h8 | h8 <;> rw [h8] <;> constructor <;> linarith
    rcases le_abs.1 h9 with h12 | h12
    · exact le_abs.2 (Or.inl (by linarith [h10.1, h11.2]))
    · exact le_abs.2 (Or.inr (by linarith [h10.2, h11.1]))

omit h in
lemma W_zero : g.W (fun _ => false) := fun _ _ => rfl

omit h in
lemma bot_zero : g.bot (fun _ => false) = 0 := g.lo_zero _

/-- before the first box: a way of length `V` -/
lemma ev_start {w : ℤ} {b : Str} {t : ℝ} (ht : 0 ≤ t) (h1 : Ev g γ w b t) : g.V ≤ t := by
  have hV := g.hV
  have h2 := h.im_lip t 0
  rw [h.zero, Complex.zero_im, sub_zero, sub_zero, abs_of_nonneg ht] at h2
  refine le_trans ?_ h2
  by_cases hb : b = fun _ => false
  · subst hb
    rcases h1.2.2 with h3 | h3 <;> rw [h3, bot_zero]
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))
  · have h3 := dist_strip' h1.1 W_zero hb
    rw [bot_zero, sub_zero, abs_of_nonneg (show 0 ≤ g.bot b from g.lo_nonneg b _)] at h3
    refine le_abs.2 (Or.inl ?_)
    rcases h1.2.2 with h4 | h4 <;> rw [h4] <;> linarith

end Pth

end Geo

end

end WallLower
