import conjectures.robot_wall_problem.Prog

/-! What the robot's commands do in a scene. -/

namespace RobotWall

variable {S : Scene}

lemma overlap {O O' : Obstacle} (hO : O ∈ S.obstacles) (hO' : O' ∈ S.obstacles)
    (h1 : O.left < O'.right) (h2 : O'.left < O.right) (h3 : O.bottom < O'.top)
    (h4 : O'.bottom < O.top) : O = O' := by
  by_contra hne
  have hd := S.disjoint hO hO' hne
  have w := O.one_le_width
  have w' := O'.one_le_width
  have v := O.one_le_height
  have v' := O'.one_le_height
  obtain ⟨x, hx, hx'⟩ : ∃ x, max O.left O'.left < x ∧ x < min O.right O'.right :=
    exists_between (max_lt (lt_min (by linarith) h1) (lt_min h2 (by linarith)))
  obtain ⟨y, hy, hy'⟩ : ∃ y, max O.bottom O'.bottom < y ∧ y < min O.top O'.top :=
    exists_between (max_lt (lt_min (by linarith) h3) (lt_min h4 (by linarith)))
  rw [max_lt_iff] at hx hy
  rw [lt_min_iff] at hx' hy'
  have m1 : (⟨x, y⟩ : ℂ) ∈ O.interior := ⟨hx.1, hx'.1, hy.1, hy'.1⟩
  have m2 : (⟨x, y⟩ : ℂ) ∈ O'.interior := ⟨hx.2, hx'.2, hy.2, hy'.2⟩
  exact Set.disjoint_left.1 hd m1 m2

lemma isClosed_free (S : Scene) : IsClosed S.free := by
  have : S.free = ⋂ O ∈ S.obstacles, O.interiorᶜ := by
    ext z; simp [Scene.free]
  rw [this]
  refine isClosed_biInter fun O _ => ?_
  rw [isClosed_compl_iff]
  have : O.interior = (Complex.re ⁻¹' Set.Ioo O.left O.right) ∩
      (Complex.im ⁻¹' Set.Ioo O.bottom O.top) := by
    ext z; simp [Obstacle.interior, and_assoc]
  rw [this]
  exact (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

/-- The distances that a command allows. -/
def Scene.ok (S : Scene) (z : ℂ) (o : Command) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ s ≤ o.dist ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ s → z + r * o.dir.vec ∈ S.free) ∧
    (∀ h ∈ o.hand, ∀ r : ℝ, 0 ≤ r → r < s → S.Blocked (z + r * o.dir.vec) h)}

lemma travel_eq (z : ℂ) (o : Command) : S.travel z o = sSup (S.ok z o) := rfl

lemma travel_nonneg (z : ℂ) (o : Command) : 0 ≤ S.travel z o :=
  Real.sSup_nonneg fun _ h => h.1

lemma travel_le_of {z : ℂ} {o : Command} {a : ℝ} (h : ∀ s ∈ S.ok z o, s ≤ a) (ha : 0 ≤ a) :
    S.travel z o ≤ a := Real.sSup_le h ha

lemma le_travel {z : ℂ} {o : Command} {s : ℝ} (h : s ∈ S.ok z o) : s ≤ S.travel z o :=
  le_csSup ⟨o.dist, fun _ h => h.2.1⟩ h

lemma travel_mem {z : ℂ} {o : Command} (hz : z ∈ S.free) (ho : 0 ≤ o.dist) :
    S.travel z o ∈ S.ok z o := by
  have h0 : (0 : ℝ) ∈ S.ok z o := by
    refine ⟨le_rfl, ho, fun r h h' => ?_, fun _ _ r h h' => absurd h' (not_lt.2 h)⟩
    obtain rfl : r = 0 := le_antisymm h' h
    simpa using hz
  have hlt : ∀ r : ℝ, 0 ≤ r → r < S.travel z o → ∃ s ∈ S.ok z o, r < s := fun r _ h' =>
    exists_lt_of_lt_csSup ⟨0, h0⟩ h'
  refine ⟨travel_nonneg z o, csSup_le ⟨0, h0⟩ fun _ h => h.2.1, ?_, ?_⟩
  · intro r hr hr'
    rcases hr'.lt_or_eq with h | h
    · obtain ⟨s, hs, hrs⟩ := hlt r hr h
      exact hs.2.2.1 r hr hrs.le
    · rcases hr.lt_or_eq with h0r | h0r
      · have hcl : IsClosed {r : ℝ | z + r * o.dir.vec ∈ S.free} :=
          (isClosed_free S).preimage (by fun_prop)
        have hsub : Set.Ico 0 r ⊆ {r : ℝ | z + r * o.dir.vec ∈ S.free} := fun q hq => by
          obtain ⟨s, hs, hrs⟩ := hlt q hq.1 (h ▸ hq.2)
          exact hs.2.2.1 q hq.1 hrs.le
        have := hcl.closure_subset_iff.2 hsub
        rw [closure_Ico h0r.ne] at this
        exact this ⟨hr, le_rfl⟩
      · rw [← h0r]; simpa using hz
  · intro d hd r hr hr'
    obtain ⟨s, hs, hrs⟩ := hlt r hr hr'
    exact hs.2.2.2 d hd r hr hrs

lemma go_free {z : ℂ} {o : Command} (hz : z ∈ S.free) (ho : 0 ≤ o.dist) : S.go z o ∈ S.free :=
  (travel_mem hz ho).2.2.1 _ (travel_nonneg z o) le_rfl

lemma travel_le {z : ℂ} {o : Command} (hz : z ∈ S.free) (ho : 0 ≤ o.dist) :
    S.travel z o ≤ o.dist := (travel_mem hz ho).2.1

/-- Run to the right, at most `l` far. -/
def run (l : ℝ) : Command := ⟨.right, none, l⟩
/-- Climb along the left side of an obstacle. -/
def climb (l : ℝ) : Command := ⟨.up, some .right, l⟩
/-- Go down along the left side of an obstacle. -/
def desc (l : ℝ) : Command := ⟨.down, some .right, l⟩

@[simp] lemma run_dist (l : ℝ) : (run l).dist = l := rfl
@[simp] lemma climb_dist (l : ℝ) : (climb l).dist = l := rfl
@[simp] lemma desc_dist (l : ℝ) : (desc l).dist = l := rfl
@[simp] lemma go_run_re (z : ℂ) (l : ℝ) : (S.go z (run l)).re = z.re + S.travel z (run l) := by
  simp [Scene.go, run, Dir.vec]
@[simp] lemma go_run_im (z : ℂ) (l : ℝ) : (S.go z (run l)).im = z.im := by
  simp [Scene.go, run, Dir.vec]
@[simp] lemma go_climb_re (z : ℂ) (l : ℝ) : (S.go z (climb l)).re = z.re := by
  simp [Scene.go, climb, Dir.vec]
@[simp] lemma go_climb_im (z : ℂ) (l : ℝ) :
    (S.go z (climb l)).im = z.im + S.travel z (climb l) := by
  simp [Scene.go, climb, Dir.vec]
@[simp] lemma go_desc_re (z : ℂ) (l : ℝ) : (S.go z (desc l)).re = z.re := by
  simp [Scene.go, desc, Dir.vec]
@[simp] lemma go_desc_im (z : ℂ) (l : ℝ) :
    (S.go z (desc l)).im = z.im - S.travel z (desc l) := by
  simp [Scene.go, desc, Dir.vec, sub_eq_add_neg]

/-- The robot stands at the left side of the obstacle `O`, strictly between its corners. -/
def At (S : Scene) (O : Obstacle) (z : ℂ) : Prop :=
  O ∈ S.obstacles ∧ O.left = z.re ∧ O.bottom < z.im ∧ z.im < O.top

/-- A run that is stopped early ends at the left side of an obstacle. -/
lemma run_stopped {z : ℂ} {l : ℝ} (hz : z ∈ S.free) (hl : 0 ≤ l)
    (h : S.travel z (run l) < l) : ∃ O, At S O (S.go z (run l)) := by
  by_contra hno
  push Not at hno
  set t := S.travel z (run l) with ht
  have hmem := travel_mem (S := S) (o := run l) hz hl
  have hfree := go_free (S := S) (o := run l) hz hl
  have key : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ O ∈ S.obstacles,
      ∀ r, t < r → r ≤ t + e → z + r * (1 : ℂ) ∉ O.interior := by
    rw [Filter.eventually_all_finite S.finite]
    intro O hO
    by_cases hc : O.bottom < z.im ∧ z.im < O.top ∧ z.re + t < O.right
    · have hleft : z.re + t < O.left := by
        rcases lt_trichotomy O.left (z.re + t) with h1 | h1 | h1
        · exact absurd (hfree O hO) (by
            simp only [Obstacle.interior, Set.mem_ofPred_eq, go_run_re, go_run_im, not_not]
            exact ⟨h1, hc.2.2, hc.1, hc.2.1⟩)
        · exact absurd ⟨hO, by simpa using h1, by simpa using hc.1, by simpa using hc.2.1⟩ (hno O)
        · exact h1
      have : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), e < O.left - (z.re + t) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [this] with e he r _ hr hin
      have := hin.1
      simp at this
      linarith
    · refine Filter.Eventually.of_forall fun e r hr _ hin => hc ?_
      obtain ⟨_, h2, h3, h4⟩ := hin
      simp at h2 h3 h4
      exact ⟨h3, h4, by linarith⟩
  have hsmall : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), e < l - t :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨e, ⟨he, he'⟩, hpos⟩ :=
    ((key.and hsmall).and self_mem_nhdsWithin).exists
  have hpos : 0 < e := hpos
  have : t + e ≤ t := by
    refine le_travel (S := S) (o := run l) ⟨by linarith [hmem.1], by simp; linarith, ?_, ?_⟩
    · intro r hr hr'
      rcases le_or_gt r t with h1 | h1
      · exact hmem.2.2.1 r hr h1
      · exact fun O hO => he O hO r h1 hr'
    · intro h hh; simp [run] at hh
  linarith

lemma climb_travel {O : Obstacle} {z : ℂ} {l : ℝ} (h : At S O z) (hl : 0 ≤ l) :
    S.travel z (climb l) = min l (O.top - z.im) := by
  obtain ⟨hO, h1, h2, h3⟩ := h
  have w := O.one_le_width
  apply le_antisymm
  · refine travel_le_of ?_ (le_min hl (by linarith))
    rintro s ⟨s0, s1, _, s3⟩
    refine le_min s1 ?_
    by_contra hs
    push Not at hs
    obtain ⟨r, r0, r1, hr⟩ := s3 .right rfl (O.top - z.im) (by linarith) hs 1 one_pos
    apply hr
    intro O' hO' hin
    obtain ⟨q1, q2, q3, q4⟩ := hin
    simp [climb, Dir.vec] at q1 q2 q3 q4
    have := overlap hO hO' (by linarith) (by linarith) (by linarith) (by linarith)
    subst this
    linarith
  · refine le_travel ⟨le_min hl (by linarith), min_le_left _ _, ?_, ?_⟩
    · intro r r0 r1 O' hO' hin
      have r2 := r1.trans (min_le_right _ _)
      obtain ⟨q1, q2, q3, q4⟩ := hin
      simp [climb, Dir.vec] at q1 q2 q3 q4
      have := overlap hO hO' (by linarith) (by linarith) (by linarith) (by linarith)
      subst this
      linarith
    · rintro d hd r r0 r1 e he
      obtain rfl : Dir.right = d := by simpa [climb] using hd
      have r2 := r1.trans_le (min_le_right _ _)
      refine ⟨min (e / 2) (1 / 2), by positivity, (min_le_left _ _).trans_lt (by linarith), ?_⟩
      intro hf
      apply hf O hO
      have a1 : 0 < min (e / 2) (1 / 2) := by positivity
      have a2 : min (e / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      simp only [Obstacle.interior, Set.mem_ofPred_eq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [climb, Dir.vec] <;> linarith

lemma desc_travel {O : Obstacle} {z : ℂ} {l : ℝ} (h : At S O z) (hl : 0 ≤ l) :
    S.travel z (desc l) = min l (z.im - O.bottom) := by
  obtain ⟨hO, h1, h2, h3⟩ := h
  have w := O.one_le_width
  apply le_antisymm
  · refine travel_le_of ?_ (le_min hl (by linarith))
    rintro s ⟨s0, s1, _, s3⟩
    refine le_min s1 ?_
    by_contra hs
    push Not at hs
    obtain ⟨r, r0, r1, hr⟩ := s3 .right rfl (z.im - O.bottom) (by linarith) hs 1 one_pos
    apply hr
    intro O' hO' hin
    obtain ⟨q1, q2, q3, q4⟩ := hin
    simp [desc, Dir.vec] at q1 q2 q3 q4
    have := overlap hO hO' (by linarith) (by linarith) (by linarith) (by linarith)
    subst this
    linarith
  · refine le_travel ⟨le_min hl (by linarith), min_le_left _ _, ?_, ?_⟩
    · intro r r0 r1 O' hO' hin
      have r2 := r1.trans (min_le_right _ _)
      obtain ⟨q1, q2, q3, q4⟩ := hin
      simp [desc, Dir.vec] at q1 q2 q3 q4
      have := overlap hO hO' (by linarith) (by linarith) (by linarith) (by linarith)
      subst this
      linarith
    · rintro d hd r r0 r1 e he
      obtain rfl : Dir.right = d := by simpa [desc] using hd
      have r2 := r1.trans_le (min_le_right _ _)
      refine ⟨min (e / 2) (1 / 2), by positivity, (min_le_left _ _).trans_lt (by linarith), ?_⟩
      intro hf
      apply hf O hO
      have a1 : 0 < min (e / 2) (1 / 2) := by positivity
      have a2 : min (e / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      simp only [Obstacle.interior, Set.mem_ofPred_eq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [desc, Dir.vec] <;> linarith

/-- From a corner of the left side the robot can run at least one unit. -/
lemma corner_run {O : Obstacle} {z : ℂ} {l : ℝ} (hO : O ∈ S.obstacles) (h1 : O.left = z.re)
    (h2 : z.im = O.top ∨ z.im = O.bottom) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    S.travel z (run l) = l := by
  have w := O.one_le_width
  have v := O.one_le_height
  apply le_antisymm
  · exact travel_le_of (fun s hs => hs.2.1) hl
  · refine le_travel ⟨hl, le_rfl, ?_, ?_⟩
    · intro r r0 r1 O' hO' hin
      obtain ⟨q1, q2, q3, q4⟩ := hin
      simp [run, Dir.vec] at q1 q2 q3 q4 r1
      rcases h2 with h2 | h2
      · have := overlap hO hO' (by linarith) (by linarith) (by linarith) (by linarith)
        subst this; linarith
      · have := overlap hO hO' (by linarith) (by linarith) (by linarith) (by linarith)
        subst this; linarith
    · intro h hh; simp [run] at hh

end RobotWall
