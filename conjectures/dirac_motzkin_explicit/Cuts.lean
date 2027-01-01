import conjectures.dirac_motzkin_explicit.Conic

/-! Cuts of a finite set of points by lines: the faces of the dual picture, each one twice. -/

namespace DME

open Classical

/-- a finite set of points in the plane `z = 1`, not on a line, with different first coordinates -/
structure Cfg (P : Finset V) : Prop where
  one : ∀ p ∈ P, p 2 = 1
  inj : ∀ p ∈ P, ∀ q ∈ P, p 0 = q 0 → p = q
  nc : ∀ l : V, l ≠ 0 → ∃ p ∈ P, lin l p ≠ 0

variable {P : Finset V}

lemma Cfg.cr_ne (h : Cfg P) {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) : cr p q ≠ 0 := by
  intro h0
  have := congrFun h0 1
  simp only [cr, h.one p hp, h.one q hq, one_mul, mul_one, Pi.zero_apply] at this
  apply hne; apply h.inj p hp q hq
  simpa using (sub_eq_zero.mp this).symm

/-- the sign of a point -/
noncomputable def sg (A : Finset V) (p : V) : ℝ := if p ∈ A then 1 else -1

lemma sg_sq (A : Finset V) (p : V) : sg A p * sg A p = 1 := by unfold sg; split_ifs <;> norm_num
lemma sg_ne (A : Finset V) (p : V) : sg A p ≠ 0 := by unfold sg; split_ifs <;> norm_num
lemma sg_mem {A : Finset V} {p : V} (h : p ∈ A) : sg A p = 1 := by simp [sg, h]
lemma sg_not {A : Finset V} {p : V} (h : p ∉ A) : sg A p = -1 := by simp [sg, h]
lemma mem_iff_sg {A : Finset V} {p : V} : p ∈ A ↔ sg A p = 1 := by
  unfold sg; split_ifs with h <;> simp [h]; norm_num

/-- `A` is cut off by a line -/
def IsCut (P A : Finset V) : Prop := A ⊆ P ∧ ∃ l : V, ∀ p ∈ P, 0 < sg A p * lin l p

/-- flip one point -/
noncomputable def flip (A : Finset V) (x : V) : Finset V := symmDiff A {x}

lemma mem_flip {A : Finset V} {x p : V} : p ∈ flip A x ↔ (p ∈ A ∧ p ≠ x) ∨ (p = x ∧ x ∉ A) := by
  unfold flip; rw [Finset.mem_symmDiff]; simp only [Finset.mem_singleton]
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩

lemma sg_flip_self (A : Finset V) (x : V) : sg (flip A x) x = - sg A x := by
  by_cases h : x ∈ A
  · rw [sg_mem h, sg_not (by rw [mem_flip]; tauto)]
  · rw [sg_not h, sg_mem (by rw [mem_flip]; tauto)]; norm_num

lemma sg_flip_ne {A : Finset V} {x p : V} (h : p ≠ x) : sg (flip A x) p = sg A p := by
  by_cases hp : p ∈ A
  · rw [sg_mem hp, sg_mem (by rw [mem_flip]; tauto)]
  · rw [sg_not hp, sg_not (by rw [mem_flip]; tauto)]

lemma flip_flip (A : Finset V) (x : V) : flip (flip A x) x = A := by
  unfold flip; rw [symmDiff_assoc, symmDiff_self]; simp

lemma flip_comm (A : Finset V) (x y : V) : flip (flip A x) y = flip (flip A y) x := by
  unfold flip; rw [symmDiff_assoc, symmDiff_assoc]; congr 1; exact symmDiff_comm _ _

lemma flip_sub {A : Finset V} {x : V} (hA : A ⊆ P) (hx : x ∈ P) : flip A x ⊆ P := by
  intro p hp
  rcases mem_flip.mp hp with h | ⟨rfl, _⟩
  · exact hA h.1
  · exact hx

lemma ext_sg {A B : Finset V} (hA : A ⊆ P) (hB : B ⊆ P) (h : ∀ p ∈ P, sg A p = sg B p) : A = B := by
  ext p
  by_cases hp : p ∈ P
  · rw [mem_iff_sg, mem_iff_sg, h p hp]
  · exact ⟨fun h => absurd (hA h) hp, fun h => absurd (hB h) hp⟩

/-- the walls of a cut -/
noncomputable def hull (P A : Finset V) : Finset V := P.filter (fun x => IsCut P (flip A x))

lemma mem_hull {A : Finset V} {x : V} : x ∈ hull P A ↔ x ∈ P ∧ IsCut P (flip A x) := by
  unfold hull; rw [Finset.mem_filter]

lemma mem_hull_flip {A : Finset V} {x : V} (hA : IsCut P A) (hx : x ∈ hull P A) : x ∈ hull P (flip A x) := by
  rw [mem_hull, flip_flip]; exact ⟨(mem_hull.mp hx).1, hA⟩

/-- the other side -/
lemma sg_sdiff {A : Finset V} {p : V} (hp : p ∈ P) : sg (P \ A) p = - sg A p := by
  by_cases h : p ∈ A
  · rw [sg_mem h, sg_not (by simp [h])]
  · rw [sg_not h, sg_mem (by simp [h, hp])]; norm_num

lemma lin_neg (l v : V) : lin (-l) v = - lin l v := by simp [lin]; ring

lemma IsCut.compl {A : Finset V} (h : IsCut P A) : IsCut P (P \ A) := by
  obtain ⟨hA, l, hl⟩ := h
  refine ⟨Finset.sdiff_subset, -l, fun p hp => ?_⟩
  rw [sg_sdiff hp, lin_neg]; have := hl p hp; linarith

lemma flip_compl {A : Finset V} {x : V} (hA : A ⊆ P) (hx : x ∈ P) : flip (P \ A) x = P \ flip A x := by
  refine ext_sg (P := P) (flip_sub Finset.sdiff_subset hx) Finset.sdiff_subset (fun p hp => ?_)
  rw [sg_sdiff hp]
  by_cases h : p = x
  · subst h; rw [sg_flip_self, sg_flip_self, sg_sdiff hp]
  · rw [sg_flip_ne h, sg_flip_ne h, sg_sdiff hp]

lemma compl_compl' {A : Finset V} (hA : A ⊆ P) : P \ (P \ A) = A := by
  ext p; simp only [Finset.mem_sdiff, not_and, not_not]
  exact ⟨fun h => h.2 h.1, fun h => ⟨hA h, fun _ => h⟩⟩

lemma hull_compl {A : Finset V} (hA : A ⊆ P) : hull P (P \ A) = hull P A := by
  ext x
  rw [mem_hull, mem_hull]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have := h.compl
    rwa [flip_compl hA hx, compl_compl' (flip_sub hA hx)] at this
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [flip_compl hA hx]; exact h.compl

/-- a small push of a line -/
lemma push (P : Finset V) (f g : V) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ P, lin f x ≠ 0 →
    ε * |lin g x| < |lin f x| := by
  induction P using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, h0, h⟩ := ih
    by_cases hf : lin f a = 0
    · refine ⟨ε, h0, fun x hx hx' => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact absurd hf hx'
      · exact h x hx hx'
    · have hp : 0 < |lin f a| := abs_pos.mpr hf
      have hq : 0 < |lin g a| + 1 := by positivity
      refine ⟨min ε (|lin f a| / (|lin g a| + 1)), lt_min h0 (div_pos hp hq), fun x hx hx' => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · calc _ ≤ |lin f x| / (|lin g x| + 1) * |lin g x| :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
          _ < |lin f x| / (|lin g x| + 1) * (|lin g x| + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (div_pos hp hq)
          _ = _ := by field_simp
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)) (h x hx hx')

lemma lin_add_left (f g v : V) (c : ℝ) : lin (f + c • g) v = lin f v + c * lin g v := by
  simp [lin]; ring

/-- the cut by a line `f`, pushed in the direction `g` -/
lemma cut_push {A : Finset V} (hA : A ⊆ P) (f g : V) (h : ∀ x ∈ P, lin f x ≠ 0 → 0 < sg A x * lin f x)
    (h' : ∀ x ∈ P, lin f x = 0 → 0 < sg A x * lin g x) : IsCut P A := by
  obtain ⟨ε, h0, hε⟩ := push P f g
  refine ⟨hA, f + ε • g, fun x hx => ?_⟩
  rw [lin_add_left]
  by_cases hf : lin f x = 0
  · rw [hf]; have := h' x hx hf
    have e : sg A x * (0 + ε * lin g x) = ε * (sg A x * lin g x) := by ring
    rw [e]; exact mul_pos h0 this
  · have h1 := h x hx hf
    have h2 := hε x hx hf
    have h3 : |sg A x| = 1 := by unfold sg; split_ifs <;> simp
    have h4 : sg A x * lin f x = |lin f x| := by
      rw [← abs_of_pos h1, abs_mul, h3, one_mul]
    have h5 : |sg A x * (ε * lin g x)| = ε * |lin g x| := by
      rw [abs_mul, h3, one_mul, abs_mul, abs_of_pos h0]
    have h6 := neg_abs_le (sg A x * (ε * lin g x))
    rw [h5] at h6
    rw [mul_add, h4]; linarith

/-! ### Number of cuts -/

lemma D_one {p q x : V} (hp : p 2 = 1) (hq : q 2 = 1) (hx : x 2 = 1) :
    D p q x = (q 0 - p 0) * (x 1 - p 1) - (q 1 - p 1) * (x 0 - p 0) := by
  rw [D_eq, hp, hq, hx]; ring

/-- the points on one side of the line `p q`, and those on it up to `p` -/
noncomputable def side (P : Finset V) (p q : V) : Finset V :=
  P.filter (fun x => 0 < D p q x ∨ (D p q x = 0 ∧ (x 0 - p 0) * (q 0 - p 0) ≤ 0))

/-- no point of `P` strictly between `p` and `q` -/
def Adj (P : Finset V) (p q : V) : Prop :=
  ∀ x ∈ P, D p q x = 0 → (x 0 - p 0) * (q 0 - p 0) ≤ 0 ∨ (q 0 - p 0) ^ 2 ≤ (x 0 - p 0) * (q 0 - p 0)

lemma side_left {p q : V} (hp : p ∈ P) : p ∈ side P p q := by
  unfold side; rw [Finset.mem_filter]
  exact ⟨hp, Or.inr ⟨D_left p q, by simp⟩⟩

lemma side_right (h : Cfg P) {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) : q ∉ side P p q := by
  unfold side; rw [Finset.mem_filter]
  rintro ⟨-, h1 | ⟨-, h1⟩⟩
  · rw [D_right] at h1; exact lt_irrefl _ h1
  · have : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0)]
    exact hne (h.inj p hp q hq (by linarith))

lemma side_cut (h : Cfg P) {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) (ha : Adj P p q) :
    IsCut P (side P p q) := by
  have d0 : q 0 - p 0 ≠ 0 := fun h0 => hne (h.inj p hp q hq (by linarith))
  -- the second form is the vertical line in the middle
  refine cut_push (Finset.filter_subset _ _) (cr p q)
    (![-(q 0 - p 0), 0, (q 0 - p 0) * ((p 0 + q 0) / 2)]) ?_ ?_
  · intro x hx hx'
    rw [lin_cr] at hx' ⊢
    by_cases hs : 0 < D p q x
    · rw [sg_mem (by unfold side; rw [Finset.mem_filter]; exact ⟨hx, Or.inl hs⟩)]; linarith
    · rw [sg_not (by
        unfold side; rw [Finset.mem_filter]; rintro ⟨-, h1 | ⟨h1, -⟩⟩
        · exact hs h1
        · exact hx' h1)]
      have := lt_of_le_of_ne (not_lt.mp hs) hx'
      linarith
  · intro x hx hx'
    rw [lin_cr] at hx'
    have e : lin (![-(q 0 - p 0), 0, (q 0 - p 0) * ((p 0 + q 0) / 2)]) x =
        (q 0 - p 0) ^ 2 / 2 - (x 0 - p 0) * (q 0 - p 0) := by
      simp [lin, h.one x hx]; ring
    have d1 : 0 < (q 0 - p 0) ^ 2 := by positivity
    rw [e]
    by_cases hs : (x 0 - p 0) * (q 0 - p 0) ≤ 0
    · rw [sg_mem (by unfold side; rw [Finset.mem_filter]; exact ⟨hx, Or.inr ⟨hx', hs⟩⟩)]; linarith
    · rw [sg_not (by
        unfold side; rw [Finset.mem_filter]; rintro ⟨-, h1 | ⟨-, h1⟩⟩
        · rw [hx'] at h1; exact lt_irrefl _ h1
        · exact hs h1)]
      have := (ha x hx hx').resolve_left hs
      linarith

/-- a cut has at most one inner line with a given orientation -/
lemma side_inj (h : Cfg P) {p q p' q' : V} (hp : p ∈ P) (hq : q ∈ P) (hp' : p' ∈ P) (hq' : q' ∈ P)
    (hpq : p ≠ q) (hpq' : p' ≠ q') (ha : Adj P p q) (ha' : Adj P p' q')
    (he : side P p q = side P p' q') : p = p' ∧ q = q' := by
  have m1 : p ∈ side P p' q' := he ▸ side_left hp
  have m2 : q ∉ side P p' q' := he ▸ side_right h hp hq hpq
  have m3 : p' ∈ side P p q := he ▸ side_left hp'
  have m4 : q' ∉ side P p q := he ▸ side_right h hp' hq' hpq'
  unfold side at m1 m2 m3 m4
  simp only [Finset.mem_filter, hp, hq, hp', hq', true_and] at m1 m2 m3 m4
  push Not at m2 m4
  have o := h.one
  have w1 : 0 ≤ D p' q' p := by
    rcases m1 with m | ⟨m, _⟩
    · exact m.le
    · rw [m]
  have w3 : 0 ≤ D p q p' := by
    rcases m3 with m | ⟨m, _⟩
    · exact m.le
    · rw [m]
  have e : D p q q' - D p q p' = -(D p' q' q - D p' q' p) := by
    rw [D_one (o p hp) (o q hq) (o q' hq'), D_one (o p hp) (o q hq) (o p' hp'),
      D_one (o p' hp') (o q' hq') (o q hq), D_one (o p' hp') (o q' hq') (o p hp)]; ring
  have z1 : D p' q' p = 0 := by linarith [m2.1, m4.1]
  have z2 : D p' q' q = 0 := by linarith [m2.1, m4.1]
  have z3 : D p q p' = 0 := by linarith [m2.1, m4.1]
  have z4 : D p q q' = 0 := by linarith [m2.1, m4.1]
  have t1 : (p 0 - p' 0) * (q' 0 - p' 0) ≤ 0 := by
    rcases m1 with m | ⟨_, m⟩
    · rw [z1] at m; exact absurd m (lt_irrefl _)
    · exact m
  have t3 : (p' 0 - p 0) * (q 0 - p 0) ≤ 0 := by
    rcases m3 with m | ⟨_, m⟩
    · rw [z3] at m; exact absurd m (lt_irrefl _)
    · exact m
  have t2 := (ha' q hq z2).resolve_left (not_le.mpr (m2.2 z2))
  have t4 := (ha q' hq' z4).resolve_left (not_le.mpr (m4.2 z4))
  have d0 : q 0 - p 0 ≠ 0 := fun h0 => hpq (h.inj p hp q hq (by linarith))
  have d1 : 0 < (q 0 - p 0) ^ 2 := by positivity
  -- in units of q - p
  set u := q 0 - p 0 with hu
  set s := p' 0 - p 0 with hs
  set t := q' 0 - p 0 with ht
  have e1 : p 0 - p' 0 = -s := by rw [hs]; ring
  have e2 : q' 0 - p' 0 = t - s := by rw [hs, ht]; ring
  have e3 : q 0 - p' 0 = u - s := by rw [hs, hu]; ring
  rw [e1, e2] at t1
  rw [e3, e2] at t2
  -- s u ≤ 0, t u ≥ u², (-s)(t-s) ≤ 0, (t-s)² ≤ (u-s)(t-s)
  have k1 : 0 < (t - s) * u := by nlinarith
  have k2 : 0 ≤ (-s) * u := by nlinarith
  have k3 : ((-s) * u) * ((t - s) * u) ≤ 0 := by
    have : ((-s) * u) * ((t - s) * u) = (-s * (t - s)) * u ^ 2 := by ring
    rw [this]; exact mul_nonpos_of_nonpos_of_nonneg t1 d1.le
  have k4 : (-s) * u = 0 := by
    apply le_antisymm _ k2
    by_contra hc
    push Not at hc
    exact absurd k3 (not_le.mpr (mul_pos hc k1))
  have s0 : s = 0 := by
    rcases mul_eq_zero.mp k4 with h | h
    · linarith
    · exact absurd h d0
  have k5 : t = u := by
    rw [s0] at t2 k1
    simp only [sub_zero] at t2 k1
    -- t² ≤ u t and t u ≥ u², same sign
    have k6 : (t - u) * u ≥ 0 := by nlinarith
    have k7 : (t - u) * t ≤ 0 := by nlinarith
    have k8 : (t - u) ^ 2 ≤ 0 := by nlinarith
    have := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm k8 (sq_nonneg _))
    linarith
  exact ⟨h.inj p hp p' hp' (by linarith), h.inj q hq q' hq' (by linarith)⟩

end DME
