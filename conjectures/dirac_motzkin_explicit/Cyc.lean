import conjectures.dirac_motzkin_explicit.Hull

/-! The lines through one point, in the order of their slopes, as a cycle. -/

namespace DME

open Classical

/-! ### The cyclic successor in a finite set of reals -/

/-- the next element, after the largest one the smallest -/
noncomputable def nx (M : Finset ℝ) (s : ℝ) : ℝ :=
  if h : (M.filter (fun t => s < t)).Nonempty then (M.filter (fun t => s < t)).min' h
  else if h : M.Nonempty then M.min' h else s

lemma nx_mem {M : Finset ℝ} {s : ℝ} (hs : s ∈ M) : nx M s ∈ M := by
  unfold nx
  split_ifs with h1 h2
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h1)).1
  · exact Finset.min'_mem _ h2
  · exact hs

lemma nx_up {M : Finset ℝ} {s t : ℝ} (ht : t ∈ M) (hst : s < t) : s < nx M s ∧ nx M s ≤ t := by
  have h1 : (M.filter (fun t => s < t)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hst⟩⟩
  unfold nx; rw [dite_eq_left h1]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ h1)).2, Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨ht, hst⟩)⟩

lemma nx_top {M : Finset ℝ} {s : ℝ} (hs : ∀ t ∈ M, t ≤ s) {t : ℝ} (ht : t ∈ M) : nx M s ≤ t := by
  have h1 : ¬ (M.filter (fun t => s < t)).Nonempty := by
    rintro ⟨r, hr⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
    exact absurd (hs r h1) (not_le.mpr h2)
  unfold nx; rw [dite_eq_right h1, dite_eq_left ⟨t, ht⟩]
  exact Finset.min'_le _ _ ht

lemma nx_lt_inj {M : Finset ℝ} {a b : ℝ} (ha : a ∈ M) (hb : b ∈ M) (hab : a < b) : nx M a ≠ nx M b := by
  intro h
  have h1 := nx_up hb hab
  by_cases hc : ∃ t ∈ M, b < t
  · obtain ⟨t, ht, hbt⟩ := hc
    have h2 := nx_up ht hbt
    linarith
  · push Not at hc
    have h2 := nx_top hc ha
    linarith

lemma nx_inj {M : Finset ℝ} {a b : ℝ} (ha : a ∈ M) (hb : b ∈ M) (h : nx M a = nx M b) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd h (nx_lt_inj ha hb h1)
  · exact h1
  · exact absurd h.symm (nx_lt_inj hb ha h1)

/-- a closed set is everything -/
lemma nx_closed {M S : Finset ℝ} (hS : S ⊆ M) (hne : S.Nonempty) (hc : ∀ s ∈ S, nx M s ∈ S) : S = M := by
  have h1 := S.max'_mem hne
  set m := S.max' hne with hm
  have top : ∀ t ∈ M, t ≤ m := by
    intro t ht
    by_contra h2
    push Not at h2
    have h3 := nx_up ht h2
    have h4 := S.le_max' _ (hc m h1)
    linarith
  have h2 := hc m h1
  by_contra hSM
  have h3 : (M \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]; intro h; exact hSM (Finset.Subset.antisymm hS h)
  have h4 := (M \ S).min'_mem h3
  set r := (M \ S).min' h3 with hr
  obtain ⟨h5, h6⟩ := Finset.mem_sdiff.mp h4
  have h7 : nx M m ≤ r := nx_top top h5
  have h8 : nx M m < r := lt_of_le_of_ne h7 (fun e => h6 (e ▸ h2))
  have h9 : (M.filter (fun t => t < r)).Nonempty := ⟨nx M m, Finset.mem_filter.mpr ⟨hS h2, h8⟩⟩
  have h10 := (M.filter (fun t => t < r)).max'_mem h9
  set q := (M.filter (fun t => t < r)).max' h9 with hq
  obtain ⟨h11, h12⟩ := Finset.mem_filter.mp h10
  have h13 : q ∈ S := by
    by_contra h13
    have := (M \ S).min'_le q (Finset.mem_sdiff.mpr ⟨h11, h13⟩)
    linarith
  have h14 := nx_up h5 h12
  have h15 := hc q h13
  have h16 : nx M q = r := by
    by_contra hne
    have := (M.filter (fun t => t < r)).le_max' (nx M q)
      (Finset.mem_filter.mpr ⟨hS h15, lt_of_le_of_ne h14.2 hne⟩)
    linarith [h14.1]
  exact h6 (h16 ▸ h15)

/-- the orbit does not close early -/
lemma nx_iter_ne {M : Finset ℝ} {s : ℝ} (hs : s ∈ M) {j : ℕ} (hj : 0 < j) (hK : j < M.card) :
    (nx M)^[j] s ≠ s := by
  intro h
  have key : (Finset.range j).image (fun i => (nx M)^[i] s) = M := by
    have mem : ∀ i, (nx M)^[i] s ∈ M := by
      intro i
      induction i with
      | zero => exact hs
      | succ i ih => rw [Function.iterate_succ_apply']; exact nx_mem ih
    apply nx_closed
    · intro t ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
      exact mem i
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)⟩
    · intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      rw [← Function.iterate_succ_apply' (nx M) i s]
      rw [Finset.mem_range] at hi
      by_cases h1 : i + 1 = j
      · rw [Nat.succ_eq_add_one, h1, h]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hj, rfl⟩
      · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have := Finset.card_image_le (s := Finset.range j) (f := fun i => (nx M)^[i] s)
  rw [key, Finset.card_range] at this
  omega

lemma nx_iter_ne' {M : Finset ℝ} {s : ℝ} (hs : s ∈ M) {i j : ℕ} (hij : i < j) (hK : j < M.card) :
    (nx M)^[i] s ≠ (nx M)^[j] s := by
  have mem : ∀ i, (nx M)^[i] s ∈ M := by
    intro i
    induction i with
    | zero => exact hs
    | succ i ih => rw [Function.iterate_succ_apply']; exact nx_mem ih
  intro h
  have e : j = (j - i) + i := by omega
  rw [e, Function.iterate_add_apply] at h
  exact nx_iter_ne (mem i) (by omega) (by omega) h.symm

/-! ### Slopes -/

variable {P : Finset V}

/-- the slope of the line from `x` to `p` -/
noncomputable def sl (x p : V) : ℝ := (p 1 - x 1) / (p 0 - x 0)

/-- the slopes at `x` -/
noncomputable def Sl (P : Finset V) (x : V) : Finset ℝ := (P.erase x).image (sl x)

lemma mem_Sl {x p : V} (hp : p ∈ P) (hne : p ≠ x) : sl x p ∈ Sl P x :=
  Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hp⟩)

lemma Cfg.dx (h : Cfg P) {x p : V} (hx : x ∈ P) (hp : p ∈ P) (hne : p ≠ x) : p 0 - x 0 ≠ 0 :=
  fun h0 => hne (h.inj p hp x hx (by linarith))

lemma Cfg.dy (h : Cfg P) {x p : V} (hx : x ∈ P) (hp : p ∈ P) (hne : p ≠ x) :
    p 1 - x 1 = sl x p * (p 0 - x 0) := by
  unfold sl; rw [div_mul_cancel₀ _ (h.dx hx hp hne)]

lemma Cfg.D_sl (h : Cfg P) {x y p : V} (hx : x ∈ P) (hy : y ∈ P) (hp : p ∈ P) (hyx : y ≠ x) (hpx : p ≠ x) :
    D x y p = (y 0 - x 0) * (p 0 - x 0) * (sl x p - sl x y) := by
  rw [D_one (h.one x hx) (h.one y hy) (h.one p hp), h.dy hx hy hyx, h.dy hx hp hpx]; ring

lemma Cfg.sl_eq_iff (h : Cfg P) {x y p : V} (hx : x ∈ P) (hy : y ∈ P) (hp : p ∈ P) (hyx : y ≠ x)
    (hpx : p ≠ x) : sl x p = sl x y ↔ D x y p = 0 := by
  rw [h.D_sl hx hy hp hyx hpx]
  constructor
  · intro e; rw [e]; ring
  · intro e
    have := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (h.dx hx hy hyx) (h.dx hx hp hpx))
    linarith

lemma ln_self_left {x y : V} (hx : x ∈ P) : x ∈ ln P x y := mem_ln.mpr ⟨hx, D_left _ _⟩
lemma ln_self_right {x y : V} (hy : y ∈ P) : y ∈ ln P x y := mem_ln.mpr ⟨hy, D_right _ _⟩

lemma ln_comm (x y : V) : ln P x y = ln P y x := by
  ext p; rw [mem_ln, mem_ln, D_swap y x p, neg_eq_zero]

/-- a line by two others of its points -/
lemma ln_eq (h : Cfg P) {x y p : V} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (hp : p ∈ ln P x y)
    (hpx : p ≠ x) : ln P x p = ln P x y := by
  obtain ⟨hpP, hp0⟩ := mem_ln.mp hp
  ext q
  rw [mem_ln, mem_ln]
  refine and_congr_right (fun hq => ?_)
  by_cases hqx : q = x
  · subst hqx; rw [D_left, D_left]
  · rw [← h.sl_eq_iff hx hpP hq hpx hqx, ← h.sl_eq_iff hx hy hq hxy.symm hqx,
      (h.sl_eq_iff hx hy hpP hxy.symm hpx).mpr hp0]

lemma ln_eq_iff (h : Cfg P) {x y p : V} (hx : x ∈ P) (hy : y ∈ P) (hp : p ∈ P) (hyx : y ≠ x)
    (hpx : p ≠ x) : ln P x p = ln P x y ↔ sl x p = sl x y := by
  rw [h.sl_eq_iff hx hy hp hyx hpx]
  constructor
  · intro e; exact (mem_ln.mp (e ▸ ln_self_right hp)).2
  · intro e; exact ln_eq h hx hy hyx.symm (mem_ln.mpr ⟨hp, e⟩) hpx

/-! ### Gaps -/

/-- the cut `A`, without `x`, is the line through `x` with a slope just after `m` -/
def Gap (P : Finset V) (x : V) (A : Finset V) (m : ℝ) : Prop :=
  m ∈ Sl P x ∧ ∃ t, m < t ∧ (∀ s ∈ Sl P x, m < s → t < s) ∧ ∃ c : ℝ, c ≠ 0 ∧
    ∀ p ∈ P, p ≠ x → 0 < c * (sg A p * ((p 0 - x 0) * (sl x p - t)))

lemma exists_gap (h : Cfg P) {A : Finset V} {x : V} (hA : IsCut P A) (hx : x ∈ hull P A)
    (hne : ∃ p ∈ P, p ≠ x) : ∃ m, Gap P x A m := by
  have hxP := hull_sub hx
  obtain ⟨-, l1, h1⟩ := id hA
  obtain ⟨-, -, l2, h2⟩ := mem_hull.mp hx
  have a1 := h1 x hxP
  have a2 := h2 x hxP
  rw [sg_flip_self] at a2
  -- a form that vanishes at x
  set l : V := (-(sg A x * lin l2 x)) • l1 + (sg A x * lin l1 x) • l2 with hl
  have lx : lin l x = 0 := by
    have : lin l x = (-(sg A x * lin l2 x)) * lin l1 x + (sg A x * lin l1 x) * lin l2 x := by
      simp [hl, lin]; ring
    rw [this]; ring
  have lp : ∀ p ∈ P, p ≠ x → 0 < sg A p * lin l p := by
    intro p hp hpx
    have e : lin l p = (-(sg A x * lin l2 x)) * lin l1 p + (sg A x * lin l1 x) * lin l2 p := by
      simp [hl, lin]; ring
    have b1 := h1 p hp
    have b2 := h2 p hp
    rw [sg_flip_ne hpx] at b2
    have c1 : 0 < -(sg A x * lin l2 x) := by linarith
    have := mul_pos c1 b1
    have := mul_pos a1 b2
    rw [e]; linarith
  have form : ∀ p ∈ P, p ≠ x → lin l p = (p 0 - x 0) * (l 1 * sl x p + l 0) := by
    intro p hp hpx
    have e : lin l p = lin l p - lin l x := by rw [lx]; ring
    rw [e]
    have := h.dy hxP hp hpx
    simp only [lin, h.one p hp, h.one x hxP]
    linear_combination l 1 * this
  obtain ⟨p0, hp0, hpx0⟩ := hne
  have Mne : (Sl P x).Nonempty := ⟨_, mem_Sl hp0 hpx0⟩
  have hmax := (Sl P x).max'_mem Mne
  have lemax : ∀ s ∈ Sl P x, s ≤ (Sl P x).max' Mne := fun s hs => Finset.le_max' _ s hs
  by_cases l10 : l 1 = 0
  · -- the vertical line
    refine ⟨_, hmax, (Sl P x).max' Mne + 1, by linarith, fun s hs hms => by
      have := lemax s hs; linarith, ?_⟩
    have l00 : l 0 ≠ 0 := by
      intro h0
      have := lp p0 hp0 hpx0
      rw [form p0 hp0 hpx0, l10, h0] at this; simp at this
    refine ⟨-(l 0), neg_ne_zero.mpr l00, fun p hp hpx => ?_⟩
    have h3 := lp p hp hpx
    rw [form p hp hpx, l10] at h3
    have h4 : 0 < (Sl P x).max' Mne + 1 - sl x p := by
      have := lemax _ (mem_Sl hp hpx); linarith
    have := mul_pos h3 h4
    linarith
  · set t := - l 0 / l 1 with ht
    have ht' : l 1 * t = - l 0 := by rw [ht]; field_simp
    have f2 : ∀ p ∈ P, p ≠ x → 0 < l 1 * (sg A p * ((p 0 - x 0) * (sl x p - t))) := by
      intro p hp hpx
      have := lp p hp hpx
      rw [form p hp hpx] at this
      have e : l 1 * (sg A p * ((p 0 - x 0) * (sl x p - t))) =
          sg A p * ((p 0 - x 0) * (l 1 * sl x p - l 1 * t)) := by ring
      rw [e, ht']
      have e2 : l 1 * sl x p - - l 0 = l 1 * sl x p + l 0 := by ring
      rw [e2]; exact this
    have nt : ∀ s ∈ Sl P x, s ≠ t := by
      intro s hs hst
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hpx, hp⟩ := Finset.mem_erase.mp hp
      have := f2 p hp hpx
      rw [hst] at this; simp at this
    by_cases hb : ((Sl P x).filter (fun s => s < t)).Nonempty
    · have hm := ((Sl P x).filter (fun s => s < t)).max'_mem hb
      obtain ⟨m1, m2⟩ := Finset.mem_filter.mp hm
      refine ⟨_, m1, t, m2, fun s hs hms => ?_, l 1, l10, f2⟩
      by_contra hc
      push Not at hc
      have := ((Sl P x).filter (fun s => s < t)).le_max' s
        (Finset.mem_filter.mpr ⟨hs, lt_of_le_of_ne hc (nt s hs)⟩)
      linarith
    · -- all slopes are larger than t
      have big : ∀ s ∈ Sl P x, t < s := by
        intro s hs
        by_contra hc
        push Not at hc
        exact hb ⟨s, Finset.mem_filter.mpr ⟨hs, lt_of_le_of_ne hc (nt s hs)⟩⟩
      refine ⟨_, hmax, (Sl P x).max' Mne + 1, by linarith, fun s hs hms => by
        have := lemax s hs; linarith, -(l 1), neg_ne_zero.mpr l10, fun p hp hpx => ?_⟩
      have h3 := f2 p hp hpx
      have h4 := big _ (mem_Sl hp hpx)
      have h5 := lemax _ (mem_Sl hp hpx)
      have e : -(l 1) * (sg A p * ((p 0 - x 0) * (sl x p - ((Sl P x).max' Mne + 1)))) =
        (l 1 * (sg A p * ((p 0 - x 0) * (sl x p - t)))) * (((Sl P x).max' Mne + 1 - sl x p) / (sl x p - t)) := by
        have : sl x p - t ≠ 0 := by intro h0; linarith
        field_simp; ring
      rw [e]; exact mul_pos h3 (div_pos (by linarith) (by linarith))

/-- the two ends of an edge -/
lemma gap_ends (h : Cfg P) {A : Finset V} {x y : V} {m : ℝ} (hx : x ∈ P) (hy : y ∈ P) (hyx : y ≠ x)
    (hg : Gap P x A m) (hf : FaceAt P A x y) : sl x y = m ∨ sl x y = nx (Sl P x) m := by
  obtain ⟨hm, t, hmt, htn, c, c0, hc⟩ := hg
  obtain ⟨k, k0, hk⟩ := hf
  set r := sl x y with hr
  have hrM : r ∈ Sl P x := mem_Sl hy hyx
  have dy0 := h.dx hx hy hyx
  -- a constant sign
  set K := k * c * (y 0 - x 0) with hK
  have K0 : K ≠ 0 := mul_ne_zero (mul_ne_zero k0 c0) dy0
  have key : ∀ s ∈ Sl P x, 0 ≤ K * ((s - r) * (s - t)) := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hpx, hp⟩ := Finset.mem_erase.mp hp
    have h1 := hk p hp
    have h2 := hc p hp hpx
    rw [h.D_sl hx hy hp hyx hpx] at h1
    have h3 := mul_nonneg h1 h2.le
    have e : k * (sg A p * ((y 0 - x 0) * (p 0 - x 0) * (sl x p - sl x y))) *
        (c * (sg A p * ((p 0 - x 0) * (sl x p - t)))) =
        (sg A p * sg A p) * ((p 0 - x 0) ^ 2 * (K * ((sl x p - r) * (sl x p - t)))) := by
      rw [hK, hr]; ring
    rw [e, sg_sq, one_mul] at h3
    have h4 : 0 < (p 0 - x 0) ^ 2 := by have := h.dx hx hp hpx; positivity
    exact (mul_nonneg_iff_of_pos_left h4).mp h3
  rcases lt_or_gt_of_ne K0 with hK' | hK'
  · -- all slopes are between r and t
    have key' : ∀ s ∈ Sl P x, (s - r) * (s - t) ≤ 0 := fun s hs => by
      have := key s hs; nlinarith
    have h1 := key' m hm
    have h2 : r ≤ m := by nlinarith
    right
    have top : ∀ s ∈ Sl P x, s ≤ m := by
      intro s hs
      by_contra hc
      push Not at hc
      have h3 := htn s hs hc
      have := key' s hs
      nlinarith
    apply le_antisymm
    · have h3 := key' _ (nx_mem hm)
      have h4 := top _ (nx_mem hm)
      nlinarith
    · exact nx_top top hrM
  · have key' : ∀ s ∈ Sl P x, 0 ≤ (s - r) * (s - t) := fun s hs => by
      have := key s hs; exact (mul_nonneg_iff_of_pos_left hK').mp this
    by_cases hrm : r ≤ m
    · left
      have := key' m hm
      nlinarith
    · right
      push Not at hrm
      have h1 := nx_up hrM hrm
      have h2 := htn _ (nx_mem hm) h1.1
      have h3 := key' _ (nx_mem hm)
      have h4 := h1.2
      apply le_antisymm _ h4
      nlinarith

/-- two cuts in the same gap -/
lemma gap_same (h : Cfg P) {A B : Finset V} {x : V} (hx : x ∈ P) {m : ℝ} (hA : Gap P x A m) (hB : Gap P x B m) :
    (∀ p ∈ P, p ≠ x → sg A p = sg B p) ∨ (∀ p ∈ P, p ≠ x → sg A p = - sg B p) := by
  obtain ⟨hm, t, hmt, htn, c, c0, hc⟩ := hA
  obtain ⟨-, t', hmt', htn', c', c0', hc'⟩ := hB
  have key : ∀ p ∈ P, p ≠ x → 0 < (c * c') * (sg A p * sg B p) := by
    intro p hp hpx
    have h1 := hc p hp hpx
    have h2 := hc' p hp hpx
    have h3 := mul_pos h1 h2
    have h4 : 0 < (sl x p - t) * (sl x p - t') := by
      by_cases hs : m < sl x p
      · exact mul_pos (by linarith [htn _ (mem_Sl hp hpx) hs]) (by linarith [htn' _ (mem_Sl hp hpx) hs])
      · push Not at hs
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have e : c * (sg A p * ((p 0 - x 0) * (sl x p - t))) * (c' * (sg B p * ((p 0 - x 0) * (sl x p - t')))) =
      ((c * c') * (sg A p * sg B p)) * ((p 0 - x 0) ^ 2 * ((sl x p - t) * (sl x p - t'))) := by ring
    rw [e] at h3
    have h5 : 0 < (p 0 - x 0) ^ 2 := by have := h.dx hx hp hpx; positivity
    exact (pos_iff_pos_of_mul_pos h3).mpr (mul_pos h5 h4)
  rcases lt_or_gt_of_ne (mul_ne_zero c0 c0') with hs | hs
  · right
    intro p hp hpx
    have := key p hp hpx
    unfold sg at *; split_ifs at * <;> norm_num at * <;> linarith
  · left
    intro p hp hpx
    have := key p hp hpx
    unfold sg at *; split_ifs at * <;> norm_num at * <;> linarith

/-- the two cuts in a gap -/
lemma gap_cut (h : Cfg P) {x : V} (hx : x ∈ P) {m : ℝ} (hm : m ∈ Sl P x) : ∃ A, IsCut P A ∧ x ∈ hull P A ∧
    Gap P x A m ∧ (∀ y ∈ P, y ≠ x → sl x y = m ∨ sl x y = nx (Sl P x) m → FaceAt P A x y) := by
  obtain ⟨t, hmt, htn, htn'⟩ : ∃ t, m < t ∧ (∀ s ∈ Sl P x, m < s → t < s) ∧
      ((∀ s ∈ Sl P x, s ≤ m) ∨ t < nx (Sl P x) m) := by
    by_cases hc : ∃ s ∈ Sl P x, m < s
    · obtain ⟨s, hs, hms⟩ := hc
      have h1 := nx_up hs hms
      refine ⟨(m + nx (Sl P x) m) / 2, by linarith, fun r hr hmr => ?_, Or.inr (by linarith)⟩
      have := nx_up hr hmr
      linarith
    · push Not at hc
      exact ⟨m + 1, by linarith, fun s hs hms => absurd (hc s hs) (not_le.mpr hms), Or.inl hc⟩
  set f : V := ![-t, 1, t * x 0 - x 1] with hf
  have fx : lin f x = 0 := by simp [hf, lin, h.one x hx]
  have fp : ∀ p ∈ P, p ≠ x → lin f p = (p 0 - x 0) * (sl x p - t) := by
    intro p hp hpx
    have := h.dy hx hp hpx
    simp only [hf, lin, h.one p hp]
    simp
    linear_combination this
  have nz : ∀ p ∈ P, p ≠ x → (p 0 - x 0) * (sl x p - t) ≠ 0 := by
    intro p hp hpx
    refine mul_ne_zero (h.dx hx hp hpx) (fun h0 => ?_)
    have e : sl x p = t := by linarith
    have := htn _ (mem_Sl hp hpx) (by rw [e]; exact hmt)
    linarith
  set A := P.filter (fun p => 0 < lin f p) with hA
  have sA : ∀ p ∈ P, p ≠ x → 0 < sg A p * lin f p := by
    intro p hp hpx
    have h1 := nz p hp hpx
    rw [← fp p hp hpx] at h1
    by_cases h2 : 0 < lin f p
    · rw [sg_mem (Finset.mem_filter.mpr ⟨hp, h2⟩)]; linarith
    · rw [sg_not (by rw [hA, Finset.mem_filter]; tauto)]
      have := lt_of_le_of_ne (not_lt.mp h2) h1; linarith
  have hAP : A ⊆ P := Finset.filter_subset _ _
  have xA : x ∉ A := by rw [hA, Finset.mem_filter, fx]; simp
  have e2 : lin (![0, 0, 1] : V) x = 1 := by simp [lin, h.one x hx]
  have cutA : IsCut P A := cut_push hAP f (-![0, 0, 1]) (fun p hp hp0 => by
      have : p ≠ x := by rintro rfl; exact hp0 fx
      exact sA p hp this) (fun p hp hp0 => by
      have : p = x := by
        by_contra hpx; exact nz p hp hpx (by rw [← fp p hp hpx]; exact hp0)
      subst this
      rw [sg_not xA, lin_neg, e2]; norm_num)
  refine ⟨A, cutA, ?_, ⟨hm, t, hmt, htn, 1, one_ne_zero, fun p hp hpx => by
    rw [one_mul, ← fp p hp hpx]; exact sA p hp hpx⟩, ?_⟩
  · rw [mem_hull]
    refine ⟨hx, cut_push (flip_sub hAP hx) f (![0, 0, 1]) (fun p hp hp0 => by
      have : p ≠ x := by rintro rfl; exact hp0 fx
      rw [sg_flip_ne this]; exact sA p hp this) (fun p hp hp0 => by
      have : p = x := by
        by_contra hpx; exact nz p hp hpx (by rw [← fp p hp hpx]; exact hp0)
      subst this
      rw [sg_flip_self, sg_not xA, e2]; norm_num)⟩
  · intro y hy hyx hs
    have dy0 := h.dx hx hy hyx
    -- the sign
    have key : ∃ e : ℝ, e ≠ 0 ∧ ∀ s ∈ Sl P x, 0 ≤ e * ((s - sl x y) * (s - t)) := by
      rcases hs with hs | hs
      · refine ⟨1, one_ne_zero, fun s hs' => ?_⟩
        rw [hs, one_mul]
        by_cases h1 : m < s
        · exact mul_nonneg (by linarith) (by linarith [htn s hs' h1])
        · push Not at h1
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · by_cases hc : ∃ s ∈ Sl P x, m < s
        · refine ⟨1, one_ne_zero, fun s hs' => ?_⟩
          rw [hs, one_mul]
          obtain ⟨s1, hs1, hms1⟩ := hc
          have h3 := nx_up hs1 hms1
          have h4 := htn _ (nx_mem hm) h3.1
          by_cases h1 : m < s
          · exact mul_nonneg (by linarith [(nx_up hs' h1).2]) (by linarith [htn s hs' h1])
          · push Not at h1
            exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · push Not at hc
          refine ⟨-1, by norm_num, fun s hs' => ?_⟩
          rw [hs]
          have h1 := nx_top hc hs'
          have h2 := hc s hs'
          have : (s - nx (Sl P x) m) * (s - t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          linarith
    obtain ⟨e, e0, he⟩ := key
    refine ⟨e * (y 0 - x 0), mul_ne_zero e0 dy0, fun p hp => ?_⟩
    by_cases hpx : p = x
    · rw [hpx, D_left]; simp
    · have h1 := sA p hp hpx
      rw [fp p hp hpx] at h1
      have h2 := he _ (mem_Sl hp hpx)
      rw [h.D_sl hx hy hp hyx hpx]
      -- multiply by the square
      have h3 : 0 < (sl x p - t) ^ 2 := by
        have := right_ne_zero_of_mul (nz p hp hpx); positivity
      have e3 : e * (y 0 - x 0) * (sg A p * ((y 0 - x 0) * (p 0 - x 0) * (sl x p - sl x y))) * (sl x p - t) ^ 2
        = (y 0 - x 0) ^ 2 * ((e * ((sl x p - sl x y) * (sl x p - t))) *
          (sg A p * ((p 0 - x 0) * (sl x p - t)))) := by ring
      have h4 : 0 ≤ e * (y 0 - x 0) * (sg A p * ((y 0 - x 0) * (p 0 - x 0) * (sl x p - sl x y))) *
          (sl x p - t) ^ 2 := by
        rw [e3]; exact mul_nonneg (sq_nonneg _) (mul_nonneg h2 h1.le)
      exact (mul_nonneg_iff_of_pos_right h3).mp h4

end DME
