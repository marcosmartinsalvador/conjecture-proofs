import conjectures.planar_layout_area.Tre

/-! Tiles near each other: contacts and short paths. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {l g : ℝ} {B : Finset Dq}

/-- dyadic intervals are nested -/
theorem nest (hl : 0 < l) {W V : Dq} (h : W.sd l ≤ V.sd l) {i k : ℕ} {y : ℝ} (h1 : i * W.sd l ≤ y ∧ y < i * W.sd l + W.sd l) (h2 : k * V.sd l ≤ y ∧ y < k * V.sd l + V.sd l) :
    k * V.sd l ≤ i * W.sd l ∧ i * W.sd l + W.sd l ≤ k * V.sd l + V.sd l := by
  have w0 := W.sd_pos hl
  have v0 := V.sd_pos hl
  have hj : V.j ≤ W.j := by
    unfold sd at h
    rw [div_le_div_iff_of_pos_left hl (by positivity) (by positivity)] at h
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
  have y0 : 0 ≤ y := le_trans (by positivity) h1.1
  have e1 := (floor_iff hl y0).2 h1
  have e2 := (floor_iff hl y0).2 h2
  have key : ∀ z : ℝ, i * W.sd l ≤ z → z < i * W.sd l + W.sd l → k * V.sd l ≤ z ∧ z < k * V.sd l + V.sd l := by
    intro z z1 z2
    have z0 : 0 ≤ z := le_trans (by positivity) z1
    have e3 := (floor_iff hl z0).2 ⟨z1, z2⟩
    have : at' l W.j (z, z) = at' l W.j (y, y) := by unfold at'; simp only; rw [e3, e1]
    have := at_anc hl hj this
    refine (floor_iff hl z0).1 ?_
    rw [← e2]; exact congrArg Dq.i this
  refine ⟨(key _ le_rfl (by linarith)).1, ?_⟩
  by_contra hh
  exact lt_irrefl _ (key (k * V.sd l + V.sd l) (by linarith) (not_le.1 hh)).2

/-- the size of a place -/
def mq (l : ℝ) : Option (Tl l g B) → ℝ
  | some W => W.1.sd l
  | none => l

/-- two places have a long contact -/
def Nb (p q : Option (Tl l g B)) : Prop := ∃ m s, Cn p q m s ∧ min (mq l p) (mq l q) ≤ 2 * m.q

theorem Cn.flip {p q : Option (Tl l g B)} {m : Mark} {s : Side} (h : Cn p q m s) : ∃ s', Cn q p m s' := by
  cases s
  · exact ⟨.R, h⟩
  · exact ⟨.L, h⟩
  · exact ⟨.T, h⟩
  · exact ⟨.B, h⟩

theorem Nb.symm {p q : Option (Tl l g B)} (h : Nb p q) : Nb q p := by
  obtain ⟨m, s, h1, h2⟩ := h
  obtain ⟨s', h3⟩ := h1.flip
  exact ⟨m, s', h3, by rwa [min_comm]⟩

/-- the mark of a contact -/
def cmk (p q : Option (Tl l g B)) : Mark := if h : ∃ m, ∃ p' q' s, s(p, q) = s(p', q') ∧ Cn p' q' m s ∧ min (mq l p') (mq l q') ≤ 2 * m.q then Classical.choose h else ⟨true, 0, 0, 0, 0⟩

theorem cmk_comm (p q : Option (Tl l g B)) : cmk p q = cmk q p := by unfold cmk; rw [Sym2.eq_swap]

theorem Nb.cmk {p q : Option (Tl l g B)} (h : Nb p q) : (∃ s, Cn p q (cmk p q) s) ∧ min (mq l p) (mq l q) ≤ 2 * (PlanarLayout.cmk p q).q := by
  obtain ⟨m, s, h1, h2⟩ := h
  have h3 : ∃ m, ∃ p' q' s, s(p, q) = s(p', q') ∧ Cn p' q' m s ∧ min (mq l p') (mq l q') ≤ 2 * m.q := ⟨m, p, q, s, rfl, h1, h2⟩
  unfold PlanarLayout.cmk
  rw [dif_pos h3]
  obtain ⟨p', q', s', a1, a2, a3⟩ := Classical.choose_spec h3
  rcases Sym2.eq_iff.1 a1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨s', a2⟩, a3⟩
  · exact ⟨a2.flip, by rwa [min_comm]⟩

/-- the tile of a point -/
def Til.tl' (_ : Til l g B) {p : ℝ × ℝ} (h : In l p) : Tl l g B := ⟨tl l g B p, p, h, rfl⟩

section

variable (T : Til l g B)
include T

omit T in
theorem pd_h {x x' y : ℝ} : pd (x, y) (x', y) = |x - x'| := by unfold pd; simp
omit T in
theorem pd_v {x y y' : ℝ} : pd (x, y) (x, y') = |y - y'| := by unfold pd; simp

/-- a point on the right of a tile: the next tile starts at the side of this tile -/
theorem adj_h {x x' y : ℝ} (h : In l (x, y)) (h' : In l (x', y)) (hx : x ≤ x') (hd : x' - x ≤ (tl l g B (x, y)).sd l / 4) : tl l g B (x', y) = tl l g B (x, y) ∨ ∃ m, VC (some (T.tl' h)) (some (T.tl' h')) m ∧ min ((tl l g B (x, y)).sd l) ((tl l g B (x', y)).sd l) ≤ 2 * m.q := by
  set W := tl l g B (x, y) with hW
  have hm := T.tl_mem h
  rw [← hW] at hm
  have w0 := W.sd_pos T.hl
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hm
  simp only at a1 a2 a3 a4
  rcases lt_or_ge x' (W.X l + W.sd l) with h1 | h1
  · left; exact T.tl_same h ⟨⟨a1.trans hx, h1⟩, a3, a4⟩
  · right
    have hr : In l (W.X l + W.sd l, y) := ⟨⟨by linarith [h.1.1], lt_of_le_of_lt h1 h'.1.2⟩, h.2⟩
    have hZ := T.tl_mem hr
    have hc := T.comp h hr (by rw [pd_h, abs_le]; constructor <;> linarith)
    rw [← hW] at hc
    set Z := tl l g B (W.X l + W.sd l, y) with hZe
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hZ
    simp only at b1 b2 b3 b4
    have z0 := Z.sd_pos T.hl
    have hZX : Z.X l = W.X l + W.sd l := by
      refine le_antisymm b1 ?_
      by_contra hh
      have hh := not_le.1 hh
      have p1 : W.Mem l (max (Z.X l) (W.X l), y) := ⟨⟨le_max_right _ _, max_lt hh (by linarith)⟩, a3, a4⟩
      have p2 : Z.Mem l (max (Z.X l) (W.X l), y) := ⟨⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩, b3, b4⟩
      have e : W = Z := (T.tl_same h p1).symm.trans (T.tl_same hr p2)
      rw [← e] at b2; exact lt_irrefl _ b2
    have hV : tl l g B (x', y) = Z := T.tl_same hr ⟨⟨by simp only; linarith, by simp only; linarith⟩, b3, b4⟩
    refine ⟨⟨true, Z.X l, (max (W.Y l) (Z.Y l) + min (W.Y l + W.sd l) (Z.Y l + Z.sd l)) / 2, (min (W.Y l + W.sd l) (Z.Y l + Z.sd l) - max (W.Y l) (Z.Y l)) / 2, 0⟩, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · have : max (W.Y l) (Z.Y l) < min (W.Y l + W.sd l) (Z.Y l + Z.sd l) := max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      simp only; linarith
    · change W.X l + W.sd l = Z.X l ∧ _ ≤ _ ∧ _ ≤ W.Y l + W.sd l
      refine ⟨hZX.symm, ?_, ?_⟩
      · change W.Y l ≤ _; simp only; linarith [le_max_left (W.Y l) (Z.Y l)]
      · simp only; linarith [min_le_left (W.Y l + W.sd l) (Z.Y l + Z.sd l)]
    · change (tl l g B (x', y)).X l = _ ∧ (tl l g B (x', y)).Y l ≤ _ ∧ _ ≤ (tl l g B (x', y)).Y l + (tl l g B (x', y)).sd l
      rw [hV]
      refine ⟨rfl, ?_, ?_⟩
      · simp only; linarith [le_max_right (W.Y l) (Z.Y l)]
      · simp only; linarith [min_le_right (W.Y l + W.sd l) (Z.Y l + Z.sd l)]
    · rw [hV]; simp only
      rcases le_total (W.sd l) (Z.sd l) with hs | hs
      · obtain ⟨n1, n2⟩ := nest T.hl hs (i := W.k) (k := Z.k) ⟨a3, a4⟩ ⟨b3, b4⟩
        change Z.Y l ≤ W.Y l at n1
        change W.Y l + W.sd l ≤ Z.Y l + Z.sd l at n2
        rw [min_eq_left hs, max_eq_left n1, min_eq_left n2]; linarith
      · obtain ⟨n1, n2⟩ := nest T.hl hs (i := Z.k) (k := W.k) ⟨b3, b4⟩ ⟨a3, a4⟩
        change W.Y l ≤ Z.Y l at n1
        change Z.Y l + Z.sd l ≤ W.Y l + W.sd l at n2
        rw [min_eq_right hs, max_eq_right n1, min_eq_right n2]; linarith

theorem adj_v {x y y' : ℝ} (h : In l (x, y)) (h' : In l (x, y')) (hx : y ≤ y') (hd : y' - y ≤ (tl l g B (x, y)).sd l / 4) : tl l g B (x, y') = tl l g B (x, y) ∨ ∃ m, HC (some (T.tl' h)) (some (T.tl' h')) m ∧ min ((tl l g B (x, y)).sd l) ((tl l g B (x, y')).sd l) ≤ 2 * m.q := by
  set W := tl l g B (x, y) with hW
  have hm := T.tl_mem h
  rw [← hW] at hm
  have w0 := W.sd_pos T.hl
  obtain ⟨⟨a3, a4⟩, a1, a2⟩ := hm
  simp only at a1 a2 a3 a4
  rcases lt_or_ge y' (W.Y l + W.sd l) with h1 | h1
  · left; exact T.tl_same h ⟨⟨a3, a4⟩, a1.trans hx, h1⟩
  · right
    have hr : In l (x, W.Y l + W.sd l) := ⟨h.1, by simp only; linarith [h.2.1], lt_of_le_of_lt h1 h'.2.2⟩
    have hZ := T.tl_mem hr
    have hc := T.comp h hr (by rw [pd_v, abs_le]; constructor <;> linarith)
    rw [← hW] at hc
    set Z := tl l g B (x, W.Y l + W.sd l) with hZe
    obtain ⟨⟨b3, b4⟩, b1, b2⟩ := hZ
    simp only at b1 b2 b3 b4
    have z0 := Z.sd_pos T.hl
    have hZX : Z.Y l = W.Y l + W.sd l := by
      refine le_antisymm b1 ?_
      by_contra hh
      have hh := not_le.1 hh
      have p1 : W.Mem l (x, max (Z.Y l) (W.Y l)) := ⟨⟨a3, a4⟩, le_max_right _ _, max_lt hh (by linarith)⟩
      have p2 : Z.Mem l (x, max (Z.Y l) (W.Y l)) := ⟨⟨b3, b4⟩, le_max_left _ _, max_lt (by linarith) (by linarith)⟩
      have e : W = Z := (T.tl_same h p1).symm.trans (T.tl_same hr p2)
      rw [← e] at b2; exact lt_irrefl _ b2
    have hV : tl l g B (x, y') = Z := T.tl_same hr ⟨⟨b3, b4⟩, by simp only; linarith, by simp only; linarith⟩
    refine ⟨⟨false, (max (W.X l) (Z.X l) + min (W.X l + W.sd l) (Z.X l + Z.sd l)) / 2, Z.Y l, (min (W.X l + W.sd l) (Z.X l + Z.sd l) - max (W.X l) (Z.X l)) / 2, 0⟩, ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · have : max (W.X l) (Z.X l) < min (W.X l + W.sd l) (Z.X l + Z.sd l) := max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      simp only; linarith
    · change W.Y l + W.sd l = Z.Y l ∧ _ ≤ _ ∧ _ ≤ W.X l + W.sd l
      refine ⟨hZX.symm, ?_, ?_⟩
      · change W.X l ≤ _; simp only; linarith [le_max_left (W.X l) (Z.X l)]
      · simp only; linarith [min_le_left (W.X l + W.sd l) (Z.X l + Z.sd l)]
    · change (tl l g B (x, y')).Y l = _ ∧ (tl l g B (x, y')).X l ≤ _ ∧ _ ≤ (tl l g B (x, y')).X l + (tl l g B (x, y')).sd l
      rw [hV]
      refine ⟨rfl, ?_, ?_⟩
      · simp only; linarith [le_max_right (W.X l) (Z.X l)]
      · simp only; linarith [min_le_right (W.X l + W.sd l) (Z.X l + Z.sd l)]
    · rw [hV]; simp only
      rcases le_total (W.sd l) (Z.sd l) with hs | hs
      · obtain ⟨n1, n2⟩ := nest T.hl hs (i := W.i) (k := Z.i) ⟨a3, a4⟩ ⟨b3, b4⟩
        change Z.X l ≤ W.X l at n1
        change W.X l + W.sd l ≤ Z.X l + Z.sd l at n2
        rw [min_eq_left hs, max_eq_left n1, min_eq_left n2]; linarith
      · obtain ⟨n1, n2⟩ := nest T.hl hs (i := Z.i) (k := W.i) ⟨b3, b4⟩ ⟨a3, a4⟩
        change W.X l ≤ Z.X l at n1
        change Z.X l + Z.sd l ≤ W.X l + W.sd l at n2
        rw [min_eq_right hs, max_eq_right n1, min_eq_right n2]; linarith

/-- equal, or with a long contact -/
def Nb' (p q : Option (Tl l g B)) : Prop := p = q ∨ Nb p q

theorem nb_h {x x' y : ℝ} (h : In l (x, y)) (h' : In l (x', y)) (hd : |x - x'| ≤ (tl l g B (x, y)).sd l / 8) : Nb' (some (T.tl' h)) (some (T.tl' h')) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  have w0 := (tl l g B (x, y)).sd_pos T.hl
  rcases le_total x x' with hx | hx
  · rcases adj_h T h h' hx (by linarith) with e | ⟨m, e1, e2⟩
    · exact Or.inl (congrArg some (Subtype.ext e.symm))
    · exact Or.inr ⟨m, .R, e1, e2⟩
  · have hc := T.comp h h' (by rw [pd_h]; linarith)
    rcases adj_h T h' h hx (by linarith) with e | ⟨m, e1, e2⟩
    · exact Or.inl (congrArg some (Subtype.ext e))
    · exact Or.inr ⟨m, .L, e1, by rw [min_comm]; exact e2⟩

theorem nb_v {x y y' : ℝ} (h : In l (x, y)) (h' : In l (x, y')) (hd : |y - y'| ≤ (tl l g B (x, y)).sd l / 8) : Nb' (some (T.tl' h)) (some (T.tl' h')) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  have w0 := (tl l g B (x, y)).sd_pos T.hl
  rcases le_total y y' with hx | hx
  · rcases adj_v T h h' hx (by linarith) with e | ⟨m, e1, e2⟩
    · exact Or.inl (congrArg some (Subtype.ext e.symm))
    · exact Or.inr ⟨m, .T, e1, e2⟩
  · have hc := T.comp h h' (by rw [pd_v]; linarith)
    rcases adj_v T h' h hx (by linarith) with e | ⟨m, e1, e2⟩
    · exact Or.inl (congrArg some (Subtype.ext e))
    · exact Or.inr ⟨m, .B, e1, by rw [min_comm]; exact e2⟩

/-- **Paths.** Tiles near each other are joined by a path with one tile between them. -/
theorem path {p q : ℝ × ℝ} (h : In l p) (h' : In l q) (hd : pd p q ≤ (tl l g B p).sd l / 16) : ∃ r, ∃ hr : In l r, Nb' (some (T.tl' h)) (some (T.tl' hr)) ∧ Nb' (some (T.tl' hr)) (some (T.tl' h')) ∧ pd p r ≤ pd p q := by
  have hr : In l (q.1, p.2) := ⟨h'.1, h.2⟩
  have w0 := (tl l g B p).sd_pos T.hl
  have d1 : |p.1 - q.1| ≤ pd p q := le_max_left _ _
  have d2 : |p.2 - q.2| ≤ pd p q := le_max_right _ _
  have e : pd p (q.1, p.2) = |p.1 - q.1| := pd_h
  have hc := T.comp h hr (by rw [e]; linarith)
  exact ⟨_, hr, nb_h T (x := p.1) (y := p.2) h hr (by linarith [show tl l g B (p.1, p.2) = tl l g B p from rfl]), nb_v T (x := q.1) hr h' (by linarith), by rw [e]; exact d1⟩

/-- tiles near the border of the root have a side on the border -/
theorem edge_nb {p : ℝ × ℝ} (h : In l p) (hd : (p.1 ≤ (tl l g B p).sd l / 8 ∨ l - p.1 ≤ (tl l g B p).sd l / 8) ∨ (p.2 ≤ (tl l g B p).sd l / 8 ∨ l - p.2 ≤ (tl l g B p).sd l / 8)) : Nb (some (T.tl' h)) none := by
  set W := tl l g B p with hW
  have w0 := W.sd_pos T.hl
  have l0 := T.hl
  have wl := W.sd_le T.hl
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := T.tl_mem h
  rw [← hW] at a1 a2 a3 a4
  have hmin : min (mq l (some (T.tl' h))) (mq l (none : Option (Tl l g B))) = W.sd l := min_eq_left wl
  have hin := X_le T.hl (T.tl_ins h)
  rw [← hW] at hin
  rcases hd with (hd | hd) | (hd | hd)
  · have hX : W.X l = 0 := by
      by_contra hh
      have h0 : In l ((0 : ℝ), p.2) := ⟨⟨le_rfl, T.hl⟩, h.2⟩
      have hc := T.comp (q := (0, p.2)) h h0 (by rw [show pd p (0, p.2) = |p.1 - 0| from pd_h, sub_zero, abs_of_nonneg h.1.1, ← hW]; linarith)
      rw [← hW] at hc
      have z0 := (tl l g B (0, p.2)).sd_pos T.hl
      have hmZ := T.tl_mem h0
      rcases adj_h T (x := 0) (x' := p.1) (y := p.2) h0 h h.1.1 (by linarith) with e | ⟨m, e1, -⟩
      · apply hh
        have e' : tl l g B (0, p.2) = W := e.symm
        rw [e'] at hmZ
        exact le_antisymm hmZ.1.1 (X_nonneg T.hl _)
      · obtain ⟨-, -, c3, c4⟩ := e1
        have c3' : (tl l g B (0, p.2)).X l + (tl l g B (0, p.2)).sd l = m.x := c3.1
        have c4' : W.X l = m.x := c4.1
        have := X_nonneg T.hl (tl l g B (0, p.2))
        linarith
    refine ⟨⟨true, 0, W.Y l + W.sd l / 2, W.sd l / 2, 0⟩, .L, ⟨rfl, by simp only; linarith, rfl, ?_⟩, by rw [hmin]; simp only; linarith⟩
    change W.X l = 0 ∧ W.Y l ≤ _ ∧ _ ≤ W.Y l + W.sd l
    refine ⟨hX, ?_, ?_⟩ <;> simp only <;> linarith
  · have hX : W.X l + W.sd l = l := by
      by_contra hh
      have hlt : W.X l + W.sd l < l := lt_of_le_of_ne hin.1 hh
      have h0 : In l (W.X l + W.sd l, p.2) := ⟨⟨by simp only; linarith [h.1.1], hlt⟩, h.2⟩
      have hc := T.comp (q := (W.X l + W.sd l, p.2)) h h0 (by rw [show pd p (W.X l + W.sd l, p.2) = |p.1 - (W.X l + W.sd l)| from pd_h, ← hW, abs_le]; constructor <;> linarith)
      rw [← hW] at hc
      have hz := X_le T.hl (T.tl_ins h0)
      rcases adj_h T (x := p.1) (x' := W.X l + W.sd l) (y := p.2) h h0 a2.le (by change _ ≤ W.sd l / 4; linarith) with e | ⟨m, e1, -⟩
      · have hmZ := T.tl_mem h0
        have e' : tl l g B (W.X l + W.sd l, p.2) = W := e
        rw [e'] at hmZ
        exact lt_irrefl _ hmZ.1.2
      · obtain ⟨-, -, c3, c4⟩ := e1
        have c3' : W.X l + W.sd l = m.x := c3.1
        have c4' : (tl l g B (W.X l + W.sd l, p.2)).X l = m.x := c4.1
        linarith [hz.1]
    refine ⟨⟨true, l, W.Y l + W.sd l / 2, W.sd l / 2, 0⟩, .R, ⟨rfl, by simp only; linarith, ?_, rfl⟩, by rw [hmin]; simp only; linarith⟩
    change W.X l + W.sd l = l ∧ W.Y l ≤ _ ∧ _ ≤ W.Y l + W.sd l
    refine ⟨hX, ?_, ?_⟩ <;> simp only <;> linarith
  · have hX : W.Y l = 0 := by
      by_contra hh
      have h0 : In l (p.1, (0 : ℝ)) := ⟨h.1, le_rfl, T.hl⟩
      have hc := T.comp (q := (p.1, 0)) h h0 (by rw [show pd p (p.1, 0) = |p.2 - 0| from pd_v, sub_zero, abs_of_nonneg h.2.1, ← hW]; linarith)
      rw [← hW] at hc
      have z0 := (tl l g B (p.1, 0)).sd_pos T.hl
      have hmZ := T.tl_mem h0
      rcases adj_v T (x := p.1) (y := 0) (y' := p.2) h0 h h.2.1 (by linarith) with e | ⟨m, e1, -⟩
      · apply hh
        have e' : tl l g B (p.1, 0) = W := e.symm
        rw [e'] at hmZ
        exact le_antisymm hmZ.2.1 (Y_nonneg T.hl _)
      · obtain ⟨-, -, c3, c4⟩ := e1
        have c3' : (tl l g B (p.1, 0)).Y l + (tl l g B (p.1, 0)).sd l = m.y := c3.1
        have c4' : W.Y l = m.y := c4.1
        have := Y_nonneg T.hl (tl l g B (p.1, 0))
        linarith
    refine ⟨⟨false, W.X l + W.sd l / 2, 0, W.sd l / 2, 0⟩, .B, ⟨rfl, by simp only; linarith, rfl, ?_⟩, by rw [hmin]; simp only; linarith⟩
    change W.Y l = 0 ∧ W.X l ≤ _ ∧ _ ≤ W.X l + W.sd l
    refine ⟨hX, ?_, ?_⟩ <;> simp only <;> linarith
  · have hX : W.Y l + W.sd l = l := by
      by_contra hh
      have hlt : W.Y l + W.sd l < l := lt_of_le_of_ne hin.2 hh
      have h0 : In l (p.1, W.Y l + W.sd l) := ⟨h.1, by simp only; linarith [h.2.1], hlt⟩
      have hc := T.comp (q := (p.1, W.Y l + W.sd l)) h h0 (by rw [show pd p (p.1, W.Y l + W.sd l) = |p.2 - (W.Y l + W.sd l)| from pd_v, ← hW, abs_le]; constructor <;> linarith)
      rw [← hW] at hc
      have hz := X_le T.hl (T.tl_ins h0)
      rcases adj_v T (x := p.1) (y := p.2) (y' := W.Y l + W.sd l) h h0 a4.le (by change _ ≤ W.sd l / 4; linarith) with e | ⟨m, e1, -⟩
      · have hmZ := T.tl_mem h0
        have e' : tl l g B (p.1, W.Y l + W.sd l) = W := e
        rw [e'] at hmZ
        exact lt_irrefl _ hmZ.2.2
      · obtain ⟨-, -, c3, c4⟩ := e1
        have c3' : W.Y l + W.sd l = m.y := c3.1
        have c4' : (tl l g B (p.1, W.Y l + W.sd l)).Y l = m.y := c4.1
        linarith [hz.2]
    refine ⟨⟨false, W.X l + W.sd l / 2, l, W.sd l / 2, 0⟩, .T, ⟨rfl, by simp only; linarith, ?_, rfl⟩, by rw [hmin]; simp only; linarith⟩
    change W.Y l + W.sd l = l ∧ W.X l ≤ _ ∧ _ ≤ W.X l + W.sd l
    refine ⟨hX, ?_, ?_⟩ <;> simp only <;> linarith

end

end PlanarLayout
