import conjectures.white_genus.Tab

/-!
# Table systems with one mark, for an even number of residues

Rows and residues are `ZMod m`, `m` even, and there is one mark. In the row `r` the residue `b`
has the offset `(b - r).val`. The row is one cycle made of two strands outside, the same in all
rows, and two paths inside (`m + 1 = w + 2 h`, `h` even):

* from the offset `w` the row runs up the offsets `w, w + 2, …, w + 2h`, and `w + 2h` is the
  offset `1`; from the offset `0`, that is `w + 2h - 1`, it runs down the offsets
  `w + 2h - 1, w + 2h - 3, …, w + 1, w - 1`. The steps are `U i : w + 2i → w + 2i + 2` and
  `D i : w + 2i + 1 → w + 2i - 1` (`i < h`), and `U i` is paired with `D (i + 1)` for even `i`
  and with `D (i - 1)` for odd `i`;
* inside, the row runs from the offset `w - 1` to the offset `w` and from the offset `1` to the
  offset `0`, through all the offsets `0, …, w` and the mark. This part may be different in every
  row and is given by functions `nx`, `dl` on codes, as in `Tab.lean` (the mark has the code
  `w + 1`). In the table the outside strands count as single steps: `nx r w = 1`, and
  `dl r (w - 1) = w - 1` leads from the offset `w - 1` to the offset `0`.

`IntE` collects what the inside has to satisfy. `endSys_acyc`, `endSys_mcyc`, `endSys_quad`: then
the system `endSys` has one cycle in every row and around every symbol, and all its faces are
quadrangles except those of the listed corners.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace WhiteGenus

open Function

section defs

variable {m : ℕ}

/-- The table system with two strands. -/
def endSys (w : ℕ) (nx : ZMod m → ℕ → ℕ) (dl : ZMod m → ℕ → ℤ) :
    Sys (ZMod m) (ZMod m ⊕ Fin 1) where
  a r v := match v with
    | .inl b =>
      if (b - r).val = 0 ∨ (w < (b - r).val ∧ ((b - r).val - w) % 2 = 1) then .inl (b - 2)
      else if w ≤ (b - r).val then .inl (b + 2)
      else tDec 1 w r (nx r (b - r).val)
    | .inr _ => tDec 1 w r (nx r (w + 1))
  mate r v := match v with
    | .inl b =>
      if (b - r).val = 1 then r + 3
      else if (b - r).val ≤ w ∧ (b - r).val ≠ w - 1 then r + ((dl r (b - r).val : ℤ) : ZMod m)
      else if ((b - r).val + 1 - w) % 4 = 0 then r - 3
      else if ((b - r).val + 1 - w) % 4 = 3 then r - 1
      else if ((b - r).val + 1 - w) % 4 = 2 then r + 1
      else r + 3
    | .inr _ => r + ((dl r (w + 1) : ℤ) : ZMod m)

/-- What the inside has to satisfy. `exc r x`: the corner at the code `x` of the row `r` is not
on a quadrangle. -/
structure IntE (w : ℕ) (nx : ZMod m → ℕ → ℕ) (dl : ZMod m → ℕ → ℤ)
    (exc : ZMod m → ℕ → Prop) : Prop where
  nx_lt : ∀ r x, x < w + 2 → x ≠ 0 → nx r x < w + 2
  nx_w : ∀ r, nx r w = 1
  row : ∀ r x, x < w + 2 →
    ∃ i : ℕ, (nx r)^[i] (w - 1) = x ∧ ∀ j, j < i → (nx r)^[j] (w - 1) ≠ 0
  dl_w : ∀ r, dl r (w - 1) = ((w - 1 : ℕ) : ℤ)
  col_le : ∀ (b : ZMod m) (o : ℕ), o ≤ w → o ≠ 1 →
    0 ≤ (o : ℤ) - dl (b - (o : ℕ)) o ∧ (o : ℤ) - dl (b - (o : ℕ)) o ≤ w
  col : ∀ (b : ZMod m) (o : ℕ), o ≤ w →
    ∃ i : ℕ, (tCs w dl b)^[i] w = o ∧ ∀ j, j < i → (tCs w dl b)^[j] w ≠ 1
  mrk : ∀ r t : ZMod m, ∃ i : ℕ,
    (fun x => x + ((dl x (w + 1) : ℤ) : ZMod m))^[i] r = t
  quad : ∀ r x, x < w + 2 → x ≠ w - 1 → x ≠ 1 → ¬ exc r x →
    ∃ x' u' u : ℕ, (x' < w + 2 ∧ x' ≠ w ∧ x' ≠ 0) ∧ (u < w + 2 ∧ u ≠ w ∧ u ≠ 0) ∧
      (u' < w + 2 ∧ u' ≠ w - 1 ∧ u' ≠ 1) ∧
      ((x ≤ w ∧ x' ≤ w ∧ (x : ℤ) = x' + dl r x) ∨ (w < x ∧ x' = x)) ∧
      nx (r + ((dl r x : ℤ) : ZMod m)) x' = u' ∧
      ((u ≤ w ∧ u' ≤ w ∧ (u : ℤ) = u' + dl r x) ∨ (w < u' ∧ u = u')) ∧
      nx r u = x ∧ dl (r + ((dl r x : ℤ) : ZMod m)) u' = - dl r x

end defs

section

variable {m w h : ℕ} [NeZero m]
  {nx : ZMod m → ℕ → ℕ} {dl : ZMod m → ℕ → ℤ} {exc : ZMod m → ℕ → Prop}

theorem e_dec {n : ℕ} (r : ZMod m) {x : ℕ} (hx : x ≤ w) :
    tDec n w r x = .inl (r + ((x : ℕ) : ZMod m)) := ite_eq_left hx

theorem e_mk (r : ZMod m) : tDec 1 w r (w + 1) = .inr 0 := by
  have h2 : tDec 1 w r (w + 1) = tMk m 1 (w + 1 - (w + 1)) := ite_eq_right (by omega)
  rw [h2, t_mk_lt (by omega)]; congr 1; exact Subsingleton.elim _ _

variable (hm : m + 1 = w + 2 * h) (hw : 3 ≤ w) (hh : 2 ≤ h) (h2 : h % 2 = 0)
include hm hw hh h2

local notation "S" => endSys w nx dl

theorem eA_int (r : ZMod m) {x : ℕ} (hx : x < w + 2) (h0 : x ≠ 0) (hxw : x ≠ w) :
    (S).a r (tDec 1 w r x) = tDec 1 w r (nx r x) := by
  by_cases h1 : x ≤ w
  · rw [e_dec r h1]
    show (if (r + ((x : ℕ) : ZMod m) - r).val = 0 ∨ (w < (r + ((x : ℕ) : ZMod m) - r).val ∧
      ((r + ((x : ℕ) : ZMod m) - r).val - w) % 2 = 1) then _ else _) = _
    rw [t_val (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · obtain rfl : x = w + 1 := by omega
    rw [e_mk]; rfl

theorem eA_U (r : ZMod m) {i : ℕ} (hi : i < h) :
    (S).a r (.inl (r + ((w + 2 * i : ℕ) : ZMod m))) =
      .inl (r + ((w + 2 * i + 2 : ℕ) : ZMod m)) := by
  show (if (r + ((w + 2 * i : ℕ) : ZMod m) - r).val = 0 ∨
    (w < (r + ((w + 2 * i : ℕ) : ZMod m) - r).val ∧
      ((r + ((w + 2 * i : ℕ) : ZMod m) - r).val - w) % 2 = 1) then _ else _) = _
  rw [t_val (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1; push_cast; ring

theorem eA_D (r : ZMod m) {i : ℕ} (hi : i < h) :
    (S).a r (.inl (r + ((w + 2 * i + 1 : ℕ) : ZMod m))) =
      .inl (r + ((w + 2 * i - 1 : ℕ) : ZMod m)) := by
  have hc : r + ((w + 2 * i + 1 : ℕ) : ZMod m) - 2 = r + ((w + 2 * i - 1 : ℕ) : ZMod m) := by
    rw [show w + 2 * i + 1 = (w + 2 * i - 1) + 2 by omega]; push_cast; ring
  rw [← hc]
  show (if (r + ((w + 2 * i + 1 : ℕ) : ZMod m) - r).val = 0 ∨
    (w < (r + ((w + 2 * i + 1 : ℕ) : ZMod m) - r).val ∧
      ((r + ((w + 2 * i + 1 : ℕ) : ZMod m) - r).val - w) % 2 = 1) then _ else _) = _
  refine ite_eq_left ?_
  rcases Nat.lt_or_ge (w + 2 * i + 1) m with h3 | h3
  · right; rw [t_val h3]; omega
  · left
    rw [show w + 2 * i + 1 = m by omega, ZMod.natCast_self]
    simp

theorem eM_int (r : ZMod m) {x : ℕ} (hx : x < w + 2) (h1 : x ≠ 1) (hxw : x ≠ w - 1) :
    (S).mate r (tDec 1 w r x) = r + ((dl r x : ℤ) : ZMod m) := by
  by_cases h3 : x ≤ w
  · rw [e_dec r h3]
    show (if (r + ((x : ℕ) : ZMod m) - r).val = 1 then _ else if
      (r + ((x : ℕ) : ZMod m) - r).val ≤ w ∧ (r + ((x : ℕ) : ZMod m) - r).val ≠ w - 1
      then _ else _) = _
    rw [t_val (by omega), ite_eq_right h1, ite_eq_left ⟨h3, hxw⟩]
  · obtain rfl : x = w + 1 := by omega
    rw [e_mk]; rfl

/-- The link at a residue outside. -/
theorem eM_ext (r : ZMod m) {o : ℕ} (ho : o < m) (ho1 : o ≠ 1) (ho2 : o = w - 1 ∨ w < o) :
    (S).mate r (.inl (r + (o : ℕ))) = if (o + 1 - w) % 4 = 0 then r - 3
      else if (o + 1 - w) % 4 = 3 then r - 1 else if (o + 1 - w) % 4 = 2 then r + 1
      else r + 3 := by
  show (if (r + ((o : ℕ) : ZMod m) - r).val = 1 then _ else if
      (r + ((o : ℕ) : ZMod m) - r).val ≤ w ∧ (r + ((o : ℕ) : ZMod m) - r).val ≠ w - 1
      then _ else _) = _
  rw [t_val ho, ite_eq_right ho1, ite_eq_right (by omega)]

theorem eM_D0 (r : ZMod m) {g : ℕ} (hg : 2 * g < h) :
    (S).mate r (.inl (r + ((w + 4 * g - 1 : ℕ) : ZMod m))) = r - 3 := by
  rw [eM_ext hm hw hh h2 r (by omega) (by omega) (by omega), ite_eq_left (by omega)]

theorem eM_U0 (r : ZMod m) {g : ℕ} (hg : 2 * g < h) :
    (S).mate r (.inl (r + ((w + 4 * g + 2 : ℕ) : ZMod m))) = r - 1 := by
  rw [eM_ext hm hw hh h2 r (by omega) (by omega) (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

theorem eM_D1 (r : ZMod m) {g : ℕ} (hg : 2 * g + 1 < h) :
    (S).mate r (.inl (r + ((w + 4 * g + 1 : ℕ) : ZMod m))) = r + 1 := by
  rw [eM_ext hm hw hh h2 r (by omega) (by omega) (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]

theorem eM_U1 (r : ZMod m) {g : ℕ} (hg : 2 * g + 1 < h) :
    (S).mate r (.inl (r + ((w + 4 * g + 4 : ℕ) : ZMod m))) = r + 3 := by
  rcases Nat.lt_or_ge (w + 4 * g + 4) m with h3 | h3
  · rw [eM_ext hm hw hh h2 r h3 (by omega) (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · have h4 : r + ((w + 4 * g + 4 : ℕ) : ZMod m) = r + ((1 : ℕ) : ZMod m) := by
      rw [show w + 4 * g + 4 = m + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [h4]
    show (if (r + ((1 : ℕ) : ZMod m) - r).val = 1 then _ else _) = _
    rw [t_val (by omega), ite_eq_left rfl]

/-- The offset `1` at the end of the way up. -/
theorem e_one (r : ZMod m) : r + ((w + 2 * h : ℕ) : ZMod m) = r + ((1 : ℕ) : ZMod m) := by
  rw [← hm, Nat.cast_add, ZMod.natCast_self, zero_add]

/-- The offset `0` at the start of the way down. -/
theorem e_zero (r : ZMod m) : r + ((w + 2 * h - 1 : ℕ) : ZMod m) = r + ((0 : ℕ) : ZMod m) := by
  rw [← hm, Nat.add_sub_cancel, ZMod.natCast_self, Nat.cast_zero]

/-- Every symbol, sorted by its place in the row `r`. -/
theorem e_cases (r : ZMod m) (v : ZMod m ⊕ Fin 1) :
    (∃ x, x < w + 2 ∧ v = tDec 1 w r x) ∨
    (∃ i, i < h ∧ v = .inl (r + ((w + 2 * i + 2 : ℕ) : ZMod m))) ∨
    (∃ i, i < h ∧ v = .inl (r + ((w + 2 * i - 1 : ℕ) : ZMod m))) := by
  rcases v with b | c
  · have hb := ZMod.val_lt (b - r)
    have hb2 := t_res b r
    generalize (b - r).val = o at *
    subst hb2
    by_cases h1 : o ≤ w
    · left; exact ⟨o, by omega, (e_dec r h1).symm⟩
    · right
      rcases Nat.even_or_odd' (o - w) with ⟨i, hi | hi⟩
      · left; exact ⟨i - 1, by omega, by rw [show w + 2 * (i - 1) + 2 = o by omega]⟩
      · right; exact ⟨i + 1, by omega, by rw [show w + 2 * (i + 1) - 1 = o by omega]⟩
  · left; refine ⟨w + 1, by omega, ?_⟩
    rw [e_mk]; congr 1; exact Subsingleton.elim _ _

/-- Every row is one cycle. -/
theorem endSys_acyc (I : IntE w nx dl exc) (r : ZMod m) (u v : ZMod m ⊕ Fin 1) :
    ∃ i : ℕ, ((S).a r)^[i] u = v := by
  have hU : ∀ i, i ≤ h → Rch ((S).a r) (tDec 1 w r w)
      (.inl (r + ((w + 2 * i : ℕ) : ZMod m))) := by
    intro i
    induction i with
    | zero => intro _; rw [e_dec r le_rfl]; exact Rch.refl _
    | succ i ih => intro hi; exact (ih (by omega)).step (eA_U hm hw hh h2 r (by omega))
  have hin : ∀ i : ℕ, (∀ j, j < i → (nx r)^[j] (w - 1) ≠ 0) →
      (nx r)^[i] (w - 1) < w + 2 ∧
      Rch ((S).a r) (tDec 1 w r (w - 1)) (tDec 1 w r ((nx r)^[i] (w - 1))) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨by show w - 1 < _; omega, Rch.refl _⟩
    | succ i ih =>
      intro hj
      obtain ⟨h1, h3⟩ := ih (fun j h => hj j (by omega))
      have h4 := hj i (by omega)
      rw [iterate_succ_apply']
      refine ⟨I.nx_lt _ _ h1 h4, ?_⟩
      by_cases h5 : (nx r)^[i] (w - 1) = w
      · rw [h5] at h3 ⊢
        rw [I.nx_w, e_dec r (by omega : 1 ≤ w), ← e_one hm hw hh h2 r]
        exact h3.trans (hU h le_rfl)
      · exact h3.step (eA_int hm hw hh h2 r h1 h4 h5)
  have hinx : ∀ x, x < w + 2 → Rch ((S).a r) (tDec 1 w r (w - 1)) (tDec 1 w r x) := by
    intro x hx
    obtain ⟨i, hi, hj⟩ := I.row r x hx
    have := (hin i hj).2
    rwa [hi] at this
  have hD : ∀ j, j ≤ h → Rch ((S).a r) (tDec 1 w r (w - 1))
      (.inl (r + ((w + 2 * (h - j) - 1 : ℕ) : ZMod m))) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero, e_zero hm hw hh h2 r, ← e_dec (n := 1) (w := w) r (Nat.zero_le _)]
      exact hinx 0 (by omega)
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [show w + 2 * (h - j) - 1 = w + 2 * (h - (j + 1)) + 1 by omega] at h1
      exact h1.step (eA_D hm hw hh h2 r (by omega))
  refine Rch.cyc (x₀ := tDec 1 w r (w - 1)) (fun v => ?_) ?_ u v
  · rcases e_cases hm hw hh h2 r v with ⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact hinx x hx
    · exact (hinx w (by omega)).trans (hU (i + 1) (by omega))
    · have := hD (h - i) (by omega)
      rwa [show h - (h - i) = i by omega] at this
  · refine ⟨_, (eA_D hm hw hh h2 r (i := 0) (by omega)).trans ?_⟩
    rw [e_dec r (by omega)]; rfl

/-- The link at a residue in terms of offsets, inside. -/
theorem eM_col_int (I : IntE w nx dl exc) (b : ZMod m) {o : ℕ} (ho : o ≤ w) (ho1 : o ≠ 1)
    (ho2 : o ≠ w - 1) :
    (S).mate (b - (o : ℕ)) (.inl b) = b - ((tCs w dl b o : ℕ) : ZMod m) := by
  have h1 := eM_int (nx := nx) (dl := dl) hm hw hh h2 (b - (o : ℕ)) (x := o) (by omega) ho1 ho2
  rw [e_dec _ ho, sub_add_cancel] at h1
  obtain ⟨h3, h4⟩ := I.col_le b o ho ho1
  rw [h1]
  have h5 : ((tCs w dl b o : ℕ) : ℤ) = (o : ℤ) - dl (b - (o : ℕ)) o := Int.toNat_of_nonneg h3
  have h6 : ((tCs w dl b o : ℕ) : ZMod m) =
      (o : ℕ) - ((dl (b - (o : ℕ)) o : ℤ) : ZMod m) := by
    have := congrArg (Int.cast : ℤ → ZMod m) h5
    push_cast at this
    exact this
  rw [h6]; ring

/-- The rows around every residue are one cycle. -/
theorem endSys_mcyc_inl (I : IntE w nx dl exc) (b : ZMod m) (r t : ZMod m) :
    ∃ i : ℕ, (fun x => (S).mate x (.inl b))^[i] r = t := by
  set F := fun x => (S).mate x (.inl b) with hF
  have hstep : ∀ (o o' : ℕ) (d : ZMod m),
      (∀ r : ZMod m, (S).mate r (.inl (r + ((o : ℕ) : ZMod m))) = r + d) →
      ((o : ℕ) : ZMod m) = ((o' : ℕ) : ZMod m) + d → F (b - (o : ℕ)) = b - ((o' : ℕ) : ZMod m) := by
    intro o o' d h1 h3
    have h4 := h1 (b - (o : ℕ))
    rw [sub_add_cancel] at h4
    show (S).mate (b - (o : ℕ)) (.inl b) = _
    rw [h4, h3]; ring
  have a1 : ∀ g, 2 * g < h → F (b - ((w + 4 * g - 1 : ℕ) : ZMod m)) =
      b - ((w + 4 * g + 2 : ℕ) : ZMod m) := by
    intro g hg
    refine hstep _ _ (-3) (fun r => by rw [eM_D0 hm hw hh h2 r hg]; ring) ?_
    rw [show w + 4 * g + 2 = (w + 4 * g - 1) + 3 by omega]; push_cast; ring
  have a2 : ∀ g, 2 * g < h → F (b - ((w + 4 * g + 2 : ℕ) : ZMod m)) =
      b - ((w + 4 * (g + 1) - 1 : ℕ) : ZMod m) := by
    intro g hg
    refine hstep _ _ (-1) (fun r => by rw [eM_U0 hm hw hh h2 r hg]; ring) ?_
    rw [show w + 4 * (g + 1) - 1 = (w + 4 * g + 2) + 1 by omega]; push_cast; ring
  have a3 : ∀ g, 2 * g + 1 < h → F (b - ((w + 4 * (g + 1) : ℕ) : ZMod m)) =
      b - ((w + 4 * g + 1 : ℕ) : ZMod m) := by
    intro g hg
    refine hstep _ _ 3 (fun r => by
      rw [show w + 4 * (g + 1) = w + 4 * g + 4 by ring]; exact eM_U1 hm hw hh h2 r hg) ?_
    push_cast; ring
  have a4 : ∀ g, 2 * g + 1 < h → F (b - ((w + 4 * g + 1 : ℕ) : ZMod m)) =
      b - ((w + 4 * g : ℕ) : ZMod m) := by
    intro g hg
    refine hstep _ _ 1 (fun r => eM_D1 hm hw hh h2 r hg) ?_
    push_cast; ring
  obtain ⟨f, hf⟩ : ∃ f, h = 2 * f := ⟨h / 2, by omega⟩
  have hA : ∀ g, g ≤ f → Rch F (b - ((w - 1 : ℕ) : ZMod m))
      (b - ((w + 4 * g - 1 : ℕ) : ZMod m)) := by
    intro g
    induction g with
    | zero => intro _; exact Rch.refl _
    | succ g ih =>
      intro hg
      exact ((ih (by omega)).step (a1 g (by omega))).step (a2 g (by omega))
  have h0 : b - ((w + 4 * f - 1 : ℕ) : ZMod m) = b - ((0 : ℕ) : ZMod m) := by
    rw [show w + 4 * f - 1 = m by omega, ZMod.natCast_self, Nat.cast_zero]
  have h1 : b - ((w + 4 * f : ℕ) : ZMod m) = b - ((1 : ℕ) : ZMod m) := by
    rw [show w + 4 * f = m + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add]
  -- the inside, from the offset `w` to the offset `1`
  have hin : ∀ i : ℕ, (∀ j, j < i → (tCs w dl b)^[j] w ≠ 1) →
      (tCs w dl b)^[i] w ≤ w ∧
      Rch F (b - ((w : ℕ) : ZMod m)) (b - (((tCs w dl b)^[i] w : ℕ) : ZMod m)) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨le_rfl, Rch.refl _⟩
    | succ i ih =>
      intro hj
      obtain ⟨h3, h4⟩ := ih (fun j h => hj j (by omega))
      have h5 := hj i (by omega)
      rw [iterate_succ_apply']
      have h6 := I.col_le b _ h3 h5
      refine ⟨by unfold tCs at h6 ⊢; omega, ?_⟩
      by_cases h7 : (tCs w dl b)^[i] w = w - 1
      · rw [h7] at h4 ⊢
        have h8 : tCs w dl b (w - 1) = 0 := by unfold tCs; rw [I.dl_w]; omega
        rw [h8, ← h0]; exact h4.trans (hA f le_rfl)
      · exact h4.step (eM_col_int hm hw hh h2 I b h3 h5 h7)
  have hinx : ∀ o, o ≤ w → Rch F (b - ((w : ℕ) : ZMod m)) (b - ((o : ℕ) : ZMod m)) := by
    intro o ho
    obtain ⟨i, hi, hj⟩ := I.col b o ho
    have := (hin i hj).2
    rwa [hi] at this
  have hB : ∀ g, g ≤ f → Rch F (b - ((w : ℕ) : ZMod m))
      (b - ((w + 4 * (f - g) : ℕ) : ZMod m)) := by
    intro g
    induction g with
    | zero => intro _; rw [Nat.sub_zero, h1]; exact hinx 1 (by omega)
    | succ g ih =>
      intro hg
      have h3 := ih (by omega)
      rw [show f - g = f - (g + 1) + 1 by omega] at h3
      exact (h3.step (a3 _ (by omega))).step (a4 _ (by omega))
  have hall : ∀ o, o < m → Rch F (b - ((w : ℕ) : ZMod m)) (b - ((o : ℕ) : ZMod m)) := by
    intro o ho
    by_cases h3 : o ≤ w
    · exact hinx o h3
    · have hA' := fun g hg => (hinx (w - 1) (by omega)).trans (hA g hg)
      have h4 : o - w = 4 * ((o - w) / 4) + (o - w) % 4 := by omega
      have h5 : (o - w) % 4 < 4 := Nat.mod_lt _ (by norm_num)
      generalize (o - w) / 4 = g at *
      generalize (o - w) % 4 = c at *
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
      · have := hB (f - g) (by omega)
        rwa [show w + 4 * (f - (f - g)) = o by omega] at this
      · have h6 := hB (f - (g + 1)) (by omega)
        rw [show f - (f - (g + 1)) = g + 1 by omega] at h6
        have := h6.step (a3 g (by omega))
        rwa [show w + 4 * g + 1 = o by omega] at this
      · have := (hA' g (by omega)).step (a1 g (by omega))
        rwa [show w + 4 * g + 2 = o by omega] at this
      · have := hA' (g + 1) (by omega)
        rwa [show w + 4 * (g + 1) - 1 = o by omega] at this
  refine Rch.cyc (x₀ := b - ((w : ℕ) : ZMod m)) (fun v => ?_) ⟨_, a4 0 (by omega)⟩ r t
  have := hall (b - v).val (ZMod.val_lt _)
  rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at this

theorem endSys_mcyc (I : IntE w nx dl exc) (v : ZMod m ⊕ Fin 1) (r t : ZMod m) :
    ∃ i : ℕ, (fun x => (S).mate x v)^[i] r = t := by
  rcases v with b | c
  · exact endSys_mcyc_inl hm hw hh h2 I b r t
  · exact I.mrk r t

theorem endSys_quad_int (I : IntE w nx dl exc) (r : ZMod m) {x : ℕ} (hx : x < w + 2)
    (hx1 : x ≠ 1) (hx2 : x ≠ w - 1) (he : ¬ exc r x) : (S).Q r (tDec 1 w r x) := by
  obtain ⟨x', u', u, ⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, ⟨b7, b8, b9⟩, h7, h8, h9, h10, h11⟩ :=
    I.quad r x hx hx2 hx1 he
  have hx' : tDec 1 w r x = tDec 1 w (r + ((dl r x : ℤ) : ZMod m)) x' := by
    apply t_dec_eq
    rcases h7 with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h'.symm⟩
  have hu' : tDec 1 w r u = tDec 1 w (r + ((dl r x : ℤ) : ZMod m)) u' := t_dec_eq r h9
  refine Sys.Q.mk' (eM_int hm hw hh h2 r hx hx1 hx2) (u := tDec 1 w r u) ?_ ?_ ?_
  · rw [hx', eA_int hm hw hh h2 _ b1 b3 b2, h8, hu']
  · rw [hu', eM_int hm hw hh h2 _ b7 b9 b8, h11]; push_cast; ring
  · rw [eA_int hm hw hh h2 r b4 b6 b5, h10]

theorem endSys_quad_D (r : ZMod m) {i : ℕ} (hi : i < h) :
    (S).Q r (.inl (r + ((w + 2 * i - 1 : ℕ) : ZMod m))) := by
  rcases Nat.even_or_odd' i with ⟨g, rfl | rfl⟩
  · have M1 := eM_D0 (nx := nx) (dl := dl) hm hw hh h2 r hi
    rw [show w + 2 * (2 * g) - 1 = w + 4 * g - 1 by omega]
    have hc : ((w + 4 * g - 1 : ℕ) : ZMod m) = (w : ZMod m) + 4 * g - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine Sys.Q.mk' M1 (u := .inl (r - 3 + ((w + 4 * g + 4 : ℕ) : ZMod m))) ?_ ?_ ?_
    · have := eA_U (nx := nx) (dl := dl) hm hw hh h2 (r - 3) (i := 2 * g + 1) (by omega)
      rw [show w + 2 * (2 * g + 1) + 2 = w + 4 * g + 4 by ring] at this
      rw [← this]; congr 2; rw [hc]; push_cast; ring
    · rw [eM_U1 hm hw hh h2 _ (by omega)]; ring
    · have := eA_D (nx := nx) (dl := dl) hm hw hh h2 r (i := 2 * g) (by omega)
      rw [show w + 2 * (2 * g) - 1 = w + 4 * g - 1 by omega] at this
      rw [← this]; congr 2; push_cast; ring
  · have M1 := eM_D1 (nx := nx) (dl := dl) hm hw hh h2 r hi
    rw [show w + 2 * (2 * g + 1) - 1 = w + 4 * g + 1 by omega]
    refine Sys.Q.mk' M1 (u := .inl (r + 1 + ((w + 4 * g + 2 : ℕ) : ZMod m))) ?_ ?_ ?_
    · have := eA_U (nx := nx) (dl := dl) hm hw hh h2 (r + 1) (i := 2 * g) (by omega)
      rw [show w + 2 * (2 * g) + 2 = w + 4 * g + 2 by ring] at this
      rw [← this]; congr 2; push_cast; ring
    · rw [eM_U0 hm hw hh h2 _ (by omega)]; ring
    · have := eA_D (nx := nx) (dl := dl) hm hw hh h2 r (i := 2 * g + 1) (by omega)
      rw [show w + 2 * (2 * g + 1) - 1 = w + 4 * g + 1 by omega] at this
      rw [← this]; congr 2; push_cast; ring

theorem endSys_quad_U (r : ZMod m) {i : ℕ} (hi : i < h) :
    (S).Q r (.inl (r + ((w + 2 * i + 2 : ℕ) : ZMod m))) := by
  rcases Nat.even_or_odd' i with ⟨g, rfl | rfl⟩
  · have M1 := eM_U0 (nx := nx) (dl := dl) hm hw hh h2 r hi
    rw [show w + 2 * (2 * g) + 2 = w + 4 * g + 2 by ring]
    refine Sys.Q.mk' M1 (u := .inl (r - 1 + ((w + 4 * g + 1 : ℕ) : ZMod m))) ?_ ?_ ?_
    · have := eA_D (nx := nx) (dl := dl) hm hw hh h2 (r - 1) (i := 2 * g + 1) (by omega)
      rw [show w + 2 * (2 * g + 1) - 1 = w + 4 * g + 1 by omega] at this
      rw [← this]; congr 2; push_cast; ring
    · rw [eM_D1 hm hw hh h2 _ (by omega)]; ring
    · have := eA_U (nx := nx) (dl := dl) hm hw hh h2 r (i := 2 * g) (by omega)
      rw [show w + 2 * (2 * g) + 2 = w + 4 * g + 2 by ring] at this
      rw [← this]; congr 2; push_cast; ring
  · have M1 := eM_U1 (nx := nx) (dl := dl) hm hw hh h2 r hi
    rw [show w + 2 * (2 * g + 1) + 2 = w + 4 * g + 4 by ring]
    have hc : ((w + 4 * g - 1 : ℕ) : ZMod m) = (w : ZMod m) + 4 * g - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine Sys.Q.mk' M1 (u := .inl (r + 3 + ((w + 4 * g - 1 : ℕ) : ZMod m))) ?_ ?_ ?_
    · have := eA_D (nx := nx) (dl := dl) hm hw hh h2 (r + 3) (i := 2 * g) (by omega)
      rw [show w + 2 * (2 * g) - 1 = w + 4 * g - 1 by omega] at this
      rw [← this]; congr 2; push_cast; ring
    · rw [eM_D0 hm hw hh h2 _ (by omega)]; ring
    · have := eA_U (nx := nx) (dl := dl) hm hw hh h2 r (i := 2 * g + 1) (by omega)
      rw [show w + 2 * (2 * g + 1) + 2 = w + 4 * g + 4 by ring] at this
      rw [← this]; congr 2; rw [hc]; push_cast; ring

/-- All faces are quadrangles, except at the listed corners of the inside. -/
theorem endSys_quad (I : IntE w nx dl exc) (r : ZMod m) (v : ZMod m ⊕ Fin 1)
    (hv : ∀ x, x < w + 2 → x ≠ w - 1 → x ≠ 1 → v = tDec 1 w r x → ¬ exc r x) : (S).Q r v := by
  rcases e_cases hm hw hh h2 r v with ⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · by_cases hx2 : x = w - 1
    · have := endSys_quad_D (nx := nx) (dl := dl) hm hw hh h2 r (i := 0) (by omega)
      rw [e_dec r (by omega), hx2]; exact this
    · by_cases hx1 : x = 1
      · have := endSys_quad_U (nx := nx) (dl := dl) hm hw hh h2 r (i := h - 1) (by omega)
        rw [show w + 2 * (h - 1) + 2 = w + 2 * h by omega, e_one hm hw hh h2] at this
        rw [e_dec r (by omega), hx1]; exact this
      · exact endSys_quad_int hm hw hh h2 I r hx hx1 hx2 (hv x hx hx2 hx1 rfl)
  · exact endSys_quad_U hm hw hh h2 r hi
  · exact endSys_quad_D hm hw hh h2 r hi

/-- A residue is followed by the mark in some row, if this is so in the table. -/
theorem endSys_dia (b : ZMod m) (c : Fin 1)
    (hD : ∃ o : ℕ, o < w ∧ o ≠ 0 ∧ nx (b - (o : ℕ)) o = w + 1) :
    ∃ r, (S).a r (.inl b) = .inr c := by
  obtain ⟨o, ho, ho0, h3⟩ := hD
  refine ⟨b - (o : ℕ), ?_⟩
  have h4 := eA_int (nx := nx) (dl := dl) hm hw hh h2 (b - (o : ℕ)) (x := o) (by omega) ho0
    (by omega)
  rw [e_dec _ (by omega : o ≤ w), sub_add_cancel, h3, e_mk] at h4
  rw [h4]; congr 1; exact Subsingleton.elim _ _

end

end WhiteGenus
