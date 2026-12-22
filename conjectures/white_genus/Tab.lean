import Mathlib.Data.ZMod.Basic
import conjectures.white_genus.RowOp

/-!
# Table systems: a translated outside and an inside read from a table

Rows and residues are `ZMod m`, `m` odd. In the row `r` the residue `b` has the *offset*
`(b - r).val`. The row is one cycle made of two parts:

* the **outside**, the same in all rows (translated): from the offset `w` the row runs up the
  offsets `w, w + 2, …, w + 2h`, then `w + 2h - 1, w + 2h - 3, …, w + 1` and back to `w - 1`
  (here `m = w + 1 + 2h`). The steps are `U i : w + 2i → w + 2i + 2` (`i < h`),
  `T : w + 2h → w + 2h - 1` and `D i : w + 2i + 1 → w + 2i - 1` (`i < h`). The steps `U i`,
  `D i` with `i < e` are bare (`e` is even), and `U i` is paired with `D (ptn i)`, where
  `ptn` swaps `2j` and `2j + 1`; all other steps carry one mark each, `2 (h - e) + 1` marks in
  all, with the numbers `k, k + 1, …`;
* the **inside**: from the offset `w - 1` through all the offsets `0, …, w` and the `k` marks
  `0, …, k - 1` to the offset `w`. It may be different in every row, and is given by two
  functions on *codes*: the code `x ≤ w` is the offset `x`, the code `w + 1 + c` is the mark
  `c`. `nx r x` is the code after `x` in the row `r`; `dl r x` is the shift of the row: around
  the symbol with the code `x` in the row `r`, the row `r` is followed by the row `r + dl r x`.

`IntData` collects what the inside has to satisfy (finitely many local conditions and one
condition on the marks). `tab_acyc`, `tab_mcyc`, `tab_quad`: then the system `tabSys` has one
cycle in every row and around every symbol, and all its faces are quadrangles except those of
the listed corners (`exc`). `tab_dia`: every residue is followed by every mark somewhere.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace WhiteGenus

open Function

/-- `y` is an iterate of `x`. -/
def Rch {α : Type} (f : α → α) (x y : α) : Prop := ∃ i : ℕ, f^[i] x = y

namespace Rch
variable {α : Type} {f : α → α} {x y z : α}
theorem refl (x : α) : Rch f x x := ⟨0, rfl⟩
theorem one (h : f x = y) : Rch f x y := ⟨1, h⟩
theorem trans (h1 : Rch f x y) (h2 : Rch f y z) : Rch f x z := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + i, by rw [iterate_add_apply, hi, hj]⟩
theorem step (h1 : Rch f x y) (h2 : f y = z) : Rch f x z := h1.trans (one h2)

/-- If everything is reached from `x₀`, and `x₀` is a value, then all is one cycle. -/
theorem cyc {x₀ : α} (h : ∀ v, Rch f x₀ v) (h0 : ∃ v, f v = x₀) : ∀ u v, ∃ i : ℕ, f^[i] u = v := by
  obtain ⟨v₀, hv₀⟩ := h0
  obtain ⟨N, hN⟩ := (h v₀).step hv₀
  have hN1 : ∃ N, 0 < N ∧ f^[N] x₀ = x₀ := by
    obtain ⟨i, hi⟩ := h v₀
    exact ⟨i + 1, Nat.succ_pos _, by rw [iterate_succ_apply', hi, hv₀]⟩
  obtain ⟨N, hN0, hN⟩ := hN1
  intro u v
  obtain ⟨i, rfl⟩ := h u
  have hback : Rch f (f^[i] x₀) x₀ := by
    refine ⟨N * i + N - i, ?_⟩
    have hle : i ≤ N * i := Nat.le_mul_of_pos_left i hN0
    rw [← iterate_add_apply, show N * i + N - i + i = N * (i + 1) by
      rw [Nat.sub_add_cancel (by omega)]; ring, iterate_mul]
    exact iterate_fixed hN _
  exact hback.trans (h v)
end Rch

/-- The quadrangle rule for a corner. -/
def Sys.Q {ρ σ : Type} (S : Sys ρ σ) (r : ρ) (v : σ) : Prop :=
  S.mate (S.mate r v) (S.a (S.mate r v) v) = r ∧ S.a r (S.a (S.mate r v) v) = v

theorem Sys.Q.mk' {ρ σ : Type} {S : Sys ρ σ} {r t : ρ} {v u : σ} (h1 : S.mate r v = t)
    (h2 : S.a t v = u) (h3 : S.mate t u = r) (h4 : S.a r u = v) : S.Q r v := by
  unfold Sys.Q; rw [h1, h2]; exact ⟨h3, h4⟩

/-- The partner of a bare step. -/
def ptn (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

theorem ptn_lt {e i : ℕ} (he : e % 2 = 0) (hi : i < e) : ptn i < e := by
  unfold ptn; split_ifs <;> omega

theorem ptn_ptn (i : ℕ) : ptn (ptn i) = i := by
  unfold ptn; split_ifs <;> omega

section defs

variable {m n : ℕ}

/-- The mark with the number `c`. -/
def tMk (m n c : ℕ) : ZMod m ⊕ Fin n := if h : c < n then .inr ⟨c, h⟩ else .inl 0

/-- The symbol with the code `x` in the row `r`. -/
def tDec (n w : ℕ) (r : ZMod m) (x : ℕ) : ZMod m ⊕ Fin n :=
  if x ≤ w then .inl (r + (x : ℕ)) else tMk m n (x - (w + 1))

/-- The offset at which the partner of an outside arrival at the offset `o` starts. -/
def tPsi (w h e o : ℕ) : ℕ :=
  if (o + 1 - w) % 2 = 0 then
    (if (o + 1 - w) / 2 = h then w + 2 * h
      else if (o + 1 - w) / 2 < e then w + 2 * ptn ((o + 1 - w) / 2)
      else w + 2 * ((o + 1 - w) / 2) + 1)
  else
    (if (o + 1 - w) / 2 - 1 < e then w + 2 * ptn ((o + 1 - w) / 2 - 1) + 1
      else w + 2 * ((o + 1 - w) / 2 - 1))

/-- The table system. -/
def tabSys (n w k h e : ℕ) (nx : ZMod m → ℕ → ℕ) (dl : ZMod m → ℕ → ℤ) :
    Sys (ZMod m) (ZMod m ⊕ Fin n) where
  a r v := match v with
    | .inl b =>
      if (b - r).val < w then tDec n w r (nx r (b - r).val)
      else if ((b - r).val - w) % 2 = 0 then
        (if ((b - r).val - w) / 2 = h then tMk m n (k + 2 * (h - e))
          else if ((b - r).val - w) / 2 < e then .inl (b + 2)
          else tMk m n (k + (((b - r).val - w) / 2 - e)))
      else
        (if ((b - r).val - w) / 2 < e then .inl (b - 2)
          else tMk m n (k + (h - e) + (((b - r).val - w) / 2 - e)))
    | .inr c =>
      if c.val < k then tDec n w r (nx r (w + 1 + c.val))
      else if c.val - k < h - e then .inl (r + ((w + 2 * (e + (c.val - k)) + 2 : ℕ) : ZMod m))
      else if c.val - k < 2 * (h - e) then
        .inl (r + ((w + 2 * (e + (c.val - k - (h - e))) - 1 : ℕ) : ZMod m))
      else .inl (r + ((w + 2 * h - 1 : ℕ) : ZMod m))
  mate r v := match v with
    | .inl b =>
      if (b - r).val ≤ w ∧ (b - r).val ≠ w - 1 then r + ((dl r (b - r).val : ℤ) : ZMod m)
      else b - ((tPsi w h e (b - r).val : ℕ) : ZMod m)
    | .inr c =>
      if c.val < k then r + ((dl r (w + 1 + c.val) : ℤ) : ZMod m)
      else if c.val - k < h - e then r - 2
      else if c.val - k < 2 * (h - e) then r + 2
      else r + 1

/-- The code of a residue after a change of the row by `d`. -/
def tCs (w : ℕ) (dl : ZMod m → ℕ → ℤ) (b : ZMod m) (o : ℕ) : ℕ :=
  ((o : ℤ) - dl (b - (o : ℕ)) o).toNat

/-- The quadrangle rule at the code `x` of the row `r`, in codes. -/
def tQuad (w k : ℕ) (nx : ZMod m → ℕ → ℕ) (dl : ZMod m → ℕ → ℤ) (r : ZMod m) (x : ℕ) : Prop :=
  ∃ x' u' u : ℕ, x' < w + 1 + k ∧ x' ≠ w ∧ u < w + 1 + k ∧ u ≠ w ∧ u' < w + 1 + k ∧ u' ≠ w - 1 ∧
    ((x ≤ w ∧ x' ≤ w ∧ (x : ℤ) = x' + dl r x) ∨ (w < x ∧ x' = x)) ∧
    nx (r + ((dl r x : ℤ) : ZMod m)) x' = u' ∧
    ((u ≤ w ∧ u' ≤ w ∧ (u : ℤ) = u' + dl r x) ∨ (w < u' ∧ u = u')) ∧
    nx r u = x ∧ dl (r + ((dl r x : ℤ) : ZMod m)) u' = - dl r x

/-- What the inside of a table system has to satisfy. `exc r x`: the corner at the code `x`
of the row `r` is not on a quadrangle. -/
structure IntData (w k : ℕ) (nx : ZMod m → ℕ → ℕ) (dl : ZMod m → ℕ → ℤ)
    (exc : ZMod m → ℕ → Prop) : Prop where
  nx_lt : ∀ r x, x < w + 1 + k → x ≠ w → nx r x < w + 1 + k
  row : ∀ r x, x < w + 1 + k →
    ∃ i : ℕ, (nx r)^[i] (w - 1) = x ∧ ∀ j, j < i → (nx r)^[j] (w - 1) ≠ w
  col_le : ∀ (b : ZMod m) (o : ℕ), o ≤ w → o ≠ w - 1 →
    0 ≤ (o : ℤ) - dl (b - (o : ℕ)) o ∧ (o : ℤ) - dl (b - (o : ℕ)) o ≤ w
  col : ∀ (b : ZMod m) (o : ℕ), o ≤ w →
    ∃ i : ℕ, (tCs w dl b)^[i] w = o ∧ ∀ j, j < i → (tCs w dl b)^[j] w ≠ w - 1
  mrk : ∀ c, c < k → ∀ r t : ZMod m, ∃ i : ℕ,
    (fun x => x + ((dl x (w + 1 + c) : ℤ) : ZMod m))^[i] r = t
  quad : ∀ r x, x < w + 1 + k → x ≠ w - 1 → ¬ exc r x → tQuad w k nx dl r x

end defs

section tab

variable {m n w k h e : ℕ} [NeZero m]
  {nx : ZMod m → ℕ → ℕ} {dl : ZMod m → ℕ → ℤ} {exc : ZMod m → ℕ → Prop}

theorem t_val {o : ℕ} (ho : o < m) (r : ZMod m) : (r + ((o : ℕ) : ZMod m) - r).val = o := by
  rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt ho]

theorem t_res (b r : ZMod m) : b = r + (((b - r).val : ℕ) : ZMod m) := by
  rw [ZMod.natCast_zmod_val]; ring

omit [NeZero m] in
theorem t_mk_lt {c : ℕ} (hc : c < n) : tMk m n c = .inr ⟨c, hc⟩ := dite_eq_left hc

variable (hm : m = w + 1 + 2 * h) (hn : n = k + 1 + 2 * (h - e)) (hw : 1 ≤ w) (heh : e ≤ h)

section
include hm hn hw heh

local notation "S" => tabSys n w k h e nx dl

theorem tA_int (r : ZMod m) {x : ℕ} (hx : x < w + 1 + k) (hxw : x ≠ w) :
    (S).a r (tDec n w r x) = tDec n w r (nx r x) := by
  by_cases h1 : x ≤ w
  · have h2 : tDec n w r x = .inl (r + (x : ℕ)) := ite_eq_left h1
    rw [h2]
    show (if (r + ((x : ℕ) : ZMod m) - r).val < w then _ else _) = _
    rw [t_val (by omega), ite_eq_left (by omega)]
  · have h2 : tDec n w r x = tMk m n (x - (w + 1)) := ite_eq_right h1
    have h3 : x - (w + 1) < n := by omega
    rw [h2, t_mk_lt h3]
    show (if x - (w + 1) < k then tDec n w r (nx r (w + 1 + (x - (w + 1)))) else _) = _
    rw [ite_eq_left (by omega), show w + 1 + (x - (w + 1)) = x by omega]

theorem tA_Ub (r : ZMod m) {i : ℕ} (hi : i < e) :
    (S).a r (.inl (r + ((w + 2 * i : ℕ) : ZMod m))) =
      .inl (r + ((w + 2 * i + 2 : ℕ) : ZMod m)) := by
  show (if (r + ((w + 2 * i : ℕ) : ZMod m) - r).val < w then _ else _) = _
  rw [t_val (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  congr 1; push_cast; ring

theorem tA_Um (r : ZMod m) {i : ℕ} (h1 : e ≤ i) (h2 : i < h) :
    (S).a r (.inl (r + ((w + 2 * i : ℕ) : ZMod m))) = tMk m n (k + (i - e)) := by
  show (if (r + ((w + 2 * i : ℕ) : ZMod m) - r).val < w then _ else _) = _
  rw [t_val (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  congr 1; omega

theorem tA_T (r : ZMod m) :
    (S).a r (.inl (r + ((w + 2 * h : ℕ) : ZMod m))) = tMk m n (k + 2 * (h - e)) := by
  show (if (r + ((w + 2 * h : ℕ) : ZMod m) - r).val < w then _ else _) = _
  rw [t_val (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

theorem tA_Db (r : ZMod m) {i : ℕ} (hi : i < e) :
    (S).a r (.inl (r + ((w + 2 * i + 1 : ℕ) : ZMod m))) =
      .inl (r + ((w + 2 * i - 1 : ℕ) : ZMod m)) := by
  show (if (r + ((w + 2 * i + 1 : ℕ) : ZMod m) - r).val < w then _ else _) = _
  rw [t_val (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  rw [show w + 2 * i + 1 = (w + 2 * i - 1) + 2 by omega]; push_cast; ring

theorem tA_Dm (r : ZMod m) {i : ℕ} (h1 : e ≤ i) (h2 : i < h) :
    (S).a r (.inl (r + ((w + 2 * i + 1 : ℕ) : ZMod m))) = tMk m n (k + (h - e) + (i - e)) := by
  show (if (r + ((w + 2 * i + 1 : ℕ) : ZMod m) - r).val < w then _ else _) = _
  rw [t_val (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1; omega

theorem tA_cU (r : ZMod m) {i : ℕ} (h1 : e ≤ i) (h2 : i < h) :
    (S).a r (tMk m n (k + (i - e))) = .inl (r + ((w + 2 * i + 2 : ℕ) : ZMod m)) := by
  rw [t_mk_lt (by omega)]
  show (if k + (i - e) < k then _ else if k + (i - e) - k < h - e then
    (.inl (r + ((w + 2 * (e + (k + (i - e) - k)) + 2 : ℕ) : ZMod m)) : ZMod m ⊕ Fin n) else _) = _
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show w + 2 * (e + (k + (i - e) - k)) + 2 = w + 2 * i + 2 by omega]

theorem tA_cD (r : ZMod m) {i : ℕ} (h1 : e ≤ i) (h2 : i < h) :
    (S).a r (tMk m n (k + (h - e) + (i - e))) = .inl (r + ((w + 2 * i - 1 : ℕ) : ZMod m)) := by
  rw [t_mk_lt (by omega)]
  show (if k + (h - e) + (i - e) < k then _ else if k + (h - e) + (i - e) - k < h - e then
    _ else if k + (h - e) + (i - e) - k < 2 * (h - e) then
    (.inl (r + ((w + 2 * (e + (k + (h - e) + (i - e) - k - (h - e))) - 1 : ℕ) : ZMod m)) :
      ZMod m ⊕ Fin n) else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show w + 2 * (e + (k + (h - e) + (i - e) - k - (h - e))) - 1 = w + 2 * i - 1 by omega]

theorem tA_cT (r : ZMod m) :
    (S).a r (tMk m n (k + 2 * (h - e))) = .inl (r + ((w + 2 * h - 1 : ℕ) : ZMod m)) := by
  rw [t_mk_lt (by omega)]
  show (if k + 2 * (h - e) < k then _ else if k + 2 * (h - e) - k < h - e then
    _ else if k + 2 * (h - e) - k < 2 * (h - e) then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem tM_int (r : ZMod m) {x : ℕ} (hx : x < w + 1 + k) (hxw : x ≠ w - 1) :
    (S).mate r (tDec n w r x) = r + ((dl r x : ℤ) : ZMod m) := by
  by_cases h1 : x ≤ w
  · have h2 : tDec n w r x = .inl (r + (x : ℕ)) := ite_eq_left h1
    rw [h2]
    show (if (r + ((x : ℕ) : ZMod m) - r).val ≤ w ∧ (r + ((x : ℕ) : ZMod m) - r).val ≠ w - 1
      then _ else _) = _
    rw [t_val (by omega), ite_eq_left ⟨h1, hxw⟩]
  · have h2 : tDec n w r x = tMk m n (x - (w + 1)) := ite_eq_right h1
    have h3 : x - (w + 1) < n := by omega
    rw [h2, t_mk_lt h3]
    show (if x - (w + 1) < k then r + ((dl r (w + 1 + (x - (w + 1))) : ℤ) : ZMod m) else _) = _
    rw [ite_eq_left (by omega), show w + 1 + (x - (w + 1)) = x by omega]

/-- The link at a residue, outside. -/
theorem tM_ext (r : ZMod m) {o : ℕ} (ho : o < m) (ho2 : o = w - 1 ∨ w < o) :
    (S).mate r (.inl (r + (o : ℕ))) = r + (o : ℕ) - ((tPsi w h e o : ℕ) : ZMod m) := by
  show (if (r + ((o : ℕ) : ZMod m) - r).val ≤ w ∧ (r + ((o : ℕ) : ZMod m) - r).val ≠ w - 1
      then _ else _) = _
  rw [t_val ho, ite_eq_right (by omega)]

omit hm hn in
theorem tPsi_Ub {i : ℕ} (hi : i < e) : tPsi w h e (w + 2 * i + 2) = w + 2 * ptn i + 1 := by
  unfold tPsi
  rw [ite_eq_right (by omega), show (w + 2 * i + 2 + 1 - w) / 2 - 1 = i by omega, ite_eq_left hi]

omit hm hn in
theorem tPsi_Um {i : ℕ} (h1 : e ≤ i) (h2 : i < h) : tPsi w h e (w + 2 * i + 2) = w + 2 * i := by
  unfold tPsi
  rw [ite_eq_right (by omega), show (w + 2 * i + 2 + 1 - w) / 2 - 1 = i by omega,
    ite_eq_right (by omega)]

omit hm hn in
theorem tPsi_T : tPsi w h e (w + 2 * h - 1) = w + 2 * h := by
  unfold tPsi
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

omit hm hn in
theorem tPsi_Db {i : ℕ} (hi : i < e) : tPsi w h e (w + 2 * i - 1) = w + 2 * ptn i := by
  unfold tPsi
  rw [ite_eq_left (by omega), show (w + 2 * i - 1 + 1 - w) / 2 = i by omega,
    ite_eq_right (by omega), ite_eq_left hi]

omit hm hn in
theorem tPsi_Dm {i : ℕ} (h1 : e ≤ i) (h2 : i < h) :
    tPsi w h e (w + 2 * i - 1) = w + 2 * i + 1 := by
  unfold tPsi
  rw [ite_eq_left (by omega), show (w + 2 * i - 1 + 1 - w) / 2 = i by omega,
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem tM_cU (r : ZMod m) {i : ℕ} (h1 : e ≤ i) (h2 : i < h) :
    (S).mate r (tMk m n (k + (i - e))) = r - 2 := by
  rw [t_mk_lt (by omega)]
  show (if k + (i - e) < k then _ else if k + (i - e) - k < h - e then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem tM_cD (r : ZMod m) {i : ℕ} (h1 : e ≤ i) (h2 : i < h) :
    (S).mate r (tMk m n (k + (h - e) + (i - e))) = r + 2 := by
  rw [t_mk_lt (by omega)]
  show (if k + (h - e) + (i - e) < k then _ else if k + (h - e) + (i - e) - k < h - e then _
    else if k + (h - e) + (i - e) - k < 2 * (h - e) then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem tM_cT (r : ZMod m) : (S).mate r (tMk m n (k + 2 * (h - e))) = r + 1 := by
  rw [t_mk_lt (by omega)]
  show (if k + 2 * (h - e) < k then _ else if k + 2 * (h - e) - k < h - e then _
    else if k + 2 * (h - e) - k < 2 * (h - e) then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Every symbol, sorted by its place in the row `r`. -/
theorem t_cases (r : ZMod m) (v : ZMod m ⊕ Fin n) :
    (∃ x, x < w + 1 + k ∧ v = tDec n w r x) ∨
    (∃ i, i < h ∧ v = .inl (r + ((w + 2 * i + 2 : ℕ) : ZMod m))) ∨
    (∃ i, 1 ≤ i ∧ i ≤ h ∧ v = .inl (r + ((w + 2 * i - 1 : ℕ) : ZMod m))) ∨
    (∃ i, e ≤ i ∧ i < h ∧ v = tMk m n (k + (i - e))) ∨
    (∃ i, e ≤ i ∧ i < h ∧ v = tMk m n (k + (h - e) + (i - e))) ∨
    v = tMk m n (k + 2 * (h - e)) := by
  rcases v with b | c
  · have hb := ZMod.val_lt (b - r)
    have hb2 := t_res b r
    generalize (b - r).val = o at *
    subst hb2
    by_cases h1 : o ≤ w
    · left; exact ⟨o, by omega, (ite_eq_left h1).symm⟩
    · right
      rcases Nat.even_or_odd' (o - w) with ⟨i, hi | hi⟩
      · left; exact ⟨i - 1, by omega, by rw [show w + 2 * (i - 1) + 2 = o by omega]⟩
      · right; left; exact ⟨i + 1, by omega, by omega, by
          rw [show w + 2 * (i + 1) - 1 = o by omega]⟩
  · obtain ⟨c, hc⟩ := c
    have e1 : ∀ c', c' = c → (Sum.inr ⟨c, hc⟩ : ZMod m ⊕ Fin n) = tMk m n c' := by
      rintro c' rfl; exact (t_mk_lt hc).symm
    by_cases h1 : c < k
    · left; refine ⟨w + 1 + c, by omega, ?_⟩
      have : tDec n w r (w + 1 + c) = tMk m n (w + 1 + c - (w + 1)) := ite_eq_right (by omega)
      rw [this]; exact e1 _ (by omega)
    · right; right; right
      by_cases h2 : c - k < h - e
      · left; exact ⟨e + (c - k), by omega, by omega, e1 _ (by omega)⟩
      · right
        by_cases h3 : c - k < 2 * (h - e)
        · left; exact ⟨e + (c - k - (h - e)), by omega, by omega, e1 _ (by omega)⟩
        · right; exact e1 _ (by omega)

/-- Every row is one cycle. -/
theorem tab_acyc (I : IntData w k nx dl exc) (r : ZMod m) (u v : ZMod m ⊕ Fin n) :
    ∃ i : ℕ, ((S).a r)^[i] u = v := by
  have hS : tDec n w r (w - 1) = .inl (r + ((w - 1 : ℕ) : ZMod m)) := ite_eq_left (by omega)
  have hE : tDec n w r w = .inl (r + ((w : ℕ) : ZMod m)) := ite_eq_left le_rfl
  have hU : ∀ i, i ≤ h → Rch ((S).a r) (tDec n w r w) (.inl (r + ((w + 2 * i : ℕ) : ZMod m))) := by
    intro i
    induction i with
    | zero => intro _; rw [hE]; exact Rch.refl _
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      by_cases he : i < e
      · exact h1.step (tA_Ub hm hn hw heh r he)
      · exact (h1.step (tA_Um hm hn hw heh r (by omega) (by omega))).step
          (tA_cU hm hn hw heh r (by omega) (by omega))
  have hT1 := (hU h le_rfl).step (tA_T hm hn hw heh r)
  have hT := hT1.step (tA_cT hm hn hw heh r)
  have hD : ∀ j, j ≤ h → Rch ((S).a r) (tDec n w r w)
      (.inl (r + ((w + 2 * (h - j) - 1 : ℕ) : ZMod m))) := by
    intro j
    induction j with
    | zero => intro _; exact hT
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [show w + 2 * (h - j) - 1 = w + 2 * (h - (j + 1)) + 1 by omega] at h1
      by_cases he : h - (j + 1) < e
      · exact h1.step (tA_Db hm hn hw heh r he)
      · exact (h1.step (tA_Dm hm hn hw heh r (by omega) (by omega))).step
          (tA_cD hm hn hw heh r (by omega) (by omega))
  have hD' : ∀ i, i ≤ h → Rch ((S).a r) (tDec n w r w)
      (.inl (r + ((w + 2 * i - 1 : ℕ) : ZMod m))) := by
    intro i hi
    have := hD (h - i) (by omega)
    rwa [show h - (h - i) = i by omega] at this
  have hS' : Rch ((S).a r) (tDec n w r w) (tDec n w r (w - 1)) := by
    rw [hS]; exact hD' 0 (by omega)
  -- the inside
  have hin : ∀ i : ℕ, (∀ j, j < i → (nx r)^[j] (w - 1) ≠ w) →
      (nx r)^[i] (w - 1) < w + 1 + k ∧
      Rch ((S).a r) (tDec n w r (w - 1)) (tDec n w r ((nx r)^[i] (w - 1))) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨by show w - 1 < _; omega, Rch.refl _⟩
    | succ i ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (fun j h => hj j (by omega))
      have h3 := hj i (by omega)
      rw [iterate_succ_apply']
      exact ⟨I.nx_lt _ _ h1 h3, h2.step (tA_int hm hn hw heh r h1 h3)⟩
  have hinx : ∀ x, x < w + 1 + k → Rch ((S).a r) (tDec n w r w) (tDec n w r x) := by
    intro x hx
    obtain ⟨i, hi, hj⟩ := I.row r x hx
    have := (hin i hj).2
    rw [hi] at this
    exact hS'.trans this
  refine Rch.cyc (x₀ := tDec n w r w) (fun v => ?_) ?_ u v
  · rcases t_cases hm hn hw heh r v with ⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, hi', rfl⟩ |
      ⟨i, hi, hi', rfl⟩ | ⟨i, hi, hi', rfl⟩ | rfl
    · exact hinx x hx
    · exact hU (i + 1) (by omega)
    · exact hD' i hi'
    · exact (hU i (by omega)).step (tA_Um hm hn hw heh r hi hi')
    · have h1 := hD' (i + 1) (by omega)
      rw [show w + 2 * (i + 1) - 1 = w + 2 * i + 1 by omega] at h1
      exact h1.step (tA_Dm hm hn hw heh r hi hi')
    · exact hT1
  · obtain ⟨i, hi, hj⟩ := I.row r w (by omega)
    rcases i with _ | i
    · exfalso; have : w - 1 = w := hi; omega
    · obtain ⟨h1, -⟩ := hin i (fun j h => hj j (by omega))
      refine ⟨tDec n w r ((nx r)^[i] (w - 1)), ?_⟩
      rw [tA_int hm hn hw heh r h1 (hj i (by omega)),
        (iterate_succ_apply' (nx r) i (w - 1)).symm.trans hi]

/-- The link at a residue in terms of offsets, inside. -/
theorem tM_col_int (I : IntData w k nx dl exc) (b : ZMod m) {o : ℕ} (ho : o ≤ w)
    (ho2 : o ≠ w - 1) :
    (S).mate (b - (o : ℕ)) (.inl b) = b - ((tCs w dl b o : ℕ) : ZMod m) ∧ tCs w dl b o ≤ w := by
  have h1 := tM_int (n := n) (nx := nx) (dl := dl) hm hn hw heh (b - (o : ℕ)) (x := o) (by omega) ho2
  have h2 : tDec n w (b - ((o : ℕ) : ZMod m)) o = .inl b := by
    have : tDec n w (b - ((o : ℕ) : ZMod m)) o = .inl (b - (o : ℕ) + (o : ℕ)) := ite_eq_left ho
    rw [this, sub_add_cancel]
  rw [h2] at h1
  obtain ⟨h3, h4⟩ := I.col_le b o ho ho2
  refine ⟨?_, by unfold tCs; omega⟩
  rw [h1]
  have h5 : ((tCs w dl b o : ℕ) : ℤ) = (o : ℤ) - dl (b - (o : ℕ)) o := Int.toNat_of_nonneg h3
  have h6 : ((tCs w dl b o : ℕ) : ZMod m) =
      (o : ℕ) - ((dl (b - (o : ℕ)) o : ℤ) : ZMod m) := by
    have := congrArg (Int.cast : ℤ → ZMod m) h5
    push_cast at this
    exact this
  rw [h6]; ring

theorem tM_col_ext (b : ZMod m) {o : ℕ} (ho : o < m) (ho2 : o = w - 1 ∨ w < o) :
    (S).mate (b - (o : ℕ)) (.inl b) = b - ((tPsi w h e o : ℕ) : ZMod m) := by
  have h1 := tM_ext (n := n) (k := k) (nx := nx) (dl := dl) hm hn hw heh (b - (o : ℕ)) ho ho2
  rwa [sub_add_cancel] at h1

/-- The rows around every residue are one cycle. -/
theorem tab_mcyc_inl (he : e % 2 = 0) (I : IntData w k nx dl exc) (b : ZMod m) (r t : ZMod m) :
    ∃ i : ℕ, (fun x => (S).mate x (.inl b))^[i] r = t := by
  set F := fun x => (S).mate x (.inl b) with hF
  have hstep : ∀ o o', o < m → (o = w - 1 ∨ w < o) → tPsi w h e o = o' →
      F (b - (o : ℕ)) = b - ((o' : ℕ) : ZMod m) := by
    rintro o o' h1 h2 rfl; exact tM_col_ext hm hn hw heh b h1 h2
  -- the inside, from the offset `w` to the offset `w - 1`
  have hin : ∀ i : ℕ, (∀ j, j < i → (tCs w dl b)^[j] w ≠ w - 1) →
      (tCs w dl b)^[i] w ≤ w ∧
      Rch F (b - ((w : ℕ) : ZMod m)) (b - (((tCs w dl b)^[i] w : ℕ) : ZMod m)) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨le_rfl, Rch.refl _⟩
    | succ i ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (fun j h => hj j (by omega))
      have h3 := hj i (by omega)
      rw [iterate_succ_apply']
      obtain ⟨h4, h5⟩ := tM_col_int (n := n) (nx := nx) (dl := dl) hm hn hw heh I b h1 h3
      exact ⟨h5, h2.step h4⟩
  have hinx : ∀ o, o ≤ w → Rch F (b - ((w : ℕ) : ZMod m)) (b - ((o : ℕ) : ZMod m)) := by
    intro o ho
    obtain ⟨i, hi, hj⟩ := I.col b o ho
    have := (hin i hj).2
    rwa [hi] at this
  have hA0 := hinx (w - 1) (by omega)
  -- the outside: way out
  have hA : ∀ g, 2 * g ≤ e → Rch F (b - ((w : ℕ) : ZMod m))
      (b - ((w + 2 * (2 * g) - 1 : ℕ) : ZMod m)) ∧
      (2 * g < e → Rch F (b - ((w : ℕ) : ZMod m))
        (b - ((w + 2 * (2 * g + 1) : ℕ) : ZMod m))) := by
    intro g
    have hone : ∀ g, 2 * g < e → F (b - ((w + 2 * (2 * g) - 1 : ℕ) : ZMod m)) =
        b - ((w + 2 * (2 * g + 1) : ℕ) : ZMod m) := by
      intro g hg
      refine hstep _ _ (by omega) (by omega) ?_
      rw [tPsi_Db hw heh hg]; unfold ptn; rw [ite_eq_left (by omega)]
    induction g with
    | zero => intro _; exact ⟨hA0, fun h => hA0.step (hone 0 h)⟩
    | succ g ih =>
      intro hg
      have h1 := (ih (by omega)).2 (by omega)
      have h2 : F (b - ((w + 2 * (2 * g + 1) : ℕ) : ZMod m)) =
          b - ((w + 2 * (2 * (g + 1)) - 1 : ℕ) : ZMod m) := by
        rw [show w + 2 * (2 * g + 1) = w + 2 * (2 * g) + 2 by ring]
        refine hstep _ _ (by omega) (by omega) ?_
        rw [tPsi_Ub hw heh (by omega)]; unfold ptn; rw [ite_eq_left (by omega)]; omega
      have h3 := h1.step h2
      exact ⟨h3, fun h => h3.step (hone (g + 1) h)⟩
  obtain ⟨f, hf⟩ : ∃ f, e = 2 * f := ⟨e / 2, by omega⟩
  have hAe := (hA f (by omega)).1
  rw [← hf] at hAe
  have hB : ∀ j, e + j ≤ h → Rch F (b - ((w : ℕ) : ZMod m))
      (b - ((w + 2 * (e + j) - 1 : ℕ) : ZMod m)) := by
    intro j
    induction j with
    | zero => intro _; exact hAe
    | succ j ih =>
      intro hj
      refine (ih (by omega)).step (hstep _ _ (by omega) (by omega) ?_)
      rw [tPsi_Dm hw heh (by omega) (by omega)]; omega
  have hBh := hB (h - e) (by omega)
  rw [show e + (h - e) = h by omega] at hBh
  have hC0 : Rch F (b - ((w : ℕ) : ZMod m)) (b - ((w + 2 * h : ℕ) : ZMod m)) := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · exact hBh.step (hstep _ _ (by omega) (by omega) (tPsi_T hw heh))
    · exact hBh.step (hstep _ _ (by omega) (by omega) (tPsi_T hw heh))
  -- the way back
  have hC : ∀ j, e + j ≤ h → Rch F (b - ((w : ℕ) : ZMod m))
      (b - ((w + 2 * (h - j) : ℕ) : ZMod m)) := by
    intro j
    induction j with
    | zero => intro _; exact hC0
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [show w + 2 * (h - j) = w + 2 * (h - (j + 1)) + 2 by omega] at h1
      exact h1.step (hstep _ _ (by omega) (by omega) (tPsi_Um hw heh (by omega) (by omega)))
  have hCe := hC (h - e) (by omega)
  rw [show h - (h - e) = e by omega] at hCe
  have hDb : ∀ g, g ≤ f → Rch F (b - ((w : ℕ) : ZMod m))
      (b - ((w + 2 * (2 * (f - g)) : ℕ) : ZMod m)) ∧
      (g < f → Rch F (b - ((w : ℕ) : ZMod m))
        (b - ((w + 2 * (2 * (f - (g + 1)) + 1) - 1 : ℕ) : ZMod m))) := by
    have hone : ∀ g, g < f → F (b - ((w + 2 * (2 * (f - g)) : ℕ) : ZMod m)) =
        b - ((w + 2 * (2 * (f - (g + 1)) + 1) - 1 : ℕ) : ZMod m) := by
      intro g hg
      rw [show w + 2 * (2 * (f - g)) = w + 2 * (2 * (f - (g + 1)) + 1) + 2 by omega]
      refine hstep _ _ (by omega) (by omega) ?_
      rw [tPsi_Ub hw heh (by omega)]; unfold ptn; rw [ite_eq_right (by omega)]; omega
    intro g
    induction g with
    | zero =>
      intro _
      rw [show f - 0 = f by omega, ← hf]
      refine ⟨hCe, fun h => ?_⟩
      have := hone 0 h
      rw [show f - 0 = f by omega, ← hf] at this
      exact hCe.step this
    | succ g ih =>
      intro hg
      have h1 := (ih (by omega)).2 (by omega)
      have h2 : F (b - ((w + 2 * (2 * (f - (g + 1)) + 1) - 1 : ℕ) : ZMod m)) =
          b - ((w + 2 * (2 * (f - (g + 1))) : ℕ) : ZMod m) := by
        refine hstep _ _ (by omega) (by omega) ?_
        rw [tPsi_Db hw heh (by omega)]; unfold ptn; rw [ite_eq_right (by omega)]; omega
      have h3 := h1.step h2
      exact ⟨h3, fun h => h3.step (hone (g + 1) h)⟩
  -- all offsets
  have hall : ∀ o, o < m → Rch F (b - ((w : ℕ) : ZMod m)) (b - ((o : ℕ) : ZMod m)) := by
    intro o ho
    by_cases h1 : o ≤ w
    · exact hinx o h1
    · rcases Nat.even_or_odd' (o - w) with ⟨i, hi | hi⟩
      · by_cases h2 : e ≤ i
        · have := hC (h - i) (by omega)
          rwa [show w + 2 * (h - (h - i)) = o by omega] at this
        · rcases Nat.even_or_odd' i with ⟨g, hg | hg⟩
          · have := (hDb (f - g) (by omega)).1
            rwa [show w + 2 * (2 * (f - (f - g))) = o by omega] at this
          · have := (hA g (by omega)).2 (by omega)
            rwa [show w + 2 * (2 * g + 1) = o by omega] at this
      · by_cases h2 : e ≤ i + 1
        · have := hB (i + 1 - e) (by omega)
          rwa [show w + 2 * (e + (i + 1 - e)) - 1 = o by omega] at this
        · rcases Nat.even_or_odd' (i + 1) with ⟨g, hg | hg⟩
          · have := (hA g (by omega)).1
            rwa [show w + 2 * (2 * g) - 1 = o by omega] at this
          · have := (hDb (f - (g + 1)) (by omega)).2 (by omega)
            rwa [show w + 2 * (2 * (f - (f - (g + 1) + 1)) + 1) - 1 = o by omega] at this
  refine Rch.cyc (x₀ := b - ((w : ℕ) : ZMod m)) (fun v => ?_) ?_ r t
  · have := hall (b - v).val (ZMod.val_lt _)
    rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at this
  · -- something comes before the offset `w`
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rcases Nat.eq_zero_or_pos h with h1 | h1
      · refine ⟨_, hstep (w - 1) w (by omega) (by omega) ?_⟩
        have := tPsi_T (w := w) (h := h) (e := e) hw heh
        rw [h1] at this ⊢; exact this
      · refine ⟨_, hstep (w + 2 * 0 + 2) w (by omega) (by omega) ?_⟩
        rw [tPsi_Um hw heh (by omega) h1]; rfl
    · refine ⟨_, hstep (w + 2 * 1 - 1) w (by omega) (by omega) ?_⟩
      rw [tPsi_Db hw heh (by omega)]; rfl

omit hm hn heh in
theorem t_cm (i : ℕ) : ((w + 2 * i - 1 : ℕ) : ZMod m) = (w : ZMod m) + 2 * (i : ZMod m) - 1 := by
  rw [Nat.cast_sub (by omega)]; push_cast; ring

omit hm hn hw heh in
theorem t_dec_eq (r : ZMod m) {x x' : ℕ} {d : ℤ}
    (hh : (x ≤ w ∧ x' ≤ w ∧ (x : ℤ) = x' + d) ∨ (w < x' ∧ x = x')) :
    tDec n w r x = tDec n w (r + ((d : ℤ) : ZMod m)) x' := by
  rcases hh with ⟨h1, h2, h3⟩ | ⟨h1, rfl⟩
  · have h4 : tDec n w r x = .inl (r + (x : ℕ)) := ite_eq_left h1
    have h5 : tDec n w (r + ((d : ℤ) : ZMod m)) x' = .inl (r + ((d : ℤ) : ZMod m) + (x' : ℕ)) :=
      ite_eq_left h2
    have h6 := congrArg (Int.cast : ℤ → ZMod m) h3
    push_cast at h6
    rw [h4, h5, h6]; congr 1; ring
  · have h4 : tDec n w r x = tMk m n (x - (w + 1)) := ite_eq_right (by omega)
    have h5 : tDec n w (r + ((d : ℤ) : ZMod m)) x = tMk m n (x - (w + 1)) :=
      ite_eq_right (by omega)
    rw [h4, h5]

theorem tab_quad_int (I : IntData w k nx dl exc) (r : ZMod m) {x : ℕ} (hx : x < w + 1 + k)
    (hx2 : x ≠ w - 1) (he : ¬ exc r x) : (S).Q r (tDec n w r x) := by
  obtain ⟨x', u', u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := I.quad r x hx hx2 he
  have hx' : tDec n w r x = tDec n w (r + ((dl r x : ℤ) : ZMod m)) x' := by
    apply t_dec_eq
    rcases h7 with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, h'.symm⟩
  have hu' : tDec n w r u = tDec n w (r + ((dl r x : ℤ) : ZMod m)) u' := t_dec_eq r h9
  refine Sys.Q.mk' (tM_int hm hn hw heh r hx hx2) (u := tDec n w r u) ?_ ?_ ?_
  · rw [hx', tA_int hm hn hw heh _ h1 h2, h8, hu']
  · rw [hu', tM_int hm hn hw heh _ h5 h6, h11]; push_cast; ring
  · rw [tA_int hm hn hw heh r h3 h4, h10]

theorem tab_quad_D (he : e % 2 = 0) (r : ZMod m) {i : ℕ} (hi : i ≤ h) :
    (S).Q r (.inl (r + ((w + 2 * i - 1 : ℕ) : ZMod m))) := by
  have M1 := tM_ext (n := n) (k := k) (nx := nx) (dl := dl) hm hn hw heh r (o := w + 2 * i - 1)
    (by omega) (by omega)
  rcases Nat.lt_or_ge i h with h1 | h1
  · by_cases h2 : i < e
    · have hp := ptn_lt he h2
      have hpp := ptn_ptn i
      rw [tPsi_Db hw heh h2] at M1
      set t := r + ((w + 2 * i - 1 : ℕ) : ZMod m) - ((w + 2 * ptn i : ℕ) : ZMod m) with ht
      have e1 : r + ((w + 2 * i - 1 : ℕ) : ZMod m) = t + ((w + 2 * ptn i : ℕ) : ZMod m) := by
        rw [ht]; ring
      refine Sys.Q.mk' M1 (u := .inl (t + ((w + 2 * ptn i + 2 : ℕ) : ZMod m))) ?_ ?_ ?_
      · rw [e1]; exact tA_Ub hm hn hw heh t hp
      · rw [tM_ext hm hn hw heh t (o := w + 2 * ptn i + 2) (by omega) (by omega),
          tPsi_Ub hw heh hp, hpp, ht, t_cm hw]
        push_cast; ring
      · have e2 : t + ((w + 2 * ptn i + 2 : ℕ) : ZMod m) = r + ((w + 2 * i + 1 : ℕ) : ZMod m) := by
          rw [ht, t_cm hw]; push_cast; ring
        rw [e2]; exact tA_Db hm hn hw heh r h2
    · rw [tPsi_Dm hw heh (by omega) h1] at M1
      have e0 : r + ((w + 2 * i - 1 : ℕ) : ZMod m) - ((w + 2 * i + 1 : ℕ) : ZMod m) = r - 2 := by
        rw [t_cm hw]; push_cast; ring
      rw [e0] at M1
      refine Sys.Q.mk' M1 (u := tMk m n (k + (h - e) + (i - e))) ?_ ?_ ?_
      · have e1 : r + ((w + 2 * i - 1 : ℕ) : ZMod m) = r - 2 + ((w + 2 * i + 1 : ℕ) : ZMod m) := by
          rw [t_cm hw]; push_cast; ring
        rw [e1]; exact tA_Dm hm hn hw heh _ (by omega) h1
      · rw [tM_cD hm hn hw heh _ (by omega) h1]; ring
      · exact tA_cD hm hn hw heh r (by omega) h1
  · obtain rfl : i = h := by omega
    rw [tPsi_T hw heh] at M1
    have e0 : r + ((w + 2 * i - 1 : ℕ) : ZMod m) - ((w + 2 * i : ℕ) : ZMod m) = r - 1 := by
      rw [t_cm hw]; push_cast; ring
    rw [e0] at M1
    refine Sys.Q.mk' M1 (u := tMk m n (k + 2 * (i - e))) ?_ ?_ ?_
    · have e1 : r + ((w + 2 * i - 1 : ℕ) : ZMod m) = r - 1 + ((w + 2 * i : ℕ) : ZMod m) := by
        rw [t_cm hw]; push_cast; ring
      rw [e1]; exact tA_T hm hn hw heh _
    · rw [tM_cT hm hn hw heh]; ring
    · exact tA_cT hm hn hw heh r

theorem tab_quad_U (he : e % 2 = 0) (r : ZMod m) {i : ℕ} (hi : i < h) :
    (S).Q r (.inl (r + ((w + 2 * i + 2 : ℕ) : ZMod m))) := by
  have M1 := tM_ext (n := n) (k := k) (nx := nx) (dl := dl) hm hn hw heh r (o := w + 2 * i + 2)
    (by omega) (by omega)
  by_cases h2 : i < e
  · have hp := ptn_lt he h2
    have hpp := ptn_ptn i
    rw [tPsi_Ub hw heh h2] at M1
    set t := r + ((w + 2 * i + 2 : ℕ) : ZMod m) - ((w + 2 * ptn i + 1 : ℕ) : ZMod m) with ht
    have e1 : r + ((w + 2 * i + 2 : ℕ) : ZMod m) = t + ((w + 2 * ptn i + 1 : ℕ) : ZMod m) := by
      rw [ht]; ring
    refine Sys.Q.mk' M1 (u := .inl (t + ((w + 2 * ptn i - 1 : ℕ) : ZMod m))) ?_ ?_ ?_
    · rw [e1]; exact tA_Db hm hn hw heh t hp
    · rw [tM_ext hm hn hw heh t (o := w + 2 * ptn i - 1) (by omega) (by omega),
        tPsi_Db hw heh hp, hpp, ht, t_cm hw]
      push_cast; ring
    · have e2 : t + ((w + 2 * ptn i - 1 : ℕ) : ZMod m) = r + ((w + 2 * i : ℕ) : ZMod m) := by
        rw [ht, t_cm hw]; push_cast; ring
      rw [e2]; exact tA_Ub hm hn hw heh r h2
  · rw [tPsi_Um hw heh (by omega) hi] at M1
    have e0 : r + ((w + 2 * i + 2 : ℕ) : ZMod m) - ((w + 2 * i : ℕ) : ZMod m) = r + 2 := by
      push_cast; ring
    rw [e0] at M1
    refine Sys.Q.mk' M1 (u := tMk m n (k + (i - e))) ?_ ?_ ?_
    · have e1 : r + ((w + 2 * i + 2 : ℕ) : ZMod m) = r + 2 + ((w + 2 * i : ℕ) : ZMod m) := by
        push_cast; ring
      rw [e1]; exact tA_Um hm hn hw heh _ (by omega) hi
    · rw [tM_cU hm hn hw heh _ (by omega) hi]; ring
    · exact tA_cU hm hn hw heh r (by omega) hi

/-- All faces are quadrangles, except at the listed corners of the inside. -/
theorem tab_quad (he : e % 2 = 0) (I : IntData w k nx dl exc) (r : ZMod m) (v : ZMod m ⊕ Fin n)
    (hv : ∀ x, x < w + 1 + k → x ≠ w - 1 → v = tDec n w r x → ¬ exc r x) : (S).Q r v := by
  rcases t_cases hm hn hw heh r v with ⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, hi', rfl⟩ |
    ⟨i, hi, hi', rfl⟩ | ⟨i, hi, hi', rfl⟩ | rfl
  · by_cases hx2 : x = w - 1
    · have h1 : tDec n w r x = .inl (r + (x : ℕ)) := ite_eq_left (by omega)
      have h2 := tab_quad_D (nx := nx) (dl := dl) hm hn hw heh he r (Nat.zero_le h)
      rw [h1, hx2]; exact h2
    · exact tab_quad_int hm hn hw heh I r hx hx2 (hv x hx hx2 rfl)
  · exact tab_quad_U hm hn hw heh he r hi
  · exact tab_quad_D hm hn hw heh he r hi'
  · have M := tM_cU (nx := nx) (dl := dl) hm hn hw heh r hi hi'
    refine Sys.Q.mk' M (tA_cU hm hn hw heh _ hi hi') ?_ ?_
    · rw [tM_ext hm hn hw heh _ (o := w + 2 * i + 2) (by omega) (by omega), tPsi_Um hw heh hi hi']
      push_cast; ring
    · have e1 : r - 2 + ((w + 2 * i + 2 : ℕ) : ZMod m) = r + ((w + 2 * i : ℕ) : ZMod m) := by
        push_cast; ring
      rw [e1]; exact tA_Um hm hn hw heh r hi hi'
  · have M := tM_cD (nx := nx) (dl := dl) hm hn hw heh r hi hi'
    refine Sys.Q.mk' M (tA_cD hm hn hw heh _ hi hi') ?_ ?_
    · rw [tM_ext hm hn hw heh _ (o := w + 2 * i - 1) (by omega) (by omega), tPsi_Dm hw heh hi hi',
        t_cm hw]
      push_cast; ring
    · have e1 : r + 2 + ((w + 2 * i - 1 : ℕ) : ZMod m) = r + ((w + 2 * i + 1 : ℕ) : ZMod m) := by
        rw [t_cm hw]; push_cast; ring
      rw [e1]; exact tA_Dm hm hn hw heh r hi hi'
  · have M := tM_cT (nx := nx) (dl := dl) hm hn hw heh r
    refine Sys.Q.mk' M (tA_cT hm hn hw heh _) ?_ ?_
    · rw [tM_ext hm hn hw heh _ (o := w + 2 * h - 1) (by omega) (by omega), tPsi_T hw heh, t_cm hw]
      push_cast; ring
    · have e1 : r + 1 + ((w + 2 * h - 1 : ℕ) : ZMod m) = r + ((w + 2 * h : ℕ) : ZMod m) := by
        rw [t_cm hw]; push_cast; ring
      rw [e1]; exact tA_T hm hn hw heh r

/-- The links at the marks. -/
theorem tab_mcyc_inr (hmo : m % 2 = 1) (I : IntData w k nx dl exc) (c : Fin n) (r t : ZMod m) :
    ∃ i : ℕ, (fun x => (S).mate x (.inr c))^[i] r = t := by
  -- translations by `±1`, `±2` are one cycle, as `m` is odd
  have htr : ∀ (F : ZMod m → ZMod m) (s : ℕ), (s : ZMod m) * 2 = 1 ∨ (s : ZMod m) * 1 = 1 →
      ∀ d : ZMod m, (d = 1 ∨ d = 2 ∨ d = -2) → ((s : ZMod m) * 2 = 1 ∨ d = 1) →
      (∀ x, F x = x + d) → ∃ i : ℕ, F^[i] r = t := by
    intro F s hs d hd hsd hF
    have hit : ∀ i : ℕ, F^[i] r = r + (i : ZMod m) * d := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [iterate_succ_apply', ih, hF]; push_cast; ring
    rcases hd with rfl | rfl | rfl
    · refine ⟨(t - r).val, ?_⟩
      rw [hit, ZMod.natCast_zmod_val]; ring
    · rcases hsd with h | h
      · refine ⟨((t - r) * s).val, ?_⟩
        rw [hit, ZMod.natCast_zmod_val]; linear_combination (t - r) * h
      · refine ⟨(t - r).val, ?_⟩
        rw [hit, ZMod.natCast_zmod_val, h]; ring
    · rcases hsd with h | h
      · refine ⟨((r - t) * s).val, ?_⟩
        rw [hit, ZMod.natCast_zmod_val]; linear_combination (t - r) * h
      · refine ⟨(t - r).val, ?_⟩
        rw [hit, ZMod.natCast_zmod_val, h]; ring
  have hs : (((m + 1) / 2 : ℕ) : ZMod m) * 2 = 1 := by
    have h1 : (m + 1) / 2 * 2 = m + 1 := by omega
    have h2 := congrArg (Nat.cast : ℕ → ZMod m) h1
    push_cast at h2
    rw [ZMod.natCast_self, zero_add] at h2
    exact h2
  obtain ⟨c, hc⟩ := c
  by_cases h1 : c < k
  · have h2 := I.mrk c h1 r t
    have h3 : (fun x => (S).mate x (.inr ⟨c, hc⟩)) =
        fun x => x + ((dl x (w + 1 + c) : ℤ) : ZMod m) := by
      funext x
      show (if c < k then x + ((dl x (w + 1 + c) : ℤ) : ZMod m) else _) = _
      rw [ite_eq_left h1]
    rw [h3]; exact h2
  · have e1 : ∀ c', c' = c → (Sum.inr ⟨c, hc⟩ : ZMod m ⊕ Fin n) = tMk m n c' := by
      rintro c' rfl; exact (t_mk_lt hc).symm
    by_cases h2 : c - k < h - e
    · refine htr _ _ (Or.inl hs) (-2) (Or.inr (Or.inr rfl)) (Or.inl hs) (fun x => ?_)
      show (S).mate x (.inr ⟨c, hc⟩) = _
      rw [e1 (k + (e + (c - k) - e)) (by omega), tM_cU hm hn hw heh x (by omega) (by omega)]; ring
    · by_cases h3 : c - k < 2 * (h - e)
      · refine htr _ _ (Or.inl hs) 2 (Or.inr (Or.inl rfl)) (Or.inl hs) (fun x => ?_)
        show (S).mate x (.inr ⟨c, hc⟩) = _
        rw [e1 (k + (h - e) + (e + (c - k - (h - e)) - e)) (by omega),
          tM_cD hm hn hw heh x (by omega) (by omega)]
      · refine htr _ _ (Or.inl hs) 1 (Or.inl rfl) (Or.inl hs) (fun x => ?_)
        show (S).mate x (.inr ⟨c, hc⟩) = _
        rw [e1 (k + 2 * (h - e)) (by omega), tM_cT hm hn hw heh x]

/-- A residue is followed by a mark in some row, if this is so in the table or if the mark
belongs to the outside. -/
theorem tab_dia (b : ZMod m) (c : Fin n)
    (hD : c.val < k → ∃ o : ℕ, o < w ∧ nx (b - (o : ℕ)) o = w + 1 + c.val) :
    ∃ r, (S).a r (.inl b) = .inr c := by
  obtain ⟨c, hc⟩ := c
  have e1 : ∀ c', c' = c → (Sum.inr ⟨c, hc⟩ : ZMod m ⊕ Fin n) = tMk m n c' := by
    rintro c' rfl; exact (t_mk_lt hc).symm
  by_cases h1 : c < k
  · obtain ⟨o, ho, h2⟩ := hD h1
    refine ⟨b - (o : ℕ), ?_⟩
    have h3 : tDec n w (b - ((o : ℕ) : ZMod m)) o = .inl b := by
      have : tDec n w (b - ((o : ℕ) : ZMod m)) o = .inl (b - (o : ℕ) + (o : ℕ)) :=
        ite_eq_left (by omega)
      rw [this, sub_add_cancel]
    have h4 : tDec n w (b - ((o : ℕ) : ZMod m)) (w + 1 + c) = tMk m n (w + 1 + c - (w + 1)) :=
      ite_eq_right (by omega)
    rw [← h3, tA_int hm hn hw heh _ (by omega) (by omega), h2, h4]
    exact (e1 _ (by omega)).symm
  · by_cases h2 : c - k < h - e
    · refine ⟨b - ((w + 2 * (e + (c - k)) : ℕ) : ZMod m), ?_⟩
      have := tA_Um (nx := nx) (dl := dl) hm hn hw heh
        (b - ((w + 2 * (e + (c - k)) : ℕ) : ZMod m)) (i := e + (c - k)) (by omega) (by omega)
      rw [sub_add_cancel] at this
      rw [this]; exact (e1 _ (by omega)).symm
    · by_cases h3 : c - k < 2 * (h - e)
      · refine ⟨b - ((w + 2 * (e + (c - k - (h - e))) + 1 : ℕ) : ZMod m), ?_⟩
        have := tA_Dm (nx := nx) (dl := dl) hm hn hw heh
          (b - ((w + 2 * (e + (c - k - (h - e))) + 1 : ℕ) : ZMod m)) (i := e + (c - k - (h - e)))
          (by omega) (by omega)
        rw [sub_add_cancel] at this
        rw [this]; exact (e1 _ (by omega)).symm
      · refine ⟨b - ((w + 2 * h : ℕ) : ZMod m), ?_⟩
        have := tA_T (nx := nx) (dl := dl) hm hn hw heh (b - ((w + 2 * h : ℕ) : ZMod m))
        rw [sub_add_cancel] at this
        rw [this]; exact (e1 _ (by omega)).symm

end

end tab

end WhiteGenus
