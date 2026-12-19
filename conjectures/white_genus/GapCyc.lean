import conjectures.white_genus.GapData

/-!
# The system of the narrow gap: the rows around a residue (PROOF.md, section 3)

Setting of `GapData.lean`: `m = 2 h + 3`, `h ≥ 4`, `T = gapData h hh`, `S = gapSys h hh`.
Around the residue `b` the rows are `b - T.P i` (`i` the position of `b`), and
`TransVar.mate_pos` / `TransVar.mate_iter` reduce the rows around `b` to the map `T.G b` on
the positions. In natural numbers (`gapG_val`; tested by machine for `h = 4, …, 15`):

* `G b 2 = h + 4` (the kind of the position `1` is `1`, `μ 1 = h + 1 = h + 1 + 0`, and the
  digit `0` is at the place `3` of every word);
* `G b (h + 5) = 1` (the position `h + 4` has the kind `h + 1`, `μ (h + 1) = 1`);
* for `i = h + 2 + s` with `s ∈ {0, 1, 2, 4}`: the position `i - 1 = h + 1 + s` is in the
  window, its step is `-1`, so its residue is `b + 1`; its kind `h + 1 + d` with
  `d = gapD (word of b + 1) s ≠ 0` is marked, and `G b i = h + 1 + gapE (word of b) d`;
* otherwise `G b i = i - 1` (mod `m`: `G b 0 = 2 h + 2`).

With `x` the word of `b + 1` and `y` the word of `b` (`x = T_{j-1}`, `y = T_j`,
`j = (3 - b) mod m`), the values at `h + 2, h + 3, h + 4, h + 6` are:

| `j`            | `x`, `y`       | `h+2 ↦` | `h+3 ↦` | `h+4 ↦` | `h+6 ↦` |
|----------------|----------------|---------|---------|---------|---------|
| `0`, odd `≥ 9` | `41203, 31204` | `h+5`   | `h+2`   | `h+3`   | `h+1`   |
| `1` (`b = 2`)  | `31204, 14203` | `h+5`   | `h+1`   | `h+3`   | `h+2`   |
| `2`            | `14203, 13204` | `h+1`   | `h+5`   | `h+3`   | `h+2`   |
| `3`            | `13204, 14203` | `h+1`   | `h+5`   | `h+3`   | `h+2`   |
| `4`            | `14203, 42301` | `h+5`   | `h+1`   | `h+2`   | `h+3`   |
| `5`            | `42301, 12304` | `h+5`   | `h+2`   | `h+3`   | `h+1`   |
| `6`            | `12304, 43102` | `h+3`   | `h+5`   | `h+2`   | `h+1`   |
| `7`            | `43102, 31204` | `h+5`   | `h+1`   | `h+2`   | `h+3`   |
| even `≥ 8`     | `31204, 41203` | `h+1`   | `h+2`   | `h+3`   | `h+5`   |

(The table is `h + 1 + gapE y (gapD x s)`; regenerate it from `gapD`, `gapE` rather than
trusting this comment. `j = 0` is `b = 3`, `j = 1` is `b = 2`, `j = 2, 3` are `b = 1, 0`,
`j = 4, …, 7` are `b = 2 h + 2, …, 2 h - 1`, and `j ≥ 8` is `4 ≤ b ≤ 2 h - 2` with `j` of
the parity opposite to `b`.)

Runs: `G b i = i - 1` for `3 ≤ i ≤ h + 1`, so every such `i` reaches `2`
(`(G b)^[i - 2] i = 2`); and for `h + 7 ≤ i ≤ 2 h + 2`, so these reach `h + 6`; `1 ↦ 0 ↦
2 h + 2`; `h + 5 ↦ 1`.

`b ≠ 2` (`gap_mcyc`): every position reaches `2`: by the runs it is enough that each of
`h + 2, h + 3, h + 4, h + 6` reaches `h + 1` (then `h + 5`, `1`, `0` and the upper run reach
`h + 6`, hence `2`), and in every row of the table other than `j = 1` the four special values
lead to `h + 1` through `h + 2, …, h + 6` (using `h + 5 ⟶ h + 6` by the long run):
e.g. for `j = 0`: `h+6 ↦ h+1`; `h+5 ⟶ h+6`; `h+2 ↦ h+5`; `h+3 ↦ h+2`; `h+4 ↦ h+3`.
Then `TransVar.mcyc_inl` with `i₀ = 2`.

`b = 2` (`gap_split`): `TransVar.split_inl` with `i₁ = 2` (the row `2 - P 2 = 0`),
`i₂ = 1` (the row `2 - P 1 = 1`) and the class `A = {2, …, h + 1} ∪ {h + 3, h + 4}`
(`gapInA`): `G 2` preserves `A` and its complement; in `A`: `h + 4 ↦ h + 3 ↦ h + 1`, then the
run down to `2` (and `2 ↦ h + 4`); outside `A`: `h + 2 ↦ h + 5 ↦ 1`, `h + 6 ↦ h + 2`, the
upper run leads to `h + 6`, and `0 ↦ 2 h + 2`. The row `7` is `2 - P (h + 5)`
(`P (h + 5) = 2 h - 2`), and `h + 5` is outside `A`.
-/

open Function

namespace WhiteGenus

/-- `G b i` in natural numbers. -/
def gapGn (h b i : ℕ) : ℕ :=
  if i = 2 then h + 4
  else if i = h + 5 then 1
  else if i = h + 2 ∨ i = h + 3 ∨ i = h + 4 ∨ i = h + 6 then
    h + 1 + gapE (gapWn h b) (gapD (gapWn h (if b = 2 * h + 2 then 0 else b + 1)) (i - (h + 2)))
  else if i = 0 then 2 * h + 2 else i - 1

/-- The class of the positions of the residue `2` in the rows of the cycle of the row `0`. -/
def gapInA (h i : ℕ) : Prop := (2 ≤ i ∧ i ≤ h + 1) ∨ i = h + 3 ∨ i = h + 4

instance (h i : ℕ) : Decidable (gapInA h i) := by
  unfold gapInA; infer_instance

/-! Facts about the nine words. -/

private lemma gapc_words_lt (h x : ℕ) : gapWn h x < 9 := by
  unfold gapWn; split_ifs <;> omega

private lemma gapc_E0 : ∀ w < 9, gapE w 0 = 3 := by decide
private lemma gapc_D3 : ∀ w < 9, gapD w 3 = 0 := by decide
private lemma gapc_Dlt : ∀ w < 9, ∀ s < 5, gapD w s < 5 := by decide
private lemma gapc_Dne : ∀ w < 9, ∀ s < 5, s ≠ 3 → gapD w s ≠ 0 := by decide
private lemma gapc_Elt : ∀ w < 9, ∀ s < 5, gapE w s < 5 := by decide

/-! The value of `G b i`. -/

private lemma gapc_eff_key (h : ℕ) (hh : 4 ≤ h) (b : ZMod (2 * h + 3)) (j : ℕ) :
    gapEffn h (b - gapStep h j).val j =
      if h + 1 ≤ j ∧ j ≤ h + 5 then
        h + 1 + gapD (gapWn h (if b.val = 2 * h + 2 then 0 else b.val + 1)) (j - (h + 1))
      else j := by
  by_cases hw : h + 1 ≤ j ∧ j ≤ h + 5
  · have hs : gapStep h j = -1 := by
      unfold gapStep
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hs, sub_neg_eq_add, gap_val_add_one, if_pos hw]
    unfold gapEffn
    rw [if_pos hw]
    have := ZMod.val_lt b
    have e : (if b.val < 2 * h + 2 then b.val + 1 else 0) =
        (if b.val = 2 * h + 2 then 0 else b.val + 1) := by split_ifs <;> omega
    rw [e]
  · rw [if_neg hw]
    unfold gapEffn
    rw [if_neg hw]

private lemma gapc_nat (h : ℕ) (hh : 4 ≤ h) (b i wx : ℕ) (hi : i < 2 * h + 3) (hwx : wx < 9) :
    gapEffinvn h b (gapMun h
      (if h + 1 ≤ (if 1 ≤ i then i - 1 else 2 * h + 2) ∧
          (if 1 ≤ i then i - 1 else 2 * h + 2) ≤ h + 5 then
        h + 1 + gapD wx ((if 1 ≤ i then i - 1 else 2 * h + 2) - (h + 1))
      else (if 1 ≤ i then i - 1 else 2 * h + 2))) =
    if i = 2 then h + 4
    else if i = h + 5 then 1
    else if i = h + 2 ∨ i = h + 3 ∨ i = h + 4 ∨ i = h + 6 then
      h + 1 + gapE (gapWn h b) (gapD wx (i - (h + 2)))
    else if i = 0 then 2 * h + 2 else i - 1 := by
  have hwb := gapc_words_lt h b
  by_cases hw : h + 2 ≤ i ∧ i ≤ h + 6
  · obtain ⟨s, rfl⟩ : ∃ s, i = h + 2 + s := ⟨i - (h + 2), by omega⟩
    have hs5 : s < 5 := by omega
    rw [if_pos (by omega : 1 ≤ h + 2 + s), if_pos (by omega),
      show h + 2 + s - 1 - (h + 1) = s by omega, show h + 2 + s - (h + 2) = s by omega]
    have hd := gapc_Dlt wx hwx s hs5
    by_cases h3 : s = 3
    · subst h3
      rw [gapc_D3 wx hwx]
      simp only [gapMun, gapEffinvn]
      split_ifs <;> omega
    · have hd0 := gapc_Dne wx hwx s hs5 h3
      simp only [gapMun, gapEffinvn]
      split_ifs <;> first | omega | (congr 2; omega)
  · simp only [gapMun, gapEffinvn]
    split_ifs <;> first | omega | (rw [Nat.sub_self, gapc_E0 _ hwb])

theorem gapG_val (h : ℕ) (hh : 4 ≤ h) (b i : ZMod (2 * h + 3)) :
    ((gapData h hh).G b i).val = gapGn h b.val i.val := by
  have hst := gap_step h (by omega) (i - 1)
  rw [sub_add_cancel] at hst
  show (gapL2 h (gapEffinvn h) b (gapL h (gapMun h) (gapL2 h (gapEffn h)
    (b - (gapL h (gapPn h) i - gapL h (gapPn h) (i - 1))) (i - 1)))).val = _
  rw [gapEffinv_val h hh, gapMu_val, gapEff_val h hh, hst, gap_val_sub_one, gapc_eff_key h hh,
    gapc_nat h hh b.val i.val _ (ZMod.val_lt i) (gapc_words_lt _ _)]
  rfl

/-! Reachability in natural numbers. -/

private def gapcR (f : ℕ → ℕ) (i j : ℕ) : Prop := ∃ k, f^[k] i = j

private lemma gapcR_refl (f : ℕ → ℕ) (i : ℕ) : gapcR f i i := ⟨0, rfl⟩

private lemma gapcR_trans {f : ℕ → ℕ} {i j l : ℕ} (h1 : gapcR f i j) (h2 : gapcR f j l) :
    gapcR f i l := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨c, hc⟩ := h2
  exact ⟨c + a, by rw [Function.iterate_add_apply, ha, hc]⟩

private lemma gapcR_step {f : ℕ → ℕ} {i l : ℕ} (h : gapcR f (f i) l) : gapcR f i l :=
  gapcR_trans ⟨1, rfl⟩ h

private lemma gapcR_run (f : ℕ → ℕ) (lo : ℕ) :
    ∀ d, (∀ x, lo < x → x ≤ lo + d → f x = x - 1) → gapcR f (lo + d) lo
  | 0, _ => gapcR_refl _ _
  | d + 1, hf => gapcR_step (by
      rw [hf _ (by omega) le_rfl, show lo + (d + 1) - 1 = lo + d by omega]
      exact gapcR_run f lo d (fun x h1 h2 => hf x h1 (by omega)))

private lemma gapcR_run' (f : ℕ → ℕ) (lo hi : ℕ) (hf : ∀ x, lo < x → x ≤ hi → f x = x - 1)
    (i : ℕ) (h1 : lo ≤ i) (h2 : i ≤ hi) : gapcR f i lo := by
  obtain ⟨d, rfl⟩ : ∃ d, i = lo + d := ⟨i - lo, by omega⟩
  exact gapcR_run f lo d (fun x a c => hf x a (by omega))

/-- The small graph on the offsets `0, …, 5` (offset `t` is the position `h + 1 + t`). -/
private def gapcS (wb wx t : ℕ) : ℕ :=
  if t = 0 then 0 else if t = 4 then 5 else gapE wb (gapD wx (if t = 5 then 4 else t - 1))

private def gapcL : List (ℕ × ℕ) :=
  [(0, 8), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (7, 8), (8, 7)]

private lemma gapc_small : ∀ p ∈ gapcL, ∀ t ∈ [1, 2, 3, 5], (gapcS p.1 p.2)^[5] t = 0 := by
  decide

private lemma gapc_S_le (wb wx : ℕ) (hb : wb < 9) (hx : wx < 9) (t : ℕ) (ht : t ≤ 5) :
    gapcS wb wx t ≤ 5 := by
  unfold gapcS
  split_ifs
  · omega
  · omega
  · exact (gapc_Elt wb hb _ (gapc_Dlt wx hx 4 (by omega))).le
  · exact (gapc_Elt wb hb _ (gapc_Dlt wx hx _ (by omega))).le

private lemma gapc_lift (f : ℕ → ℕ) (h wb wx : ℕ) (hb : wb < 9) (hx : wx < 9)
    (hf : ∀ t, 1 ≤ t → t ≤ 5 → gapcR f (h + 1 + t) (h + 1 + gapcS wb wx t)) :
    ∀ k t, t ≤ 5 → gapcR f (h + 1 + t) (h + 1 + (gapcS wb wx)^[k] t) := by
  intro k
  induction k with
  | zero => intro t _; exact gapcR_refl _ _
  | succ k ih =>
    intro t ht
    rw [Function.iterate_succ_apply]
    by_cases t0 : t = 0
    · subst t0
      have : gapcS wb wx 0 = 0 := rfl
      rw [this]; exact ih 0 (by omega)
    · exact gapcR_trans (hf t (by omega) ht) (ih _ (gapc_S_le wb wx hb hx t ht))

private lemma gapc_wn1 (h x : ℕ) (hx : x ≤ 3) : gapWn h x = 3 - x := by
  unfold gapWn; rw [if_pos hx]

private lemma gapc_wn2 (h x : ℕ) (hx : 3 < x) (h2 : 2 * h + 6 - x < 7) :
    gapWn h x = 2 * h + 6 - x := by
  unfold gapWn; rw [if_neg (by omega), if_pos h2]

private lemma gapc_wn3 (h x : ℕ) (hx : 3 < x) (h2 : ¬ 2 * h + 6 - x < 7) (hp : x % 2 = 1) :
    gapWn h x = 7 := by
  unfold gapWn; rw [if_neg (by omega), if_neg h2, if_pos (by omega)]

private lemma gapc_wn4 (h x : ℕ) (hx : 3 < x) (h2 : ¬ 2 * h + 6 - x < 7) (hp : x % 2 = 0) :
    gapWn h x = 8 := by
  unfold gapWn; rw [if_neg (by omega), if_neg h2, if_neg (by omega)]

private lemma gapc_words (h b : ℕ) (hh : 4 ≤ h) (hb : b < 2 * h + 3) (hb2 : b ≠ 2) :
    (gapWn h b, gapWn h (if b = 2 * h + 2 then 0 else b + 1)) ∈ gapcL := by
  by_cases e : b = 2 * h + 2
  · rw [if_pos e, gapc_wn1 h 0 (by omega), gapc_wn2 h b (by omega) (by omega),
      show 2 * h + 6 - b = 4 by omega]
    decide
  rw [if_neg e]
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 3 ∨ (4 ≤ b ∧ b ≤ 2 * h - 2) ∨ b = 2 * h - 1 ∨
      b = 2 * h ∨ b = 2 * h + 1) with h' | h' | h' | h' | h' | h' | h'
  · subst h'; rw [gapc_wn1 h 0 (by omega), gapc_wn1 h 1 (by omega)]; decide
  · subst h'; rw [gapc_wn1 h 1 (by omega), gapc_wn1 h 2 (by omega)]; decide
  · subst h'
    rw [gapc_wn1 h 3 (by omega), gapc_wn4 h 4 (by omega) (by omega) (by omega)]; decide
  · rcases Nat.mod_two_eq_zero_or_one b with hp | hp
    · rw [gapc_wn4 h b (by omega) (by omega) hp,
        gapc_wn3 h (b + 1) (by omega) (by omega) (by omega)]; decide
    · rw [gapc_wn3 h b (by omega) (by omega) hp,
        gapc_wn4 h (b + 1) (by omega) (by omega) (by omega)]; decide
  · rw [gapc_wn3 h b (by omega) (by omega) (by omega), gapc_wn2 h (b + 1) (by omega) (by omega),
      show 2 * h + 6 - (b + 1) = 6 by omega]; decide
  · rw [gapc_wn2 h b (by omega) (by omega), gapc_wn2 h (b + 1) (by omega) (by omega),
      show 2 * h + 6 - (b + 1) = 5 by omega, show 2 * h + 6 - b = 6 by omega]; decide
  · rw [gapc_wn2 h b (by omega) (by omega), gapc_wn2 h (b + 1) (by omega) (by omega),
      show 2 * h + 6 - (b + 1) = 4 by omega, show 2 * h + 6 - b = 5 by omega]; decide

private lemma gapc_Gn_run (h b i : ℕ) (h0 : i ≠ 0) (h2 : i ≠ 2)
    (hw : i < h + 2 ∨ h + 6 < i) : gapGn h b i = i - 1 := by
  unfold gapGn; split_ifs <;> omega

private lemma gapc_Gn_win (h b t : ℕ) (hh : 4 ≤ h) (h1 : 1 ≤ t) (h5 : t ≤ 5) (h4 : t ≠ 4) :
    gapGn h b (h + 1 + t) =
      h + 1 + gapcS (gapWn h b) (gapWn h (if b = 2 * h + 2 then 0 else b + 1)) t := by
  have e : h + 1 + t - (h + 2) = if t = 5 then 4 else t - 1 := by split_ifs <;> omega
  unfold gapGn gapcS
  rw [e]
  split_ifs <;> omega

private lemma gapc_nat_mcyc (h : ℕ) (hh : 4 ≤ h) (b : ℕ) (hb : b < 2 * h + 3) (hb2 : b ≠ 2)
    (i : ℕ) (hi : i < 2 * h + 3) : gapcR (gapGn h b) i 2 := by
  set f := gapGn h b with hfdef
  have Rlow : ∀ i, 2 ≤ i → i ≤ h + 1 → gapcR f i 2 :=
    gapcR_run' f 2 (h + 1) (fun x a c => gapc_Gn_run h b x (by omega) (by omega) (by omega))
  have Rup : ∀ i, h + 6 ≤ i → i ≤ 2 * h + 2 → gapcR f i (h + 6) :=
    gapcR_run' f (h + 6) (2 * h + 2)
      (fun x a c => gapc_Gn_run h b x (by omega) (by omega) (by omega))
  have R0 : gapcR f 0 (h + 6) := gapcR_step (by
    rw [show f 0 = 2 * h + 2 by simp [hfdef, gapGn]]
    exact Rup _ (by omega) le_rfl)
  have R5 : gapcR f (h + 5) (h + 6) := gapcR_step (by
    rw [show f (h + 5) = 1 by simp [hfdef, gapGn]]
    exact gapcR_step (by rw [show f 1 = 0 by simp [hfdef, gapGn]]; exact R0))
  have hwb := gapc_words_lt h b
  have hwx := gapc_words_lt h (if b = 2 * h + 2 then 0 else b + 1)
  have hL := gapc_words h b hh hb hb2
  have hlift := gapc_lift f h _ _ hwb hwx (fun t h1 h5 => by
    by_cases t4 : t = 4
    · subst t4; exact R5
    · exact gapcR_step (by rw [hfdef, gapc_Gn_win h b t hh h1 h5 t4]; exact gapcR_refl _ _))
  have Rwin : ∀ t, 1 ≤ t → t ≤ 5 → gapcR f (h + 1 + t) 2 := by
    have key : ∀ t ∈ [1, 2, 3, 5], gapcR f (h + 1 + t) 2 := by
      intro t ht
      have h5 := hlift 5 t (by simp at ht; omega)
      rw [gapc_small _ hL t ht] at h5
      exact gapcR_trans h5 (Rlow _ (by omega) (by omega))
    intro t h1 h5
    by_cases t4 : t = 4
    · subst t4
      exact gapcR_trans R5 (by simpa using key 5 (by simp))
    · exact key t (by simp; omega)
  have R6 : gapcR f (h + 6) 2 := by simpa using Rwin 5 (by omega) le_rfl
  rcases (by omega : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i ≤ h + 1) ∨ (h + 2 ≤ i ∧ i ≤ h + 6) ∨
      h + 6 ≤ i) with h' | h' | h' | h' | h'
  · subst h'; exact gapcR_trans R0 R6
  · subst h'
    exact gapcR_step (by rw [show f 1 = 0 by simp [hfdef, gapGn]]; exact gapcR_trans R0 R6)
  · exact Rlow i h'.1 h'.2
  · obtain ⟨t, rfl⟩ : ∃ t, i = h + 1 + t := ⟨i - (h + 1), by omega⟩
    exact Rwin t (by omega) (by omega)
  · exact gapcR_trans (Rup i h' (by omega)) R6


/-! The residue `2`. -/

private lemma gapc_G2win (h : ℕ) (hh : 4 ≤ h) (t : ℕ) (h1 : 1 ≤ t) (h5 : t ≤ 5) (h4 : t ≠ 4) :
    gapGn h 2 (h + 1 + t) = h + 1 + gapcS 1 0 t := by
  rw [gapc_Gn_win h 2 t hh h1 h5 h4, if_neg (by omega), gapc_wn1 h 2 (by omega),
    gapc_wn1 h (2 + 1) (by omega)]

private lemma gapc_G2_vals (h : ℕ) (hh : 4 ≤ h) :
    gapGn h 2 (h + 2) = h + 5 ∧ gapGn h 2 (h + 3) = h + 1 ∧ gapGn h 2 (h + 4) = h + 3 ∧
      gapGn h 2 (h + 6) = h + 2 ∧ gapGn h 2 (h + 5) = 1 ∧ gapGn h 2 0 = 2 * h + 2 ∧
      gapGn h 2 2 = h + 4 := by
  have a1 := gapc_G2win h hh 1 le_rfl (by omega) (by omega)
  have a2 := gapc_G2win h hh 2 (by omega) (by omega) (by omega)
  have a3 := gapc_G2win h hh 3 (by omega) (by omega) (by omega)
  have a5 := gapc_G2win h hh 5 (by omega) (by omega) (by omega)
  have v1 : gapcS 1 0 1 = 4 := by decide
  have v2 : gapcS 1 0 2 = 0 := by decide
  have v3 : gapcS 1 0 3 = 2 := by decide
  have v5 : gapcS 1 0 5 = 1 := by decide
  rw [v1] at a1; rw [v2] at a2; rw [v3] at a3; rw [v5] at a5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show h + 2 = h + 1 + 1 by omega, a1]
  · rw [show h + 3 = h + 1 + 2 by omega, a2]
  · rw [show h + 4 = h + 1 + 3 by omega, a3]
  · rw [show h + 6 = h + 1 + 5 by omega, a5]
  · simp [gapGn]
  · simp [gapGn]
  · simp [gapGn]

private lemma gapc_nat_A (h : ℕ) (hh : 4 ≤ h) (i : ℕ) (hi : i < 2 * h + 3) :
    gapInA h (gapGn h 2 i) ↔ gapInA h i := by
  obtain ⟨v2, v3, v4, v6, v5, v0, vt⟩ := gapc_G2_vals h hh
  rcases (by omega : i = 0 ∨ i = 2 ∨ i = h + 2 ∨ i = h + 3 ∨ i = h + 4 ∨ i = h + 5 ∨
      i = h + 6 ∨ (i ≠ 0 ∧ i ≠ 2 ∧ (i < h + 2 ∨ h + 6 < i))) with e | e | e | e | e | e | e | e
  · subst e; rw [v0]; unfold gapInA; omega
  · subst e; rw [vt]; unfold gapInA; omega
  · subst e; rw [v2]; unfold gapInA; omega
  · subst e; rw [v3]; unfold gapInA; omega
  · subst e; rw [v4]; unfold gapInA; omega
  · subst e; rw [v5]; unfold gapInA; omega
  · subst e; rw [v6]; unfold gapInA; omega
  · rw [gapc_Gn_run h 2 i e.1 e.2.1 e.2.2]; unfold gapInA; omega

private lemma gapc_nat_split (h : ℕ) (hh : 4 ≤ h) (i : ℕ) (hi : i < 2 * h + 3) :
    (gapInA h i → gapcR (gapGn h 2) i 2) ∧ (¬ gapInA h i → gapcR (gapGn h 2) i 1) := by
  obtain ⟨v2, v3, v4, v6, v5, v0, vt⟩ := gapc_G2_vals h hh
  set f := gapGn h 2 with hfdef
  have Rlow : ∀ i, 2 ≤ i → i ≤ h + 1 → gapcR f i 2 :=
    gapcR_run' f 2 (h + 1) (fun x a c => gapc_Gn_run h 2 x (by omega) (by omega) (by omega))
  have Rup : ∀ i, h + 6 ≤ i → i ≤ 2 * h + 2 → gapcR f i (h + 6) :=
    gapcR_run' f (h + 6) (2 * h + 2)
      (fun x a c => gapc_Gn_run h 2 x (by omega) (by omega) (by omega))
  have R5 : gapcR f (h + 5) 1 := gapcR_step (by rw [v5]; exact gapcR_refl _ _)
  have R2 : gapcR f (h + 2) 1 := gapcR_step (by rw [v2]; exact R5)
  have R6 : gapcR f (h + 6) 1 := gapcR_step (by rw [v6]; exact R2)
  have R0 : gapcR f 0 1 := gapcR_step (by rw [v0]; exact gapcR_trans (Rup _ (by omega) le_rfl) R6)
  have R3 : gapcR f (h + 3) 2 := gapcR_step (by rw [v3]; exact Rlow _ (by omega) le_rfl)
  have R4 : gapcR f (h + 4) 2 := gapcR_step (by rw [v4]; exact R3)
  constructor
  · intro hA
    unfold gapInA at hA
    rcases hA with hA | hA | hA
    · exact Rlow i hA.1 hA.2
    · subst hA; exact R3
    · subst hA; exact R4
  · intro hA
    unfold gapInA at hA
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = h + 2 ∨ i = h + 5 ∨ h + 6 ≤ i) with e | e | e | e | e
    · subst e; exact R0
    · subst e; exact gapcR_refl _ _
    · subst e; exact R2
    · subst e; exact R5
    · exact gapcR_trans (Rup i e (by omega)) R6

/-! Back to `ZMod`. -/

private lemma gapc_iter_val (h : ℕ) (hh : 4 ≤ h) (b i : ZMod (2 * h + 3)) (k : ℕ) :
    (((gapData h hh).G b)^[k] i).val = (gapGn h b.val)^[k] i.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', gapG_val, ih]

private lemma gapc_reach (h : ℕ) (hh : 4 ≤ h) (b i j : ZMod (2 * h + 3))
    (hr : gapcR (gapGn h b.val) i.val j.val) : ∃ k : ℕ, ((gapData h hh).G b)^[k] i = j := by
  obtain ⟨k, hk⟩ := hr
  exact ⟨k, ZMod.val_injective _ (by rw [gapc_iter_val, hk])⟩

private lemma gapc_val_nat (h c : ℕ) (hc : c < 2 * h + 3) :
    ((c : ℕ) : ZMod (2 * h + 3)).val = c := gap_val_cast hc

private lemma gapc_two (h : ℕ) : (2 : ZMod (2 * h + 3)) = ((2 : ℕ) : ZMod (2 * h + 3)) := by
  norm_num

private lemma gapc_one (h : ℕ) : (1 : ZMod (2 * h + 3)) = ((1 : ℕ) : ZMod (2 * h + 3)) := by
  norm_num

/-- Around a residue other than `2` the rows form one cycle. -/
theorem gap_mcyc (h : ℕ) (hh : 4 ≤ h) (b : ZMod (2 * h + 3)) (hb : b ≠ 2)
    (r t : ZMod (2 * h + 3)) :
    ∃ k : ℕ, (fun x => (gapSys h hh).mate x (Sum.inl b))^[k] r = t := by
  have hb2 : b.val ≠ 2 := by
    intro e
    apply hb
    apply ZMod.val_injective
    rw [e, gapc_two, gapc_val_nat h 2 (by omega)]
  refine (gapData h hh).mcyc_inl b 2 (fun i => ?_) r t
  apply gapc_reach
  rw [gapc_two, gapc_val_nat h 2 (by omega)]
  exact gapc_nat_mcyc h hh b.val (ZMod.val_lt b) hb2 i.val (ZMod.val_lt i)

/-- Around the residue `2` the rows form two cycles, the one of the row `0` and the one of
the row `1`; the row `7` is in the cycle of the row `1`. -/
theorem gap_split (h : ℕ) (hh : 4 ≤ h) :
    (∀ r, (∃ k : ℕ, (fun x => (gapSys h hh).mate x (Sum.inl 2))^[k] 0 = r) ∨
      (∃ k : ℕ, (fun x => (gapSys h hh).mate x (Sum.inl 2))^[k] 1 = r)) ∧
    (∀ k : ℕ, (fun x => (gapSys h hh).mate x (Sum.inl 2))^[k] 0 ≠ 1) ∧
    (∃ k : ℕ, (fun x => (gapSys h hh).mate x (Sum.inl 2))^[k] 1 = 7) := by
  have v2 : (2 : ZMod (2 * h + 3)).val = 2 := by rw [gapc_two, gapc_val_nat h 2 (by omega)]
  have v1 : (1 : ZMod (2 * h + 3)).val = 1 := by rw [gapc_one, gapc_val_nat h 1 (by omega)]
  obtain ⟨p1, p2, p3⟩ := (gapData h hh).split_inl 2 2 1 (fun i => gapInA h i.val)
    (by show gapInA h _; rw [v2]; unfold gapInA; omega)
    (by show ¬ gapInA h _; rw [v1]; unfold gapInA; omega)
    (fun i => by
      show gapInA h _ ↔ gapInA h _
      rw [gapG_val, v2]; exact gapc_nat_A h hh i.val (ZMod.val_lt i))
    (fun i hi => by
      apply gapc_reach; rw [v2]
      exact (gapc_nat_split h hh i.val (ZMod.val_lt i)).1 hi)
    (fun i hi => by
      apply gapc_reach; rw [v1, v2]
      exact (gapc_nat_split h hh i.val (ZMod.val_lt i)).2 hi)
  have P2 : (gapData h hh).P 2 = 2 := by
    apply ZMod.val_injective
    show (gapL h (gapPn h) 2).val = _
    rw [gapP_val, v2]; unfold gapPn; rw [if_pos (by omega)]
  have P1 : (gapData h hh).P 1 = 1 := by
    apply ZMod.val_injective
    show (gapL h (gapPn h) 1).val = _
    rw [gapP_val, v1]; unfold gapPn; rw [if_pos (by omega)]
  have e0 : (2 : ZMod (2 * h + 3)) - (gapData h hh).P 2 = 0 := by rw [P2, sub_self]
  have e1 : (2 : ZMod (2 * h + 3)) - (gapData h hh).P 1 = 1 := by rw [P1]; norm_num
  have e7 : (2 : ZMod (2 * h + 3)) - (gapData h hh).P ((h + 5 : ℕ) : ZMod (2 * h + 3)) = 7 := by
    have hP : (gapData h hh).P ((h + 5 : ℕ) : ZMod (2 * h + 3)) = ((2 * h - 2 : ℕ) : ZMod (2 * h + 3)) := by
      show ((gapPn h (((h + 5 : ℕ) : ZMod (2 * h + 3)).val) : ℕ) : ZMod (2 * h + 3)) = _
      rw [gapc_val_nat h (h + 5) (by omega)]
      unfold gapPn; rw [if_neg (by omega)]
      congr 1; omega
    have hz : ((2 * h + 3 : ℕ) : ZMod (2 * h + 3)) = 0 := ZMod.natCast_self _
    rw [hP, Nat.cast_sub (by omega)]
    push_cast at hz ⊢
    linear_combination -hz
  rw [e0, e1] at p1 p2
  rw [e1] at p3
  refine ⟨p1, p2, ?_⟩
  have := p3 ((h + 5 : ℕ) : ZMod (2 * h + 3))
    (by show ¬ gapInA h _; rw [gapc_val_nat h (h + 5) (by omega)]; unfold gapInA; omega)
  rwa [e7] at this

end WhiteGenus
