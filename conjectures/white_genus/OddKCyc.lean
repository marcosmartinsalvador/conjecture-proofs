import conjectures.white_genus.OddKData

/-!
# The switched translated system: one cycle of rows around every residue other than `2`

Setting of `OddKData.lean`: `m = 2 h + 1`, `k` odd, `3 ≤ k ≤ h - 1`, `T = okData h k _ _`,
`S = okSys h k _ _ = T.sys`. By `TransPre.mcyc_inl`, the rows around the residue `b` form one
cycle as soon as the map `i ↦ μ b i + 1` on the positions is one cycle, with a certificate
`cy`, `cyinv` (`cy (cyinv i) = i` and `μ b (cy j) + 1 = cy (j + 1)`).

Every residue `b ≠ 2` is a head or a tail (`okHead b.val ∨ okTail b.val`: `0` is a tail, `1`
is a head, an odd number `≥ 3` is a tail, an even number `≥ 4` is a head), and never both.

* `b` a head: `okMun h k b i` is `2` for `i = h + 1`, `1` for `i = h + 2`, and `okMu0 h k i`
  otherwise. The cycle of `i ↦ μ b i + 1`, starting at `0`:
  `0, 1, h+2, 2, h+3, 4, h+5, 6, …, k-1, h+k, k+1, k+2, …, h, h+1, 3, h+4, 5, h+6, …, k-2,
  h+k-1, k, h+k+1, h+k+2, …, m-1`.
  The `j`-th entry is `okCyH h k j` and the place of `x` in the list is `okCyHinv h k x`.
* `b` a tail: `okMun h k b i` is `h + 2` for `i = 1`, `h + 1` for `i = 2`, and `okMu0 h k i`
  otherwise. The cycle, starting at `0`:
  `0, 1, h+3, 4, h+5, 6, …, k-1, h+k, k+1, k+2, …, h, h+1, 2, h+2, 3, h+4, 5, …, k-2, h+k-1,
  k, h+k+1, …, m-1`.
  The `j`-th entry is `okCyT h k j` and the place of `x` is `okCyTinv h k x`.

Facts in natural numbers (tested by machine for all odd `m ≤ 43` and all admissible `k`), for
`b < m` a head, `j, x < m = 2 h + 1`:
* `okCyH h k j < m`, `okCyHinv h k x < m`, `okCyH h k (okCyHinv h k x) = x`;
* if `j + 1 < m`: `okMun h k b (okCyH h k j) + 1 = okCyH h k (j + 1)`;
* `okMun h k b (okCyH h k (2 * h)) + 1 = 2 * h + 1` and `okCyH h k 0 = 0`;
and the same with `T` in place of `H` for `b` a tail. Each is a case distinction that
`unfold …; split_ifs <;> omega` should settle (use `k % 2 = 1`, `3 ≤ k`, `k + 1 ≤ h`;
if `omega` struggles with the parities, first write `k = 2 * q + 1` or split on `j % 2`).
The lifting to `ZMod (2 h + 1)` is as in `cy_succ` of `evData` in `Even.lean`
(`okL`, `ok_val_cast`, `ok_succ`, `ok_self`, `okMu_val` from `OddKData.lean`).
-/

namespace WhiteGenus

def okCyH (h k j : ℕ) : ℕ :=
  if j ≤ 1 then j
  else if j = 2 then h + 2
  else if j ≤ k + 1 then (if j % 2 = 1 then j - 1 else h + j - 1)
  else if j ≤ h + 2 then j - 1
  else if j ≤ h + k then (if (j - h) % 2 = 1 then j - h else j)
  else j

def okCyHinv (h k x : ℕ) : ℕ :=
  if x ≤ 1 then x
  else if x = h + 2 then 2
  else if x ≤ k ∧ x % 2 = 0 then x + 1
  else if x ≤ k then x + h
  else if x ≤ h + 1 then x + 1
  else if x ≤ h + k ∧ (x - h) % 2 = 1 then x - h + 1
  else x

def okCyT (h k j : ℕ) : ℕ :=
  if j ≤ 1 then j
  else if j ≤ k then (if j % 2 = 0 then h + j + 1 else j + 1)
  else if j ≤ h then j + 1
  else if j = h + 1 then 2
  else if j ≤ h + k then (if (j - h) % 2 = 0 then j else j - h)
  else j

def okCyTinv (h k x : ℕ) : ℕ :=
  if x ≤ 1 then x
  else if x = 2 then h + 1
  else if x ≤ k ∧ x % 2 = 1 then x + h
  else if x ≤ k then x - 1
  else if x ≤ h + 1 then x - 1
  else if x ≤ h + k ∧ (x - h) % 2 = 1 then x - h - 1
  else x

private def okc_gH (h k i : ℕ) : ℕ := if i = h + 1 then 2 else if i = h + 2 then 1 else okMu0 h k i
private def okc_gT (h k i : ℕ) : ℕ := if i = 1 then h + 2 else if i = 2 then h + 1 else okMu0 h k i

set_option maxHeartbeats 1000000 in
private lemma okc_H1 (h k : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1) (j : ℕ) (hj : j < 2 * h + 1) :
    okCyH h k j < 2 * h + 1 := by unfold okCyH; split_ifs <;> omega
set_option maxHeartbeats 1000000 in
private lemma okc_H2 (h k : ℕ) (hk : k + 1 ≤ h) (hko : k % 2 = 1) (j : ℕ) (hj : j < 2 * h + 1) :
    okCyHinv h k j < 2 * h + 1 := by unfold okCyHinv; split_ifs <;> omega
set_option maxHeartbeats 1000000 in
private lemma okc_H3 (h k : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1) (x : ℕ) (hx : x < 2 * h + 1) :
    okCyH h k (okCyHinv h k x) = x := by
  unfold okCyHinv; split_ifs <;> (unfold okCyH; split_ifs <;> omega)
set_option maxHeartbeats 1000000 in
private lemma okc_H4 (h k : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1) (j : ℕ) (hj : j + 1 < 2 * h + 1) :
    okc_gH h k (okCyH h k j) + 1 = okCyH h k (j + 1) := by unfold okc_gH okMu0 okCyH; split_ifs <;> omega
set_option maxHeartbeats 1000000 in
private lemma okc_T1 (h k : ℕ) (hk : k + 1 ≤ h) (hko : k % 2 = 1) (j : ℕ) (hj : j < 2 * h + 1) :
    okCyT h k j < 2 * h + 1 := by unfold okCyT; split_ifs <;> omega
set_option maxHeartbeats 1000000 in
private lemma okc_T2 (h k : ℕ) (hk : k + 1 ≤ h) (hko : k % 2 = 1) (j : ℕ) (hj : j < 2 * h + 1) :
    okCyTinv h k j < 2 * h + 1 := by unfold okCyTinv; split_ifs <;> omega
set_option maxHeartbeats 1000000 in
private lemma okc_T3 (h k : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1) (x : ℕ) (hx : x < 2 * h + 1) :
    okCyT h k (okCyTinv h k x) = x := by
  unfold okCyTinv; split_ifs <;> (unfold okCyT; split_ifs <;> omega)
set_option maxHeartbeats 1000000 in
private lemma okc_T4 (h k : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1) (j : ℕ) (hj : j + 1 < 2 * h + 1) :
    okc_gT h k (okCyT h k j) + 1 = okCyT h k (j + 1) := by unfold okc_gT okMu0 okCyT; split_ifs <;> omega


private lemma okc_H5 (h k : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) : okc_gH h k (okCyH h k (2 * h)) + 1 = 2 * h + 1 := by
  rw [show okCyH h k (2 * h) = 2 * h by unfold okCyH; split_ifs <;> omega]
  unfold okc_gH okMu0; split_ifs <;> omega

private lemma okc_H6 (h k : ℕ) : okCyH h k 0 = 0 := by unfold okCyH; simp

private lemma okc_T5 (h k : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) : okc_gT h k (okCyT h k (2 * h)) + 1 = 2 * h + 1 := by
  rw [show okCyT h k (2 * h) = 2 * h by unfold okCyT; split_ifs <;> omega]
  unfold okc_gT okMu0; split_ifs <;> omega

private lemma okc_T6 (h k : ℕ) : okCyT h k 0 = 0 := by unfold okCyT; simp

private lemma okc_lift (h : ℕ) (g cy cyi : ℕ → ℕ) (hcy : ∀ j < 2 * h + 1, cy j < 2 * h + 1)
    (hcyi : ∀ x < 2 * h + 1, cyi x < 2 * h + 1) (hinv : ∀ x < 2 * h + 1, cy (cyi x) = x)
    (hs : ∀ j, j + 1 < 2 * h + 1 → g (cy j) + 1 = cy (j + 1))
    (hl : g (cy (2 * h)) + 1 = 2 * h + 1) (h0 : cy 0 = 0) :
    (∀ i, okL h cy (okL h cyi i) = i) ∧
      ∀ j : ZMod (2 * h + 1), ((g (okL h cy j).val : ℕ) : ZMod (2 * h + 1)) + 1 = okL h cy (j + 1) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · unfold okL
    rw [ok_val_cast (hcyi _ (ZMod.val_lt i)), hinv _ (ZMod.val_lt i), ZMod.natCast_zmod_val]
  · have hx := ZMod.val_lt j
    unfold okL
    rw [ok_val_cast (hcy _ hx), ok_succ j]
    generalize j.val = x at hx ⊢
    rcases Nat.lt_or_ge (x + 1) (2 * h + 1) with h1 | h1
    · rw [ok_val_cast h1, ← hs x h1]; push_cast; rfl
    · have hx2 : x = 2 * h := by omega
      subst hx2
      rw [show ((2 * h + 1 : ℕ) : ZMod (2 * h + 1)).val = 0 by
          rw [ZMod.val_natCast, Nat.mod_self], h0,
        show ((g (cy (2 * h)) : ℕ) : ZMod (2 * h + 1)) + 1 = ((g (cy (2 * h)) + 1 : ℕ) : ZMod (2 * h + 1)) by
          push_cast; rfl, hl, ok_self]
      simp

private lemma okc_ht (h : ℕ) (b : ZMod (2 * h + 1)) (hb : b ≠ 2) :
    okHead b.val ∨ okTail b.val := by
  by_contra H
  have h2 : b.val = 2 := by unfold okHead okTail at H; omega
  apply hb
  rw [← ZMod.natCast_zmod_val b, h2]; rfl

private lemma okc_munH (h k x i : ℕ) (hx : okHead x) : okMun h k x i = okc_gH h k i := by
  have nt : ¬ okTail x := by unfold okTail; unfold okHead at hx; omega
  simp only [okMun, nt, hx, false_and, true_and, ite_false]
  rfl

private lemma okc_munT (h k x i : ℕ) (hx : okTail x) : okMun h k x i = okc_gT h k i := by
  have nt : ¬ okHead x := by unfold okHead; unfold okTail at hx; omega
  simp only [okMun, nt, hx, false_and, true_and, ite_false]
  rfl

/-- Around every residue other than `2` the rows of the switched system form one cycle. -/
theorem ok_mcyc (h k : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1)
    (b : ZMod (2 * h + 1)) (hb : b ≠ 2) (r t : ZMod (2 * h + 1)) :
    ∃ i : ℕ, (fun x => (okSys h k hk (by omega)).mate x (Sum.inl b))^[i] r = t := by
  show ∃ i : ℕ, (fun x => (okData h k hk (by omega)).sys.mate x (Sum.inl b))^[i] r = t
  rcases okc_ht h b hb with hH | hT
  · obtain ⟨h1, h2⟩ := okc_lift h (okc_gH h k) (okCyH h k) (okCyHinv h k)
      (okc_H1 h k hk hk3 hko) (okc_H2 h k hk hko) (okc_H3 h k hk hk3 hko)
      (okc_H4 h k hk hk3 hko)
      (okc_H5 h k hk hk3) (okc_H6 h k)
    refine TransPre.mcyc_inl (okData h k hk (by omega)) b _ _ h1 (fun j => ?_) r t
    show ((okMun h k b.val (okL h (okCyH h k) j).val : ℕ) : ZMod (2 * h + 1)) + 1 = _
    rw [okc_munH h k _ _ hH]
    exact h2 j
  · obtain ⟨h1, h2⟩ := okc_lift h (okc_gT h k) (okCyT h k) (okCyTinv h k)
      (okc_T1 h k hk hko) (okc_T2 h k hk hko) (okc_T3 h k hk hk3 hko)
      (okc_T4 h k hk hk3 hko)
      (okc_T5 h k hk hk3) (okc_T6 h k)
    refine TransPre.mcyc_inl (okData h k hk (by omega)) b _ _ h1 (fun j => ?_) r t
    show ((okMun h k b.val (okL h (okCyT h k) j).val : ℕ) : ZMod (2 * h + 1)) + 1 = _
    rw [okc_munT h k _ _ hT]
    exact h2 j


end WhiteGenus
