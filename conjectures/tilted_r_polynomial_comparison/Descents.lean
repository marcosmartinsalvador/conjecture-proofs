import conjectures.tilted_r_polynomial_comparison.Order

/-!
# `a`-descents: Lemma 7 of PROOF.md and the lifting property (C5)

Throughout `α = simple k h` and `w s = mulRefl w α`. `k ∈ Des_a(w)` / `Asc_a(w)` are
`IsDesA a w k h` / `IsAscA a w k h` (GGG `def:ascdes`); both include `a_k = a_{k+1}`.

* `lenA a w = ℓ_a(w)`, the `a`-tilted length (GGG `def:a-tilted-length`), used only as an
  induction measure: `lenA_of_des` is the last clause of Lemma 7(i).
* `lessA_of_des`: Lemma 7(i), `w s ≲_a w` for `k ∈ Des_a(w)`.
* `lessA_ss`: Lemma 7(ii).
* `lift`: GGG `thm:lifting` (Thm 3.23; C5 of PROOF.md).

The proofs of `lessA_of_des`, `lessA_ss` and `lift` only touch the prefix of length `k + 1`
(`pre_mulRefl_simple`), where `a_k = a_{k+1} =: r` is a lowest point for the lengths
`k, k+1, k+2` (by `lessA_iff`); they are best done in the counting form `isLow_iff_count`,
with the initial segments `I_c = {x | keyR r x < c}` of `≤_r`, as in PROOF.md's proof of
Lemma 7(ii).
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-! ### `w s` on positions -/

theorem ms_apply (w : Perm n) (k : Fin n) (h : k.val + 1 < n) (p : Fin n) :
    mulRefl w (simple k h) p = w (Equiv.swap k ⟨k.val + 1, h⟩ p) := rfl

theorem ms_apply_fst (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    mulRefl w (simple k h) k = w ⟨k.val + 1, h⟩ := by
  rw [ms_apply, Equiv.swap_apply_left]

theorem ms_apply_snd (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    mulRefl w (simple k h) ⟨k.val + 1, h⟩ = w k := by
  rw [ms_apply, Equiv.swap_apply_right]

/-- The `a`-tilted length `ℓ_a(w) = #{(i, j) | i < j, w_i >_{a_i} w_j}` (GGG
`def:a-tilted-length`). -/
def lenA (a : Fin n → Fin n) (w : Perm n) : ℕ :=
  (univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ keyR (a p.1) (w p.2) < keyR (a p.1) (w p.1)).card

theorem lenA_le (a : Fin n → Fin n) (w : Perm n) : lenA a w ≤ n * n := by
  unfold lenA
  calc _ ≤ Fintype.card (Fin n × Fin n) := card_le_univ _
    _ = n * n := by simp

/-- If `a_k = a_{k+1}`, every `w` has `k ∈ Des_a(w)` or `k ∈ Asc_a(w)` (`keyR` is injective and
`w_k ≠ w_{k+1}`). -/
theorem des_or_asc {a : Fin n → Fin n} {k : Fin n} {h : k.val + 1 < n}
    (hak : a k = a ⟨k.val + 1, h⟩) (w : Perm n) : IsDesA a w k h ∨ IsAscA a w k h := by
  have hne : w k ≠ w ⟨k.val + 1, h⟩ := by
    intro he
    have := congrArg Fin.val (w.injective he)
    simp at this
  have hk : keyR (a k) (w k) ≠ keyR (a k) (w ⟨k.val + 1, h⟩) := fun he =>
    hne (keyR_injective _ he)
  rcases Nat.lt_or_gt_of_ne hk with hlt | hlt
  · exact Or.inr ⟨hak, hlt⟩
  · exact Or.inl ⟨hak, hlt⟩

/-- `k ∈ Asc_a(w) ↔ k ∈ Des_a(w s)`. -/
theorem isAscA_iff_isDesA (a : Fin n → Fin n) (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    IsAscA a w k h ↔ IsDesA a (mulRefl w (simple k h)) k h := by
  unfold IsAscA IsDesA
  rw [ms_apply_fst, ms_apply_snd]

/-! ### Helper facts on `w s` and prefix sets -/

/-- Number of elements of `X` in the initial segment `{x | keyR r x < c}` of `≤_r`. -/
theorem fcard_insert (r : Fin n) (c : ℕ) {x : Fin n} {A : Finset (Fin n)} (hx : x ∉ A) :
    ((insert x A).filter fun y => keyR r y < c).card =
      (A.filter fun y => keyR r y < c).card + if keyR r x < c then 1 else 0 := by
  rw [filter_insert]
  split_ifs with hc
  · rw [card_insert_of_notMem]
    simp [hx]
  · simp

theorem isLow_pre_iff {r : Fin n} (u v : Perm n) (p : ℕ) :
    IsLow r (pre u p) (pre v p) ↔ ∀ c : ℕ,
      ((pre v p).filter fun x => keyR r x < c).card ≤
        ((pre u p).filter fun x => keyR r x < c).card :=
  isLow_iff_count (by rw [card_pre, card_pre])

theorem mem_pre_k (w : Perm n) (k : Fin n) : w k ∉ pre w k.val := not_mem_pre_self w k

theorem mem_pre_k1 (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    w ⟨k.val + 1, h⟩ ∉ pre w k.val := by
  rw [mem_pre]
  simp

theorem mem_pre_k1' (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    w ⟨k.val + 1, h⟩ ∉ insert (w k) (pre w k.val) := by
  rw [mem_insert, not_or]
  refine ⟨?_, mem_pre_k1 w k h⟩
  intro he
  have := congrArg Fin.val (w.injective he)
  simp at this

theorem fpre1 (r : Fin n) (c : ℕ) (w : Perm n) (k : Fin n) :
    ((pre w (k.val + 1)).filter fun x => keyR r x < c).card =
      ((pre w k.val).filter fun x => keyR r x < c).card + if keyR r (w k) < c then 1 else 0 := by
  rw [pre_succ, fcard_insert r c (mem_pre_k w k)]

theorem fpre2 (r : Fin n) (c : ℕ) (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    ((pre w (k.val + 1 + 1)).filter fun x => keyR r x < c).card =
      ((pre w k.val).filter fun x => keyR r x < c).card + (if keyR r (w k) < c then 1 else 0)
        + if keyR r (w ⟨k.val + 1, h⟩) < c then 1 else 0 := by
  have e : pre w (k.val + 1 + 1) = insert (w ⟨k.val + 1, h⟩) (insert (w k) (pre w k.val)) := by
    rw [← pre_succ w k]
    exact pre_succ w ⟨k.val + 1, h⟩
  rw [e, fcard_insert r c (mem_pre_k1' w k h), fcard_insert r c (mem_pre_k w k)]

theorem fpres (r : Fin n) (c : ℕ) (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    ((pre (mulRefl w (simple k h)) (k.val + 1)).filter fun x => keyR r x < c).card =
      ((pre w k.val).filter fun x => keyR r x < c).card
        + if keyR r (w ⟨k.val + 1, h⟩) < c then 1 else 0 := by
  rw [pre_succ, pre_mulRefl_simple w k h (by omega), ms_apply_fst,
    fcard_insert r c (mem_pre_k1 w k h)]

/-- Only the prefix of length `k + 1` matters: if `u', v'` have the same prefix sets as
`u, v` except possibly for length `k + 1`, `a_k = a_{k+1}`, `u ≲_a v`, and `a_k` is a lowest
point for the new prefix sets of length `k + 1`, then `u' ≲_a v'`. -/
theorem lessA_of_mid {a : Fin n → Fin n} {u v u' v' : Perm n} {k : Fin n} (h : k.val + 1 < n)
    (hak : a k = a ⟨k.val + 1, h⟩) (huv : lessA a u v)
    (hu : ∀ p, p ≠ k.val + 1 → pre u' p = pre u p) (hv : ∀ p, p ≠ k.val + 1 → pre v' p = pre v p)
    (hmid : IsLow (a k) (pre u' (k.val + 1)) (pre v' (k.val + 1))) : lessA a u' v' := by
  rw [lessA_iff] at huv ⊢
  intro j
  by_cases hj : j = k
  · subst hj
    refine ⟨?_, hmid⟩
    rw [hu _ (by omega), hv _ (by omega)]
    exact (huv j).1
  by_cases hj' : j.val = k.val + 1
  · have hjk : j = ⟨k.val + 1, h⟩ := Fin.ext hj'
    subst hjk
    refine ⟨?_, ?_⟩
    · rw [← hak]
      exact hmid
    · have hp : (⟨k.val + 1, h⟩ : Fin n).val + 1 ≠ k.val + 1 := by
        show k.val + 1 + 1 ≠ k.val + 1
        omega
      rw [hu _ hp, hv _ hp]
      exact (huv _).2
  · have h1 : j.val ≠ k.val + 1 := hj'
    have h2 : j.val + 1 ≠ k.val + 1 := fun e => hj (Fin.ext (by omega))
    rw [hu _ h1, hv _ h1, hu _ h2, hv _ h2]
    exact huv j

theorem pre_ms (w : Perm n) (k : Fin n) (h : k.val + 1 < n) :
    ∀ p, p ≠ k.val + 1 → pre (mulRefl w (simple k h)) p = pre w p :=
  fun _ hp => pre_mulRefl_simple w k h hp

/-- The three lowest-point conditions of `u ≲_a v` around `k` (with `a_k = a_{k+1}`), in
counting form. -/
theorem counts_of_lessA {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (hak : a k = a ⟨k.val + 1, h⟩) (huv : lessA a u v) (c : ℕ) :
    ((pre v k.val).filter fun x => keyR (a k) x < c).card ≤
        ((pre u k.val).filter fun x => keyR (a k) x < c).card ∧
    ((pre v k.val).filter fun x => keyR (a k) x < c).card
          + (if keyR (a k) (v k) < c then 1 else 0) ≤
        ((pre u k.val).filter fun x => keyR (a k) x < c).card
          + (if keyR (a k) (u k) < c then 1 else 0) ∧
    ((pre v k.val).filter fun x => keyR (a k) x < c).card
          + (if keyR (a k) (v k) < c then 1 else 0)
          + (if keyR (a k) (v ⟨k.val + 1, h⟩) < c then 1 else 0) ≤
        ((pre u k.val).filter fun x => keyR (a k) x < c).card
          + (if keyR (a k) (u k) < c then 1 else 0)
          + (if keyR (a k) (u ⟨k.val + 1, h⟩) < c then 1 else 0) := by
  rw [lessA_iff] at huv
  obtain ⟨H0, H1⟩ := huv k
  have H2 : IsLow (a k) (pre u (k.val + 1 + 1)) (pre v (k.val + 1 + 1)) := by
    have := (huv ⟨k.val + 1, h⟩).2
    rw [← hak] at this
    exact this
  rw [isLow_pre_iff] at H0 H1 H2
  have h0 := H0 c
  have h1 := H1 c
  have h2 := H2 c
  rw [fpre1, fpre1] at h1
  rw [fpre2 _ _ _ _ h, fpre2 _ _ _ _ h] at h2
  exact ⟨h0, h1, h2⟩

/-- Lemma 7(i) of PROOF.md: if `k ∈ Des_a(w)` then `w s ≲_a w`. Only the prefix of length
`k + 1` changes, and there `w_k` is replaced by the `≤_r`-smaller `w_{k+1}`; the prefix of
length `k` and `k + 2` are unchanged (and `r` is lowest for `p(A, A)`). -/
theorem lessA_of_des {a : Fin n → Fin n} {w : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (hd : IsDesA a w k h) : lessA a (mulRefl w (simple k h)) w := by
  obtain ⟨hak, hlt⟩ := hd
  refine lessA_of_mid h hak (lessA_refl a w) (pre_ms w k h) (fun _ _ => rfl) ?_
  rw [isLow_pre_iff]
  intro c
  rw [fpres _ _ _ _ h, fpre1]
  split_ifs <;> omega

/-- `a ∘ s_k = a` when `a_k = a_{k+1}`. -/
theorem swap_fix_a {a : Fin n → Fin n} {k : Fin n} {h : k.val + 1 < n}
    (hak : a k = a ⟨k.val + 1, h⟩) (i : Fin n) : a (Equiv.swap k ⟨k.val + 1, h⟩ i) = a i := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hak]
  · rw [h2, hak]
  · rfl

/-- `s_k` preserves `i < j` unless `(i, j) = (k, k+1)`. -/
theorem swap_lt {k : Fin n} (h : k.val + 1 < n) {i j : Fin n} (hij : i < j)
    (hne : ¬ (i = k ∧ j = ⟨k.val + 1, h⟩)) :
    Equiv.swap k ⟨k.val + 1, h⟩ i < Equiv.swap k ⟨k.val + 1, h⟩ j := by
  rw [Fin.lt_def] at hij
  simp only [Fin.ext_iff] at hne
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega

/-- Last clause of Lemma 7(i): `ℓ_a(w s) = ℓ_a(w) - 1` for `k ∈ Des_a(w)`. Pairs not involving
both positions `k, k+1` are permuted among themselves with the same comparison order (this
uses `a_k = a_{k+1}` for pairs `(k, j)`, `(k+1, j)` with `j > k + 1`); the pair `(k, k+1)` is an
`a`-inversion of `w` and not of `w s`. -/
theorem lenA_of_des {a : Fin n → Fin n} {w : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (hd : IsDesA a w k h) : lenA a (mulRefl w (simple k h)) + 1 = lenA a w := by
  obtain ⟨hak, hlt⟩ := hd
  have hmem : ((k, ⟨k.val + 1, h⟩) : Fin n × Fin n) ∈ univ.filter (fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ keyR (a p.1) (w p.2) < keyR (a p.1) (w p.1)) :=
    mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (Nat.lt_succ_self _), hlt⟩
  unfold lenA
  rw [← card_erase_add_one hmem]
  congr 1
  apply card_equiv (Equiv.prodCongr (Equiv.swap k ⟨k.val + 1, h⟩) (Equiv.swap k ⟨k.val + 1, h⟩))
  rintro ⟨i, j⟩
  simp only [mem_filter, mem_univ, true_and, mem_erase, Equiv.prodCongr_apply, Prod.map,
    ne_eq, Prod.mk.injEq]
  simp only [ms_apply, swap_fix_a hak]
  constructor
  · rintro ⟨hij, hkey⟩
    have hne : ¬ (i = k ∧ j = ⟨k.val + 1, h⟩) := by
      rintro ⟨rfl, rfl⟩
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hkey
      omega
    refine ⟨?_, swap_lt h hij hne, hkey⟩
    rintro ⟨h1, h2⟩
    have e1 := congrArg (Equiv.swap k ⟨k.val + 1, h⟩) h1
    have e2 := congrArg (Equiv.swap k ⟨k.val + 1, h⟩) h2
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at e1
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at e2
    subst e1 e2
    rw [Fin.lt_def] at hij
    simp at hij
  · rintro ⟨hne, hij, hkey⟩
    refine ⟨?_, hkey⟩
    have := swap_lt h hij (by
      rintro ⟨h1, h2⟩
      exact hne ⟨h1, h2⟩)
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_self] at this

/-- Lemma 7(ii) of PROOF.md: if `u ≲_a v` and `k ∈ Des_a(u)`, then `u s ≲_a v s`.

Proof (PROOF.md): only `us[k+1] ≤_r vs[k+1]` needs proof (`r = a_k = a_{k+1}`). For an
initial segment `I` of `≤_r` and `f_X = #(X ∩ I)`, one needs
`f_{u[k]} + [u_{k+1} ∈ I] ≥ f_{v[k]} + [v_{k+1} ∈ I]`; this follows from
`f_{u[k]} ≥ f_{v[k]}` unless `v_{k+1} ∈ I`, `u_{k+1} ∉ I`, and then `u_k ∉ I` too
(`u_k >_r u_{k+1}`), so `f_{u[k]} = f_{u[k+2]} ≥ f_{v[k+2]} ≥ f_{v[k]} + 1`. -/
theorem lessA_ss {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hu : IsDesA a u k h) :
    lessA a (mulRefl u (simple k h)) (mulRefl v (simple k h)) := by
  obtain ⟨hak, hlt⟩ := hu
  refine lessA_of_mid h hak huv (pre_ms u k h) (pre_ms v k h) ?_
  rw [isLow_pre_iff]
  intro c
  obtain ⟨h0, h1, h2⟩ := counts_of_lessA hak huv c
  rw [fpres _ _ _ _ h, fpres _ _ _ _ h]
  split_ifs at h0 h1 h2 ⊢ <;> omega

/-- The lifting property, GGG `thm:lifting` (Thm 3.23; C5 of PROOF.md): if `u ≲_a v` and
`k ∈ Des_a(v) ∩ Asc_a(u)`, then `u s ≲_a v` and `u ≲_a v s`.

Proof sketch (counting form, `r = a_k = a_{k+1}`, `A = u[k]`, `C = v[k]`, `x = u_k <_r x' =
u_{k+1}`, `y = v_k >_r y' = v_{k+1}`; given `A ⪯ C`, `A + x ⪯ C + y`, `A + x + x' ⪯ C + y + y'`
where `X ⪯ Y` means `#(X ∩ I) ≥ #(Y ∩ I)` for all initial segments `I` of `≤_r`):
`A + x ⪯ C + y'`: the only problem is `y' ∈ I`, `y ∉ I`; if `x ∈ I` use `A ⪯ C`, otherwise
`x' ∉ I` and `#((A+x) ∩ I) = #((A+x+x') ∩ I) ≥ #((C+y+y') ∩ I) = #((C+y') ∩ I)`.
`A + x' ⪯ C + y`: if `x' ∈ I` then `x ∈ I` and use `A + x ⪯ C + y`; if `x', y ∉ I` use
`A ⪯ C`; if `x' ∉ I`, `y ∈ I` then `y' ∈ I` and `#(A ∩ I) + 1 ≥ #((A+x+x') ∩ I) ≥ #(C ∩ I) + 2`. -/
theorem lift {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (huv : lessA a u v) (hv : IsDesA a v k h) (hu : IsAscA a u k h) :
    lessA a (mulRefl u (simple k h)) v ∧ lessA a u (mulRefl v (simple k h)) := by
  obtain ⟨hak, hltv⟩ := hv
  obtain ⟨-, hltu⟩ := hu
  constructor
  · refine lessA_of_mid h hak huv (pre_ms u k h) (fun _ _ => rfl) ?_
    rw [isLow_pre_iff]
    intro c
    obtain ⟨h0, h1, h2⟩ := counts_of_lessA hak huv c
    rw [fpres _ _ _ _ h, fpre1]
    split_ifs at h0 h1 h2 ⊢ <;> omega
  · refine lessA_of_mid h hak huv (fun _ _ => rfl) (pre_ms v k h) ?_
    rw [isLow_pre_iff]
    intro c
    obtain ⟨h0, h1, h2⟩ := counts_of_lessA hak huv c
    rw [fpres _ _ _ _ h, fpre1]
    split_ifs at h0 h1 h2 ⊢ <;> omega

end TiltedCore
