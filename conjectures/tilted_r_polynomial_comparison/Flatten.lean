import conjectures.tilted_r_polynomial_comparison.Descents

/-!
# Flattening (GGG `def:flatten`, `lemma:u<flatten(a)v`; C6 of PROOF.md)

* `numJumps a = |Jump_a|`, `Jump_a = {j | a_j ≠ a_{j+1}}` with `a_{n+1} := 1` (`aNext`).
* `numJumps_flatten`: flattening removes exactly one jump (GGG, line after `def:flatten`).
* `lessA_flatten`: if `u ≲_a v` and `Des_a(v) = ∅` then `u ≲_{flatten a} v` (C6 with the
  argument of PROOF.md §4, rule (4): `v` is then `a`-flattenable).
* `eq_of_numJumps_zero`: with no jumps (`a = (1, …, 1)`, the Bruhat order) and no descent of
  `v`, `u ≲_a v` forces `u = v` (PROOF.md §4, rule (4)).

0-indexed: `j = min Jump_a`, `a_0 = ⋯ = a_j = r`, `r' = aNext a j ≠ r`;
`flatten a = r'` on `0..j` and `= a` after.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- `|Jump_a|`, with GGG's convention `a_{n+1} := 1` (`aNext`). -/
def numJumps (a : Fin n → Fin n) : ℕ := (univ.filter fun j => a j ≠ aNext a j).card

/-! ### Auxiliary facts (local to this file) -/

/-- The flattened sequence for an explicit jump position `j`. -/
def flAt (a : Fin n → Fin n) (j : Fin n) : Fin n → Fin n :=
  fun i => if i ≤ j then aNext a j else a i

theorem fl_flatten_eq {a : Fin n → Fin n}
    (hne : (univ.filter fun j => a j ≠ aNext a j).Nonempty) :
    flatten a = flAt a ((univ.filter fun j => a j ≠ aNext a j).min' hne) := by
  unfold flatten flAt
  rw [dif_pos hne]

theorem fl_aNext_of_lt (a : Fin n → Fin n) (i : Fin n) (h : i.val + 1 < n) :
    aNext a i = a ⟨i.val + 1, h⟩ := by
  unfold aNext; rw [dif_pos h]

theorem fl_min_props {a : Fin n → Fin n}
    (hne : (univ.filter fun j => a j ≠ aNext a j).Nonempty) :
    a ((univ.filter fun j => a j ≠ aNext a j).min' hne) ≠
        aNext a ((univ.filter fun j => a j ≠ aNext a j).min' hne) ∧
      ∀ i, i < (univ.filter fun j => a j ≠ aNext a j).min' hne → a i = aNext a i := by
  refine ⟨(mem_filter.1 (min'_mem _ hne)).2, ?_⟩
  intro i hi
  by_contra hc
  have hle := min'_le (univ.filter fun j => a j ≠ aNext a j) i (mem_filter.2 ⟨mem_univ _, hc⟩)
  exact absurd hi (not_lt.2 hle)

/-- Before the first jump the sequence is constant. -/
theorem fl_const_before {a : Fin n → Fin n} {j : Fin n}
    (hmin : ∀ i, i < j → a i = aNext a i) : ∀ i, i ≤ j → a i = a j := by
  suffices H : ∀ m : ℕ, ∀ i : Fin n, i.val + m = j.val → a i = a j by
    intro i hi
    rw [Fin.le_def] at hi
    exact H (j.val - i.val) i (by omega)
  intro m
  induction m with
  | zero =>
    intro i hi
    exact congrArg a (Fin.ext (by omega))
  | succ m ih =>
    intro i hi
    have hlt : i < j := by rw [Fin.lt_def]; omega
    have h1 : i.val + 1 < n := by have := j.isLt; omega
    rw [hmin i hlt, fl_aNext_of_lt a i h1]
    exact ih _ (by simp only; omega)

theorem fl_aNext_flAt (a : Fin n → Fin n) (j i : Fin n) :
    aNext (flAt a j) i = if i < j then aNext a j else aNext a i := by
  by_cases h : i.val + 1 < n
  · rw [fl_aNext_of_lt _ i h, fl_aNext_of_lt a i h]
    unfold flAt
    by_cases hij : i < j
    · rw [if_pos hij, if_pos]
      rw [Fin.le_def]; rw [Fin.lt_def] at hij; simp only; omega
    · rw [if_neg hij, if_neg]
      rw [Fin.le_def]; rw [Fin.lt_def] at hij; simp only; omega
  · have hij : ¬ i < j := by
      rw [Fin.lt_def]; have := j.isLt; omega
    rw [if_neg hij]
    unfold aNext
    rw [dif_neg h, dif_neg h]

/-- An increasing chain condition along consecutive positions propagates. -/
theorem fl_chain_lt (f : Fin n → ℕ) (b : ℕ)
    (hstep : ∀ (k : Fin n) (h : k.val + 1 < n), k.val + 1 ≤ b → f k < f ⟨k.val + 1, h⟩) :
    ∀ k k' : Fin n, k < k' → k'.val ≤ b → f k < f k' := by
  suffices H : ∀ d : ℕ, ∀ k k' : Fin n, k.val + d + 1 = k'.val → k'.val ≤ b → f k < f k' by
    intro k k' hlt hb
    rw [Fin.lt_def] at hlt
    exact H (k'.val - k.val - 1) k k' (by omega) hb
  intro d
  induction d with
  | zero =>
    intro k k' hk hb
    have h1 : k.val + 1 < n := by have := k'.isLt; omega
    have e : (⟨k.val + 1, h1⟩ : Fin n) = k' := Fin.ext (by simp only; omega)
    have := hstep k h1 (by omega)
    rw [e] at this
    exact this
  | succ d ih =>
    intro k k' hk hb
    have h1 : k.val + d + 1 < n := by have := k'.isLt; omega
    have h2 : k.val + d + 1 + 1 < n := by have := k'.isLt; omega
    have i1 := ih k ⟨k.val + d + 1, h1⟩ rfl (by simp only; omega)
    have i2 := hstep ⟨k.val + d + 1, h1⟩ h2 (by simp only; omega)
    have e : (⟨k.val + d + 1 + 1, h2⟩ : Fin n) = k' := Fin.ext (by simp only; omega)
    calc f k < f ⟨k.val + d + 1, h1⟩ := i1
      _ < f ⟨k.val + d + 1 + 1, h2⟩ := i2
      _ = f k' := congrArg f e

theorem fl_cnt_zero (X : Finset (Fin n)) : cnt X 0 = 0 := by
  simp [cnt]

theorem fl_cnt_n (X : Finset (Fin n)) : cnt X n = X.card := by
  unfold cnt
  rw [filter_true_of_mem]
  intro x _
  exact x.isLt

theorem fl_keyR_val (r x : Fin n) :
    r.val + keyR r x = x.val ∨ r.val + keyR r x = x.val + n := by
  unfold keyR
  have hx := x.isLt
  have hr := r.isLt
  by_cases h : r.val ≤ x.val
  · left
    rw [show x.val + n - r.val = (x.val - r.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The count over the initial segment `{x | x <_r r'}` of `≤_r` is the height difference
between `r` and `r'`. -/
theorem fl_card_seg_sub (r r' : Fin n) {A C : Finset (Fin n)} (hAC : A.card = C.card) :
    ((A.filter fun x => keyR r x < keyR r r').card : ℤ) -
        (C.filter fun x => keyR r x < keyR r r').card =
      ((cnt C r : ℤ) - cnt A r) - ((cnt C r' : ℤ) - cnt A r') := by
  have hc : keyR r r' ≤ n := (keyR_lt r r').le
  rw [card_filter_keyR_lt r A hc, card_filter_keyR_lt r C hc]
  have hr' := r'.isLt
  rcases fl_keyR_val r r' with h1 | h1
  · rw [if_pos (by omega), if_pos (by omega), h1]
    ring
  · by_cases h2 : r.val + keyR r r' ≤ n
    · have h0 : r'.val = 0 := by omega
      have h3 : r.val + keyR r r' = n := by omega
      rw [if_pos h2, if_pos h2, h3, fl_cnt_n, fl_cnt_n, h0, fl_cnt_zero, fl_cnt_zero, hAC]
      ring
    · rw [if_neg h2, if_neg h2, show r.val + keyR r r' - n = r'.val by omega, hAC]
      ring

/-- If `r` is lowest for `p(A, C)`, then `r'` is lowest iff the initial segment of `≤_r`
ending just before `r'` meets `A` and `C` equally often. -/
theorem fl_isLow_iff_seg {r r' : Fin n} {A C : Finset (Fin n)} (hAC : A.card = C.card)
    (hr : IsLow r A C) :
    IsLow r' A C ↔ (A.filter fun x => keyR r x < keyR r r').card =
      (C.filter fun x => keyR r x < keyR r r').card := by
  have hid := fl_card_seg_sub r r' hAC
  unfold IsLow at hr ⊢
  constructor
  · intro h'
    have : ((A.filter fun x => keyR r x < keyR r r').card : ℤ) =
        (C.filter fun x => keyR r x < keyR r r').card := by linarith
    exact_mod_cast this
  · intro he
    have : ((A.filter fun x => keyR r x < keyR r r').card : ℤ) =
        (C.filter fun x => keyR r x < keyR r r').card := by exact_mod_cast he
    linarith

theorem fl_isLow_self (r : Fin n) (A : Finset (Fin n)) : IsLow r A A := by
  unfold IsLow
  rw [depth_self]
  ring

theorem fl_pre_mono (w : Perm n) {p q : ℕ} (hpq : p ≤ q) : pre w p ⊆ pre w q := by
  intro x hx
  rw [mem_pre] at hx ⊢
  omega

/-! ### Main statements -/

/-- Flattening removes exactly the least jump: for `i < j` there was no jump and there is
none after; at `j` the new value `r'` equals `aNext a j = aNext (flatten a) j`; after `j`
nothing changes. -/
theorem numJumps_flatten {a : Fin n → Fin n} (h : numJumps a ≠ 0) :
    numJumps (flatten a) + 1 = numJumps a := by
  have hne : (univ.filter fun j => a j ≠ aNext a j).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply h
    unfold numJumps
    rw [he]
    rfl
  obtain ⟨hj, hmin⟩ := fl_min_props hne
  rw [fl_flatten_eq hne]
  set J := univ.filter fun j => a j ≠ aNext a j with hJ
  set j := J.min' hne with hjdef
  have key : (univ.filter fun i => flAt a j i ≠ aNext (flAt a j) i) = J.erase j := by
    ext i
    rw [mem_filter, mem_erase, hJ, mem_filter, fl_aNext_flAt]
    unfold flAt
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [if_pos hij.le, if_pos hij]
      simp [hmin i hij]
    · subst hij
      simp
    · rw [if_neg (not_le.2 hij), if_neg (not_lt.2 hij.le)]
      simp [hij.ne']
  have hJc : numJumps a = J.card := rfl
  rw [hJc]
  unfold numJumps
  rw [key, card_erase_of_mem (min'_mem J hne)]
  have : 0 < J.card := card_pos.2 hne
  omega

/-- C6 of PROOF.md (GGG `lemma:u<flatten(a)v`, in the case `Des_a(v) = ∅`): if `u ≲_a v` and
`v` has no `a`-descent, then `u ≲_{flatten a} v`. (If there is no jump, `flatten a = a`.)

Proof sketch (by `lessA_iff`; only the prefixes of length `p ≤ j + 1` matter, for which the
new point is `r'`): no descent gives `v_0 <_r v_1 <_r ⋯ <_r v_j`. The point `r'` is lowest for
length `j + 1` (it is `a_{j+1}`, or `0` when `j + 1 = n` and the path is flat). Let `I` be the
initial segment of `≤_r` that ends just before `r'` (`I = {x | keyR r x < keyR r r'}`); `r'`
is lowest for `(A, C)` (`r` being lowest) iff `#(A ∩ I) = #(C ∩ I)` (`card_filter_keyR_lt`).
With `m = #(v[j+1] ∩ I)`, sortedness gives `#(v[p] ∩ I) = min(p, m)`, and
`min(p, m) ≤ #(u[p] ∩ I) ≤ min(p, #(u[j+1] ∩ I)) = min(p, m)` for `p ≤ j + 1`. -/
theorem lessA_flatten {a : Fin n → Fin n} {u v : Perm n} (huv : lessA a u v)
    (hv : ∀ (k : Fin n) (h : k.val + 1 < n), ¬ IsDesA a v k h) : lessA (flatten a) u v := by
  by_cases hne : (univ.filter fun j => a j ≠ aNext a j).Nonempty
  swap
  · unfold flatten
    rw [dif_neg hne]
    exact huv
  obtain ⟨hj, hmin⟩ := fl_min_props hne
  rw [fl_flatten_eq hne]
  set J := univ.filter fun j => a j ≠ aNext a j with hJ
  set j := J.min' hne with hjdef
  have hconst := fl_const_before hmin
  rw [lessA_iff] at huv ⊢
  have hjn := j.isLt
  -- `r = a j` is lowest for all lengths `p ≤ j + 1`
  have F3 : ∀ p : ℕ, p ≤ j.val + 1 → IsLow (a j) (pre u p) (pre v p) := by
    intro p hp
    rcases Nat.lt_or_ge p (j.val + 1) with hp' | hp'
    · have h1 := (huv ⟨p, by omega⟩).1
      rw [hconst ⟨p, by omega⟩ (by rw [Fin.le_def]; simp only; omega)] at h1
      exact h1
    · have e : p = j.val + 1 := by omega
      subst e
      exact (huv j).2
  -- `r' = aNext a j` is lowest for length `j + 1`
  have F4 : IsLow (aNext a j) (pre u (j.val + 1)) (pre v (j.val + 1)) := by
    by_cases hj1 : j.val + 1 < n
    · have h1 := (huv ⟨j.val + 1, hj1⟩).1
      rw [fl_aNext_of_lt a j hj1]
      exact h1
    · have e : j.val + 1 = n := by omega
      rw [e, pre_of_le u le_rfl, pre_of_le v le_rfl]
      exact fl_isLow_self _ _
  -- `v_0 <_r v_1 <_r ⋯ <_r v_j`
  have F5 : ∀ k k' : Fin n, k < k' → k'.val ≤ j.val →
      keyR (a j) (v k) < keyR (a j) (v k') := by
    refine fl_chain_lt (fun i => keyR (a j) (v i)) j.val ?_
    intro k hk hkj
    have hk1 : a k = a j := hconst k (by rw [Fin.le_def]; omega)
    have hk2 : a ⟨k.val + 1, hk⟩ = a j := hconst _ (by rw [Fin.le_def]; simp only; omega)
    have hnd := hv k hk
    unfold IsDesA at hnd
    rw [hk1, hk2] at hnd
    have hle : keyR (a j) (v k) ≤ keyR (a j) (v ⟨k.val + 1, hk⟩) := by
      by_contra hc
      exact hnd ⟨rfl, not_le.1 hc⟩
    have hneq : keyR (a j) (v k) ≠ keyR (a j) (v ⟨k.val + 1, hk⟩) := by
      intro e
      have e2 := v.injective (keyR_injective _ e)
      have := congrArg Fin.val e2
      simp only at this
      omega
    exact lt_of_le_of_ne hle hneq
  have hcard : ∀ p, (pre u p).card = (pre v p).card := by
    intro p
    rw [card_pre, card_pre]
  have key : ∀ p : ℕ, p ≤ j.val + 1 → IsLow (aNext a j) (pre u p) (pre v p) := by
    intro p hp
    rw [fl_isLow_iff_seg (hcard p) (F3 p hp)]
    have hm := (fl_isLow_iff_seg (hcard _) (F3 _ le_rfl)).1 F4
    apply le_antisymm
    · by_cases hall : ∀ i : Fin n, i.val < p → keyR (a j) (v i) < keyR (a j) (aNext a j)
      · calc ((pre u p).filter fun x => keyR (a j) x < keyR (a j) (aNext a j)).card
            ≤ (pre u p).card := card_filter_le _ _
          _ = (pre v p).card := hcard p
          _ = ((pre v p).filter fun x => keyR (a j) x < keyR (a j) (aNext a j)).card := by
              rw [filter_true_of_mem]
              intro x hx
              rw [mem_pre] at hx
              have := hall (v.symm x) hx
              simpa using this
      · push_neg at hall
        obtain ⟨i0, hi0p, hi0⟩ := hall
        have hsub : ((pre v (j.val + 1)).filter fun x =>
              keyR (a j) x < keyR (a j) (aNext a j)) =
            ((pre v p).filter fun x => keyR (a j) x < keyR (a j) (aNext a j)) := by
          ext x
          simp only [mem_filter, mem_pre]
          constructor
          · rintro ⟨hx1, hx2⟩
            refine ⟨?_, hx2⟩
            by_contra hc
            push_neg at hc
            have h5 := F5 i0 (v.symm x) (by rw [Fin.lt_def]; omega) (by omega)
            simp only [Equiv.apply_symm_apply] at h5
            omega
          · rintro ⟨hx1, hx2⟩
            exact ⟨by omega, hx2⟩
        calc ((pre u p).filter fun x => keyR (a j) x < keyR (a j) (aNext a j)).card
            ≤ ((pre u (j.val + 1)).filter fun x =>
                keyR (a j) x < keyR (a j) (aNext a j)).card :=
              card_le_card (filter_subset_filter _ (fl_pre_mono u hp))
          _ = ((pre v (j.val + 1)).filter fun x =>
                keyR (a j) x < keyR (a j) (aNext a j)).card := hm
          _ = ((pre v p).filter fun x => keyR (a j) x < keyR (a j) (aNext a j)).card := by
              rw [hsub]
    · exact (isLow_iff_count (hcard p)).1 (F3 p hp) (keyR (a j) (aNext a j))
  intro i
  unfold flAt
  by_cases hij : i ≤ j
  · rw [if_pos hij]
    rw [Fin.le_def] at hij
    exact ⟨key _ (by omega), key _ (by omega)⟩
  · rw [if_neg hij]
    exact huv i

/-- No jump means `a = 0` (GGG's `(1, …, 1)`): then `≲_a` is the Bruhat order, no descent
means `v = id`, and `u ≲_a id` forces `u = id` (for each `p`, `0` being lowest for
`(u[p], {0, …, p-1})` gives `u[p] ⊇ {0, …, p-1}`). -/
theorem eq_of_numJumps_zero {a : Fin n → Fin n} {u v : Perm n} (huv : lessA a u v)
    (hv : ∀ (k : Fin n) (h : k.val + 1 < n), ¬ IsDesA a v k h) (h0 : numJumps a = 0) :
    u = v := by
  have hJ : ∀ j, a j = aNext a j := by
    intro j
    by_contra hc
    have hmem : j ∈ univ.filter fun j => a j ≠ aNext a j := mem_filter.2 ⟨mem_univ _, hc⟩
    unfold numJumps at h0
    rw [card_eq_zero] at h0
    rw [h0] at hmem
    simp at hmem
  have ha0 : ∀ j : Fin n, (a j).val = 0 := by
    suffices H : ∀ m : ℕ, ∀ j : Fin n, j.val + m + 1 = n → (a j).val = 0 by
      intro j
      have := j.isLt
      exact H (n - j.val - 1) j (by omega)
    intro m
    induction m with
    | zero =>
      intro j hj
      rw [hJ j]
      unfold aNext
      rw [dif_neg (by omega)]
    | succ m ih =>
      intro j hj
      have h1 : j.val + 1 < n := by omega
      rw [hJ j, fl_aNext_of_lt a j h1]
      exact ih _ (by simp only; omega)
  have hkey : ∀ j x : Fin n, keyR (a j) x = x.val := by
    intro j x
    unfold keyR
    rw [ha0 j, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  -- `v` is increasing, hence the identity
  have hvmono : StrictMono v := by
    intro k k' hkk'
    have hc := fl_chain_lt (fun i => (v i).val) n (by
      intro k hk _
      have hnd := hv k hk
      unfold IsDesA at hnd
      have haeq : a k = a ⟨k.val + 1, hk⟩ := Fin.ext (by rw [ha0, ha0])
      rw [hkey, hkey] at hnd
      have hle : (v k).val ≤ (v ⟨k.val + 1, hk⟩).val := by
        by_contra hc
        exact hnd ⟨haeq, not_le.1 hc⟩
      have hneq : (v k).val ≠ (v ⟨k.val + 1, hk⟩).val := by
        intro e
        have e2 := v.injective (Fin.ext e)
        have := congrArg Fin.val e2
        simp only at this
        omega
      exact lt_of_le_of_ne hle hneq) k k' hkk' (by have := k'.isLt; omega)
    rw [Fin.lt_def]
    exact hc
  have hsmono : StrictMono v.symm := by
    intro x y hxy
    by_contra hc
    push_neg at hc
    have := hvmono.monotone hc
    simp only [Equiv.apply_symm_apply] at this
    exact absurd hxy (not_lt.2 this)
  have hvid : ∀ i, v i = i := by
    intro i
    apply le_antisymm
    · have := hsmono.le_apply (x := v i)
      simpa using this
    · exact hvmono.le_apply
  have hvsymm : ∀ x, v.symm x = x := by
    intro x
    have := hvid (v.symm x)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  -- prefixes agree
  have hpre1 : ∀ k : Fin n, pre u (k.val + 1) = pre v (k.val + 1) := by
    intro k
    have hcardk : (pre u (k.val + 1)).card = (pre v (k.val + 1)).card := by
      rw [card_pre, card_pre]
    have hg := (galeLe_iff_count hcardk).1 (huv.1 k) (k.val + 1)
    have hvf : ((pre v (k.val + 1)).filter fun x => keyR (a k) x < k.val + 1) =
        pre v (k.val + 1) := by
      rw [filter_true_of_mem]
      intro x hx
      rw [mem_pre, hvsymm] at hx
      rw [hkey]
      exact hx
    rw [hvf, ← hcardk] at hg
    have hfe := eq_of_subset_of_card_le (filter_subset _ _) hg
    apply eq_of_subset_of_card_le _ hcardk.ge
    intro x hx
    rw [← hfe, mem_filter] at hx
    rw [mem_pre, hvsymm]
    have := hx.2
    rw [hkey] at this
    exact this
  have hpre : ∀ p : ℕ, pre u p = pre v p := by
    intro p
    rcases Nat.eq_zero_or_pos p with hp | hp
    · rw [hp, pre_zero, pre_zero]
    · by_cases hpn : p ≤ n
      · have := hpre1 ⟨p - 1, by omega⟩
        simp only at this
        rw [show p - 1 + 1 = p by omega] at this
        exact this
      · rw [pre_of_le u (by omega), pre_of_le v (by omega)]
  have hsymm : ∀ x, u.symm x = v.symm x := by
    intro x
    have h1 := mem_pre u x ((u.symm x).val + 1)
    have h2 := mem_pre v x ((u.symm x).val + 1)
    have h3 := mem_pre u x ((v.symm x).val + 1)
    have h4 := mem_pre v x ((v.symm x).val + 1)
    rw [hpre] at h1 h3
    have a1 : (v.symm x).val < (u.symm x).val + 1 := h2.1 (h1.2 (Nat.lt_succ_self _))
    have a2 : (u.symm x).val < (v.symm x).val + 1 := h3.1 (h4.2 (Nat.lt_succ_self _))
    apply Fin.ext
    omega
  have hs : u.symm = v.symm := Equiv.ext hsymm
  rw [← Equiv.symm_symm u, hs, Equiv.symm_symm]

end TiltedCore
