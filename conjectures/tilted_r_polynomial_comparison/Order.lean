import conjectures.tilted_r_polynomial_comparison.Gale

/-!
# The order `≲_a`: Cor. 3.11 form, partial order, and the interval criterion

* `lessA_iff`: GGG `cor:alter-a-lesssim` (Cor. 3.11), in the form used everywhere below.
* `lessA_refl`, `lessA_trans`, `lessA_antisymm`: `≲_a` is a partial order (C3 of PROOF.md;
  GGG state it after `def:tilted-bruhat-order`).
* `chain_iff`: the interval criterion GGG `thm:tilted-criterion` (Thm 3.13; C4 of PROOF.md),
  in the form `u ≲_a w ≲_a v ↔ d(u,w) + d(w,v) = d(u,v)` (for `u ≲_a v`), with `d = depthVec`.

All four follow from `lessA_iff` and elementary facts on lattice paths:
the height functions add, `ht_{A,C} = ht_{A,B} + ht_{B,C}`, so a point that is lowest for
both `p(A,B)` and `p(B,C)` is lowest for `p(A,C)`, and conversely depths add exactly when the
three paths share a lowest point.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-! ### Auxiliary facts on `cnt`, cyclic intervals and lowest points -/

/-- `cnt X n = |X|`. -/
theorem cnt_top (X : Finset (Fin n)) : cnt X n = X.card := by
  unfold cnt
  rw [filter_true_of_mem (fun x _ => x.isLt)]

theorem cnt_at_zero (X : Finset (Fin n)) : cnt X 0 = 0 := by
  simp [cnt]

/-- One more step: `cnt X (x + 1) = cnt X x + [x ∈ X]`. -/
theorem cnt_succ_val (X : Finset (Fin n)) (x : Fin n) :
    cnt X (x.val + 1) = cnt X x.val + if x ∈ X then 1 else 0 := by
  unfold cnt
  have hsplit : X.filter (fun y : Fin n => y.val < x.val + 1) =
      X.filter (fun y : Fin n => y.val < x.val) ∪ X.filter (fun y => y = x) := by
    ext y
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hy, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, Fin.ext h⟩
    · rintro (⟨hy, h⟩ | ⟨hy, rfl⟩)
      · exact ⟨hy, by omega⟩
      · exact ⟨hy, by omega⟩
  have hdisj : Disjoint (X.filter (fun y : Fin n => y.val < x.val)) (X.filter (fun y => y = x)) := by
    rw [disjoint_filter]
    intro y _ h1 h2
    subst h2
    omega
  rw [hsplit, card_union_of_disjoint hdisj, filter_eq']
  split_ifs <;> simp

theorem inter_cycIco_eq (A : Finset (Fin n)) (r s : Fin n) :
    A ∩ cycIco r s = A.filter fun x => keyR r x < keyR r s := by
  ext x
  simp [cycIco]

/-- The number of elements of `A` in the cyclic interval `[r, s)_c`. -/
theorem card_inter_cycIco (A : Finset (Fin n)) (r s : Fin n) :
    ((A ∩ cycIco r s).card : ℤ) =
      (cnt A s : ℤ) - cnt A r + (if s.val < r.val then (A.card : ℤ) else 0) := by
  rw [inter_cycIco_eq, card_filter_keyR_lt r A (keyR_lt r s).le]
  have hr := r.isLt
  have hs := s.isLt
  by_cases hrs : r.val ≤ s.val
  · have hk : keyR r s = s.val - r.val := by
      unfold keyR
      rw [show s.val + n - r.val = (s.val - r.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have e : r.val + keyR r s = s.val := by omega
    rw [e, ite_eq_left hs.le, ite_eq_right (show ¬ s.val < r.val by omega)]
    ring
  · have hk : keyR r s = s.val + n - r.val := by
      unfold keyR
      exact Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_left (show s.val < r.val by omega)]
    by_cases hs0 : s.val = 0
    · have e : r.val + keyR r s = n := by omega
      rw [e, ite_eq_left le_rfl, cnt_top, hs0, cnt_at_zero]
      push_cast
      ring
    · have e : r.val + keyR r s - n = s.val := by omega
      rw [ite_eq_right (show ¬ (r.val + keyR r s ≤ n) by omega), e]
      ring

/-- For `|A| = |B|`, the difference of the counts over `[r, s)_c` is the difference of the
heights of `p(A, B)` after `s` and after `r` steps. -/
theorem card_inter_cycIco_sub {A B : Finset (Fin n)} (hAB : A.card = B.card) (r s : Fin n) :
    ((A ∩ cycIco r s).card : ℤ) - (B ∩ cycIco r s).card =
      ((cnt B r : ℤ) - cnt A r) - ((cnt B s : ℤ) - cnt A s) := by
  rw [card_inter_cycIco, card_inter_cycIco, hAB]
  split_ifs <;> ring

/-- If `r` is a lowest point, then `s` is one iff `A` and `B` meet `[r, s)_c` equally often
(GGG `lemma:both-r-comparable`(1)). -/
theorem isLow_iff_of_isLow {A B : Finset (Fin n)} (hAB : A.card = B.card) {r : Fin n}
    (s : Fin n) (hr : IsLow r A B) :
    IsLow s A B ↔ (A ∩ cycIco r s).card = (B ∩ cycIco r s).card := by
  have h := card_inter_cycIco_sub hAB r s
  unfold IsLow at hr ⊢
  constructor
  · intro hs
    omega
  · intro hc
    omega

theorem isLow_self (r : Fin n) (A : Finset (Fin n)) : IsLow r A A := by
  unfold IsLow
  rw [depth_self]
  simp

/-- A common lowest point of `p(A,B)` and `p(B,C)` is a lowest point of `p(A,C)`. -/
theorem isLow_trans {r : Fin n} {A B C : Finset (Fin n)} (h1 : IsLow r A B)
    (h2 : IsLow r B C) : IsLow r A C := by
  have ht := depth_triangle A B C
  have hl := le_depth A C (m := r.val) r.isLt.le
  unfold IsLow at h1 h2 ⊢
  omega

/-- Depths add along a common lowest point. -/
theorem depth_add_of_isLow {r : Fin n} {A B C : Finset (Fin n)} (h1 : IsLow r A B)
    (h2 : IsLow r B C) : depth A B + depth B C = depth A C := by
  have ht := depth_triangle A B C
  have hl := le_depth A C (m := r.val) r.isLt.le
  unfold IsLow at h1 h2
  omega

/-- If depths add, every lowest point of `p(A,C)` is lowest for `p(A,B)` and `p(B,C)`. -/
theorem isLow_split {r : Fin n} {A B C : Finset (Fin n)}
    (hd : depth A B + depth B C = depth A C) (h : IsLow r A C) :
    IsLow r A B ∧ IsLow r B C := by
  have l1 := le_depth A B (m := r.val) r.isLt.le
  have l2 := le_depth B C (m := r.val) r.isLt.le
  unfold IsLow at h ⊢
  constructor <;> omega

/-- A point lowest for `p(A,B)` and `p(B,A)` forces `A = B`. -/
theorem eq_of_isLow_isLow {r : Fin n} {A B : Finset (Fin n)} (h1 : IsLow r A B)
    (h2 : IsLow r B A) : A = B := by
  have d1 := depth_nonneg A B
  have d2 := depth_nonneg B A
  unfold IsLow at h1 h2
  have e1 : depth A B = 0 := by omega
  have e2 : depth B A = 0 := by omega
  have hc : ∀ m ≤ n, cnt A m = cnt B m := by
    intro m hm
    have q1 := le_depth A B hm
    have q2 := le_depth B A hm
    omega
  ext x
  have k1 := hc (x.val + 1) x.isLt
  have k2 := hc x.val x.isLt.le
  rw [cnt_succ_val, cnt_succ_val] at k1
  constructor
  · intro hA
    by_contra hB
    rw [ite_eq_left hA, ite_eq_right hB] at k1
    omega
  · intro hB
    by_contra hA
    rw [ite_eq_left hB, ite_eq_right hA] at k1
    omega

theorem card_pre_eq (u v : Perm n) (k : ℕ) : (pre u k).card = (pre v k).card := by
  rw [card_pre, card_pre]

/-- GGG `cor:alter-a-lesssim` (Cor. 3.11), re-indexed: `u ≲_a v` iff for every `j`, `a_j` is a
lowest point of the lattice paths for the prefixes of lengths `j` and `j + 1` (for `j = 0` and
`j + 1 = n` the paths are flat and the condition is empty).

Proof sketch: `galeLe_iff_isLow` (with `card_pre`) turns the condition `u[k+1] ≤_{a_k} v[k+1]`
of `def:tilted-bruhat-order` into "`a_k` low for length `k+1`". Given that, the cardinality
condition of `u ∼_a v` for `k` says that the path for length `k+1` has the same height after
`a_k` and after `a_{k+1}` steps (by `card_filter_keyR_lt` with `c = keyR (a k) (a (k+1))`:
the steps in `[a_k, a_{k+1})_c` are those between them, read cyclically, and the path ends
at height `0`), i.e. `a_{k+1}` is also low for length `k+1` (GGG
`lemma:both-r-comparable`(1)). For the last length `n` both sets are `univ`. -/
theorem lessA_iff (a : Fin n → Fin n) (u v : Perm n) :
    lessA a u v ↔ ∀ j : Fin n,
      IsLow (a j) (pre u j.val) (pre v j.val) ∧
        IsLow (a j) (pre u (j.val + 1)) (pre v (j.val + 1)) := by
  constructor
  · rintro ⟨hg, hc⟩ j
    have hlow : ∀ k : Fin n, IsLow (a k) (pre u (k.val + 1)) (pre v (k.val + 1)) := fun k =>
      (galeLe_iff_isLow (card_pre_eq u v _)).1 (hg k)
    refine ⟨?_, hlow j⟩
    by_cases hj : j.val = 0
    · rw [hj, pre_zero, pre_zero]
      exact isLow_self _ _
    · obtain ⟨k, hk⟩ : ∃ k : Fin n, k.val + 1 = j.val := ⟨⟨j.val - 1, by omega⟩, by simp; omega⟩
      have h1 : k.val + 1 < n := hk ▸ j.isLt
      have hkj : (⟨k.val + 1, h1⟩ : Fin n) = j := Fin.ext hk
      have hck := hc k h1
      rw [hkj] at hck
      have hlk := hlow k
      rw [hk] at hck hlk
      exact (isLow_iff_of_isLow (card_pre_eq u v _) (a j) hlk).2 hck
  · intro H
    refine ⟨fun k => (galeLe_iff_isLow (card_pre_eq u v _)).2 (H k).2, fun k h => ?_⟩
    exact (isLow_iff_of_isLow (card_pre_eq u v _) (a ⟨k.val + 1, h⟩) (H k).2).1
      (H ⟨k.val + 1, h⟩).1

/-- `≲_a` is reflexive (the paths `p(A, A)` are flat). -/
theorem lessA_refl (a : Fin n → Fin n) (u : Perm n) : lessA a u u := by
  exact (lessA_iff a u u).2 fun _ => ⟨isLow_self _ _, isLow_self _ _⟩

/-- `≲_a` is transitive: a common lowest point of `p(A,B)` and `p(B,C)` is a lowest point of
`p(A,C)`, since heights add and `depth_triangle`. -/
theorem lessA_trans {a : Fin n → Fin n} {u v w : Perm n} (huv : lessA a u v)
    (hvw : lessA a v w) : lessA a u w := by
  have h1 := (lessA_iff a u v).1 huv
  have h2 := (lessA_iff a v w).1 hvw
  exact (lessA_iff a u w).2 fun j =>
    ⟨isLow_trans (h1 j).1 (h2 j).1, isLow_trans (h1 j).2 (h2 j).2⟩

/-- `≲_a` is antisymmetric: if `r` is lowest for `p(A,B)` and for `p(B,A) = -p(A,B)`, the
path is flat (it is `0` after `0` steps), so `cnt A m = cnt B m` for all `m` and `A = B`;
equal prefix sets for all lengths give `u = v`. -/
theorem lessA_antisymm {a : Fin n → Fin n} {u v : Perm n} (huv : lessA a u v)
    (hvu : lessA a v u) : u = v := by
  have h1 := (lessA_iff a u v).1 huv
  have h2 := (lessA_iff a v u).1 hvu
  have hpre : ∀ j : Fin n, pre u (j.val + 1) = pre v (j.val + 1) := fun j =>
    eq_of_isLow_isLow (h1 j).2 (h2 j).2
  have hs : ∀ x, u.symm x = v.symm x := by
    intro x
    have a1 : x ∈ pre u ((u.symm x).val + 1) := (mem_pre u x _).2 (Nat.lt_succ_self _)
    have a2 : x ∈ pre v ((v.symm x).val + 1) := (mem_pre v x _).2 (Nat.lt_succ_self _)
    rw [hpre, mem_pre] at a1
    rw [← hpre, mem_pre] at a2
    exact Fin.ext (by omega)
  refine Equiv.ext fun p => ?_
  apply v.symm.injective
  rw [← hs, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The interval criterion (GGG `thm:tilted-criterion`, Thm 3.13; C4 of PROOF.md, with
`w ∈ [u,v] ↔ d(u,w) + d(w,v) = d(u,v)`): for `u ≲_a v`,
`u ≲_a w ≲_a v ↔ depthVec u w + depthVec w v = depthVec u v`.

Proof sketch, prefix by prefix (`A = u[p]`, `B = w[p]`, `C = v[p]`, `r` one of the two
points `a_{p-1}, a_p` that `lessA_iff` makes lowest for `p(A, C)`): heights add, so
`depth A C = -ht_{A,C}(r) = -ht_{A,B}(r) - ht_{B,C}(r) ≤ depth A B + depth B C`, with
equality iff `r` is lowest for both `p(A,B)` and `p(B,C)`. (`→` does not need `huv`.) -/
theorem chain_iff {a : Fin n → Fin n} {u v : Perm n} (huv : lessA a u v) (w : Perm n) :
    (lessA a u w ∧ lessA a w v) ↔ depthVec u w + depthVec w v = depthVec u v := by
  have H := (lessA_iff a u v).1 huv
  constructor
  · rintro ⟨h1, h2⟩
    have H1 := (lessA_iff a u w).1 h1
    have H2 := (lessA_iff a w v).1 h2
    funext m
    simp only [Pi.add_apply, depthVec]
    exact depth_add_of_isLow (H1 m).2 (H2 m).2
  · intro hsum
    have hp : ∀ p : ℕ, p ≤ n →
        depth (pre u p) (pre w p) + depth (pre w p) (pre v p) = depth (pre u p) (pre v p) := by
      intro p hp
      rcases Nat.eq_zero_or_pos p with h0 | hpos
      · subst h0
        simp [pre_zero, depth_self]
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, by omega⟩
        have hm := congrFun hsum ⟨m, by omega⟩
        simp only [Pi.add_apply, depthVec] at hm
        exact hm
    refine ⟨(lessA_iff a u w).2 fun j => ?_, (lessA_iff a w v).2 fun j => ?_⟩
    · exact ⟨(isLow_split (hp j.val j.isLt.le) (H j).1).1,
        (isLow_split (hp (j.val + 1) j.isLt) (H j).2).1⟩
    · exact ⟨(isLow_split (hp j.val j.isLt.le) (H j).1).2,
        (isLow_split (hp (j.val + 1) j.isLt) (H j).2).2⟩

end TiltedCore
