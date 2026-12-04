import conjectures.tilted_r_polynomial_comparison.Basic
import conjectures.tilted_r_polynomial_comparison.GaleSort

/-!
# Lattice paths, depth, lowest points (GGG Section 3.1-3.2)

For sets `A, B ⊆ Fin n` of the same size, GGG `def:up-down-path` draws the lattice path whose
`i`-th step goes up if `i ∈ A \ B`, down if `i ∈ B \ A`, flat otherwise. After `m` steps it is
at height `cnt A m - cnt B m`, where `cnt X m = #{x ∈ X | x < m}` (0-indexed values). Its
depth is `depth A B = max_{0 ≤ m ≤ n} (cnt B m - cnt A m) ≥ 0`.

`IsLow r A B` says that the path reaches its minimum after `r` steps (GGG: passes through
`(r, -depth)` in 1-indexed coordinates); equivalently `depth A B = cnt B r - cnt A r`, which
is (W) of PROOF.md (C2). By GGG `lemma:r-comparable` (Lemma 3.9), `A ≤_r B` iff `IsLow r A B`
(`galeLe_iff_isLow`).

`depthVec u v` is the vector `d(u,v)` of GGG `thm:weight-distance` (Thm 3.3): its coordinate
`m` is `depth (u[m+1]) (v[m+1])`. Here it is only a definition: the proof never needs that it
is the weight of a shortest path of the quantum Bruhat graph (that comes out in
`Interval.lean`).

Main results: `galeLe_iff_isLow` (GGG Lemma 3.9), the rotated counting form
`isLow_iff_count`, the triangle inequality for `depthVec`, and `edgeWt_eq_depthVec` (Lemma 1
of PROOF.md). `lessA_iff` (GGG Cor. 3.11) is in `Order.lean`.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- `cnt X m = #{x ∈ X | x < m}` (0-indexed values); `N_r(X)` of PROOF.md C2 is `cnt X r`
in 0-indexed form. -/
def cnt (X : Finset (Fin n)) (m : ℕ) : ℕ := (X.filter fun x => x.val < m).card

/-- The depth of the lattice path `p(A, B)` (GGG `def:up-down-path`):
`max_{0 ≤ m ≤ n} (cnt B m - cnt A m)` (the term `m = 0` is `0`). -/
def depth (A B : Finset (Fin n)) : ℤ :=
  (range (n + 1)).sup' nonempty_range_add_one fun m => (cnt B m : ℤ) - cnt A m

/-- `d(u,v)` in the form of GGG `thm:weight-distance`: coordinate `m` (GGG's `d_{m+1}`) is the
depth for the prefix sets `u[m+1], v[m+1]`. Coordinate `n - 1` is `0`. -/
def depthVec (u v : Perm n) : Fin n → ℤ :=
  fun m => depth (pre u (m.val + 1)) (pre v (m.val + 1))

/-- `r` is a lowest point of the lattice path `p(A, B)`: `depth A B = cnt B r - cnt A r`
((W) of PROOF.md C2; GGG `lemma:r-comparable`). -/
def IsLow (r : Fin n) (A B : Finset (Fin n)) : Prop := depth A B = (cnt B r : ℤ) - cnt A r

/-! ### Prefix sets -/

theorem mem_pre (w : Perm n) (x : Fin n) (k : ℕ) : x ∈ pre w k ↔ (w.symm x).val < k := by
  unfold pre
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using hi
  · intro h
    exact ⟨w.symm x, h, by simp⟩

theorem card_pre (w : Perm n) (k : ℕ) : (pre w k).card = min k n := by
  unfold pre
  rw [card_image_of_injective _ w.injective]
  have e : (univ.filter fun i : Fin n => i.val < k).map Fin.valEmbedding = range (min k n) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range,
      Nat.lt_min]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← card_map Fin.valEmbedding, e, card_range]

theorem pre_zero (w : Perm n) : pre w 0 = ∅ := by
  ext x
  simp [mem_pre]

theorem pre_of_le (w : Perm n) {k : ℕ} (hk : n ≤ k) : pre w k = univ := by
  ext x
  simp only [mem_pre, mem_univ, iff_true]
  exact lt_of_lt_of_le (w.symm x).isLt hk

/-- `w[p+1] = w[p] ∪ {w_p}` (0-indexed position `p`). -/
theorem pre_succ (w : Perm n) (p : Fin n) : pre w (p.val + 1) = insert (w p) (pre w p.val) := by
  ext x
  rw [mem_insert, mem_pre, mem_pre, ← Equiv.symm_apply_eq, ← Fin.val_inj]
  omega

theorem not_mem_pre_self (w : Perm n) (p : Fin n) : w p ∉ pre w p.val := by
  rw [mem_pre]
  simp

theorem mem_pre_mulRefl (w : Perm n) (β : PosRoot n) (x : Fin n) (p : ℕ) :
    x ∈ pre (mulRefl w β) p ↔ (Equiv.swap β.1.1 β.1.2 (w.symm x)).val < p := by
  rw [mem_pre]
  have : (mulRefl w β).symm x = Equiv.swap β.1.1 β.1.2 (w.symm x) := by
    simp [mulRefl, Equiv.Perm.mul_def, Equiv.symm_swap]
  rw [this]

/-- The prefix sets of `w` and `w t_β` agree unless `i < p ≤ j`. -/
theorem pre_mulRefl_of_not (w : Perm n) (β : PosRoot n) {p : ℕ}
    (hp : ¬ (β.1.1.val < p ∧ p ≤ β.1.2.val)) : pre (mulRefl w β) p = pre w p := by
  ext x
  rw [mem_pre_mulRefl, mem_pre]
  have hlt : β.1.1.val < β.1.2.val := β.2
  by_cases h1 : w.symm x = β.1.1
  · rw [h1, Equiv.swap_apply_left]
    omega
  · by_cases h2 : w.symm x = β.1.2
    · rw [h2, Equiv.swap_apply_right]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- For `i < p ≤ j`, `(w t_β)[p] = w[p] \ {w_i} ∪ {w_j}`. -/
theorem pre_mulRefl_of (w : Perm n) (β : PosRoot n) {p : ℕ}
    (hp : β.1.1.val < p ∧ p ≤ β.1.2.val) :
    pre (mulRefl w β) p = insert (w β.1.2) ((pre w p).erase (w β.1.1)) := by
  ext x
  obtain ⟨y, rfl⟩ := w.surjective x
  rw [mem_pre_mulRefl, mem_insert, mem_erase, mem_pre, Equiv.symm_apply_apply,
    w.injective.eq_iff, w.injective.ne_iff]
  have hlt : β.1.1.val < β.1.2.val := β.2
  have hne : β.1.1 ≠ β.1.2 := ne_of_lt β.2
  by_cases h1 : y = β.1.1
  · rw [h1, Equiv.swap_apply_left]
    simp only [hne, false_or, ne_eq, not_true_eq_false, false_and, iff_false]
    omega
  · by_cases h2 : y = β.1.2
    · rw [h2, Equiv.swap_apply_right]
      simp only [true_or, iff_true]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp only [h2, h1, false_or, ne_eq, not_false_eq_true, true_and]

/-- Swapping the positions `k, k+1` changes only the prefix set of length `k + 1`. -/
theorem pre_mulRefl_simple (w : Perm n) (k : Fin n) (h : k.val + 1 < n) {p : ℕ}
    (hp : p ≠ k.val + 1) : pre (mulRefl w (simple k h)) p = pre w p := by
  apply pre_mulRefl_of_not
  simp only [simple]
  omega

/-! ### Depth -/

theorem cnt_zero (X : Finset (Fin n)) : cnt X 0 = 0 := by
  simp [cnt]

theorem cnt_of_le (X : Finset (Fin n)) {m : ℕ} (hm : n ≤ m) : cnt X m = X.card := by
  unfold cnt
  rw [filter_true_of_mem fun x _ => lt_of_lt_of_le x.isLt hm]

theorem le_depth (A B : Finset (Fin n)) {m : ℕ} (hm : m ≤ n) :
    (cnt B m : ℤ) - cnt A m ≤ depth A B := by
  unfold depth
  exact le_sup' (fun m => (cnt B m : ℤ) - cnt A m) (mem_range.2 (Nat.lt_succ_of_le hm))

theorem exists_eq_depth (A B : Finset (Fin n)) :
    ∃ m ≤ n, depth A B = (cnt B m : ℤ) - cnt A m := by
  obtain ⟨m, hm, he⟩ :=
    exists_mem_eq_sup' (nonempty_range_add_one (n := n)) fun m => (cnt B m : ℤ) - cnt A m
  exact ⟨m, Nat.lt_succ_iff.mp (mem_range.mp hm), he⟩

theorem depth_nonneg (A B : Finset (Fin n)) : 0 ≤ depth A B := by
  have := le_depth A B (Nat.zero_le n)
  simpa [cnt_zero] using this

theorem depth_self (A : Finset (Fin n)) : depth A A = 0 := by
  apply le_antisymm _ (depth_nonneg A A)
  unfold depth
  apply sup'_le
  intro m _
  simp

/-- Heights add: `p(A, C)` is the sum of `p(A, B)` and `p(B, C)`, so depths are subadditive. -/
theorem depth_triangle (A B C : Finset (Fin n)) : depth A C ≤ depth A B + depth B C := by
  obtain ⟨m, hm, he⟩ := exists_eq_depth A C
  rw [he]
  have h1 := le_depth A B hm
  have h2 := le_depth B C hm
  linarith

/-! ### Lowest points -/

/-- `r` is a lowest point iff the height after `r` steps is at most every other height. -/
theorem isLow_iff_le (r : Fin n) (A B : Finset (Fin n)) :
    IsLow r A B ↔ ∀ m ≤ n, (cnt B m : ℤ) - cnt A m ≤ (cnt B r : ℤ) - cnt A r := by
  unfold IsLow
  constructor
  · intro h m hm
    rw [← h]
    exact le_depth A B hm
  · intro h
    apply le_antisymm
    · obtain ⟨m, hm, he⟩ := exists_eq_depth A B
      rw [he]
      exact h m hm
    · exact le_depth A B r.isLt.le

theorem keyR_of_le {r x : Fin n} (h : r.val ≤ x.val) : keyR r x = x.val - r.val := by
  have := x.isLt
  unfold keyR
  rw [show x.val + n - r.val = (x.val - r.val) + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem keyR_of_lt {r x : Fin n} (h : x.val < r.val) : keyR r x = x.val + n - r.val := by
  have := r.isLt
  unfold keyR
  exact Nat.mod_eq_of_lt (by omega)

theorem card_filter_split (A : Finset (Fin n)) (P Q R : Fin n → Prop) [DecidablePred P]
    [DecidablePred Q] [DecidablePred R] (hPQR : ∀ x, P x ↔ Q x ∨ R x)
    (hQR : ∀ x, Q x → ¬ R x) :
    (A.filter P).card = (A.filter Q).card + (A.filter R).card := by
  have e : A.filter P = A.filter Q ∪ A.filter R := by
    ext x
    simp only [mem_filter, mem_union, hPQR]
    tauto
  rw [e, card_union_of_disjoint (disjoint_filter.2 fun x _ => hQR x)]

/-- Counting over an initial segment of `≤_r`: the segment `{x | keyR r x < c}` (`c ≤ n`) is
`[r, r + c)` if `r + c ≤ n` and `[r, n) ∪ [0, r + c - n)` otherwise. -/
theorem card_filter_keyR_lt (r : Fin n) (A : Finset (Fin n)) {c : ℕ} (hc : c ≤ n) :
    ((A.filter fun x => keyR r x < c).card : ℤ) =
      if r.val + c ≤ n then (cnt A (r.val + c) : ℤ) - cnt A r.val
      else (A.card : ℤ) - cnt A r.val + cnt A (r.val + c - n) := by
  have hr := r.isLt
  split_ifs with h
  · have e := card_filter_split A (fun x : Fin n => x.val < r.val + c) (fun x => x.val < r.val)
      (fun x => keyR r x < c) (fun x => by
        rcases le_or_gt r.val x.val with hx | hx
        · rw [keyR_of_le hx]
          omega
        · rw [keyR_of_lt hx]
          omega)
      (fun x hx => by
        rw [keyR_of_lt hx]
        omega)
    unfold cnt
    rw [e]
    push_cast
    ring
  · have e1 := card_filter_split A (fun x : Fin n => keyR r x < c) (fun x => ¬ x.val < r.val)
      (fun x => x.val < r.val + c - n) (fun x => by
        have := x.isLt
        rcases le_or_gt r.val x.val with hx | hx
        · rw [keyR_of_le hx]
          omega
        · rw [keyR_of_lt hx]
          omega)
      (fun x hx => by
        omega)
    have e2 := card_filter_add_card_filter_not (s := A) (fun x : Fin n => x.val < r.val)
    unfold cnt
    rw [e1]
    push_cast
    omega

theorem seg_diff_of_le (r : Fin n) (A B : Finset (Fin n)) {c : ℕ} (hc : c ≤ n)
    (h : r.val + c ≤ n) :
    ((B.filter fun x => keyR r x < c).card : ℤ) - (A.filter fun x => keyR r x < c).card =
      ((cnt B (r.val + c) : ℤ) - cnt A (r.val + c)) - ((cnt B r : ℤ) - cnt A r) := by
  rw [card_filter_keyR_lt r A hc, card_filter_keyR_lt r B hc]
  simp only [ite_eq_left h]
  ring

theorem seg_diff_of_gt (r : Fin n) {A B : Finset (Fin n)} (hAB : A.card = B.card) {c : ℕ}
    (hc : c ≤ n) (h : n < r.val + c) :
    ((B.filter fun x => keyR r x < c).card : ℤ) - (A.filter fun x => keyR r x < c).card =
      ((cnt B (r.val + c - n) : ℤ) - cnt A (r.val + c - n)) - ((cnt B r : ℤ) - cnt A r) := by
  rw [card_filter_keyR_lt r A hc, card_filter_keyR_lt r B hc]
  simp only [ite_eq_right (not_le.2 h)]
  have : (A.card : ℤ) = B.card := by exact_mod_cast hAB
  linarith

/-- Lowest point in the rotated counting form: for `|A| = |B|`, `r` is a lowest point iff
every initial segment `{x | keyR r x < c}` of `≤_r` meets `A` at least as often as `B`.
(The count over the segment of length `c` starting at `r` is the height difference between
`r` and `r + c`, read cyclically; GGG, proof of `lemma:r-comparable`.) -/
theorem isLow_iff_count {r : Fin n} {A B : Finset (Fin n)} (hAB : A.card = B.card) :
    IsLow r A B ↔ ∀ c : ℕ,
      (B.filter fun x => keyR r x < c).card ≤ (A.filter fun x => keyR r x < c).card := by
  have hr := r.isLt
  have hA0 := cnt_zero A
  have hB0 := cnt_zero B
  have hAn := cnt_of_le A (le_refl n)
  have hBn := cnt_of_le B (le_refl n)
  rw [isLow_iff_le]
  constructor
  · intro H c
    rcases le_or_gt c n with hc | hc
    · have : ((B.filter fun x => keyR r x < c).card : ℤ) ≤
          (A.filter fun x => keyR r x < c).card := by
        by_cases h1 : r.val + c ≤ n
        · have e := seg_diff_of_le r A B hc h1
          have := H (r.val + c) h1
          linarith
        · have e := seg_diff_of_gt r hAB hc (not_le.1 h1)
          have := H (r.val + c - n) (by omega)
          linarith
      exact_mod_cast this
    · rw [filter_true_of_mem fun x _ => lt_trans (keyR_lt r x) hc,
        filter_true_of_mem fun x _ => lt_trans (keyR_lt r x) hc]
      omega
  · intro H m hm
    have key : ∀ c : ℕ, ((B.filter fun x => keyR r x < c).card : ℤ) ≤
        (A.filter fun x => keyR r x < c).card := fun c => by exact_mod_cast H c
    rcases le_or_gt r.val m with h1 | h1
    · have e := seg_diff_of_le r A B (c := m - r.val) (by omega) (by omega)
      rw [show r.val + (m - r.val) = m by omega] at e
      have := key (m - r.val)
      linarith
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        have e := seg_diff_of_le r A B (c := n - r.val) (by omega) (by omega)
        rw [show r.val + (n - r.val) = n by omega, hAn, hBn] at e
        have := key (n - r.val)
        have : (A.card : ℤ) = B.card := by exact_mod_cast hAB
        rw [hA0, hB0]
        push_cast
        linarith
      · have e := seg_diff_of_gt r hAB (c := m + n - r.val) (by omega) (by omega)
        rw [show r.val + (m + n - r.val) - n = m by omega] at e
        have := key (m + n - r.val)
        linarith

/-- GGG `lemma:r-comparable` (Lemma 3.9): for `|A| = |B|`, `A ≤_r B` iff `r` is a lowest point
of `p(A, B)`. (From `galeLe_iff_count` and `isLow_iff_count`.) -/
theorem galeLe_iff_isLow {r : Fin n} {A B : Finset (Fin n)} (hAB : A.card = B.card) :
    galeLe r A B ↔ IsLow r A B := by
  exact (galeLe_iff_count hAB).trans (isLow_iff_count hAB).symm

/-! ### The vector `depthVec` -/

theorem depthVec_nonneg (u v : Perm n) : 0 ≤ depthVec u v := by
  exact fun m => depth_nonneg _ _

theorem depthVec_self (u : Perm n) : depthVec u u = 0 := by
  funext m
  exact depth_self _

/-- The last coordinate (not one of GGG's) is `0`. -/
theorem depthVec_last (u v : Perm n) (m : Fin n) (hm : m.val + 1 = n) : depthVec u v m = 0 := by
  show depth (pre u (m.val + 1)) (pre v (m.val + 1)) = 0
  rw [pre_of_le u (le_of_eq hm.symm), pre_of_le v (le_of_eq hm.symm), depth_self]

/-- Triangle inequality, coordinatewise (from `depth_triangle`). -/
theorem depthVec_triangle (u v w : Perm n) : depthVec u w ≤ depthVec u v + depthVec v w := by
  exact fun m => depth_triangle _ _ _

theorem cnt_insert_erase {A : Finset (Fin n)} {x y : Fin n} (hx : x ∈ A) (hy : y ∉ A)
    (m : ℕ) :
    (cnt (insert y (A.erase x)) m : ℤ) =
      cnt A m + (if y.val < m then 1 else 0) - (if x.val < m then 1 else 0) := by
  unfold cnt
  have hy2 : y ∉ (A.filter fun z : Fin n => z.val < m).erase x := fun h =>
    hy (mem_filter.1 (mem_of_mem_erase h)).1
  simp only [filter_insert, filter_erase]
  by_cases h2 : x.val < m
  · have e := card_erase_add_one (mem_filter.2 ⟨hx, h2⟩ :
      x ∈ A.filter fun z : Fin n => z.val < m)
    by_cases h1 : y.val < m
    · simp only [ite_eq_left h1, ite_eq_left h2, card_insert_of_notMem hy2]
      push_cast
      omega
    · simp only [ite_eq_right h1, ite_eq_left h2]
      omega
  · have e : (A.filter fun z : Fin n => z.val < m).erase x = A.filter fun z : Fin n => z.val < m :=
      erase_eq_of_notMem (fun h => h2 (mem_filter.1 h).2)
    have hy3 : y ∉ A.filter fun z : Fin n => z.val < m := fun h => hy (mem_filter.1 h).1
    by_cases h1 : y.val < m
    · simp only [ite_eq_left h1, ite_eq_right h2, e, card_insert_of_notMem hy3]
      push_cast
      ring
    · simp only [ite_eq_right h1, ite_eq_right h2, e]
      ring

/-- Lemma 1 of PROOF.md: the weight of the tilted Bruhat graph edge `w → w t_β` is
`depthVec w (w t_β)`. For the prefix of length `p` the two sets are equal unless
`i < p ≤ j` (`β = e_i - e_j`, 0-indexed positions), and then the path has one up step at
`w_i` and one down step at `w_j`: depth `0` if `w_i < w_j`, `1` otherwise. -/
theorem edgeWt_eq_depthVec (w : Perm n) (β : PosRoot n) :
    depthVec w (mulRefl w β) = edgeWt w β := by
  funext m
  show depth (pre w (m.val + 1)) (pre (mulRefl w β) (m.val + 1)) = edgeWt w β m
  have hlt : β.1.1.val < β.1.2.val := β.2
  have hco : coroot β m = if β.1.1.val ≤ m.val ∧ m.val < β.1.2.val then 1 else 0 := by
    simp only [coroot, Fin.le_def, Fin.lt_def]
  by_cases hp : β.1.1.val < m.val + 1 ∧ m.val + 1 ≤ β.1.2.val
  · rw [pre_mulRefl_of w β hp]
    have hx : w β.1.1 ∈ pre w (m.val + 1) := by
      rw [mem_pre, Equiv.symm_apply_apply]
      omega
    have hy : w β.1.2 ∉ pre w (m.val + 1) := by
      rw [mem_pre, Equiv.symm_apply_apply]
      omega
    have hm : β.1.1.val ≤ m.val ∧ m.val < β.1.2.val := by omega
    unfold edgeWt
    split_ifs with hw
    · rw [Pi.zero_apply]
      have hw' : (w β.1.1).val < (w β.1.2).val := hw
      apply le_antisymm _ (depth_nonneg _ _)
      unfold depth
      apply sup'_le
      intro q _
      rw [cnt_insert_erase hx hy]
      split_ifs <;> omega
    · rw [hco, ite_eq_left hm]
      have hw' : (w β.1.2).val < (w β.1.1).val := by
        have hne : w β.1.1 ≠ w β.1.2 := fun e => (ne_of_lt β.2) (w.injective e)
        rcases lt_or_gt_of_ne hne with h | h
        · exact absurd h hw
        · exact h
      have hb := (w β.1.2).isLt
      apply le_antisymm
      · unfold depth
        apply sup'_le
        intro q _
        rw [cnt_insert_erase hx hy]
        split_ifs <;> omega
      · have := le_depth (pre w (m.val + 1))
          (insert (w β.1.2) ((pre w (m.val + 1)).erase (w β.1.1))) (m := (w β.1.2).val + 1)
          (by omega)
        rw [cnt_insert_erase hx hy] at this
        have h3 : (w β.1.2).val < (w β.1.2).val + 1 := by omega
        have h4 : ¬ (w β.1.1).val < (w β.1.2).val + 1 := by omega
        simp only [ite_eq_left h3, ite_eq_right h4] at this
        linarith
  · rw [pre_mulRefl_of_not w β hp, depth_self]
    have hm : ¬ (β.1.1.val ≤ m.val ∧ m.val < β.1.2.val) := by omega
    unfold edgeWt
    split_ifs
    · rfl
    · rw [hco, ite_eq_right hm]

end TiltedCore
