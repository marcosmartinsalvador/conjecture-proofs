import conjectures.meir_moser_squares.Grid
import conjectures.meir_moser_squares.SoundState

/-!
**The grid, block by block.** The blocks come as a list `(first label, columns, height of the ceiling)`, the last one first.
-/

namespace MeirMoser

open Finset Check

abbrev Bl := List (ℕ × ℕ × ℝ)

/-- The number of columns. -/
def ncol : Bl → ℕ
  | [] => 0
  | (_, q, _) :: l => ncol l + q
/-- The first label of column `j`. After the last column it goes on by steps of `r`. -/
def col (r : ℕ) : Bl → ℕ → ℕ
  | [] => fun j => 1 + j * r
  | (n, _, _) :: l => fun j => if j < ncol l then col r l j else n + (j - ncol l) * r
def qf : Bl → ℕ → ℕ
  | [] => fun _ => 0
  | (_, q, _) :: l => fun b => if b < l.length then qf l b else q
def zf : Bl → ℕ → ℝ
  | [] => fun _ => 0
  | (_, _, z) :: l => fun b => if b < l.length then zf l b else z
/-- A sum over the blocks. -/
def bsum {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℝ → M) : Bl → M
  | [] => 0
  | (n, q, z) :: l => bsum F l + F n q z
/-- The end of the last block. -/
def fin' (r : ℕ) : Bl → ℕ
  | [] => 0
  | (n, q, _) :: _ => n + q * r
/-- Blocks in order. -/
def BlOk (r : ℕ) : Bl → Prop
  | [] => True
  | (n, q, _) :: l => BlOk r l ∧ 1 ≤ n ∧ 1 ≤ q ∧ fin' r l ≤ n
def labs (r : ℕ) : Bl → Finset ℕ
  | [] => ∅
  | (n, q, _) :: l => labs r l ∪ Ico n (n + q * r)

variable {r : ℕ}

theorem col_lt {x : ℕ × ℕ × ℝ} {l : Bl} {j : ℕ} (h : j < ncol l) : col r (x :: l) j = col r l j := by
  obtain ⟨n, q, z⟩ := x; exact ite_eq_left h
theorem col_ge (n q : ℕ) (z : ℝ) (l : Bl) (t : ℕ) : col r ((n, q, z) :: l) (ncol l + t) = n + t * r := by
  show (if _ then _ else _) = _; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
theorem qf_lt {x : ℕ × ℕ × ℝ} {l : Bl} {b : ℕ} (h : b < l.length) : qf (x :: l) b = qf l b := by
  obtain ⟨n, q, z⟩ := x; exact ite_eq_left h
theorem zf_lt {x : ℕ × ℕ × ℝ} {l : Bl} {b : ℕ} (h : b < l.length) : zf (x :: l) b = zf l b := by
  obtain ⟨n, q, z⟩ := x; exact ite_eq_left h

theorem beta_cons {x : ℕ × ℕ × ℝ} {l : Bl} {b : ℕ} (h : b ≤ l.length) : beta (qf (x :: l)) b = beta (qf l) b :=
  sum_congr rfl fun i hi => qf_lt (by have := mem_range.1 hi; omega)
theorem beta_len : ∀ l : Bl, beta (qf l) l.length = ncol l
  | [] => rfl
  | (n, q, z) :: l => by
    rw [List.length_cons, beta_succ, beta_cons le_rfl, beta_len l]
    show ncol l + (if l.length < l.length then _ else q) = _
    rw [ite_eq_right (lt_irrefl _)]; rfl
theorem beta_lt {l : Bl} {b t : ℕ} (hb : b < l.length) (ht : t < qf l b) : beta (qf l) b + t < ncol l := by
  have := beta_mono (qf l) (Nat.succ_le_of_lt hb)
  rw [Nat.succ_eq_add_one, beta_succ, beta_len] at this; omega

/-- The block `b`. -/
theorem blk_at : ∀ {l : Bl} {b : ℕ}, b < l.length → ∃ n q z, (n, q, z) ∈ l ∧ qf l b = q ∧ zf l b = z ∧ ∀ t < q, col r l (beta (qf l) b + t) = n + t * r
  | [], b, h => absurd h (Nat.not_lt_zero b)
  | (n, q, z) :: l, b, h => by
    rcases Nat.lt_or_ge b l.length with k | k
    · obtain ⟨n', q', z', h1, h2, h3, h4⟩ := blk_at k
      refine ⟨n', q', z', List.mem_cons_of_mem _ h1, (qf_lt k).trans h2, (zf_lt k).trans h3, fun t ht => ?_⟩
      rw [beta_cons k.le, col_lt (beta_lt k (h2 ▸ ht)), h4 t ht]
    · have e : b = l.length := by rw [List.length_cons] at h; omega
      subst e
      refine ⟨n, q, z, List.mem_cons_self, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), fun t _ => ?_⟩
      rw [beta_cons le_rfl, beta_len, col_ge]

theorem sum_blocks {M : Type*} [AddCommMonoid M] {F : ℕ → (ℕ → ℕ) → ℝ → M} (hF : ∀ q f g z, (∀ t < q, f t = g t) → F q f z = F q g z) : ∀ l : Bl,
    ∑ b ∈ range l.length, F (qf l b) (fun t => col r l (beta (qf l) b + t)) (zf l b) = bsum (fun n q z => F q (fun t => n + t * r) z) l
  | [] => rfl
  | (n, q, z) :: l => by
    rw [List.length_cons, sum_range_succ]
    show _ = bsum (fun n q z => F q (fun t => n + t * r) z) l + F q (fun t => n + t * r) z
    rw [← sum_blocks hF l]
    congr 1
    · refine sum_congr rfl fun b hb => ?_
      have hb := mem_range.1 hb
      rw [qf_lt hb, zf_lt hb]
      refine hF _ _ _ _ fun t ht => ?_
      rw [beta_cons hb.le, col_lt (beta_lt hb ht)]
    · have e1 : qf ((n, q, z) :: l) l.length = q := ite_eq_right (lt_irrefl _)
      have e2 : zf ((n, q, z) :: l) l.length = z := ite_eq_right (lt_irrefl _)
      rw [e1, e2]
      refine hF _ _ _ _ fun t _ => ?_
      rw [beta_cons le_rfl, beta_len, col_ge]

theorem sum_cols {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∀ l : Bl, ∑ j ∈ range (ncol l), f (col r l j) = bsum (fun n q _ => ∑ t ∈ range q, f (n + t * r)) l
  | [] => rfl
  | (n, q, z) :: l => by
    show ∑ j ∈ range (ncol l + q), _ = bsum _ l + _
    rw [sum_range_add, ← sum_cols f l]
    congr 1
    · exact sum_congr rfl fun j hj => by rw [col_lt (mem_range.1 hj)]
    · exact sum_congr rfl fun t _ => by rw [col_ge]

theorem ncol_pos {l : Bl} (h : BlOk r l) (hl : l ≠ []) : 0 < ncol l := by
  match l, hl with
  | (n, q, z) :: l, _ => obtain ⟨_, _, h, _⟩ := h; show 0 < ncol l + q; omega

theorem col_fin {l : Bl} (h : BlOk r l) (hl : 0 < ncol l) : col r l (ncol l - 1) + r = fin' r l := by
  match l with
  | [] => exact absurd hl (lt_irrefl _)
  | (n, q, z) :: l =>
    obtain ⟨_, _, h, _⟩ := h
    have e : ncol ((n, q, z) :: l) - 1 = ncol l + (q - 1) := by show ncol l + q - 1 = _; omega
    rw [e, col_ge]
    show n + (q - 1) * r + r = n + q * r
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring

theorem col_grow : ∀ {l : Bl}, BlOk r l → ∀ j, col r l j + r ≤ col r l (j + 1)
  | [], _, j => by show 1 + j * r + r ≤ 1 + (j + 1) * r; rw [Nat.succ_mul]; omega
  | (n, q, z) :: l, h, j => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    rcases Nat.lt_trichotomy (j + 1) (ncol l) with k | k | k
    · rw [col_lt k, col_lt (by omega)]; exact col_grow h1 j
    · have := col_fin h1 (by omega)
      have e := col_ge (r := r) n q z l 0
      rw [col_lt (by omega), k]
      rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero] at e
      rw [e]
      rw [← k, Nat.add_sub_cancel] at this; omega
    · obtain ⟨t, rfl⟩ : ∃ t, j = ncol l + t := ⟨j - ncol l, by omega⟩
      rw [Nat.add_assoc, col_ge, col_ge, Nat.succ_mul]; omega

theorem col_pos : ∀ {l : Bl}, BlOk r l → 0 < col r l 0
  | [], _ => by show 0 < 1 + 0 * r; omega
  | (n, q, z) :: l, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    show 0 < if _ then _ else _
    split_ifs
    · exact col_pos h1
    · exact Nat.add_pos_left h2 _

theorem labs_eq : ∀ l : Bl, (range (ncol l)).biUnion (fun j => Ico (col r l j) (col r l j + r)) = labs r l
  | [] => rfl
  | (n, q, z) :: l => by
    show _ = labs r l ∪ Ico n (n + q * r)
    rw [← labs_eq l]
    ext m
    simp only [mem_biUnion, mem_union, mem_range]
    constructor
    · rintro ⟨j, hj, hm⟩
      rcases Nat.lt_or_ge j (ncol l) with k | k
      · rw [col_lt k] at hm; exact Or.inl ⟨j, k, hm⟩
      · obtain ⟨t, rfl⟩ : ∃ t, j = ncol l + t := ⟨j - ncol l, by omega⟩
        rw [col_ge, mem_Ico] at hm
        have ht : t + 1 ≤ q := by change ncol l + t < ncol l + q at hj; omega
        have := Nat.mul_le_mul_right r ht
        rw [Nat.succ_mul] at this
        exact Or.inr (mem_Ico.2 (by omega))
    · rintro (⟨j, hj, hm⟩ | hm)
      · exact ⟨j, by show j < ncol l + q; omega, by rwa [col_lt hj]⟩
      · rw [mem_Ico] at hm
        have hr : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | h
          · omega
          · exact h
        refine ⟨ncol l + (m - n) / r, ?_, ?_⟩
        · show _ < ncol l + q
          have : (m - n) / r < q := (Nat.div_lt_iff_lt_mul hr).2 (by omega)
          omega
        · rw [col_ge, mem_Ico]
          have h1 := Nat.div_add_mod (m - n) r
          have h2 := Nat.mod_lt (m - n) hr
          rw [mul_comm] at h1
          generalize (m - n) / r * r = u at h1 ⊢
          omega

/-! ### The free boxes -/

/-- The sum of row `i`. -/
noncomputable def rowS (r : ℕ) (l : Bl) (i : ℕ) : ℝ := bsum (fun n q _ => ssum (n + i) q r) l
/-- The sum of row `i` from column `j` on. -/
noncomputable def rsF (r : ℕ) (l : Bl) (i j : ℕ) : ℝ := ∑ v ∈ Ico j (ncol l), 1 / ((col r l v + i : ℕ) : ℝ)
/-- The cell between the rows `i`, `i + 1` and the columns `j`, `j + 1`. -/
noncomputable def cellF (r : ℕ) (l : Bl) (i j : ℕ) : ℝ × ℝ :=
  (rsF r l i (j + 1) - rsF r l (i + 1) (j + 1), hsum (col r l j) (i + 1) - hsum (col r l (j + 1)) (i + 1))
/-- The tops of a block under a ceiling `z`. -/
noncomputable def topF (r n q : ℕ) (z : ℝ) : Multiset (ℝ × ℝ) :=
  fams q (fun t => 1 / ((n + t * r + (r - 1) : ℕ) : ℝ)) (fun t => z - hsum (n + t * r) r)
noncomputable def topsF (r : ℕ) (Y : ℝ) (l : Bl) : Multiset (ℝ × ℝ) := bsum (fun n q z => topF r n q z + {(ssum (n + (r - 1)) q r, Y - z)}) l
/-- The strips at the left end. -/
noncomputable def stripF (r : ℕ) (X Y : ℝ) (l : Bl) : Multiset (ℝ × ℝ) :=
  fams r (fun i => X - rowS r l i) (fun i => if i + 1 = r then Y - hsum (col r l 0) (r - 1) else 1 / ((col r l 0 + i : ℕ) : ℝ))
noncomputable def cellsF (r : ℕ) (l : Bl) : Multiset (ℝ × ℝ) := ∑ i ∈ range (r - 1), ∑ j ∈ range (ncol l - 1), {cellF r l i j}

theorem fams_eq_sum (k : ℕ) (W H : ℕ → ℝ) : fams k W H = ∑ i ∈ range k, {(W i, H i)} := by
  unfold fams
  rw [Finset.sum, ← Multiset.sum_map_singleton ((range k).val.map fun i => (W i, H i)), Multiset.map_map]; rfl

theorem rowS_eq (l : Bl) (i : ℕ) : rowS r l i = rsF r l i 0 := by
  unfold rowS rsF
  rw [← range_eq_Ico, sum_cols (r := r) (fun a => 1 / ((a + i : ℕ) : ℝ)) l]
  congr 1
  funext n q _
  unfold ssum
  exact sum_congr rfl fun t _ => by congr 2; ring

/-- The grid with its free boxes, block by block. -/
theorem grid_mv {X Y : ℝ} {l : Bl} (hr : 1 ≤ r) (hl : l ≠ []) (h : BlOk r l) (hX : rowS r l 0 ≤ X) (hz : ∀ n q z, (n, q, z) ∈ l → hsum n r ≤ z ∧ z ≤ Y) :
    Mv {(X, Y)} (labs r l) (stripF r X Y l + (topsF r Y l + cellsF r l)) := by
  obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
  have hc := ncol_pos h hl
  obtain ⟨C, hC⟩ : ∃ C, ncol l = C + 1 := ⟨ncol l - 1, by omega⟩
  set a := col (R + 1) l with ha
  set s : ℕ → ℕ → ℝ := fun i j => 1 / ((a j + i : ℕ) : ℝ) with hs
  have gyh : ∀ i j, gy s i j = hsum (a j) i := fun i j => rfl
  have gxr : ∀ i j, gx s X (C + 1) i j = X - rsF (R + 1) l i j := fun i j => by unfold gx rsF; rw [hC]
  have hq1 : ∀ b < l.length, 0 < qf l b ∧ hsum (a (beta (qf l) b)) (R + 1) ≤ zf l b ∧ zf l b ≤ Y := fun b hb => by
    obtain ⟨n, q, z, h1, h2, h3, h4⟩ := blk_at (r := R + 1) hb
    have hq : 1 ≤ q := by
      clear * - h h1
      induction l with
      | nil => exact absurd h1 List.not_mem_nil
      | cons x l ih =>
        obtain ⟨n', q', z'⟩ := x
        rcases List.mem_cons.1 h1 with e | e
        · cases e; exact h.2.2.1
        · exact ih h.1 e
    have e := h4 0 hq
    simp only [Nat.add_zero, Nat.zero_mul] at e
    rw [h2, h3, ha, e]
    exact ⟨hq, hz n q z h1⟩
  have F := grid_fill (s := s) (R := R) (C := C) (B := l.length) (a := a) (q := qf l) (z := zf l) (X := X) (Y := Y) (col_pos h) (col_grow h)
    ((beta_len l).trans hC) hs (by
      have := rowS_eq (r := R + 1) l 0
      unfold rsF at this
      rw [this, ← range_eq_Ico, hC] at hX
      exact hX) (fun b hb => (hq1 b hb).2.1) (fun b hb => (hq1 b hb).2.2)
  have e1 : gridLabels a (R + 1) (C + 1) = labs (R + 1) l := by rw [← labs_eq, hC]; rfl
  have e2 : gridRest s X Y R C l.length (qf l) (zf l) = stripF (R + 1) X Y l + (topsF (R + 1) Y l + cellsF (R + 1) l) := by
    unfold gridRest
    have e3 : ∀ (P : Finset Pc) (f : Pc → ℝ × ℝ), P.val.map f = ∑ x ∈ P, {f x} := fun P f => by
      rw [Finset.sum, ← Multiset.sum_map_singleton (P.val.map f), Multiset.map_map]; rfl
    rw [e3]
    simp only [pcs, sum_disjSum, sum_sigma, sum_product]
    congr 1
    · -- strips
      unfold stripF
      rw [fams_eq_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [pcBox, gxr, gyh, rowS_eq, Nat.add_sub_cancel, Nat.add_right_cancel_iff]
      rfl
    · rw [← add_assoc]
      congr 1
      · have k := sum_blocks (r := R + 1) (F := fun q f z => fams q (fun t => 1 / ((f t + (R + 1 - 1) : ℕ) : ℝ)) (fun t => z - hsum (f t) (R + 1)) +
          {(∑ t ∈ range q, 1 / ((f t + (R + 1 - 1) : ℕ) : ℝ), Y - z)}) (fun q f g z hfg => by
            rw [fams_eq_sum, fams_eq_sum]
            congr 1
            · exact sum_congr rfl fun t ht => by rw [hfg t (mem_range.1 ht)]
            · congr 2; exact sum_congr rfl fun t ht => by rw [hfg t (mem_range.1 ht)]) l
        have k2 : topsF (R + 1) Y l = bsum (fun n q z => (fun q f z => fams q (fun t => 1 / ((f t + (R + 1 - 1) : ℕ) : ℝ)) (fun t => z - hsum (f t) (R + 1)) +
          {(∑ t ∈ range q, 1 / ((f t + (R + 1 - 1) : ℕ) : ℝ), Y - z)}) q (fun t => n + t * (R + 1)) z) l := by
          unfold topsF topF ssum
          congr 1
          funext n q z
          congr 3
          exact sum_congr rfl fun t _ => by congr 2; ring
        rw [k2, ← k, ← sum_add_distrib]
        refine sum_congr rfl fun b hb => ?_
        have hb := mem_range.1 hb
        rw [fams_eq_sum]
        congr 1
        simp only [pcBox, gxr]
        congr 2
        have hle := beta_mono (qf l) (Nat.succ_le_of_lt hb)
        rw [Nat.succ_eq_add_one, beta_len] at hle
        have e4 : rsF (R + 1) l R (beta (qf l) b) - rsF (R + 1) l R (beta (qf l) (b + 1)) = ∑ v ∈ Ico (beta (qf l) b) (beta (qf l) (b + 1)), 1 / ((a v + R : ℕ) : ℝ) := by
          unfold rsF
          rw [← sum_Ico_consecutive _ (beta_mono (qf l) (Nat.le_succ b)) hle]; ring
        rw [sub_sub_sub_cancel_left, e4, beta_succ, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        rfl
      · unfold cellsF cellF
        rw [hC, Nat.add_sub_cancel, Nat.add_sub_cancel]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [pcBox, cell, gxr, gyh]
        congr 2; ring
  rw [e1, e2] at F
  exact F.mv

end MeirMoser
