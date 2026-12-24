import conjectures.meir_moser_squares.Moves

/-!
The staggered grid. `r` rows and `c` columns of squares with sides `s i j` that go down in `i` and in `j`.
Row `i` ends at the right side of the box, column `j` starts at its bottom. The free boxes are: one strip at
the left end of each row, one box above each column, and one small cell between four neighbouring squares.
-/

namespace MeirMoser

open Finset

variable (s : ℕ → ℕ → ℝ) (X : ℝ) (c : ℕ)

/-- The left side of square `(i, j)`; for `j = c` the right side of the box. -/
noncomputable def gx (i j : ℕ) : ℝ := X - ∑ v ∈ Ico j c, s i v
/-- The bottom of square `(i, j)`; for `i = r` the top of the column. -/
noncomputable def gy (i j : ℕ) : ℝ := ∑ u ∈ range i, s u j

variable {s X c} {r : ℕ}

theorem gx_succ {i j : ℕ} (h : j < c) : gx s X c i (j + 1) = gx s X c i j + s i j := by
  unfold gx; rw [Finset.sum_eq_sum_Ico_succ_bot h]; ring

@[simp] theorem gx_last (i : ℕ) : gx s X c i c = X := by simp [gx]

theorem gy_succ (i j : ℕ) : gy s (i + 1) j = gy s i j + s i j := by simp [gy, sum_range_succ]
@[simp] theorem gy_zero (j : ℕ) : gy s 0 j = 0 := by simp [gy]

theorem gx_mono_col (h0 : ∀ i j, 0 ≤ s i j) (i : ℕ) {j k : ℕ} (h : j ≤ k) : gx s X c i j ≤ gx s X c i k := by
  unfold gx
  have : ∑ v ∈ Ico k c, s i v ≤ ∑ v ∈ Ico j c, s i v :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h) fun _ _ _ => h0 _ _
  linarith

theorem gx_mono_row (hi : ∀ i j, s (i + 1) j ≤ s i j) (j : ℕ) {i k : ℕ} (h : i ≤ k) : gx s X c i j ≤ gx s X c k j := by
  unfold gx
  have : ∑ v ∈ Ico j c, s k v ≤ ∑ v ∈ Ico j c, s i v :=
    sum_le_sum fun v _ => antitone_nat_of_succ_le (f := fun i => s i v) (fun i => hi i v) h
  linarith

theorem gy_mono_row (h0 : ∀ i j, 0 ≤ s i j) (j : ℕ) {i k : ℕ} (h : i ≤ k) : gy s i j ≤ gy s k j :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun _ _ _ => h0 _ _

theorem gy_anti_col (hj : ∀ i j, s i (j + 1) ≤ s i j) (i : ℕ) {j k : ℕ} (h : j ≤ k) : gy s i k ≤ gy s i j :=
  sum_le_sum fun u _ => antitone_nat_of_succ_le (f := fun j => s u j) (fun j => hj u j) h

theorem abel (d f : ℕ → ℝ) (m : ℕ) : d 0 * f 0 + ∑ j ∈ range (m + 1), (d (j + 1) - d j) * f j +
    ∑ j ∈ range m, d (j + 1) * (f (j + 1) - f j) = d (m + 1) * f m := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ (fun j => (d (j + 1) - d j) * f j) (m + 1), sum_range_succ (fun j => d (j + 1) * (f (j + 1) - f j)) m]
    linear_combination ih

/-- The areas add up. -/
theorem grid_area (R C : ℕ) (X Y : ℝ) :
    X * Y = ∑ i ∈ range (R + 1), ∑ j ∈ range (C + 1), s i j ^ 2 + (∑ i ∈ range R, gx s X (C + 1) i 0 * s i 0 +
      gx s X (C + 1) R 0 * (Y - gy s R 0) +
      ∑ j ∈ range (C + 1), s R j * (Y - gy s (R + 1) j) +
      ∑ i ∈ range R, ∑ j ∈ range C, (gx s X (C + 1) (i + 1) (j + 1) - gx s X (C + 1) i (j + 1)) *
        (gy s (i + 1) j - gy s (i + 1) (j + 1))) := by
  induction R with
  | zero =>
    have h : ∀ j ∈ range (C + 1), s 0 j * (Y - gy s 1 j) = s 0 j * Y - s 0 j ^ 2 := fun j _ => by
      rw [gy_succ]; simp; ring
    simp only [zero_add, sum_range_one, sum_range_zero, gy_zero, sub_zero, add_zero]
    rw [sum_congr rfl h, sum_sub_distrib, ← sum_mul]
    simp only [gx, ← range_eq_Ico]; ring
  | succ R ih =>
    rw [ih, sum_range_succ _ (R + 1), sum_range_succ (fun i => gx s X (C + 1) i 0 * s i 0),
      sum_range_succ (fun i => ∑ j ∈ range C, _) R]
    have h := abel (fun j => gx s X (C + 1) (R + 1) j - gx s X (C + 1) R j) (fun j => Y - gy s (R + 1) j) C
    simp only [gx_last, sub_self, zero_mul] at h
    have h1 : ∑ j ∈ range (C + 1), (gx s X (C + 1) (R + 1) (j + 1) - gx s X (C + 1) R (j + 1) -
        (gx s X (C + 1) (R + 1) j - gx s X (C + 1) R j)) * (Y - gy s (R + 1) j) =
        ∑ j ∈ range (C + 1), s (R + 1) j ^ 2 + ∑ j ∈ range (C + 1), s (R + 1) j * (Y - gy s (R + 1 + 1) j) -
        ∑ j ∈ range (C + 1), s R j * (Y - gy s (R + 1) j) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [gx_succ (mem_range.1 hj), gx_succ (mem_range.1 hj), gy_succ (R + 1)]; ring
    have h2 : ∀ j ∈ range C, (gx s X (C + 1) (R + 1) (j + 1) - gx s X (C + 1) R (j + 1)) *
        (gy s (R + 1) j - gy s (R + 1) (j + 1)) = (gx s X (C + 1) (R + 1) (j + 1) - gx s X (C + 1) R (j + 1)) *
        (Y - gy s (R + 1) (j + 1) - (Y - gy s (R + 1) j)) := fun j _ => by ring
    rw [h1] at h
    rw [sum_congr rfl h2]
    have h3 := gy_succ (s := s) R 0
    linear_combination -h + gx s X (C + 1) R 0 * h3

variable (h0 : ∀ i j, 0 ≤ s i j) (hi : ∀ i j, s (i + 1) j ≤ s i j) (hj : ∀ i j, s i (j + 1) ≤ s i j)

variable (s X c) in
/-- The box of the square `(i, j)`. -/
noncomputable def sqBox (i j : ℕ) : Box := ⟨gx s X c i j, gy s i j, s i j, s i j⟩

include h0 hi hj

/-- The four corners of a cell lie in this order. -/
theorem sep_sq {i j i' j' : ℕ} (hc : j < c) (h : i < i' ∨ i = i' ∧ j < j') :
    Sep (sqBox s X c i j) (sqBox s X c i' j') := by
  have a1 := gx_succ (s := s) (X := X) (i := i) hc
  have a3 := gy_succ (s := s) i j
  rcases h with h | ⟨rfl, h⟩
  · rcases le_or_gt j' j with k | k
    · refine Or.inr (Or.inr (Or.inl ?_))
      have := gy_mono_row h0 j' (Nat.succ_le_of_lt h)
      have := gy_anti_col hj (i + 1) k
      simp only [sqBox]; simp only [Nat.succ_eq_add_one] at *; linarith
    · refine Or.inl ?_
      have := gx_mono_col (X := X) (c := c) h0 i (Nat.succ_le_of_lt k)
      have := gx_mono_row (X := X) (c := c) hi j' h.le
      simp only [sqBox]; simp only [Nat.succ_eq_add_one] at *; linarith
  · refine Or.inl ?_
    have := gx_mono_col (X := X) (c := c) h0 i (Nat.succ_le_of_lt h)
    simp only [sqBox]; simp only [Nat.succ_eq_add_one] at *; linarith

/-- A square and a cell. The cell `(i, j)` here lies between rows `i`, `i + 1` and columns `j`, `j + 1`. -/
theorem sep_sq_cell {i j i' j' : ℕ} (hc : j' < c) :
    Sep (sqBox s X c i' j') ⟨gx s X c i (j + 1), gy s (i + 1) (j + 1), gx s X c (i + 1) (j + 1) - gx s X c i (j + 1),
      gy s (i + 1) j - gy s (i + 1) (j + 1)⟩ := by
  have a1 := gx_succ (s := s) (X := X) (i := i') hc
  have a3 := gy_succ (s := s) i' j'
  rcases le_or_gt (i + 1) i' with h | h <;> rcases le_or_gt (j + 1) j' with k | k
  · refine Or.inr (Or.inl ?_)
    have := gx_mono_row (X := X) (c := c) hi j' h
    have := gx_mono_col (X := X) (c := c) h0 (i + 1) k
    simp only [sqBox]; linarith
  · refine Or.inr (Or.inr (Or.inr ?_))
    have := gy_mono_row h0 j' h
    have := gy_anti_col hj (i + 1) (Nat.lt_succ_iff.1 k)
    simp only [sqBox]; linarith
  · refine Or.inr (Or.inr (Or.inl ?_))
    have := gy_mono_row h0 j' (Nat.succ_le_of_lt h)
    have := gy_anti_col hj (i + 1) k
    simp only [sqBox]; simp only [Nat.succ_eq_add_one] at *; linarith
  · refine Or.inl ?_
    have := gx_mono_col (X := X) (c := c) h0 i' (Nat.succ_le_of_lt k)
    have := gx_mono_row (X := X) (c := c) hi (j + 1) (Nat.lt_succ_iff.1 h)
    simp only [sqBox]; simp only [Nat.succ_eq_add_one] at *; linarith

/-- A square and the strip of row `i'`. -/
theorem sep_sq_strip {i j i' : ℕ} (hh : ℝ) :
    Sep (sqBox s X c i j) ⟨0, gy s i' 0, gx s X c i' 0, hh⟩ := by
  have a3 := gy_succ (s := s) i j
  rcases le_or_gt i' i with h | h
  · refine Or.inr (Or.inl ?_)
    have := gx_mono_row (X := X) (c := c) hi j h
    have := gx_mono_col (X := X) (c := c) h0 i' (Nat.zero_le j)
    simp only [sqBox]; linarith
  · refine Or.inr (Or.inr (Or.inl ?_))
    have := gy_mono_row h0 j (Nat.succ_le_of_lt h)
    have := gy_anti_col hj i' (Nat.zero_le j)
    simp only [sqBox]; simp only [Nat.succ_eq_add_one] at *; linarith

/-- A square and a box above the grid that starts at column `j'`. -/
theorem sep_sq_up {R i j j' : ℕ} (hR : i ≤ R) (hc : j < c) {z : ℝ} (hz : gy s (R + 1) j' ≤ z) (w hh : ℝ) :
    Sep (sqBox s X c i j) ⟨gx s X c R j', z, w, hh⟩ := by
  have a1 := gx_succ (s := s) (X := X) (i := i) hc
  have a3 := gy_succ (s := s) i j
  rcases le_or_gt j' j with k | k
  · refine Or.inr (Or.inr (Or.inl ?_))
    have := gy_mono_row h0 j (Nat.succ_le_succ hR)
    have := gy_anti_col hj (R + 1) k
    simp only [sqBox]; simp only [Nat.succ_eq_add_one] at *; linarith
  · refine Or.inl ?_
    have := gx_mono_col (X := X) (c := c) h0 i (Nat.succ_le_of_lt k)
    have := gx_mono_row (X := X) (c := c) hi j' hR
    simp only [sqBox]; simp only [Nat.succ_eq_add_one] at *; linarith

variable (s X c) in
/-- The cell between rows `i`, `i + 1` and columns `j`, `j + 1`. -/
noncomputable def cell (i j : ℕ) : Box := ⟨gx s X c i (j + 1), gy s (i + 1) (j + 1), gx s X c (i + 1) (j + 1) - gx s X c i (j + 1),
      gy s (i + 1) j - gy s (i + 1) (j + 1)⟩

theorem sep_cell {i j i' j' : ℕ} (h : i < i' ∨ i = i' ∧ j < j') : Sep (cell s X c i j) (cell s X c i' j') := by
  rcases h with h | ⟨rfl, h⟩
  · rcases le_or_gt j j' with k | k
    · refine Or.inl ?_
      have := gx_mono_row (X := X) (c := c) hi (j + 1) (Nat.succ_le_of_lt h)
      have := gx_mono_col (X := X) (c := c) h0 i' (Nat.succ_le_succ k)
      simp only [cell]; simp only [Nat.succ_eq_add_one] at *; linarith
    · refine Or.inr (Or.inr (Or.inl ?_))
      have := gy_mono_row h0 j (Nat.succ_le_succ h.le)
      have := gy_anti_col hj (i' + 1) (Nat.succ_le_of_lt k)
      simp only [cell]; simp only [Nat.succ_eq_add_one] at *; linarith
  · refine Or.inr (Or.inr (Or.inr ?_))
    have := gy_anti_col hj (i + 1) (Nat.succ_le_of_lt h)
    simp only [cell]; simp only [Nat.succ_eq_add_one] at *; linarith

theorem sep_cell_strip {i j i' : ℕ} (hh : ℝ) : Sep (cell s X c i j) ⟨0, gy s i' 0, gx s X c i' 0, hh⟩ := by
  rcases le_or_gt i' i with h | h
  · refine Or.inr (Or.inl ?_)
    have := gx_mono_row (X := X) (c := c) hi (j + 1) h
    have := gx_mono_col (X := X) (c := c) h0 i' (Nat.zero_le (j + 1))
    simp only [cell]; linarith
  · refine Or.inr (Or.inr (Or.inl ?_))
    have := gy_mono_row h0 j (Nat.succ_le_of_lt h)
    have := gy_anti_col hj i' (Nat.zero_le j)
    simp only [cell]; simp only [Nat.succ_eq_add_one] at *; linarith

theorem sep_cell_up {R i j j' : ℕ} (hR : i < R) {z : ℝ} (hz : gy s (R + 1) j' ≤ z) (w hh : ℝ) :
    Sep (cell s X c i j) ⟨gx s X c R j', z, w, hh⟩ := by
  rcases le_or_gt j' j with k | k
  · refine Or.inr (Or.inr (Or.inl ?_))
    have := gy_mono_row h0 j (Nat.succ_le_succ hR.le)
    have := gy_anti_col hj (R + 1) k
    simp only [cell]; simp only [Nat.succ_eq_add_one] at *; linarith
  · refine Or.inl ?_
    have := gx_mono_col (X := X) (c := c) h0 (i + 1) (Nat.succ_le_of_lt k)
    have := gx_mono_row (X := X) (c := c) hi j' (Nat.succ_le_of_lt hR)
    simp only [cell]; simp only [Nat.succ_eq_add_one] at *; linarith

omit h0 hi hj

/-- Blocks of columns: block `b` has the columns `β b, ..., β (b + 1) - 1`. -/
def beta (q : ℕ → ℕ) (b : ℕ) : ℕ := ∑ i ∈ range b, q i

theorem beta_succ (q : ℕ → ℕ) (b : ℕ) : beta q (b + 1) = beta q b + q b := by simp [beta, sum_range_succ]
theorem beta_mono (q : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : beta q a ≤ beta q b :=
  sum_le_sum_of_subset (range_subset_range.2 h)

theorem sum_beta (q : ℕ → ℕ) (f : ℕ → ℝ) (B : ℕ) :
    ∑ j ∈ range (beta q B), f j = ∑ b ∈ range B, ∑ t ∈ range (q b), f (beta q b + t) := by
  induction B with
  | zero => simp [beta]
  | succ B ih => rw [beta_succ, sum_range_add, ih, sum_range_succ]

/-- The free boxes of the grid: strips; tops, in blocks of columns; the wide boxes over the blocks; cells. -/
abbrev Pc := ℕ ⊕ (Σ _ : ℕ, ℕ) ⊕ ℕ ⊕ ℕ × ℕ

variable (s X c) in
/-- The free boxes. There are `R + 1` rows and `c` columns; the last strip goes up to the top `Y`, and the
tops of block `b` go up to `z b`. -/
noncomputable def pcBox (Y : ℝ) (R : ℕ) (q : ℕ → ℕ) (z : ℕ → ℝ) : Pc → Box
  | .inl i => ⟨0, gy s i 0, gx s X c i 0, if i = R then Y - gy s R 0 else s i 0⟩
  | .inr (.inl ⟨b, t⟩) => ⟨gx s X c R (beta q b + t), gy s (R + 1) (beta q b + t), s R (beta q b + t),
      z b - gy s (R + 1) (beta q b + t)⟩
  | .inr (.inr (.inl b)) => ⟨gx s X c R (beta q b), z b, gx s X c R (beta q (b + 1)) - gx s X c R (beta q b), Y - z b⟩
  | .inr (.inr (.inr (i, j))) => cell s X c i j

/-- The free boxes that there are. -/
def pcs (R C B : ℕ) (q : ℕ → ℕ) : Finset Pc :=
  (range (R + 1)).disjSum (((range B).sigma fun b => range (q b)).disjSum ((range B).disjSum (range R ×ˢ range C)))

theorem mem_pcs {R C B : ℕ} {q : ℕ → ℕ} : ∀ {a : Pc}, a ∈ pcs R C B q ↔ match a with
    | .inl i => i ≤ R
    | .inr (.inl ⟨b, t⟩) => b < B ∧ t < q b
    | .inr (.inr (.inl b)) => b < B
    | .inr (.inr (.inr (i, j))) => i < R ∧ j < C
  | .inl i => by simp [pcs]
  | .inr (.inl ⟨b, t⟩) => by simp [pcs]
  | .inr (.inr (.inl b)) => by simp [pcs]
  | .inr (.inr (.inr (i, j))) => by simp [pcs]

include h0 hi hj

/-- The free boxes do not overlap. -/
theorem sep_pcs {R C B : ℕ} {q : ℕ → ℕ} {z : ℕ → ℝ} {Y : ℝ} (hB : beta q B = c)
    (hz : ∀ b < B, gy s (R + 1) (beta q b) ≤ z b) :
    ∀ a ∈ pcs R C B q, ∀ b ∈ pcs R C B q, a ≠ b → Sep (pcBox s X c Y R q z a) (pcBox s X c Y R q z b) := by
  have hu : ∀ {b t}, b < B → t < q b → beta q b + t < c := fun {b t} hb ht => by
    have := beta_mono q (Nat.succ_le_of_lt hb); rw [Nat.succ_eq_add_one, beta_succ] at this; omega
  have hlt : ∀ {b b' t}, b < b' → t < q b → beta q b + t < beta q b' := fun {b b' t} hb ht => by
    have := beta_mono q (Nat.succ_le_of_lt hb); rw [Nat.succ_eq_add_one, beta_succ] at this; omega
  -- strips
  have ss : ∀ i i', i < i' → i' ≤ R → Sep (pcBox s X c Y R q z (.inl i)) (pcBox s X c Y R q z (.inl i')) := by
    intro i i' h h'
    refine Or.inr (Or.inr (Or.inl ?_))
    have e : i ≠ R := by omega
    have := gy_mono_row h0 0 (Nat.succ_le_of_lt h)
    have := gy_succ (s := s) i 0
    simp only [pcBox, ite_eq_right e]; simp only [Nat.succ_eq_add_one] at *; linarith
  have su : ∀ i j w hh zz, i ≤ R → Sep (pcBox s X c Y R q z (.inl i)) ⟨gx s X c R j, zz, w, hh⟩ := by
    intro i j w hh zz h
    refine Or.inl ?_
    have := gx_mono_row (X := X) (c := c) hi 0 h
    have := gx_mono_col (X := X) (c := c) h0 R (Nat.zero_le j)
    simp only [pcBox]; linarith
  have sc : ∀ i i' j, Sep (pcBox s X c Y R q z (.inl i)) (cell s X c i' j) :=
    fun i i' j => (sep_cell_strip h0 hi hj _).symm
  -- tops
  have tt : ∀ b t b' t', b < B → t < q b → b' < B → t' < q b' → (b < b' ∨ b = b' ∧ t < t') →
      Sep (pcBox s X c Y R q z (.inr (.inl ⟨b, t⟩))) (pcBox s X c Y R q z (.inr (.inl ⟨b', t'⟩))) := by
    intro b t b' t' hb ht hb' ht' h
    refine Or.inl ?_
    have k : beta q b + t < beta q b' + t' := by
      rcases h with h | ⟨rfl, h⟩
      · have := hlt h ht; omega
      · omega
    have := gx_mono_col (X := X) (c := c) h0 R (Nat.succ_le_of_lt k)
    have := gx_succ (s := s) (X := X) (i := R) (hu hb ht)
    simp only [pcBox]; simp only [Nat.succ_eq_add_one] at *; linarith
  have tw : ∀ b t b', b < B → t < q b → b' < B →
      Sep (pcBox s X c Y R q z (.inr (.inl ⟨b, t⟩))) (pcBox s X c Y R q z (.inr (.inr (.inl b')))) := by
    intro b t b' hb ht hb'
    rcases lt_trichotomy b b' with h | rfl | h
    · refine Or.inl ?_
      have := gx_mono_col (X := X) (c := c) h0 R (Nat.succ_le_of_lt (hlt h ht))
      have := gx_succ (s := s) (X := X) (i := R) (hu hb ht)
      simp only [pcBox]; simp only [Nat.succ_eq_add_one] at *; linarith
    · refine Or.inr (Or.inr (Or.inl ?_)); simp only [pcBox]; linarith
    · refine Or.inr (Or.inl ?_)
      have := gx_mono_col (X := X) (c := c) h0 R ((beta_mono q (Nat.succ_le_of_lt h)).trans (Nat.le_add_right _ t))
      simp only [pcBox]; simp only [Nat.succ_eq_add_one] at *; linarith
  have ww : ∀ b b', b < b' → Sep (pcBox s X c Y R q z (.inr (.inr (.inl b)))) (pcBox s X c Y R q z (.inr (.inr (.inl b')))) := by
    intro b b' h
    refine Or.inl ?_
    have := gx_mono_col (X := X) (c := c) h0 R (beta_mono q (Nat.succ_le_of_lt h))
    simp only [pcBox]; simp only [Nat.succ_eq_add_one] at *; linarith
  have tc : ∀ b t i j, i < R → Sep (pcBox s X c Y R q z (.inr (.inl ⟨b, t⟩))) (cell s X c i j) :=
    fun b t i j h => (sep_cell_up h0 hi hj h le_rfl _ _).symm
  have wc : ∀ b i j, b < B → i < R → Sep (pcBox s X c Y R q z (.inr (.inr (.inl b)))) (cell s X c i j) :=
    fun b i j hb h => (sep_cell_up h0 hi hj h (hz b hb) _ _).symm
  rintro (i | ⟨b, t⟩ | b | ⟨i, j⟩) ha (i' | ⟨b', t'⟩ | b' | ⟨i', j'⟩) hb hab <;>
    have ha := mem_pcs.1 ha <;> have hb := mem_pcs.1 hb <;> simp only at ha hb
  · rcases lt_trichotomy i i' with h | rfl | h
    · exact ss _ _ h hb
    · exact absurd rfl hab
    · exact (ss _ _ h ha).symm
  · exact su _ _ _ _ _ ha
  · exact su _ _ _ _ _ ha
  · exact sc _ _ _
  · exact (su _ _ _ _ _ hb).symm
  · by_cases h : b < b' ∨ b = b' ∧ t < t'
    · exact tt _ _ _ _ ha.1 ha.2 hb.1 hb.2 h
    · refine (tt _ _ _ _ hb.1 hb.2 ha.1 ha.2 ?_).symm
      rcases lt_trichotomy b b' with k | rfl | k
      · exact absurd (Or.inl k) h
      · refine Or.inr ⟨rfl, ?_⟩
        have : t ≠ t' := by rintro rfl; exact hab rfl
        omega
      · exact Or.inl k
  · exact tw _ _ _ ha.1 ha.2 hb
  · exact tc _ _ _ _ hb.1
  · exact (su _ _ _ _ _ hb).symm
  · exact (tw _ _ _ hb.1 hb.2 ha).symm
  · rcases lt_trichotomy b b' with h | rfl | h
    · exact ww _ _ h
    · exact absurd rfl hab
    · exact (ww _ _ h).symm
  · exact wc _ _ _ ha hb.1
  · exact (sc _ _ _).symm
  · exact (tc _ _ _ _ ha.1).symm
  · exact (wc _ _ _ hb ha.1).symm
  · by_cases h : i < i' ∨ i = i' ∧ j < j'
    · exact sep_cell h0 hi hj h
    · refine (sep_cell h0 hi hj ?_).symm
      rcases lt_trichotomy i i' with k | rfl | k
      · exact absurd (Or.inl k) h
      · refine Or.inr ⟨rfl, ?_⟩
        have : j ≠ j' := by rintro rfl; exact hab rfl
        omega
      · exact Or.inl k

/-- The free boxes lie in the big box. -/
theorem in_pcs {R C B : ℕ} {q : ℕ → ℕ} {z : ℕ → ℝ} {Y : ℝ} (hB : beta q B = c) (hc : c = C + 1) (hX : 0 ≤ gx s X c 0 0)
    (hz : ∀ b < B, gy s (R + 1) (beta q b) ≤ z b) (hY : ∀ b < B, z b ≤ Y) (hY0 : gy s (R + 1) 0 ≤ Y) :
    ∀ a ∈ pcs R C B q, In (pcBox s X c Y R q z a) ⟨0, 0, X, Y⟩ := by
  have hu : ∀ {b t}, b < B → t < q b → beta q b + t < c := fun {b t} hb ht => by
    have := beta_mono q (Nat.succ_le_of_lt hb); rw [Nat.succ_eq_add_one, beta_succ] at this; omega
  have x0 : ∀ i j, 0 ≤ gx s X c i j := fun i j =>
    hX.trans ((gx_mono_row hi 0 (Nat.zero_le i)).trans (gx_mono_col h0 i (Nat.zero_le j)))
  have xX : ∀ i j, j ≤ c → gx s X c i j ≤ X := fun i j h => (gx_mono_col h0 i h).trans_eq (gx_last i)
  have y0 : ∀ i j, 0 ≤ gy s i j := fun i j => sum_nonneg fun _ _ => h0 _ _
  have yY : ∀ i j, i ≤ R + 1 → gy s i j ≤ Y := fun i j h =>
    (gy_mono_row h0 j h).trans ((gy_anti_col hj _ (Nat.zero_le j)).trans hY0)
  rintro (i | ⟨b, t⟩ | b | ⟨i, j⟩) ha <;> have ha := mem_pcs.1 ha <;> simp only at ha
  · refine ⟨le_rfl, ?_, y0 _ _, ?_⟩
    · have := xX i 0 (Nat.zero_le _); simp only [pcBox]; linarith
    · simp only [pcBox]; split_ifs with h
      · subst h; linarith
      · have := yY (i + 1) 0 (by omega); rw [gy_succ] at this; linarith
  · have k := hu ha.1 ha.2
    have := gx_succ (s := s) (X := X) (i := R) k
    have := xX R _ (Nat.succ_le_of_lt k)
    have := hY b ha.1
    refine ⟨x0 _ _, ?_, y0 _ _, ?_⟩ <;> simp only [pcBox] <;> simp only [Nat.succ_eq_add_one] at * <;> linarith
  · have := xX R (beta q (b + 1)) (hB ▸ beta_mono q (Nat.succ_le_of_lt ha))
    refine ⟨x0 _ _, ?_, (y0 _ _).trans (hz b ha), ?_⟩ <;> simp only [pcBox] <;> linarith
  · have := xX (i + 1) (j + 1) (by omega)
    have := yY (i + 1) j (by omega)
    refine ⟨x0 _ _, ?_, y0 _ _, ?_⟩ <;> simp only [pcBox, cell] <;> linarith

omit h0 hi hj

/-- The part above the grid, block by block. -/
theorem up_area {R B : ℕ} {q : ℕ → ℕ} (z : ℕ → ℝ) (Y : ℝ) (hB : beta q B = c) :
    ∑ j ∈ range c, s R j * (Y - gy s (R + 1) j) =
      ∑ b ∈ range B, ∑ t ∈ range (q b), s R (beta q b + t) * (z b - gy s (R + 1) (beta q b + t)) +
      ∑ b ∈ range B, (gx s X c R (beta q (b + 1)) - gx s X c R (beta q b)) * (Y - z b) := by
  rw [← hB, sum_beta, ← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  have h : ∀ k ≤ q b, gx s X c R (beta q b + k) - gx s X c R (beta q b) = ∑ t ∈ range k, s R (beta q b + t) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have := beta_mono q (Nat.succ_le_of_lt (mem_range.1 hb))
      rw [Nat.succ_eq_add_one, beta_succ] at this
      rw [sum_range_succ, ← ih (by omega), ← add_assoc, gx_succ (by omega)]; ring
  rw [hB, beta_succ, h _ le_rfl, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by ring

/-- The labels of the grid: column `j` has the labels `a j, ..., a j + r - 1`. -/
def gridLabels (a : ℕ → ℕ) (r c : ℕ) : Finset ℕ := (range c).biUnion fun j => Ico (a j) (a j + r)

/-- The sizes of the free boxes of the grid. -/
noncomputable def gridRest (s : ℕ → ℕ → ℝ) (X Y : ℝ) (R C B : ℕ) (q : ℕ → ℕ) (z : ℕ → ℝ) : Multiset (ℝ × ℝ) :=
  (pcs R C B q).val.map fun a => ((pcBox s X (C + 1) Y R q z a).w, (pcBox s X (C + 1) Y R q z a).h)

/-- The staggered grid. -/
theorem grid_fill {R C B : ℕ} {a : ℕ → ℕ} {q : ℕ → ℕ} {z : ℕ → ℝ} {X Y : ℝ} (ha0 : 0 < a 0)
    (ha : ∀ j, a j + (R + 1) ≤ a (j + 1)) (hB : beta q B = C + 1)
    (hs : s = fun i j => 1 / ((a j + i : ℕ) : ℝ))
    (hX : ∑ j ∈ range (C + 1), 1 / (a j : ℝ) ≤ X)
    (hz : ∀ b < B, gy s (R + 1) (beta q b) ≤ z b) (hY : ∀ b < B, z b ≤ Y) :
    Fill X Y (gridLabels a (R + 1) (C + 1)) (gridRest s X Y R C B q z) := by
  have hmono : Monotone a := monotone_nat_of_le_succ fun j => by have := ha j; omega
  have hpos : ∀ j, 0 < a j := fun j => ha0.trans_le (hmono (Nat.zero_le j))
  have h0 : ∀ i j, 0 ≤ s i j := fun i j => by rw [hs]; positivity
  have hi : ∀ i j, s (i + 1) j ≤ s i j := fun i j => by
    rw [hs]
    exact one_div_le_one_div_of_le (by have := hpos j; positivity) (by exact_mod_cast (by omega : a j + i ≤ a j + (i + 1)))
  have hj : ∀ i j, s i (j + 1) ≤ s i j := fun i j => by
    rw [hs]
    exact one_div_le_one_div_of_le (by have := hpos j; positivity) (by exact_mod_cast (by have := ha j; omega : a j + i ≤ a (j + 1) + i))
  have hBpos : 0 < B := by
    rcases Nat.eq_zero_or_pos B with rfl | h
    · simp [beta] at hB
    · exact h
  have hY0 : gy s (R + 1) 0 ≤ Y := by
    have h1 := hz 0 hBpos
    have h2 := hY 0 hBpos
    simp only [beta, range_zero, sum_empty] at h1
    linarith
  have hX' : 0 ≤ gx s X (C + 1) 0 0 := by
    rw [gx, hs, ← range_eq_Ico]; simp only [add_zero]; linarith
  have hlab : ∀ {i j i' j'}, i < R + 1 → i' < R + 1 → a j + i = a j' + i' → i = i' ∧ j = j' := by
    intro i j i' j' h h' e
    have key : ∀ j j', j < j' → a j + (R + 1) ≤ a j' := fun j j' h => (ha j).trans (hmono (Nat.succ_le_of_lt h))
    rcases lt_trichotomy j j' with k | rfl | k
    · have := key _ _ k; omega
    · exact ⟨by omega, rfl⟩
    · have := key _ _ k; omega
  have hmem : ∀ n, n ∈ gridLabels a (R + 1) (C + 1) ↔ ∃ ij : ℕ × ℕ, ij.1 < R + 1 ∧ ij.2 < C + 1 ∧ a ij.2 + ij.1 = n := by
    intro n
    simp only [gridLabels, mem_biUnion, mem_range, mem_Ico, Prod.exists]
    constructor
    · rintro ⟨j, hj, h1, h2⟩; exact ⟨n - a j, j, by omega, hj, by omega⟩
    · rintro ⟨i, j, h1, h2, rfl⟩; exact ⟨j, h2, by omega, by omega⟩
  classical
  let p : ℕ → ℝ × ℝ := fun n => if h : ∃ ij : ℕ × ℕ, ij.1 < R + 1 ∧ ij.2 < C + 1 ∧ a ij.2 + ij.1 = n then
    (gx s X (C + 1) h.choose.1 h.choose.2, gy s h.choose.1 h.choose.2) else 0
  have hp : ∀ i j, i < R + 1 → j < C + 1 → sq (a j + i) (p (a j + i)) = sqBox s X (C + 1) i j := by
    intro i j h1 h2
    have h : ∃ ij : ℕ × ℕ, ij.1 < R + 1 ∧ ij.2 < C + 1 ∧ a ij.2 + ij.1 = a j + i := ⟨(i, j), h1, h2, rfl⟩
    obtain ⟨e1, e2⟩ := hlab h.choose_spec.1 h1 h.choose_spec.2.2
    simp only [p, dite_eq_left h, sq, sqBox, e1, e2, hs]
  have hsep := sep_pcs (X := X) h0 hi hj (C := C) (Y := Y) hB hz
  have hin := in_pcs h0 hi hj (C := C) hB rfl hX' hz hY hY0
  refine ⟨?_, p, (pcs R C B q).toList.map (pcBox s X (C + 1) Y R q z), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have e1 : area (gridRest s X Y R C B q z) = ∑ a ∈ pcs R C B q, (pcBox s X (C + 1) Y R q z a).w * (pcBox s X (C + 1) Y R q z a).h := by
      simp only [area, gridRest, Multiset.map_map]; rfl
    have e2 : sqArea (gridLabels a (R + 1) (C + 1)) = ∑ i ∈ range (R + 1), ∑ j ∈ range (C + 1), s i j ^ 2 := by
      rw [sqArea, gridLabels, sum_biUnion, sum_comm]
      · refine sum_congr rfl fun j _ => ?_
        rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        exact sum_congr rfl fun i _ => by simp only [hs]; rw [div_pow, one_pow]
      · intro j _ j' _ h
        have key : ∀ j j', j < j' → a j + (R + 1) ≤ a j' := fun j j' h => (ha j).trans (hmono (Nat.succ_le_of_lt h))
        rw [Function.onFun, Finset.disjoint_left]
        intro n h1 h2
        rw [mem_Ico] at h1 h2
        rcases lt_or_gt_of_ne h with k | k
        · have := key _ _ k; omega
        · have := key _ _ k; omega
    rw [e1, e2, grid_area (s := s) R C X Y, up_area (c := C + 1) z Y hB]
    simp only [pcs, sum_disjSum, sum_sigma, sum_product]
    rw [sum_range_succ (fun i => (pcBox s X (C + 1) Y R q z (.inl i)).w * _) R]
    have e3 : ∑ i ∈ range R, (pcBox s X (C + 1) Y R q z (.inl i)).w * (pcBox s X (C + 1) Y R q z (.inl i)).h =
        ∑ i ∈ range R, gx s X (C + 1) i 0 * s i 0 := sum_congr rfl fun i hi => by
      have : i ≠ R := (mem_range.1 hi).ne
      simp only [pcBox, ite_eq_right this]
    rw [e3]
    simp only [pcBox, cell, ite_true]
    ring
  · intro n hn
    obtain ⟨⟨i, j⟩, h1, h2, rfl⟩ := (hmem n).1 hn
    rw [hp i j h1 h2]
    have := gx_succ (s := s) (X := X) (i := i) h2
    have := gx_mono_col (X := X) (c := C + 1) h0 i (Nat.succ_le_of_lt h2)
    have := gx_last (s := s) (X := X) (c := C + 1) i
    have := gy_succ (s := s) i j
    have := gy_mono_row h0 j (Nat.succ_le_of_lt h1)
    have := gy_anti_col hj (R + 1) (Nat.zero_le j)
    have hy : 0 ≤ gy s i j := sum_nonneg fun _ _ => h0 _ _
    refine ⟨hX'.trans ((gx_mono_row hi 0 (Nat.zero_le i)).trans (gx_mono_col h0 i (Nat.zero_le j))), ?_,
      hy, ?_⟩ <;> simp only [sqBox] <;> simp only [Nat.succ_eq_add_one] at * <;> linarith
  · simp only [List.mem_map, mem_toList]
    rintro _ ⟨b, hb, rfl⟩; exact hin b hb
  · intro m hm n hn hmn
    obtain ⟨⟨i, j⟩, h1, h2, rfl⟩ := (hmem m).1 hm
    obtain ⟨⟨i', j'⟩, h1', h2', rfl⟩ := (hmem n).1 hn
    simp only at *
    rw [hp i j h1 h2, hp i' j' h1' h2']
    by_cases h : i < i' ∨ i = i' ∧ j < j'
    · exact sep_sq h0 hi hj h2 h
    · refine (sep_sq h0 hi hj h2' ?_).symm
      rcases lt_trichotomy i i' with k | rfl | k
      · exact absurd (Or.inl k) h
      · refine Or.inr ⟨rfl, ?_⟩
        have : j ≠ j' := by rintro rfl; exact hmn rfl
        omega
      · exact Or.inl k
  · intro n hn
    obtain ⟨⟨i, j⟩, h1, h2, rfl⟩ := (hmem n).1 hn
    simp only [List.mem_map, mem_toList]
    simp only at h1 h2
    rw [hp i j h1 h2]
    rintro _ ⟨b, hb, rfl⟩
    rcases b with i' | ⟨b, t⟩ | b | ⟨i', j'⟩ <;> have hb := mem_pcs.1 hb <;> simp only at hb
    · exact sep_sq_strip h0 hi hj _
    · exact sep_sq_up h0 hi hj (by omega) h2 le_rfl _ _
    · exact sep_sq_up h0 hi hj (by omega) h2 (hz b hb) _ _
    · exact sep_sq_cell h0 hi hj h2
  · rw [List.pairwise_map]
    refine List.Nodup.pairwise_of_forall_ne (nodup_toList _) fun a ha b hb hab => ?_
    exact hsep a (mem_toList.1 ha) b (mem_toList.1 hb) hab
  · have : (((pcs R C B q).toList.map (pcBox s X (C + 1) Y R q z) : List Box) : Multiset Box) =
        (pcs R C B q).val.map (pcBox s X (C + 1) Y R q z) := by
      rw [← Multiset.map_coe, Finset.coe_toList]
    rw [this, gridRest, Multiset.rel_map]
    exact Multiset.rel_refl_of_refl_on fun x _ => Or.inl ⟨rfl, rfl⟩

end MeirMoser
