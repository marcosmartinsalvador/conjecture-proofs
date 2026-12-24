import conjectures.hibbard_deletion_coin.Cav

/-! Keys on a circle, and the search for the next key. Slot `j` can hold the positions
`n * a + j` with `a < M`, on a circle of length `n * M`. So two slots never hold the same position.
Positions are lifted to the integers. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The slot that can hold the position `q`. -/
def slot (n : ℕ) [NeZero n] (q : ℤ) : Fin n :=
  ⟨(q % n).toNat, by
    have h : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_neZero n
    have h1 := Int.emod_nonneg q h.ne'
    have h2 := Int.emod_lt_of_pos q h
    omega⟩

/-- The level of the position `q` in its slot. -/
def lev (n M : ℕ) [NeZero M] (q : ℤ) : Fin M :=
  ⟨(q / n % M).toNat, by
    have h : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_neZero M
    have h1 := Int.emod_nonneg (q / n) h.ne'
    have h2 := Int.emod_lt_of_pos (q / n) h
    omega⟩

/-- The position of level `a` in slot `j`. -/
def pos (j : Fin n) (a : Fin M) : ℤ := n * (a : ℕ) + (j : ℕ)

lemma n_pos : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_neZero n
lemma nM_pos : (0 : ℤ) < n * M :=
  mul_pos (by exact_mod_cast Nat.pos_of_neZero n) (by exact_mod_cast Nat.pos_of_neZero M)

lemma slot_val (q : ℤ) : ((slot n q : ℕ) : ℤ) = q % n := by
  have h1 := Int.emod_nonneg q (n_pos (n := n)).ne'
  simp only [slot]; omega

lemma lev_val (q : ℤ) : ((lev n M q : ℕ) : ℤ) = q / n % M := by
  have h1 := Int.emod_nonneg (q / n) (n_pos (n := M)).ne'
  simp only [lev]; omega

lemma slot_pos (j : Fin n) (a : Fin M) : slot n (pos j a) = j := by
  apply Fin.ext
  have h : ((slot n (pos j a) : ℕ) : ℤ) = (j : ℕ) := by
    rw [slot_val, pos, Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.2)
  exact_mod_cast h

lemma lev_pos (j : Fin n) (a : Fin M) : lev n M (pos j a) = a := by
  apply Fin.ext
  have h : ((lev n M (pos j a) : ℕ) : ℤ) = (a : ℕ) := by
    rw [lev_val, pos, Int.mul_add_ediv_left _ _ (n_pos (n := n)).ne',
      Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.2), add_zero]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.2)
  exact_mod_cast h

lemma dvd_of_slot_lev {q r : ℤ} (h1 : slot n q = slot n r) (h2 : lev n M q = lev n M r) :
    (n * M : ℤ) ∣ q - r := by
  have h3 : q % n = r % n := by rw [← slot_val, ← slot_val, h1]
  have h4 : q / n % M = r / n % M := by rw [← lev_val, ← lev_val, h2]
  obtain ⟨t, ht⟩ := (Int.emod_emod_of_dvd _ (dvd_refl _) ▸ Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h4 :
    (q / n - r / n) % M = 0) |> Int.dvd_of_emod_eq_zero
  refine ⟨t, ?_⟩
  have h5 := Int.emod_add_mul_ediv q n
  have h6 := Int.emod_add_mul_ediv r n
  calc q - r = n * (q / n - r / n) := by linarith
    _ = n * M * t := by rw [ht]; ring

lemma slot_add_mul (q t : ℤ) : slot n (q + n * M * t) = slot n q := by
  apply Fin.ext
  have h : ((slot n (q + n * M * t) : ℕ) : ℤ) = (slot n q : ℕ) := by
    rw [slot_val, slot_val, mul_assoc, Int.add_mul_emod_self_left]
  exact_mod_cast h

lemma lev_add_mul (q t : ℤ) : lev n M (q + n * M * t) = lev n M q := by
  apply Fin.ext
  have h : ((lev n M (q + n * M * t) : ℕ) : ℤ) = (lev n M q : ℕ) := by
    rw [lev_val, lev_val, mul_assoc, Int.add_mul_ediv_left _ _ (n_pos (n := n)).ne',
      Int.add_mul_emod_self_left]
  exact_mod_cast h

lemma pos_nonneg (j : Fin n) (a : Fin M) : 0 ≤ pos j a := by unfold pos; positivity

lemma pos_lt (j : Fin n) (a : Fin M) : pos j a < n * M := by
  have h1 : ((j : ℕ) : ℤ) < n := by exact_mod_cast j.2
  have h2 : ((a : ℕ) : ℤ) + 1 ≤ M := by exact_mod_cast a.2
  have h3 : (0 : ℤ) < n := n_pos
  unfold pos
  nlinarith

/-- A sign for each side of the coin. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

lemma sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

/-- Every other position is met on the way round the circle. -/
lemma exists_step (p : ℤ) (b : Bool) (i : Fin n) (a : Fin M)
    (h : ¬ (i = slot n p ∧ a = lev n M p)) :
    ∃ z : ℕ, 1 ≤ z ∧ z < n * M ∧ slot n (p + sg b * z) = i ∧ lev n M (p + sg b * z) = a := by
  have hN := nM_pos (n := n) (M := M)
  set y := sg b * (pos i a - p) with hy
  set z := y % (n * M) with hz
  have h1 : 0 ≤ z := Int.emod_nonneg _ hN.ne'
  have h2 : z < n * M := Int.emod_lt_of_pos _ hN
  have h3 : p + sg b * z = pos i a + n * M * (-(sg b * (y / (n * M)))) := by
    have h5 : z = y - n * M * (y / (n * M)) := by
      have := Int.emod_add_mul_ediv y (n * M); linarith
    have h6 : sg b * y = pos i a - p := by rw [hy, ← mul_assoc, sg_mul_self, one_mul]
    rw [h5]
    linear_combination h6
  have h4 : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h1
  have e1 : slot n (p + sg b * (z.toNat : ℕ)) = i := by rw [h4, h3, slot_add_mul, slot_pos]
  have e2 : lev n M (p + sg b * (z.toNat : ℕ)) = a := by rw [h4, h3, lev_add_mul, lev_pos]
  refine ⟨z.toNat, ?_, ?_, e1, e2⟩
  · by_contra h0
    have : z.toNat = 0 := by omega
    rw [this] at e1 e2
    exact h ⟨by simpa using e1.symm, by simpa using e2.symm⟩
  · have : ((z.toNat : ℕ) : ℤ) < (n * M : ℕ) := by rw [h4]; exact_mod_cast h2
    exact_mod_cast this

/-! ### The search -/

/-- Ask one position after another whether it holds a key; `z` is the present distance and `k` the
number of questions that are left. -/
def dist (c : Fin n → Fin M) (p e : ℤ) : ℕ → ℕ → ℕ
  | 0, z => z
  | k + 1, z => if c (slot n (p + e * z)) = lev n M (p + e * z) then z else dist c p e k (z + 1)

/-- The same search when each slot `i` is uniform on `A i`; what was learned is put in `A`. -/
noncomputable def srch (p e : ℤ) : ℕ → ℕ → (Fin n → Finset (Fin M)) →
    ((Fin n → Finset (Fin M)) → ℕ → ℝ) → ℝ
  | 0, z, A, F => F A z
  | k + 1, z, A, F =>
    if lev n M (p + e * z) ∈ A (slot n (p + e * z)) then
      1 / (A (slot n (p + e * z))).card *
        F (update A (slot n (p + e * z)) {lev n M (p + e * z)}) z +
      (1 - 1 / (A (slot n (p + e * z))).card) *
        srch p e k (z + 1) (update A (slot n (p + e * z))
          ((A (slot n (p + e * z))).erase (lev n M (p + e * z)))) F
    else srch p e k (z + 1) A F

/-- The average over the keys can be taken along the search. -/
lemma cav_dist (p e : ℤ) (G : (Fin n → Fin M) → ℕ → ℝ) (k : ℕ) :
    ∀ (z : ℕ) (A : Fin n → Finset (Fin M)),
      cav A (fun c => G c (dist c p e k z)) =
        srch p e k z A (fun A' z' => cav A' (fun c => G c z')) := by
  induction k with
  | zero => intro z A; rfl
  | succ k ih =>
    intro z A
    rw [srch]
    split_ifs with h
    · rw [cav_split_one h]
      congr 1
      · congr 1
        refine cav_congr fun c hc => ?_
        have h1 : c (slot n (p + e * z)) = lev n M (p + e * z) := by
          simpa using hc (slot n (p + e * z))
        rw [dist, if_pos h1]
      · congr 1
        rw [← ih]
        refine cav_congr fun c hc => ?_
        have h1 : c (slot n (p + e * z)) ≠ lev n M (p + e * z) := by
          have := hc (slot n (p + e * z))
          rw [update_self] at this
          exact ne_of_mem_erase this
        rw [dist, if_neg h1]
    · rw [← ih]
      refine cav_congr fun c hc => ?_
      have h1 : c (slot n (p + e * z)) ≠ lev n M (p + e * z) := fun h2 =>
        h (h2 ▸ hc (slot n (p + e * z)))
      rw [dist, if_neg h1]

lemma srch_const (p e : ℤ) (a : ℝ) (k : ℕ) : ∀ (z : ℕ) (A : Fin n → Finset (Fin M)),
    srch p e k z A (fun _ _ => a) = a := by
  induction k with
  | zero => intro z A; rfl
  | succ k ih =>
    intro z A
    rw [srch, ih, ih]
    split_ifs
    · ring
    · rfl

lemma srch_add (p e : ℤ) (F G : (Fin n → Finset (Fin M)) → ℕ → ℝ) (k : ℕ) :
    ∀ (z : ℕ) (A : Fin n → Finset (Fin M)),
      srch p e k z A (fun A z => F A z + G A z) = srch p e k z A F + srch p e k z A G := by
  induction k with
  | zero => intro z A; rfl
  | succ k ih =>
    intro z A
    rw [srch, ih, ih, srch, srch]
    split_ifs
    · ring
    · rfl

lemma srch_mul (p e : ℤ) (a : ℝ) (F : (Fin n → Finset (Fin M)) → ℕ → ℝ) (k : ℕ) :
    ∀ (z : ℕ) (A : Fin n → Finset (Fin M)),
      srch p e k z A (fun A z => a * F A z) = a * srch p e k z A F := by
  induction k with
  | zero => intro z A; rfl
  | succ k ih =>
    intro z A
    rw [srch, ih, ih, srch]
    split_ifs
    · ring
    · rfl

end Coin
