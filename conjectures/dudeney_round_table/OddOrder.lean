import conjectures.dudeney_round_table.Scheme

/-! Circular orders for `r = 2h + 1`: the blocks `{2j - 1, 2j}` in any order, and `r` at the end. -/

namespace DudeneyRoundTable

/-- An order of the blocks `1, ..., h`: block number `j` stands at place `u j`, and `v` is the inverse of `u`.
The number `r = 2h + 1` is the first half of block `h + 1`, which stays at place `h + 1`. -/
structure Ord (h : ℕ) where
  u : ℕ → ℕ
  v : ℕ → ℕ
  u_mem : ∀ j, 1 ≤ j → j ≤ h → 1 ≤ u j ∧ u j ≤ h
  v_mem : ∀ b, 1 ≤ b → b ≤ h → 1 ≤ v b ∧ v b ≤ h
  vu : ∀ j, 1 ≤ j → j ≤ h → v (u j) = j
  uv : ∀ b, 1 ≤ b → b ≤ h → u (v b) = b
  u_top : u (h + 1) = h + 1
  v_top : v (h + 1) = h + 1

namespace Ord
variable {h : ℕ} (O : Ord h)

theorem u_mem' (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ h + 1) : 1 ≤ O.u j ∧ O.u j ≤ h + 1 ∧ (O.u j = h + 1 ↔ j = h + 1) := by
  rcases Nat.lt_or_ge h j with h3 | h3
  · obtain rfl : j = h + 1 := by omega
    rw [O.u_top]; omega
  · have := O.u_mem j h1 h3; omega

theorem v_mem' (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ h + 1) : 1 ≤ O.v j ∧ O.v j ≤ h + 1 ∧ (O.v j = h + 1 ↔ j = h + 1) := by
  rcases Nat.lt_or_ge h j with h3 | h3
  · obtain rfl : j = h + 1 := by omega
    rw [O.v_top]; omega
  · have := O.v_mem j h1 h3; omega

theorem vu' (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ h + 1) : O.v (O.u j) = j := by
  rcases Nat.lt_or_ge h j with h3 | h3
  · obtain rfl : j = h + 1 := by omega
    rw [O.u_top, O.v_top]
  · exact O.vu j h1 h3

theorem uv' (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ h + 1) : O.u (O.v j) = j := by
  rcases Nat.lt_or_ge h j with h3 | h3
  · obtain rfl : j = h + 1 := by omega
    rw [O.v_top, O.u_top]
  · exact O.uv j h1 h3

/-- The place of `x`, from `1` to `r`. -/
def P (x : ℕ) : ℕ := if x % 2 = 1 then 2 * O.u ((x + 1) / 2) - 1 else 2 * O.u (x / 2)

/-- The number at a place from `1` to `r`. -/
def L (p : ℕ) : ℕ := if p % 2 = 1 then 2 * O.v ((p + 1) / 2) - 1 else 2 * O.v (p / 2)

theorem P_odd (j : ℕ) (hj : 1 ≤ j) : O.P (2 * j - 1) = 2 * O.u j - 1 := by
  have h1 : (2 * j - 1) % 2 = 1 := by omega
  have h2 : (2 * j - 1 + 1) / 2 = j := by omega
  simp only [P, h1, h2, if_pos]

theorem P_even (j : ℕ) : O.P (2 * j) = 2 * O.u j := by
  have h1 : ¬ (2 * j) % 2 = 1 := by omega
  have h2 : 2 * j / 2 = j := by omega
  simp only [P, h1, h2, ite_false]

theorem L_odd (j : ℕ) (hj : 1 ≤ j) : O.L (2 * j - 1) = 2 * O.v j - 1 := by
  have h1 : (2 * j - 1) % 2 = 1 := by omega
  have h2 : (2 * j - 1 + 1) / 2 = j := by omega
  simp only [L, h1, h2, if_pos]

theorem L_even (j : ℕ) : O.L (2 * j) = 2 * O.v j := by
  have h1 : ¬ (2 * j) % 2 = 1 := by omega
  have h2 : 2 * j / 2 = j := by omega
  simp only [L, h1, h2, ite_false]

theorem split_range {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * h + 1) :
    (∃ j, 1 ≤ j ∧ j ≤ h + 1 ∧ x = 2 * j - 1) ∨ ∃ j, 1 ≤ j ∧ j ≤ h ∧ x = 2 * j := by
  rcases Nat.even_or_odd' x with ⟨j, rfl | rfl⟩
  · exact Or.inr ⟨j, by omega, by omega, rfl⟩
  · exact Or.inl ⟨j + 1, by omega, by omega, by omega⟩

theorem P_mem {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * h + 1) : 1 ≤ O.P x ∧ O.P x ≤ 2 * h + 1 := by
  rcases split_range h1 h2 with ⟨j, h3, h4, rfl⟩ | ⟨j, h3, h4, rfl⟩
  · rw [O.P_odd j h3]; have := O.u_mem' j h3 h4; omega
  · rw [O.P_even]; have := O.u_mem j h3 h4; omega

theorem L_mem {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * h + 1) : 1 ≤ O.L x ∧ O.L x ≤ 2 * h + 1 := by
  rcases split_range h1 h2 with ⟨j, h3, h4, rfl⟩ | ⟨j, h3, h4, rfl⟩
  · rw [O.L_odd j h3]; have := O.v_mem' j h3 h4; omega
  · rw [O.L_even]; have := O.v_mem j h3 h4; omega

theorem LP {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * h + 1) : O.L (O.P x) = x := by
  rcases split_range h1 h2 with ⟨j, h3, h4, rfl⟩ | ⟨j, h3, h4, rfl⟩
  · rw [O.P_odd j h3, O.L_odd _ (O.u_mem' j h3 h4).1, O.vu' j h3 h4]
  · rw [O.P_even, O.L_even, O.vu j h3 h4]

theorem PL {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * h + 1) : O.P (O.L x) = x := by
  rcases split_range h1 h2 with ⟨j, h3, h4, rfl⟩ | ⟨j, h3, h4, rfl⟩
  · rw [O.L_odd j h3, O.P_odd _ (O.v_mem' j h3 h4).1, O.uv' j h3 h4]
  · rw [O.L_even, O.P_even, O.uv j h3 h4]

/-- The place of a residue, from `1` to `r`. -/
def rep (q : ZMod (2 * h + 1)) : ℕ := if q.val = 0 then 2 * h + 1 else q.val

theorem rep_mem (q : ZMod (2 * h + 1)) : 1 ≤ rep q ∧ rep q ≤ 2 * h + 1 := by
  have := ZMod.val_lt q
  unfold rep; split_ifs <;> omega

theorem cast_rep (q : ZMod (2 * h + 1)) : ((rep q : ℕ) : ZMod (2 * h + 1)) = q := by
  unfold rep; split_ifs with h1
  · rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero q).1 h1).symm
  · exact ZMod.natCast_zmod_val q

theorem rep_cast {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ 2 * h + 1) : rep ((p : ℕ) : ZMod (2 * h + 1)) = p := by
  unfold rep
  rcases Nat.lt_or_ge p (2 * h + 1) with h3 | h3
  · rw [ZMod.val_natCast_of_lt h3]; split_ifs <;> omega
  · obtain rfl : p = 2 * h + 1 := by omega
    rw [ZMod.natCast_self]; simp

/-- The next place. -/
theorem next {x y : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 2 * h + 1) (hy : 1 ≤ y) (hy' : y ≤ 2 * h + 1)
    (hn : ((O.P y : ℕ) : ZMod (2 * h + 1)) = (O.P x : ℕ) + 1) :
    (x < 2 * h + 1 ∧ x % 2 = 1 ∧ y = x + 1) ∨ (x = 2 * h + 1 ∧ y % 2 = 1) ∨ (x % 2 = 0 ∧ y % 2 = 1) := by
  have m1 := O.P_mem hx hx'
  have m2 := O.P_mem hy hy'
  have e1 : rep (((O.P y : ℕ) : ZMod (2 * h + 1))) = O.P y := rep_cast m2.1 m2.2
  have cases : O.P y = O.P x + 1 ∨ (O.P x = 2 * h + 1 ∧ O.P y = 1) := by
    rcases Nat.lt_or_ge (O.P x) (2 * h + 1) with h3 | h3
    · left
      rw [hn, ← Nat.cast_succ, rep_cast (by omega) (by omega)] at e1
      omega
    · right
      have h4 : O.P x = 2 * h + 1 := by omega
      refine ⟨h4, ?_⟩
      rw [hn, h4, ZMod.natCast_self, zero_add, ← Nat.cast_one, rep_cast le_rfl (by omega)] at e1
      omega
  rcases split_range hx hx' with ⟨a, ha, ha', rfl⟩ | ⟨a, ha, ha', rfl⟩ <;>
    rcases split_range hy hy' with ⟨b, hb, hb', rfl⟩ | ⟨b, hb, hb', rfl⟩
  · right; left
    rw [O.P_odd a ha, O.P_odd b hb] at cases
    have h1 := O.u_mem' a ha ha'
    have h2 := O.u_mem' b hb hb'
    omega
  · left
    rw [O.P_odd a ha, O.P_even b] at cases
    have h1 := O.u_mem' a ha ha'
    have h2 := O.u_mem' b hb (by omega)
    have h3 : O.u a = O.u b := by omega
    have h4 := congrArg O.v h3
    rw [O.vu' a ha ha', O.vu' b hb (by omega)] at h4
    omega
  · right; right; omega
  · exfalso
    rw [O.P_even, O.P_even] at cases
    omega

theorem half_mul (q : ZMod (2 * h + 1)) : 2 * (q * ((h : ZMod (2 * h + 1)) + 1)) = q := by
  have := ZMod.natCast_self (2 * h + 1)
  push_cast at this
  linear_combination q * this

/-- The scheme of an order of the blocks. -/
def scheme : Scheme (2 * h + 1) where
  pos x := (O.P x : ℕ)
  lab q := O.L (rep q)
  lab_pos_mem q := (O.L_mem (rep_mem q).1 (rep_mem q).2).1
  lab_le q := (O.L_mem (rep_mem q).1 (rep_mem q).2).2
  pos_lab q := by rw [O.PL (rep_mem q).1 (rep_mem q).2, cast_rep]
  lab_pos x h1 h2 := by rw [rep_cast (O.P_mem h1 h2).1 (O.P_mem h1 h2).2, O.LP h1 h2]
  k x _ := od x
  z _ := false
  loc x y y' h1 h2 h3 h4 h5 h6 hn := by
    have := O.next h3 h4 h5 h6 hn
    simp only [sg, od]
    rcases this with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> simp <;>
      first | omega | (exfalso; assumption)
  nz c := O.L (rep (c * ((h : ZMod (2 * h + 1)) + 1)))
  ni c := O.L (rep ((c + 1) * ((h : ZMod (2 * h + 1)) + 1)))
  nz_mem c := O.L_mem (rep_mem _).1 (rep_mem _).2
  ni_mem c := O.L_mem (rep_mem _).1 (rep_mem _).2
  nz_eq c := by
    rw [O.PL (rep_mem _).1 (rep_mem _).2, cast_rep, half_mul]; simp [tv]
  ni_eq c := by
    rw [O.PL (rep_mem _).1 (rep_mem _).2, cast_rep, half_mul]; simp [tv]
  nz_un y h1 h2 := by
    have : (2 * ((O.P y : ℕ) : ZMod (2 * h + 1)) - tv (2 * h + 1) false) * ((h : ZMod (2 * h + 1)) + 1) = (O.P y : ℕ) := by
      have := ZMod.natCast_self (2 * h + 1)
      push_cast at this
      simp only [tv, Bool.false_eq_true, ite_false]
      linear_combination ((O.P y : ℕ) : ZMod (2 * h + 1)) * this
    rw [this, rep_cast (O.P_mem h1 h2).1 (O.P_mem h1 h2).2, O.LP h1 h2]
  ni_un y h1 h2 := by
    have : (2 * ((O.P y : ℕ) : ZMod (2 * h + 1)) - tv (2 * h + 1) (!false) + 1) * ((h : ZMod (2 * h + 1)) + 1) = (O.P y : ℕ) := by
      have := ZMod.natCast_self (2 * h + 1)
      push_cast at this
      simp only [tv, Bool.not_false, ite_true]
      linear_combination ((O.P y : ℕ) : ZMod (2 * h + 1)) * this
    rw [this, rep_cast (O.P_mem h1 h2).1 (O.P_mem h1 h2).2, O.LP h1 h2]

end Ord

end DudeneyRoundTable
