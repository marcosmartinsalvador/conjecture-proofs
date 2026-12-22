import conjectures.dudeney_round_table.OddSwap

/-! Schemes and repairs for `r` even, with every condition stated for natural numbers. -/

namespace DudeneyRoundTable

/-- The sign at `x` of the edge of type `false` between `x` and `y` is plus. -/
def SF (K : ℕ → ℕ → Prop) (Z : ℕ → Prop) (x y : ℕ) : Prop :=
  (x = y ∧ ¬ Z x ∧ x % 2 = 1) ∨ (x < y ∧ K x y) ∨ (y < x ∧ (x - y) % 2 = 1)

/-- The sign at `x` of the edge of type `true` between `x` and `y` is plus. -/
def ST (K : ℕ → ℕ → Prop) (Z : ℕ → Prop) (x y : ℕ) : Prop :=
  (x = y ∧ Z x ∧ x % 2 = 1) ∨ (x < y ∧ ¬ K x y) ∨ (y < x ∧ (x - y) % 2 = 1)

section
variable {K : ℕ → ℕ → Prop} {Z : ℕ → Prop} {x y : ℕ}
theorem SF_lt (h : x < y) : SF K Z x y ↔ K x y := by
  have h1 : x ≠ y := by omega
  have h2 : ¬ y < x := by omega
  simp [SF, h, h1, h2]
theorem ST_lt (h : x < y) : ST K Z x y ↔ ¬ K x y := by
  have h1 : x ≠ y := by omega
  have h2 : ¬ y < x := by omega
  simp [ST, h, h1, h2]
theorem SF_gt (h : y < x) : SF K Z x y ↔ (x - y) % 2 = 1 := by
  have h1 : x ≠ y := by omega
  have h2 : ¬ x < y := by omega
  simp [SF, h, h1, h2]
theorem ST_gt (h : y < x) : ST K Z x y ↔ (x - y) % 2 = 1 := by
  have h1 : x ≠ y := by omega
  have h2 : ¬ x < y := by omega
  simp [ST, h, h1, h2]
theorem SF_eq (h : x = y) : SF K Z x y ↔ ¬ Z x ∧ x % 2 = 1 := by subst h; simp [SF]
theorem ST_eq (h : x = y) : ST K Z x y ↔ Z x ∧ x % 2 = 1 := by subst h; simp [ST]

/-- The local condition, by the order of the numbers. -/
theorem loc_of {y' : ℕ} (h1 : x < y → x < y' → (K x y ↔ K x y')) (h2 : x < y → y' < x → (K x y ↔ ¬ (x - y') % 2 = 1))
    (h3 : x < y → x = y' → (K x y ↔ ¬ (Z x ∧ x % 2 = 1))) (h4 : y < x → x < y' → ((x - y) % 2 = 1 ↔ K x y'))
    (h5 : y < x → y' < x → ((x - y) % 2 = 1 ↔ ¬ (x - y') % 2 = 1)) (h6 : y < x → x = y' → ((x - y) % 2 = 1 ↔ ¬ (Z x ∧ x % 2 = 1)))
    (h7 : x = y → x < y' → ((¬ Z x ∧ x % 2 = 1) ↔ K x y')) (h8 : x = y → y' < x → ((¬ Z x ∧ x % 2 = 1) ↔ ¬ (x - y') % 2 = 1))
    (h9 : x = y → x = y' → False) : SF K Z x y ↔ ¬ ST K Z x y' := by
  rcases Nat.lt_trichotomy x y with h | h | h <;> rcases Nat.lt_trichotomy x y' with h' | h' | h'
  · rw [SF_lt h, ST_lt h', not_not]; exact h1 h h'
  · rw [SF_lt h, ST_eq h']; exact h3 h h'
  · rw [SF_lt h, ST_gt h']; exact h2 h h'
  · rw [SF_eq h, ST_lt h', not_not]; exact h7 h h'
  · exact (h9 h h').elim
  · rw [SF_eq h, ST_gt h']; exact h8 h h'
  · rw [SF_gt h, ST_lt h', not_not]; exact h4 h h'
  · rw [SF_gt h, ST_eq h']; exact h6 h h'
  · rw [SF_gt h, ST_gt h']; exact h5 h h'
end

/-- A circular order of `1, ..., r`: `x` is at place `P x`, and `L` is the inverse of `P`. -/
structure Ex (r : ℕ) where
  P : ℕ → ℕ
  L : ℕ → ℕ
  K : ℕ → ℕ → Prop
  Z : ℕ → Prop
  even : r % 2 = 0
  hr : 0 < r
  P_mem : ∀ x, 1 ≤ x → x ≤ r → P x < r
  L_mem : ∀ p, p < r → 1 ≤ L p ∧ L p ≤ r
  LP : ∀ x, 1 ≤ x → x ≤ r → L (P x) = x
  PL : ∀ p, p < r → P (L p) = p
  loc : ∀ x y y', 1 ≤ x → x ≤ r → 1 ≤ y → y ≤ r → 1 ≤ y' → y' ≤ r → (P y' = P y + 1 ∨ (P y = r - 1 ∧ P y' = 0)) →
    (SF K Z x y ↔ ¬ ST K Z x y')
  opp : ∀ x y, 1 ≤ x → x ≤ r → 1 ≤ y → y ≤ r → P y = P x + r / 2 → (Z x ↔ ¬ Z y)

namespace Ex
variable {r : ℕ} (E : Ex r)
open Classical

noncomputable def k (x y : ℕ) : Bool := decide (E.K x y)
noncomputable def z (x : ℕ) : Bool := decide (E.Z x)

theorem sgF (x y : ℕ) : sg E.k E.z false x y = decide (SF E.K E.Z x y) := by
  rcases Nat.lt_trichotomy x y with h | rfl | h
  · have h1 : x ≠ y := by omega
    have h2 : ¬ y < x := by omega
    simp [sg, SF, k, h, h1, h2]
  · by_cases hz : E.Z x <;> simp [sg, SF, z, od, hz]
  · have h1 : x ≠ y := by omega
    have h2 : ¬ x < y := by omega
    simp [sg, SF, od, h, h1, h2]

theorem sgT (x y : ℕ) : sg E.k E.z true x y = decide (ST E.K E.Z x y) := by
  rcases Nat.lt_trichotomy x y with h | rfl | h
  · have h1 : x ≠ y := by omega
    have h2 : ¬ y < x := by omega
    by_cases hk : E.K x y <;> simp [sg, ST, k, h, h1, h2, hk]
  · by_cases hz : E.Z x <;> simp [sg, ST, z, od, hz]
  · have h1 : x ≠ y := by omega
    have h2 : ¬ x < y := by omega
    simp [sg, ST, od, h, h1, h2]

theorem cong2 {a b : ℕ} (hr : 0 < r) (ha : a ≤ 2 * r) (hb : b ≤ 2 * r) (h : (a : ZMod r) = (b : ZMod r)) :
    a = b ∨ a = b + r ∨ a + r = b ∨ a = b + 2 * r ∨ a + 2 * r = b := by
  have h' : ((a : ℤ) : ZMod r) = ((b : ℤ) : ZMod r) := by push_cast; exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h'
  have h1 : k ≤ 2 := by
    by_contra h3
    have : (r : ℤ) * 3 ≤ r * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have h2 : -2 ≤ k := by
    by_contra h3
    have : (r : ℤ) * k ≤ r * (-3) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  interval_cases k <;> omega

theorem cong {a b : ℕ} (hr : 0 < r) (ha : a < 2 * r) (hb : b ≤ r) (h : (a : ZMod r) = (b : ZMod r)) :
    a = b ∨ a = b + r ∨ a + r = b := by
  have := cong2 hr ha.le (by omega) h
  omega

/-- The two ways in which a place can be paired with itself. -/
noncomputable def g (s : Bool) (q : ZMod r) : ZMod r := 2 * q - tv r (xor s (E.z (E.L q.val)))

include E in
theorem two_eq {p q : ℕ} {s t : Bool} (hp : p < r) (hq : q < r)
    (h : 2 * ((p : ℕ) : ZMod r) - tv r s = 2 * ((q : ℕ) : ZMod r) - tv r t) :
    s = t ∧ (p = q ∨ p = q + r / 2 ∨ q = p + r / 2) := by
  have he := E.even
  have h' : ((2 * p + (if t then 1 else 0) : ℕ) : ZMod r) = ((2 * q + (if s then 1 else 0) : ℕ) : ZMod r) := by
    cases s <;> cases t <;> simp only [tv, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> push_cast <;>
      linear_combination h
  have := cong2 E.hr (by split_ifs <;> omega) (by split_ifs <;> omega) h'
  cases s <;> cases t <;> simp at this ⊢ <;> omega

theorem g_inj [NeZero r] (s : Bool) : Function.Injective (E.g s) := by
  intro q q' h
  have hq := ZMod.val_lt q
  have hq' := ZMod.val_lt q'
  have m := E.L_mem _ hq
  have m' := E.L_mem _ hq'
  unfold g at h
  rw [← ZMod.natCast_zmod_val q, ← ZMod.natCast_zmod_val q'] at h ⊢
  rw [ZMod.val_natCast_of_lt hq, ZMod.val_natCast_of_lt hq'] at h
  obtain ⟨h1, h2⟩ := E.two_eq hq hq' h
  have hz : E.z (E.L q.val) = E.z (E.L q'.val) := by
    revert h1; cases s <;> cases E.z (E.L q.val) <;> cases E.z (E.L q'.val) <;> simp
  have hz' : E.Z (E.L q.val) ↔ E.Z (E.L q'.val) := by simpa [z] using hz
  rcases h2 with h2 | h2 | h2
  · rw [h2]
  · have := E.opp _ _ m'.1 m'.2 m.1 m.2 (by rw [E.PL _ hq, E.PL _ hq']; exact h2)
    tauto
  · have := E.opp _ _ m.1 m.2 m'.1 m'.2 (by rw [E.PL _ hq, E.PL _ hq']; exact h2)
    tauto

theorem exists_g (s : Bool) : ∃ gi : ZMod r → ZMod r, ∀ q, gi (E.g s q) = q ∧ E.g s (gi q) = q := by
  have : NeZero r := ⟨by have := E.hr; omega⟩
  have hb : Function.Bijective (E.g s) := (Finite.injective_iff_bijective).1 (E.g_inj s)
  exact ⟨(Equiv.ofBijective _ hb).symm, fun q => ⟨(Equiv.ofBijective _ hb).symm_apply_apply q,
    (Equiv.ofBijective _ hb).apply_symm_apply q⟩⟩

noncomputable def gi (s : Bool) : ZMod r → ZMod r := (E.exists_g s).choose
theorem gi_spec (s : Bool) (q : ZMod r) : E.gi s (E.g s q) = q ∧ E.g s (E.gi s q) = q := (E.exists_g s).choose_spec q

/-- The scheme of the order. -/
noncomputable def scheme : Scheme r where
  pos x := (E.P x : ℕ)
  lab q := E.L q.val
  lab_pos_mem q := by have : NeZero r := ⟨by have := E.hr; omega⟩; exact (E.L_mem _ (ZMod.val_lt q)).1
  lab_le q := by have : NeZero r := ⟨by have := E.hr; omega⟩; exact (E.L_mem _ (ZMod.val_lt q)).2
  pos_lab q := by
    have : NeZero r := ⟨by have := E.hr; omega⟩
    rw [E.PL _ (ZMod.val_lt q), ZMod.natCast_zmod_val]
  lab_pos x h1 h2 := by rw [ZMod.val_natCast_of_lt (E.P_mem x h1 h2), E.LP x h1 h2]
  k := E.k
  z := E.z
  loc x y y' h1 h2 h3 h4 h5 h6 hn := by
    have m := E.P_mem y h3 h4
    have m' := E.P_mem y' h5 h6
    have hc : E.P y' = E.P y + 1 ∨ (E.P y = r - 1 ∧ E.P y' = 0) := by
      have := cong (a := E.P y') (b := E.P y + 1) E.hr (by omega) (by omega) (by rw [hn]; push_cast; ring)
      omega
    have := E.loc x y y' h1 h2 h3 h4 h5 h6 hc
    rw [E.sgF, E.sgT]
    by_cases a : SF E.K E.Z x y <;> by_cases b : ST E.K E.Z x y' <;> simp_all
  nz c := E.L (E.gi false c).val
  ni c := E.L (E.gi true c).val
  nz_mem c := by have : NeZero r := ⟨by have := E.hr; omega⟩; exact E.L_mem _ (ZMod.val_lt _)
  ni_mem c := by have : NeZero r := ⟨by have := E.hr; omega⟩; exact E.L_mem _ (ZMod.val_lt _)
  nz_eq c := by
    have : NeZero r := ⟨by have := E.hr; omega⟩
    have := (E.gi_spec false c).2
    rw [E.PL _ (ZMod.val_lt _), ZMod.natCast_zmod_val]
    simpa [g] using this
  ni_eq c := by
    have : NeZero r := ⟨by have := E.hr; omega⟩
    have := (E.gi_spec true c).2
    rw [E.PL _ (ZMod.val_lt _), ZMod.natCast_zmod_val]
    simpa [g] using this
  nz_un y h1 h2 := by
    have := (E.gi_spec false (E.P y : ℕ)).1
    simp only [g, ZMod.val_natCast_of_lt (E.P_mem y h1 h2), E.LP y h1 h2, Bool.false_xor] at this
    rw [this, ZMod.val_natCast_of_lt (E.P_mem y h1 h2), E.LP y h1 h2]
  ni_un y h1 h2 := by
    have := (E.gi_spec true (E.P y : ℕ)).1
    simp only [g, ZMod.val_natCast_of_lt (E.P_mem y h1 h2), E.LP y h1 h2, Bool.true_xor] at this
    rw [this, ZMod.val_natCast_of_lt (E.P_mem y h1 h2), E.LP y h1 h2]

end Ex
end DudeneyRoundTable
