import conjectures.dudeney_round_table.OddSwap

/-! Circular orders for `r = 2h`, `h` odd: the blocks `{2j - 1, 2j}` in any order that starts with block 1 and ends
with block `h`. -/

namespace DudeneyRoundTable

/-- An order of the blocks `1, ..., h` on the places `0, ..., h - 1`. -/
structure Ord2 (h : ℕ) where
  u : ℕ → ℕ
  v : ℕ → ℕ
  u_mem : ∀ j, 1 ≤ j → j ≤ h → u j < h
  v_mem : ∀ b, b < h → 1 ≤ v b ∧ v b ≤ h
  vu : ∀ j, 1 ≤ j → j ≤ h → v (u j) = j
  uv : ∀ b, b < h → u (v b) = b
  u_one : u 1 = 0
  odd : h % 2 = 1
  h3 : 3 ≤ h

namespace Ord2
variable {h : ℕ} (O : Ord2 h)

theorem v_zero : O.v 0 = 1 := by
  have := O.h3
  rw [← O.u_one, O.vu 1 le_rfl (by omega)]

theorem v_ne {b b' : ℕ} (h1 : b < h) (h2 : b' < h) (hn : b ≠ b') : O.v b ≠ O.v b' := by
  intro h3
  have := congrArg O.u h3
  rw [O.uv b h1, O.uv b' h2] at this
  exact hn this

/-- The place of `x`, from `0` to `r - 1`. -/
def P (x : ℕ) : ℕ := if x % 2 = 1 then 2 * O.u ((x + 1) / 2) else 2 * O.u (x / 2) + 1

/-- The number at a place. -/
def L (p : ℕ) : ℕ := if p % 2 = 0 then 2 * O.v (p / 2) - 1 else 2 * O.v (p / 2)

theorem P_odd (j : ℕ) (hj : 1 ≤ j) : O.P (2 * j - 1) = 2 * O.u j := by
  have h1 : (2 * j - 1) % 2 = 1 := by omega
  have h2 : (2 * j - 1 + 1) / 2 = j := by omega
  simp only [P, h1, h2, ite_true]

theorem P_even (j : ℕ) : O.P (2 * j) = 2 * O.u j + 1 := by
  have h1 : ¬ (2 * j) % 2 = 1 := by omega
  have h2 : 2 * j / 2 = j := by omega
  simp only [P, h1, h2, ite_false]

theorem L_odd (j : ℕ) : O.L (2 * j + 1) = 2 * O.v j := by
  have h1 : ¬ (2 * j + 1) % 2 = 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp only [L, h1, h2, ite_false]

theorem L_even (j : ℕ) : O.L (2 * j) = 2 * O.v j - 1 := by
  have h1 : (2 * j) % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  simp only [L, h1, h2, ite_true]

theorem split_range {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * h) :
    (∃ j, 1 ≤ j ∧ j ≤ h ∧ x = 2 * j - 1) ∨ ∃ j, 1 ≤ j ∧ j ≤ h ∧ x = 2 * j := by
  rcases Nat.even_or_odd' x with ⟨j, rfl | rfl⟩
  · exact Or.inr ⟨j, by omega, by omega, rfl⟩
  · exact Or.inl ⟨j + 1, by omega, by omega, by omega⟩

theorem split_place {p : ℕ} (h2 : p < 2 * h) : (∃ b, b < h ∧ p = 2 * b) ∨ ∃ b, b < h ∧ p = 2 * b + 1 := by
  rcases Nat.even_or_odd' p with ⟨j, rfl | rfl⟩
  · exact Or.inl ⟨j, by omega, rfl⟩
  · exact Or.inr ⟨j, by omega, rfl⟩

theorem P_mem {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * h) : O.P x < 2 * h := by
  rcases split_range h1 h2 with ⟨j, h3, h4, rfl⟩ | ⟨j, h3, h4, rfl⟩
  · rw [O.P_odd j h3]; have := O.u_mem j h3 h4; omega
  · rw [O.P_even]; have := O.u_mem j h3 h4; omega

theorem L_mem {p : ℕ} (h2 : p < 2 * h) : 1 ≤ O.L p ∧ O.L p ≤ 2 * h := by
  rcases split_place h2 with ⟨j, h3, rfl⟩ | ⟨j, h3, rfl⟩
  · rw [O.L_even]; have := O.v_mem j h3; omega
  · rw [O.L_odd]; have := O.v_mem j h3; omega

theorem LP {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2 * h) : O.L (O.P x) = x := by
  rcases split_range h1 h2 with ⟨j, h3, h4, rfl⟩ | ⟨j, h3, h4, rfl⟩
  · rw [O.P_odd j h3, O.L_even, O.vu j h3 h4]
  · rw [O.P_even, O.L_odd, O.vu j h3 h4]

theorem PL {p : ℕ} (h2 : p < 2 * h) : O.P (O.L p) = p := by
  rcases split_place h2 with ⟨j, h3, rfl⟩ | ⟨j, h3, rfl⟩
  · rw [O.L_even, O.P_odd _ (O.v_mem j h3).1, O.uv j h3]
  · rw [O.L_odd, O.P_even, O.uv j h3]

theorem P_one : O.P 1 = 0 := by
  have := O.P_odd 1 le_rfl
  rw [O.u_one] at this; exact this

/-- The number at the place opposite to 1. -/
def ap : ℕ := 2 * O.v ((h - 1) / 2)

theorem P_ap : O.P O.ap = h := by
  have := O.odd
  rw [ap, O.P_even, O.uv _ (by omega)]; omega

theorem val_eq {a b : ℕ} (ha : a < 2 * h) (hb : b < 2 * h) (e : (a : ZMod (2 * h)) = (b : ZMod (2 * h))) : a = b := by
  have := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

/-- The next place. -/
theorem next {x y : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 2 * h) (hy : 1 ≤ y) (hy' : y ≤ 2 * h)
    (hn : ((O.P y : ℕ) : ZMod (2 * h)) = (O.P x : ℕ) + 1) : (x % 2 = 1 ∧ y = x + 1) ∨ (x % 2 = 0 ∧ y % 2 = 1) := by
  have h3 := O.h3
  have m1 := O.P_mem hx hx'
  have m2 := O.P_mem hy hy'
  have cases : O.P y = O.P x + 1 ∨ (O.P x = 2 * h - 1 ∧ O.P y = 0) := by
    rcases Nat.lt_or_ge (O.P x + 1) (2 * h) with h4 | h4
    · left; exact val_eq m2 h4 (by rw [hn]; push_cast; ring)
    · right
      have h5 : O.P x + 1 = 2 * h := by omega
      refine ⟨by omega, val_eq m2 (by omega) ?_⟩
      rw [hn, ← Nat.cast_succ, Nat.succ_eq_add_one, h5]; simp
  rcases split_range hx hx' with ⟨a, ha, ha', rfl⟩ | ⟨a, ha, ha', rfl⟩ <;>
    rcases split_range hy hy' with ⟨b, hb, hb', rfl⟩ | ⟨b, hb, hb', rfl⟩
  · exfalso
    rw [O.P_odd a ha, O.P_odd b hb] at cases
    omega
  · left
    rw [O.P_odd a ha, O.P_even b] at cases
    have h3 : O.u a = O.u b := by omega
    have h4 := congrArg O.v h3
    rw [O.vu a ha ha', O.vu b hb hb'] at h4
    omega
  · right; omega
  · exfalso
    rw [O.P_even, O.P_even] at cases
    omega

/-- The place of the partner of `0` in the colour `n`. -/
def NZ (h n : ℕ) : ℕ := if n % 2 = 1 then (if n = 2 * h - 1 then 0 else if (n + 1) / 2 % 2 = 1 then (n + 1) / 2 else (n + 1) / 2 + h)
  else if n = 0 then h else if n / 2 % 2 = 0 then n / 2 else n / 2 + h

/-- The place of the partner of infinity in the colour `n`. -/
def NI (h n : ℕ) : ℕ := if n % 2 = 1 then (if n = 2 * h - 1 then h else if (n + 1) / 2 % 2 = 0 then (n + 1) / 2 else (n + 1) / 2 + h)
  else if n = 0 then 0 else if n / 2 % 2 = 1 then n / 2 else n / 2 + h

/-- The type of the edge to `0`. -/
def z (x : ℕ) : Bool := if x = 1 then true else if x = O.ap then false else !od x

theorem P_ne {x y : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 2 * h) (hy : 1 ≤ y) (hy' : y ≤ 2 * h) (hn : x ≠ y) : O.P x ≠ O.P y := by
  intro e; have := congrArg O.L e
  rw [O.LP hx hx', O.LP hy hy'] at this; exact hn this

theorem ap_mem : 2 ≤ O.ap ∧ O.ap ≤ 2 * h := by
  have := O.h3
  have := O.v_mem ((h - 1) / 2) (by omega)
  unfold ap; omega

/-- The type of the edge to `0`, by the place. -/
theorem z_eq {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 2 * h) :
    (O.P x = 0 ∧ O.z x = true) ∨ (O.P x = h ∧ O.z x = false) ∨
    (O.P x ≠ 0 ∧ O.P x ≠ h ∧ ((O.P x % 2 = 0 ∧ O.z x = false) ∨ (O.P x % 2 = 1 ∧ O.z x = true))) := by
  have h3 := O.h3
  have ma := O.ap_mem
  by_cases h1 : x = 1
  · left; subst h1; exact ⟨O.P_one, by simp [z]⟩
  · by_cases h2 : x = O.ap
    · right; left; subst h2; exact ⟨O.P_ap, by simp [z, h1]⟩
    · right; right
      refine ⟨?_, ?_, ?_⟩
      · have := O.P_ne hx hx' le_rfl (by omega) h1
        rwa [O.P_one] at this
      · have := O.P_ne hx hx' (by omega) (by omega) h2
        rwa [O.P_ap] at this
      · rcases split_range hx hx' with ⟨j, h4, h5, rfl⟩ | ⟨j, h4, h5, rfl⟩
        · left; rw [O.P_odd j h4]
          refine ⟨by omega, ?_⟩
          have : od (2 * j - 1) = true := by simp only [od, decide_eq_true_eq]; omega
          simp [z, h1, h2, this]
        · right; rw [O.P_even j]
          refine ⟨by omega, ?_⟩
          have : od (2 * j) = false := by simp only [od, decide_eq_false_iff_not]; omega
          simp [z, h1, h2, this]

theorem two_mul_sub (p : ℕ) (t : Bool) (hp : p < 2 * h) :
    ∃ n < 2 * h, 2 * ((p : ℕ) : ZMod (2 * h)) - tv (2 * h) t = (n : ZMod (2 * h)) ∧
      ((t = false ∧ (n = 2 * p ∨ n + 2 * h = 2 * p)) ∨ (t = true ∧ (n + 1 = 2 * p ∨ n + 1 + 2 * h = 2 * p ∨ (p = 0 ∧ n = 2 * h - 1)))) := by
  have m := ZMod.natCast_self (2 * h)
  cases t
  · rcases Nat.lt_or_ge (2 * p) (2 * h) with h1 | h1
    · exact ⟨2 * p, h1, by simp [tv], Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · refine ⟨2 * p - 2 * h, by omega, ?_, Or.inl ⟨rfl, Or.inr (by omega)⟩⟩
      rw [Nat.cast_sub h1, m]; simp [tv]
  · rcases Nat.eq_zero_or_pos p with h0 | h0
    · refine ⟨2 * h - 1, by omega, ?_, Or.inr ⟨rfl, Or.inr (Or.inr ⟨h0, rfl⟩)⟩⟩
      rw [Nat.cast_sub (by omega), m, h0]; simp [tv]
    · rcases Nat.lt_or_ge (2 * p - 1) (2 * h) with h1 | h1
      · refine ⟨2 * p - 1, h1, ?_, Or.inr ⟨rfl, Or.inl (by omega)⟩⟩
        rw [Nat.cast_sub (by omega)]; simp [tv]
      · refine ⟨2 * p - 1 - 2 * h, by omega, ?_, Or.inr ⟨rfl, Or.inr (Or.inl (by omega))⟩⟩
        rw [Nat.cast_sub h1, m, Nat.cast_sub (by omega)]; simp [tv]

theorem NZ_eq {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 2 * h) :
    NZ h (2 * ((O.P x : ℕ) : ZMod (2 * h)) - tv (2 * h) (O.z x)).val = O.P x := by
  have h3 := O.h3
  have hodd := O.odd
  have m := O.P_mem hx hx'
  obtain ⟨n, hn, e, hc⟩ := two_mul_sub (O.P x) (O.z x) m
  rw [e, ZMod.val_natCast_of_lt hn]
  have := O.z_eq hx hx'
  unfold NZ
  rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, ⟨c, d⟩ | ⟨c, d⟩⟩ <;> simp_all <;> split_ifs <;> omega

theorem NI_eq {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 2 * h) :
    NI h (2 * ((O.P x : ℕ) : ZMod (2 * h)) - tv (2 * h) (!O.z x)).val = O.P x := by
  have h3 := O.h3
  have hodd := O.odd
  have m := O.P_mem hx hx'
  obtain ⟨n, hn, e, hc⟩ := two_mul_sub (O.P x) (!O.z x) m
  rw [e, ZMod.val_natCast_of_lt hn]
  have := O.z_eq hx hx'
  unfold NI
  rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, ⟨c, d⟩ | ⟨c, d⟩⟩ <;> simp_all <;> split_ifs <;> omega

theorem NZ_spec (hh : 3 ≤ h) (hodd : h % 2 = 1) {n : ℕ} (hn : n < 2 * h) : NZ h n < 2 * h ∧
    ((n = 2 * h - 1 ∧ NZ h n = 0) ∨ (n % 2 = 1 ∧ n ≠ 2 * h - 1 ∧ NZ h n % 2 = 1 ∧ (2 * NZ h n = n + 1 ∨ 2 * NZ h n = n + 1 + 2 * h)) ∨
      (n = 0 ∧ NZ h n = h) ∨ (n % 2 = 0 ∧ n ≠ 0 ∧ NZ h n % 2 = 0 ∧ (2 * NZ h n = n ∨ 2 * NZ h n = n + 2 * h))) := by
  unfold NZ; split_ifs <;> omega

theorem NI_spec (hh : 3 ≤ h) (hodd : h % 2 = 1) {n : ℕ} (hn : n < 2 * h) : NI h n < 2 * h ∧
    ((n = 2 * h - 1 ∧ NI h n = h) ∨ (n % 2 = 1 ∧ n ≠ 2 * h - 1 ∧ NI h n % 2 = 0 ∧ (2 * NI h n = n + 1 ∨ 2 * NI h n = n + 1 + 2 * h)) ∨
      (n = 0 ∧ NI h n = 0) ∨ (n % 2 = 0 ∧ n ≠ 0 ∧ NI h n % 2 = 1 ∧ (2 * NI h n = n ∨ 2 * NI h n = n + 2 * h))) := by
  unfold NI; split_ifs <;> omega

theorem N_mem (hh : 3 ≤ h) (hodd : h % 2 = 1) {n : ℕ} (hn : n < 2 * h) : NZ h n < 2 * h ∧ NI h n < 2 * h :=
  ⟨(NZ_spec hh hodd hn).1, (NI_spec hh hodd hn).1⟩

theorem sg_self (x : ℕ) (k : ℕ → ℕ → Bool) (hx : 1 ≤ x) :
    sg k O.z false x x = decide (x % 2 = 1 ∧ x ≠ 1) ∧ sg k O.z true x x = decide (x = 1) := by
  by_cases h1 : x = 1
  · subst h1; simp [sg, z, od]
  · have ma : O.ap % 2 = 0 := by unfold ap; omega
    by_cases h2 : x % 2 = 1
    · have h3 : x ≠ O.ap := by rintro rfl; omega
      simp [sg, z, od, h1, h2, h3]
    · have h4 : od x = false := by simp [od, h2]
      simp [sg, h1, h2, h4]

/-- The scheme of an order of the blocks. -/
def scheme : Scheme (2 * h) where
  pos x := (O.P x : ℕ)
  lab q := O.L q.val
  lab_pos_mem q := by have := O.h3; have : NeZero (2 * h) := ⟨by omega⟩; exact (O.L_mem (ZMod.val_lt q)).1
  lab_le q := by have := O.h3; have : NeZero (2 * h) := ⟨by omega⟩; exact (O.L_mem (ZMod.val_lt q)).2
  pos_lab q := by
    have := O.h3; have : NeZero (2 * h) := ⟨by omega⟩
    rw [O.PL (ZMod.val_lt q), ZMod.natCast_zmod_val]
  lab_pos x h1 h2 := by rw [ZMod.val_natCast_of_lt (O.P_mem h1 h2), O.LP h1 h2]
  k x _ := if x = 1 then false else od x
  z := O.z
  loc x y y' h1 h2 h3 h4 h5 h6 hn := by
    have hn := O.next h3 h4 h5 h6 hn
    by_cases e1 : x = y
    · subst e1
      rw [(O.sg_self x _ h1).1]
      simp only [sg, od]
      rcases hn with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> simp <;> first | omega | (simp_all; omega)
    · by_cases e2 : x = y'
      · subst e2
        rw [(O.sg_self x _ h1).2]
        simp only [sg, od]
        rcases hn with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> simp <;> omega
      · simp only [sg, od, e1, e2, ite_false]
        rcases hn with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> simp <;> omega
  nz c := O.L (NZ h c.val)
  ni c := O.L (NI h c.val)
  nz_mem c := by
    have h3 := O.h3; have : NeZero (2 * h) := ⟨by omega⟩
    exact O.L_mem (N_mem h3 O.odd (ZMod.val_lt c)).1
  ni_mem c := by
    have h3 := O.h3; have : NeZero (2 * h) := ⟨by omega⟩
    exact O.L_mem (N_mem h3 O.odd (ZMod.val_lt c)).2
  nz_eq c := by
    have h3 := O.h3; have : NeZero (2 * h) := ⟨by omega⟩
    have hc := ZMod.val_lt c
    have hodd := O.odd
    have m := N_mem h3 hodd hc
    have mm := O.L_mem m.1
    have hz := O.z_eq mm.1 mm.2
    rw [O.PL m.1] at hz ⊢
    obtain ⟨n, hn, e, hc'⟩ := two_mul_sub (NZ h c.val) (O.z (O.L (NZ h c.val))) m.1
    rw [e]
    have : n = c.val := by
      have hs := (NZ_spec h3 hodd hc).2
      clear e
      revert hz hc' hs mm m
      generalize O.z (O.L (NZ h c.val)) = b
      generalize NZ h c.val = p
      intro m mm hz hc' hs
      rcases hz with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, a', ⟨a'', rfl⟩ | ⟨a'', rfl⟩⟩ <;> simp at hc' <;> omega
    rw [this, ZMod.natCast_zmod_val]
  ni_eq c := by
    have h3 := O.h3; have : NeZero (2 * h) := ⟨by omega⟩
    have hc := ZMod.val_lt c
    have hodd := O.odd
    have m := N_mem h3 hodd hc
    have mm := O.L_mem m.2
    have hz := O.z_eq mm.1 mm.2
    rw [O.PL m.2] at hz ⊢
    obtain ⟨n, hn, e, hc'⟩ := two_mul_sub (NI h c.val) (!O.z (O.L (NI h c.val))) m.2
    rw [e]
    have : n = c.val := by
      have hs := (NI_spec h3 hodd hc).2
      clear e
      revert hz hc' hs mm m
      generalize O.z (O.L (NI h c.val)) = b
      generalize NI h c.val = p
      intro m mm hz hc' hs
      rcases hz with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, a', ⟨a'', rfl⟩ | ⟨a'', rfl⟩⟩ <;> simp at hc' <;> omega
    rw [this, ZMod.natCast_zmod_val]
  nz_un y h1 h2 := by rw [O.NZ_eq h1 h2, O.LP h1 h2]
  ni_un y h1 h2 := by rw [O.NI_eq h1 h2, O.LP h1 h2]

end Ord2
end DudeneyRoundTable
