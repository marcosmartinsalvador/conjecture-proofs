import conjectures.dudeney_round_table.OddOrder

/-! The repair for `r = 2h + 1`: exchange the colours 1 and 3 on one cycle. -/

namespace DudeneyRoundTable

/-- To prove that everything is connected, it is enough to look at functions that are constant along the edges. -/
theorem conn_of_fun {X : Type} {G M : X → X}
    (h : ∀ (Y : Type) (f : X → Y), (∀ v, f (G v) = f v) → (∀ v, f (M v) = f v) → ∀ v w, f v = f w) : Conn G M := by
  intro R hR h1 h2 v w
  let s : Setoid X := ⟨R, hR⟩
  have := h (Quotient s) (Quotient.mk s) (fun v => Quotient.sound (hR.symm (h1 v)))
    (fun v => Quotient.sound (hR.symm (h2 v))) v w
  exact Quotient.exact this

theorem cast_eq {n a b : ℕ} (k : ℕ) (h : a = b + n * k) : (a : ZMod n) = (b : ZMod n) := by
  rw [h]; push_cast; rw [ZMod.natCast_self]; ring

namespace Ord
variable {h : ℕ} (O : Ord h)

/-- The odd number of the block at place `b`, with a sign. -/
def o (b : ℕ) (s : Bool) : Pt (2 * h + 1) := sp (2 * h + 1) (2 * O.v b - 1) s
/-- The even number of the block at place `b`, with a sign. -/
def e (b : ℕ) (s : Bool) : Pt (2 * h + 1) := sp (2 * h + 1) (2 * O.v b) s

theorem pos_o {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ h + 1) : O.scheme.pos (2 * O.v b - 1) = ((2 * b - 1 : ℕ) : ZMod (2 * h + 1)) := by
  show ((O.P _ : ℕ) : ZMod (2 * h + 1)) = _
  rw [O.P_odd _ (O.v_mem' b h1 h2).1, O.uv' b h1 h2]

theorem pos_e {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ h) : O.scheme.pos (2 * O.v b) = ((2 * b : ℕ) : ZMod (2 * h + 1)) := by
  show ((O.P _ : ℕ) : ZMod (2 * h + 1)) = _
  rw [O.P_even, O.uv b h1 h2]

theorem v_ne {b b' : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ h + 1) (h1' : 1 ≤ b') (h2' : b' ≤ h + 1) (hn : b ≠ b') : O.v b ≠ O.v b' := by
  intro h3
  have := congrArg O.u h3
  rw [O.uv' b h1 h2, O.uv' b' h1' h2'] at this
  exact hn this

section edges
variable {b b' : ℕ} {c : ZMod (2 * h + 1)}

/-- `o⁺` of the earlier block and `o⁻` of the later block. -/
theorem oo (h1 : 1 ≤ b) (h2 : b ≤ h + 1) (h1' : 1 ≤ b') (h2' : b' ≤ h + 1) (hv : O.v b < O.v b')
    (hc : ((2 * (b + b') - 2 : ℕ) : ZMod (2 * h + 1)) = c) : O.scheme.C c (O.o b true) = O.o b' false := by
  have m := O.v_mem' b h1 h2
  have m' := O.v_mem' b' h1' h2'
  have := O.scheme.edge' (x := 2 * O.v b - 1) (y := 2 * O.v b' - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) false (c := c) (by
      rw [O.pos_o h1 h2, O.pos_o h1' h2', ← hc]
      simp only [tv, Bool.false_eq_true, ite_false, sub_zero]
      rw [← Nat.cast_add]; congr 1; omega)
  have e1 : sg O.scheme.k O.scheme.z false (2 * O.v b - 1) (2 * O.v b' - 1) = true := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  have e2 : sg O.scheme.k O.scheme.z false (2 * O.v b' - 1) (2 * O.v b - 1) = false := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  rwa [e1, e2] at this

/-- Two `o⁻`. -/
theorem oo' (h1 : 1 ≤ b) (h2 : b ≤ h + 1) (h1' : 1 ≤ b') (h2' : b' ≤ h + 1) (hn : b ≠ b')
    (hc : ((2 * (b + b') - 3 : ℕ) : ZMod (2 * h + 1)) = c) : O.scheme.C c (O.o b false) = O.o b' false := by
  have m := O.v_mem' b h1 h2
  have m' := O.v_mem' b' h1' h2'
  have hv := O.v_ne h1 h2 h1' h2' hn
  have := O.scheme.edge' (x := 2 * O.v b - 1) (y := 2 * O.v b' - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) true (c := c) (by
      rw [O.pos_o h1 h2, O.pos_o h1' h2', ← hc]
      simp only [tv, ite_true]
      rw [← Nat.cast_add, sub_eq_iff_eq_add, ← Nat.cast_succ]; congr 1; omega)
  have e1 : sg O.scheme.k O.scheme.z true (2 * O.v b - 1) (2 * O.v b' - 1) = false := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  have e2 : sg O.scheme.k O.scheme.z true (2 * O.v b' - 1) (2 * O.v b - 1) = false := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  rwa [e1, e2] at this

/-- `o⁻` of the earlier block and `e⁺` of the later block, or of the same block. -/
theorem oe (h1 : 1 ≤ b) (h2 : b ≤ h + 1) (h1' : 1 ≤ b') (h2' : b' ≤ h) (hv : O.v b ≤ O.v b')
    (hc : ((2 * (b + b') - 2 : ℕ) : ZMod (2 * h + 1)) = c) : O.scheme.C c (O.o b false) = O.e b' true := by
  have m := O.v_mem' b h1 h2
  have m' := O.v_mem b' h1' h2'
  have := O.scheme.edge' (x := 2 * O.v b - 1) (y := 2 * O.v b') (by omega) (by omega) (by omega) (by omega)
    (by omega) true (c := c) (by
      rw [O.pos_o h1 h2, O.pos_e h1' h2', ← hc]
      simp only [tv, ite_true]
      rw [← Nat.cast_add, sub_eq_iff_eq_add, ← Nat.cast_succ]; congr 1; omega)
  have e1 : sg O.scheme.k O.scheme.z true (2 * O.v b - 1) (2 * O.v b') = false := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  have e2 : sg O.scheme.k O.scheme.z true (2 * O.v b') (2 * O.v b - 1) = true := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  rwa [e1, e2] at this

/-- `o⁺` and `e⁺` of the same block. -/
theorem oe' (h1 : 1 ≤ b) (h2 : b ≤ h)
    (hc : ((4 * b - 1 : ℕ) : ZMod (2 * h + 1)) = c) : O.scheme.C c (O.o b true) = O.e b true := by
  have m := O.v_mem b h1 h2
  have := O.scheme.edge' (x := 2 * O.v b - 1) (y := 2 * O.v b) (by omega) (by omega) (by omega) (by omega)
    (by omega) false (c := c) (by
      rw [O.pos_o h1 (by omega), O.pos_e h1 h2, ← hc]
      simp only [tv, Bool.false_eq_true, ite_false, sub_zero]
      rw [← Nat.cast_add]; congr 1; omega)
  have e1 : sg O.scheme.k O.scheme.z false (2 * O.v b - 1) (2 * O.v b) = true := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  have e2 : sg O.scheme.k O.scheme.z false (2 * O.v b) (2 * O.v b - 1) = true := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  rwa [e1, e2] at this

/-- `e⁺` of the earlier block and `o⁺` of the later block. -/
theorem eo (h1 : 1 ≤ b) (h2 : b ≤ h) (h1' : 1 ≤ b') (h2' : b' ≤ h + 1) (hv : O.v b < O.v b')
    (hc : ((2 * (b + b') - 2 : ℕ) : ZMod (2 * h + 1)) = c) : O.scheme.C c (O.e b true) = O.o b' true := by
  have m := O.v_mem b h1 h2
  have m' := O.v_mem' b' h1' h2'
  have := O.scheme.edge' (x := 2 * O.v b) (y := 2 * O.v b' - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) true (c := c) (by
      rw [O.pos_e h1 h2, O.pos_o h1' h2', ← hc]
      simp only [tv, ite_true]
      rw [← Nat.cast_add, sub_eq_iff_eq_add, ← Nat.cast_succ]; congr 1; omega)
  have e1 : sg O.scheme.k O.scheme.z true (2 * O.v b) (2 * O.v b' - 1) = true := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  have e2 : sg O.scheme.k O.scheme.z true (2 * O.v b' - 1) (2 * O.v b) = true := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  rwa [e1, e2] at this

/-- Two `e⁻`. -/
theorem ee (h1 : 1 ≤ b) (h2 : b ≤ h) (h1' : 1 ≤ b') (h2' : b' ≤ h) (hn : b ≠ b')
    (hc : ((2 * (b + b') : ℕ) : ZMod (2 * h + 1)) = c) : O.scheme.C c (O.e b false) = O.e b' false := by
  have m := O.v_mem b h1 h2
  have m' := O.v_mem b' h1' h2'
  have hv := O.v_ne h1 (by omega) h1' (by omega) hn
  have := O.scheme.edge' (x := 2 * O.v b) (y := 2 * O.v b') (by omega) (by omega) (by omega) (by omega)
    (by omega) false (c := c) (by
      rw [O.pos_e h1 h2, O.pos_e h1' h2', ← hc]
      simp only [tv, Bool.false_eq_true, ite_false, sub_zero]
      rw [← Nat.cast_add]; congr 1; omega)
  have e1 : sg O.scheme.k O.scheme.z false (2 * O.v b) (2 * O.v b') = false := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  have e2 : sg O.scheme.k O.scheme.z false (2 * O.v b') (2 * O.v b) = false := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  rwa [e1, e2] at this

theorem o0 (h1 : 1 ≤ b) (h2 : b ≤ h + 1) (hc : ((4 * b - 2 : ℕ) : ZMod (2 * h + 1)) = c) :
    O.scheme.C c (some 0) = O.o b true ∧ O.scheme.C c (O.o b true) = some 0 := by
  have m := O.v_mem' b h1 h2
  have h3 : 2 * O.scheme.pos (2 * O.v b - 1) - tv (2 * h + 1) (O.scheme.z (2 * O.v b - 1)) = c := by
    rw [O.pos_o h1 h2, ← hc]
    simp only [tv, scheme, Bool.false_eq_true, ite_false, sub_zero]
    rw [show (2 : ZMod (2 * h + 1)) = ((2 : ℕ) : ZMod (2 * h + 1)) by norm_cast, ← Nat.cast_mul]; congr 1; omega
  have h4 : od (2 * O.v b - 1) = true := by simp only [od, decide_eq_true_eq]; omega
  have a := O.scheme.at_zero (y := 2 * O.v b - 1) (by omega) (by omega) h3
  have a' := O.scheme.to_zero (y := 2 * O.v b - 1) (by omega) (by omega) h3
  rw [h4] at a a'
  exact ⟨a, a'⟩

theorem e0 (h1 : 1 ≤ b) (h2 : b ≤ h) (hc : ((4 * b : ℕ) : ZMod (2 * h + 1)) = c) :
    O.scheme.C c (some 0) = O.e b false ∧ O.scheme.C c (O.e b false) = some 0 := by
  have m := O.v_mem b h1 h2
  have h3 : 2 * O.scheme.pos (2 * O.v b) - tv (2 * h + 1) (O.scheme.z (2 * O.v b)) = c := by
    rw [O.pos_e h1 h2, ← hc]
    simp only [tv, scheme, Bool.false_eq_true, ite_false, sub_zero]
    push_cast; ring
  have h4 : od (2 * O.v b) = false := by simp only [od, decide_eq_false_iff_not]; omega
  have a := O.scheme.at_zero (y := 2 * O.v b) (by omega) (by omega) h3
  have a' := O.scheme.to_zero (y := 2 * O.v b) (by omega) (by omega) h3
  rw [h4] at a a'
  exact ⟨a, a'⟩

theorem oi (h1 : 1 ≤ b) (h2 : b ≤ h + 1) (hc : ((4 * b - 3 : ℕ) : ZMod (2 * h + 1)) = c) :
    O.scheme.C c none = O.o b false ∧ O.scheme.C c (O.o b false) = none := by
  have m := O.v_mem' b h1 h2
  have h3 : 2 * O.scheme.pos (2 * O.v b - 1) - tv (2 * h + 1) (!O.scheme.z (2 * O.v b - 1)) = c := by
    rw [O.pos_o h1 h2, ← hc]
    simp only [tv, scheme, Bool.not_false, ite_true]
    rw [show (2 : ZMod (2 * h + 1)) = ((2 : ℕ) : ZMod (2 * h + 1)) by norm_cast, ← Nat.cast_mul, sub_eq_iff_eq_add,
      ← Nat.cast_succ]
    congr 1; omega
  exact ⟨O.scheme.at_inf (y := 2 * O.v b - 1) (by omega) (by omega) h3,
    O.scheme.to_inf (y := 2 * O.v b - 1) (by omega) (by omega) h3⟩

theorem ei (h1 : 1 ≤ b) (h2 : b ≤ h) (hc : ((4 * b - 1 : ℕ) : ZMod (2 * h + 1)) = c) :
    O.scheme.C c none = O.e b false ∧ O.scheme.C c (O.e b false) = none := by
  have m := O.v_mem b h1 h2
  have h3 : 2 * O.scheme.pos (2 * O.v b) - tv (2 * h + 1) (!O.scheme.z (2 * O.v b)) = c := by
    rw [O.pos_e h1 h2, ← hc]
    simp only [tv, scheme, Bool.not_false, ite_true]
    rw [show (2 : ZMod (2 * h + 1)) = ((2 : ℕ) : ZMod (2 * h + 1)) by norm_cast, ← Nat.cast_mul, sub_eq_iff_eq_add,
      ← Nat.cast_succ]
    congr 1; omega
  exact ⟨O.scheme.at_inf (y := 2 * O.v b) (by omega) (by omega) h3,
    O.scheme.to_inf (y := 2 * O.v b) (by omega) (by omega) h3⟩

end edges

theorem flip {c : ZMod (2 * h + 1)} {p q : Pt (2 * h + 1)} (hp : O.scheme.C c p = q) : O.scheme.C c q = p := by
  rw [← hp, O.scheme.inv]

theorem points (v : Pt (2 * h + 1)) : v = none ∨ v = some 0 ∨ (∃ b s, 1 ≤ b ∧ b ≤ h + 1 ∧ v = O.o b s) ∨
    ∃ b s, 1 ≤ b ∧ b ≤ h ∧ v = O.e b s := by
  rcases pt_cases v with rfl | rfl | ⟨x, s, h1, h2, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rcases split_range h1 h2 with ⟨j, h3, h4, rfl⟩ | ⟨j, h3, h4, rfl⟩
    · have := O.u_mem' j h3 h4
      exact Or.inr (Or.inr (Or.inl ⟨O.u j, s, this.1, this.2.1, by rw [o, O.vu' j h3 h4]⟩))
    · have := O.u_mem j h3 h4
      exact Or.inr (Or.inr (Or.inr ⟨O.u j, s, this.1, this.2, by rw [e, O.vu j h3 h4]⟩))

/-- The heights along the zigzag, and what they decide: which half of the points is exchanged. -/
def W (H : ℕ → ℤ) : Set (Pt (2 * h + 1)) := {v | v = none ∨ v = some 0 ∨
  (∃ b, 1 ≤ b ∧ b ≤ h + 1 ∧ ((v = O.o b true ∧ (0 - H b) % 3 = 1) ∨ (v = O.o b false ∧ (1 - H b) % 3 = 1))) ∨
  ∃ b, 1 ≤ b ∧ b ≤ h ∧ ((v = O.e b true ∧ (2 - H b) % 3 = 1) ∨ v = O.e b false)}

theorem o_inj {b b' : ℕ} {s s' : Bool} (h1 : 1 ≤ b) (h2 : b ≤ h + 1) (h1' : 1 ≤ b') (h2' : b' ≤ h + 1)
    (hh : O.o b s = O.o b' s') : b = b' ∧ s = s' := by
  have m := O.v_mem' b h1 h2
  have m' := O.v_mem' b' h1' h2'
  have := sp_inj (by omega) (by omega) (by omega) (by omega) hh
  refine ⟨?_, this.2⟩
  by_contra hn
  exact O.v_ne h1 h2 h1' h2' hn (by omega)

theorem e_inj {b b' : ℕ} {s s' : Bool} (h1 : 1 ≤ b) (h2 : b ≤ h) (h1' : 1 ≤ b') (h2' : b' ≤ h)
    (hh : O.e b s = O.e b' s') : b = b' ∧ s = s' := by
  have m := O.v_mem b h1 h2
  have m' := O.v_mem b' h1' h2'
  have := sp_inj (by omega) (by omega) (by omega) (by omega) hh
  refine ⟨?_, this.2⟩
  by_contra hn
  exact O.v_ne h1 (by omega) h1' (by omega) hn (by omega)

theorem o_ne_e {b b' : ℕ} {s s' : Bool} (h1 : 1 ≤ b) (h2 : b ≤ h + 1) (h1' : 1 ≤ b') (h2' : b' ≤ h) :
    O.o b s ≠ O.e b' s' := by
  intro hh
  have m := O.v_mem' b h1 h2
  have m' := O.v_mem b' h1' h2'
  have := sp_inj (by omega) (by omega) (by omega) (by omega) hh
  omega

theorem o_ne {b : ℕ} {s : Bool} (h1 : 1 ≤ b) (h2 : b ≤ h + 1) : O.o b s ≠ none ∧ O.o b s ≠ some 0 := by
  have m := O.v_mem' b h1 h2
  exact ⟨by simp [o, sp], fun hh => sp_ne_zero (by omega) (by omega) _ (Option.some.inj hh)⟩

theorem e_ne {b : ℕ} {s : Bool} (h1 : 1 ≤ b) (h2 : b ≤ h) : O.e b s ≠ none ∧ O.e b s ≠ some 0 := by
  have m := O.v_mem b h1 h2
  exact ⟨by simp [e, sp], fun hh => sp_ne_zero (by omega) (by omega) _ (Option.some.inj hh)⟩

section W
variable (H : ℕ → ℤ) {b : ℕ}

theorem W_none : (none : Pt (2 * h + 1)) ∈ O.W H := Or.inl rfl
theorem W_zero : (some 0 : Pt (2 * h + 1)) ∈ O.W H := Or.inr (Or.inl rfl)

theorem W_ot (h1 : 1 ≤ b) (h2 : b ≤ h + 1) : O.o b true ∈ O.W H ↔ (0 - H b) % 3 = 1 := by
  constructor
  · rintro (hh | hh | ⟨b', h3, h4, ⟨hh, h5⟩ | ⟨hh, h5⟩⟩ | ⟨b', h3, h4, ⟨hh, h5⟩ | hh⟩)
    · exact absurd hh (O.o_ne h1 h2).1
    · exact absurd hh (O.o_ne h1 h2).2
    · rwa [(O.o_inj h1 h2 h3 h4 hh).1]
    · exact absurd (O.o_inj h1 h2 h3 h4 hh).2 (by simp)
    · exact absurd hh (O.o_ne_e h1 h2 h3 h4)
    · exact absurd hh (O.o_ne_e h1 h2 h3 h4)
  · exact fun hh => Or.inr (Or.inr (Or.inl ⟨b, h1, h2, Or.inl ⟨rfl, hh⟩⟩))

theorem W_of (h1 : 1 ≤ b) (h2 : b ≤ h + 1) : O.o b false ∈ O.W H ↔ (1 - H b) % 3 = 1 := by
  constructor
  · rintro (hh | hh | ⟨b', h3, h4, ⟨hh, h5⟩ | ⟨hh, h5⟩⟩ | ⟨b', h3, h4, ⟨hh, h5⟩ | hh⟩)
    · exact absurd hh (O.o_ne h1 h2).1
    · exact absurd hh (O.o_ne h1 h2).2
    · exact absurd (O.o_inj h1 h2 h3 h4 hh).2 (by simp)
    · rwa [(O.o_inj h1 h2 h3 h4 hh).1]
    · exact absurd hh (O.o_ne_e h1 h2 h3 h4)
    · exact absurd hh (O.o_ne_e h1 h2 h3 h4)
  · exact fun hh => Or.inr (Or.inr (Or.inl ⟨b, h1, h2, Or.inr ⟨rfl, hh⟩⟩))

theorem W_et (h1 : 1 ≤ b) (h2 : b ≤ h) : O.e b true ∈ O.W H ↔ (2 - H b) % 3 = 1 := by
  constructor
  · rintro (hh | hh | ⟨b', h3, h4, ⟨hh, h5⟩ | ⟨hh, h5⟩⟩ | ⟨b', h3, h4, ⟨hh, h5⟩ | hh⟩)
    · exact absurd hh (O.e_ne h1 h2).1
    · exact absurd hh (O.e_ne h1 h2).2
    · exact absurd hh.symm (O.o_ne_e h3 h4 h1 h2)
    · exact absurd hh.symm (O.o_ne_e h3 h4 h1 h2)
    · rwa [(O.e_inj h1 h2 h3 h4 hh).1]
    · exact absurd (O.e_inj h1 h2 h3 h4 hh).2 (by simp)
  · exact fun hh => Or.inr (Or.inr (Or.inr ⟨b, h1, h2, Or.inl ⟨rfl, hh⟩⟩))

theorem W_ef (h1 : 1 ≤ b) (h2 : b ≤ h) : O.e b false ∈ O.W H :=
  Or.inr (Or.inr (Or.inr ⟨b, h1, h2, Or.inr rfl⟩))

end W

end Ord

end DudeneyRoundTable
