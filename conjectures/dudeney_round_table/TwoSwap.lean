import conjectures.dudeney_round_table.TwoOrder
import conjectures.dudeney_round_table.Strand

/-! The repair for `r = 2h`, `h` odd: exchange the colours `0` and `-2` on one part. -/

namespace DudeneyRoundTable
namespace Ord2
variable {h : ℕ} (O : Ord2 h)

/-- The odd number of the block at place `b`, with a sign (turned around for the number 1). -/
def o (b : ℕ) (s : Bool) : Pt (2 * h) := sp (2 * h) (2 * O.v b - 1) (if b = 0 then !s else s)
/-- The even number of the block at place `b`, with a sign. -/
def e (b : ℕ) (s : Bool) : Pt (2 * h) := sp (2 * h) (2 * O.v b) s

theorem pos_o {b : ℕ} (h2 : b < h) : O.scheme.pos (2 * O.v b - 1) = ((2 * b : ℕ) : ZMod (2 * h)) := by
  show ((O.P _ : ℕ) : ZMod (2 * h)) = _
  rw [O.P_odd _ (O.v_mem b h2).1, O.uv b h2]

theorem pos_e {b : ℕ} (h2 : b < h) : O.scheme.pos (2 * O.v b) = ((2 * b + 1 : ℕ) : ZMod (2 * h)) := by
  show ((O.P _ : ℕ) : ZMod (2 * h)) = _
  rw [O.P_even, O.uv b h2]

theorem v_one {b : ℕ} (h2 : b < h) : O.v b = 1 ↔ b = 0 := by
  constructor
  · intro h1
    by_contra hn
    exact O.v_ne h2 (by omega) hn (by rw [h1, O.v_zero])
  · rintro rfl; exact O.v_zero

section edges
variable {b b' : ℕ} {c : ZMod (2 * h)}

theorem oo (h2 : b < h) (h2' : b' < h) (hv : O.v b < O.v b')
    (hc : ((2 * (b + b') : ℕ) : ZMod (2 * h)) = c) : O.scheme.C c (O.o b true) = O.o b' false := by
  have m := O.v_mem b h2
  have m' := O.v_mem b' h2'
  have w := O.v_one h2
  have w' := O.v_one h2'
  have := O.scheme.edge' (x := 2 * O.v b - 1) (y := 2 * O.v b' - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) false (c := c) (by
      rw [O.pos_o h2, O.pos_o h2', ← hc]
      simp only [tv, Bool.false_eq_true, ite_false, sub_zero]
      rw [← Nat.cast_add]; congr 1; omega)
  have e1 : sg O.scheme.k O.scheme.z false (2 * O.v b - 1) (2 * O.v b' - 1) = if b = 0 then false else true := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  have e2 : sg O.scheme.k O.scheme.z false (2 * O.v b' - 1) (2 * O.v b - 1) = false := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  rw [e1, e2] at this
  have hb' : b' ≠ 0 := by rintro rfl; omega
  simp only [o, hb', ite_false]
  exact this

theorem oe (h2 : b < h) (h2' : b' < h) (hv : O.v b ≤ O.v b')
    (hc : ((2 * (b + b') : ℕ) : ZMod (2 * h)) = c) : O.scheme.C c (O.o b false) = O.e b' true := by
  have m := O.v_mem b h2
  have m' := O.v_mem b' h2'
  have w := O.v_one h2
  have := O.scheme.edge' (x := 2 * O.v b - 1) (y := 2 * O.v b') (by omega) (by omega) (by omega) (by omega)
    (by omega) true (c := c) (by
      rw [O.pos_o h2, O.pos_e h2', ← hc]
      simp only [tv, ite_true]
      push_cast; ring)
  have e1 : sg O.scheme.k O.scheme.z true (2 * O.v b - 1) (2 * O.v b') = if b = 0 then true else false := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  have e2 : sg O.scheme.k O.scheme.z true (2 * O.v b') (2 * O.v b - 1) = true := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  rw [e1, e2] at this
  exact this

theorem eo (h2 : b < h) (h2' : b' < h) (hv : O.v b < O.v b')
    (hc : ((2 * (b + b') : ℕ) : ZMod (2 * h)) = c) : O.scheme.C c (O.e b true) = O.o b' true := by
  have m := O.v_mem b h2
  have m' := O.v_mem b' h2'
  have w' := O.v_one h2'
  have := O.scheme.edge' (x := 2 * O.v b) (y := 2 * O.v b' - 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) true (c := c) (by
      rw [O.pos_e h2, O.pos_o h2', ← hc]
      simp only [tv, ite_true]
      push_cast; ring)
  have e1 : sg O.scheme.k O.scheme.z true (2 * O.v b) (2 * O.v b' - 1) = true := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  have e2 : sg O.scheme.k O.scheme.z true (2 * O.v b' - 1) (2 * O.v b) = true := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  rw [e1, e2] at this
  have hb' : b' ≠ 0 := by rintro rfl; omega
  simp only [o, hb', ite_false]
  exact this

theorem ee (h2 : b < h) (h2' : b' < h) (hn : b ≠ b')
    (hc : ((2 * (b + b' + 1) : ℕ) : ZMod (2 * h)) = c) : O.scheme.C c (O.e b false) = O.e b' false := by
  have m := O.v_mem b h2
  have m' := O.v_mem b' h2'
  have hv := O.v_ne h2 h2' hn
  have := O.scheme.edge' (x := 2 * O.v b) (y := 2 * O.v b') (by omega) (by omega) (by omega) (by omega)
    (by omega) false (c := c) (by
      rw [O.pos_e h2, O.pos_e h2', ← hc]
      simp only [tv, Bool.false_eq_true, ite_false, sub_zero]
      push_cast; ring)
  have e1 : sg O.scheme.k O.scheme.z false (2 * O.v b) (2 * O.v b') = false := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  have e2 : sg O.scheme.k O.scheme.z false (2 * O.v b') (2 * O.v b) = false := by
    simp only [sg, scheme, od]; split_ifs <;> first | omega | (simp; done) | (simp; omega)
  rw [e1, e2] at this
  exact this

end edges

/-- The colour `-2`. -/
abbrev cP (h : ℕ) : ZMod (2 * h) := ((2 * h - 2 : ℕ) : ZMod (2 * h))

theorem cast0 {a : ℕ} (k : ℕ) (hk : a = 2 * h * k) : (a : ZMod (2 * h)) = 0 := by
  rw [hk]; push_cast; have := ZMod.natCast_self (2 * h); push_cast at this; rw [this]; ring

theorem castP {a : ℕ} (k : ℕ) (hk : a = 2 * h - 2 + 2 * h * k) : (a : ZMod (2 * h)) = cP h := cast_eq k hk

theorem o0 : O.scheme.C (cP h) (some 0) = O.o ((h - 1) / 2) true ∧
    O.scheme.C (cP h) (O.o ((h - 1) / 2) true) = some 0 := by
  have h3 := O.h3
  have hodd := O.odd
  have hb : (h - 1) / 2 < h := by omega
  have m := O.v_mem _ hb
  have w := O.v_one hb
  have hz : O.z (2 * O.v ((h - 1) / 2) - 1) = false := by
    have : O.ap % 2 = 0 := by unfold ap; omega
    have e1 : 2 * O.v ((h - 1) / 2) - 1 ≠ O.ap := by omega
    have e2 : 2 * O.v ((h - 1) / 2) - 1 ≠ 1 := by omega
    simp only [z, e1, e2, ite_false, od, Bool.not_eq_false', decide_eq_true_eq]; omega
  have h4 : 2 * O.scheme.pos (2 * O.v ((h - 1) / 2) - 1) - tv (2 * h) (O.scheme.z (2 * O.v ((h - 1) / 2) - 1)) = cP h := by
    show _ - tv (2 * h) (O.z _) = _
    rw [O.pos_o hb, hz, ← castP (a := 2 * (2 * ((h - 1) / 2))) 0 (by omega)]
    simp only [tv, Bool.false_eq_true, ite_false, sub_zero]; push_cast; ring
  have h5 : od (2 * O.v ((h - 1) / 2) - 1) = true := by simp only [od, decide_eq_true_eq]; omega
  have a := O.scheme.at_zero (y := 2 * O.v ((h - 1) / 2) - 1) (by omega) (by omega) h4
  have a' := O.scheme.to_zero (y := 2 * O.v ((h - 1) / 2) - 1) (by omega) (by omega) h4
  rw [h5] at a a'
  have h6 : (h - 1) / 2 ≠ 0 := by omega
  simp only [o, h6, ite_false]
  exact ⟨a, a'⟩

theorem e0 : O.scheme.C 0 (some 0) = O.e ((h - 1) / 2) false ∧
    O.scheme.C 0 (O.e ((h - 1) / 2) false) = some 0 := by
  have h3 := O.h3
  have hodd := O.odd
  have hb : (h - 1) / 2 < h := by omega
  have m := O.v_mem _ hb
  have hz : O.z (2 * O.v ((h - 1) / 2)) = false := by
    have e2 : 2 * O.v ((h - 1) / 2) ≠ 1 := by omega
    simp [z, ap, e2]
  have h4 : 2 * O.scheme.pos (2 * O.v ((h - 1) / 2)) - tv (2 * h) (O.scheme.z (2 * O.v ((h - 1) / 2))) = 0 := by
    show _ - tv (2 * h) (O.z _) = _
    rw [O.pos_e hb, hz, ← cast0 (a := 2 * (2 * ((h - 1) / 2) + 1)) 1 (by omega)]
    simp only [tv, Bool.false_eq_true, ite_false, sub_zero]; push_cast; ring
  have h5 : od (2 * O.v ((h - 1) / 2)) = false := by simp only [od, decide_eq_false_iff_not]; omega
  have a := O.scheme.at_zero (y := 2 * O.v ((h - 1) / 2)) (by omega) (by omega) h4
  have a' := O.scheme.to_zero (y := 2 * O.v ((h - 1) / 2)) (by omega) (by omega) h4
  rw [h5] at a a'
  exact ⟨a, a'⟩

theorem oi : O.scheme.C 0 none = O.o 0 true ∧ O.scheme.C 0 (O.o 0 true) = none := by
  have h3 := O.h3
  have h4 : 2 * O.scheme.pos 1 - tv (2 * h) (!O.scheme.z 1) = 0 := by
    show 2 * ((O.P 1 : ℕ) : ZMod (2 * h)) - tv (2 * h) (!O.z 1) = 0
    rw [O.P_one]; simp [z, tv]
  have e1 : O.o 0 true = sp (2 * h) 1 false := by simp [o, O.v_zero]
  rw [e1]
  exact ⟨O.scheme.at_inf le_rfl (by omega) h4, O.scheme.to_inf le_rfl (by omega) h4⟩

theorem last : 2 * O.scheme.pos (2 * O.v (h - 1)) - tv (2 * h) (!O.scheme.z (2 * O.v (h - 1))) = cP h := by
  have h3 := O.h3
  have hodd := O.odd
  have hb : h - 1 < h := by omega
  have m := O.v_mem _ hb
  have hz : O.z (2 * O.v (h - 1)) = true := by
    have e2 : 2 * O.v (h - 1) ≠ 1 := by omega
    have e3 : 2 * O.v (h - 1) ≠ O.ap := by
      have := O.v_ne hb (b' := (h - 1) / 2) (by omega) (by omega)
      unfold ap; omega
    simp only [z, e2, e3, ite_false, od, Bool.not_eq_true', decide_eq_false_iff_not]; omega
  show _ - tv (2 * h) (!O.z _) = _
  rw [O.pos_e hb, hz, ← castP (a := 2 * (2 * (h - 1) + 1)) 1 (by omega)]
  simp only [tv, Bool.not_true, Bool.false_eq_true, ite_false, sub_zero]; push_cast; ring

theorem ei : O.scheme.C (cP h) none = O.e (h - 1) false ∧ O.scheme.C (cP h) (O.e (h - 1) false) = none := by
  have h3 := O.h3
  have m := O.v_mem (h - 1) (by omega)
  exact ⟨O.scheme.at_inf (by omega) (by omega) O.last, O.scheme.to_inf (by omega) (by omega) O.last⟩

theorem flip {c : ZMod (2 * h)} {p q : Pt (2 * h)} (hp : O.scheme.C c p = q) : O.scheme.C c q = p := by
  rw [← hp, O.scheme.inv]

theorem points (v : Pt (2 * h)) : v = none ∨ v = some 0 ∨ (∃ b s, b < h ∧ v = O.o b s) ∨
    ∃ b s, b < h ∧ v = O.e b s := by
  rcases pt_cases v with rfl | rfl | ⟨x, s, h1, h2, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · rcases split_range h1 h2 with ⟨j, h3, h4, rfl⟩ | ⟨j, h3, h4, rfl⟩
    · have := O.u_mem j h3 h4
      refine Or.inr (Or.inr (Or.inl ⟨O.u j, if O.u j = 0 then !s else s, this, ?_⟩))
      rw [o, O.vu j h3 h4]; split_ifs <;> simp
    · have := O.u_mem j h3 h4
      exact Or.inr (Or.inr (Or.inr ⟨O.u j, s, this, by rw [e, O.vu j h3 h4]⟩))

/-- The part that is exchanged. -/
def W (H : ℕ → ℤ) : Set (Pt (2 * h)) := {v | v = none ∨ v = some 0 ∨
  (∃ b, b < h ∧ ((v = O.o b true ∧ (0 - H b) % 3 = 1) ∨ (v = O.o b false ∧ (1 - H b) % 3 = 1))) ∨
  ∃ b, b < h ∧ ((v = O.e b true ∧ (2 - H b) % 3 = 1) ∨ v = O.e b false)}

theorem o_inj {b b' : ℕ} {s s' : Bool} (h2 : b < h) (h2' : b' < h) (hh : O.o b s = O.o b' s') : b = b' ∧ s = s' := by
  have m := O.v_mem b h2
  have m' := O.v_mem b' h2'
  have := sp_inj (by omega) (by omega) (by omega) (by omega) hh
  have hb : b = b' := by
    by_contra hn
    exact O.v_ne h2 h2' hn (by omega)
  subst hb
  refine ⟨rfl, ?_⟩
  have := this.2
  split_ifs at this <;> simpa using this

theorem e_inj {b b' : ℕ} {s s' : Bool} (h2 : b < h) (h2' : b' < h) (hh : O.e b s = O.e b' s') : b = b' ∧ s = s' := by
  have m := O.v_mem b h2
  have m' := O.v_mem b' h2'
  have := sp_inj (by omega) (by omega) (by omega) (by omega) hh
  refine ⟨?_, this.2⟩
  by_contra hn
  exact O.v_ne h2 h2' hn (by omega)

theorem o_ne_e {b b' : ℕ} {s s' : Bool} (h2 : b < h) (h2' : b' < h) : O.o b s ≠ O.e b' s' := by
  intro hh
  have m := O.v_mem b h2
  have m' := O.v_mem b' h2'
  have := sp_inj (by omega) (by omega) (by omega) (by omega) hh
  omega

theorem o_ne {b : ℕ} {s : Bool} (h2 : b < h) : O.o b s ≠ none ∧ O.o b s ≠ some 0 := by
  have m := O.v_mem b h2
  exact ⟨by simp [o, sp], fun hh => sp_ne_zero (by omega) (by omega) _ (Option.some.inj hh)⟩

theorem e_ne {b : ℕ} {s : Bool} (h2 : b < h) : O.e b s ≠ none ∧ O.e b s ≠ some 0 := by
  have m := O.v_mem b h2
  exact ⟨by simp [e, sp], fun hh => sp_ne_zero (by omega) (by omega) _ (Option.some.inj hh)⟩

section W
variable (H : ℕ → ℤ) {b : ℕ}

theorem W_none : (none : Pt (2 * h)) ∈ O.W H := Or.inl rfl
theorem W_zero : (some 0 : Pt (2 * h)) ∈ O.W H := Or.inr (Or.inl rfl)

theorem W_ot (h2 : b < h) : O.o b true ∈ O.W H ↔ (0 - H b) % 3 = 1 := by
  constructor
  · rintro (hh | hh | ⟨b', h4, ⟨hh, h5⟩ | ⟨hh, h5⟩⟩ | ⟨b', h4, ⟨hh, h5⟩ | hh⟩)
    · exact absurd hh (O.o_ne h2).1
    · exact absurd hh (O.o_ne h2).2
    · rwa [(O.o_inj h2 h4 hh).1]
    · exact absurd (O.o_inj h2 h4 hh).2 (by simp)
    · exact absurd hh (O.o_ne_e h2 h4)
    · exact absurd hh (O.o_ne_e h2 h4)
  · exact fun hh => Or.inr (Or.inr (Or.inl ⟨b, h2, Or.inl ⟨rfl, hh⟩⟩))

theorem W_of (h2 : b < h) : O.o b false ∈ O.W H ↔ (1 - H b) % 3 = 1 := by
  constructor
  · rintro (hh | hh | ⟨b', h4, ⟨hh, h5⟩ | ⟨hh, h5⟩⟩ | ⟨b', h4, ⟨hh, h5⟩ | hh⟩)
    · exact absurd hh (O.o_ne h2).1
    · exact absurd hh (O.o_ne h2).2
    · exact absurd (O.o_inj h2 h4 hh).2 (by simp)
    · rwa [(O.o_inj h2 h4 hh).1]
    · exact absurd hh (O.o_ne_e h2 h4)
    · exact absurd hh (O.o_ne_e h2 h4)
  · exact fun hh => Or.inr (Or.inr (Or.inl ⟨b, h2, Or.inr ⟨rfl, hh⟩⟩))

theorem W_et (h2 : b < h) : O.e b true ∈ O.W H ↔ (2 - H b) % 3 = 1 := by
  constructor
  · rintro (hh | hh | ⟨b', h4, ⟨hh, h5⟩ | ⟨hh, h5⟩⟩ | ⟨b', h4, ⟨hh, h5⟩ | hh⟩)
    · exact absurd hh (O.e_ne h2).1
    · exact absurd hh (O.e_ne h2).2
    · exact absurd hh.symm (O.o_ne_e h4 h2)
    · exact absurd hh.symm (O.o_ne_e h4 h2)
    · rwa [(O.e_inj h2 h4 hh).1]
    · exact absurd (O.e_inj h2 h4 hh).2 (by simp)
  · exact fun hh => Or.inr (Or.inr (Or.inr ⟨b, h2, Or.inl ⟨rfl, hh⟩⟩))

theorem W_ef (h2 : b < h) : O.e b false ∈ O.W H := Or.inr (Or.inr (Or.inr ⟨b, h2, Or.inr rfl⟩))

end W
end Ord2
end DudeneyRoundTable
