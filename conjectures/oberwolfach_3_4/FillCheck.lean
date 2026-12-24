import conjectures.oberwolfach_3_4.Assembly
import conjectures.oberwolfach_3_4.Rows

/-! Checker for the nights of one group of 48 diners with `h` extras. -/

namespace Ober

/-- The first 24 nights use all diners, the others only the 48 of the group. -/
def fillOK (h b c : ℕ) (days : List Night) : Bool :=
  Nat.beq days.length (24+(h-1)/2) &&
  (days.take 24).all (nightOK (48+h) b) && (days.drop 24).all (nightOK 48 c) &&
  Nat.beq (used (48+h) days &&& full ((48+h)*48)) (full ((48+h)*48))

theorem fill_sound {h b c : ℕ} {days : List Night} (ok : fillOK h b c days = true) :
    Filling 48 h ((h-1)/2) b c (fun k => days.getD k []) (mate (48+h)) := by
  simp only [fillOK, Bool.and_eq_true, List.all_eq_true, beq_iff] at ok
  obtain ⟨⟨⟨len,first⟩,second⟩,seen⟩ := ok
  have get {k : ℕ} (hk : k < days.length) : days.getD k [] = days[k] := by
    simp [List.getD, hk]
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    have hk' : k < days.length := by omega
    rw [get hk']
    apply night_day
    apply first
    rw [List.mem_take_iff_getElem]
    exact ⟨k,by omega,rfl⟩
  · intro k hk
    have hk' : 48/2+k < days.length := by omega
    rw [get hk']
    apply night_day
    apply second
    rw [List.mem_drop_iff_getElem]
    exact ⟨k,by omega,rfl⟩
  · intro x hx
    obtain ⟨_,h₂,h₃⟩ := mate_ok (48+h) x (by omega)
    refine ⟨?_,h₂,by rw [h₃]; omega⟩
    unfold mate
    split_ifs <;> omega
  · intro x hx y hy ne nm
    have bit := congrArg (fun z : ℕ => z.testBit ((48+h)*x+y)) seen
    have top : (48+h)*x+y < (48+h)*48 := by
      have := Nat.mul_le_mul_left (48+h) (show x+1 ≤ 48 by omega)
      rw [Nat.mul_succ] at this
      omega
    simp only [Nat.testBit_and, bit_full, top, decide_true, Bool.and_true] at bit
    obtain ⟨d,hd,e⟩ := List.mem_flatMap.mp (from_used hy ne nm bit)
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hd
    refine ⟨k,by omega,?_⟩
    rw [get hk]
    exact next_sides.mpr e

/-- Nights written as numbers, eight bits for each diner. -/
def fillData (h b c : ℕ) (A B : List ℕ) : List Night :=
  A.map (unpack8 (tables ((48+h-4*b)/3) b)) ++ B.map (unpack8 (tables ((48-4*c)/3) c))

/-- A group can be filled with `b` fours on the first nights and `c` on the others. -/
def Fills (h b c : ℕ) : Prop :=
  ∃ (F : ℕ → Night) (p : ℕ → ℕ), Filling 48 h ((h-1)/2) b c F p

theorem fills_of {h b c : ℕ} (A B : List ℕ) (ok : fillOK h b c (fillData h b c A B) = true) :
    Fills h b c := ⟨_,_,fill_sound ok⟩

end Ober
