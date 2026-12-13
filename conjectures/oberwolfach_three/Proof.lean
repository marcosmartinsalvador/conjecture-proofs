import conjectures.oberwolfach_three.Finite
import conjectures.oberwolfach_three.Positive
import conjectures.oberwolfach_three.Impossibility
import conjectures.oberwolfach_three.Orbits

namespace Ober

theorem exception : ¬ OP 3 3 5 :=
  Eleven.exclude Eleven.reps Eleven.orbits Eleven.search

theorem existence (n : ℕ) : GoodOrder n := by
  by_cases hn : n ≤ 100
  · exact finite n (Nat.zero_le _) hn
  · exact large n (by omega)

end Ober

theorem result : Claim := by
  intro a b c ha hab hbc
  constructor
  · rintro h ⟨rfl,rfl,rfl⟩
    exact Ober.exception h
  · exact Ober.existence (a+b+c) a b c ha hab hbc rfl
