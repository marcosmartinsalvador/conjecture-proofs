import conjectures.oberwolfach_many.AllCover
import conjectures.oberwolfach_many.Impossibility
import conjectures.oberwolfach_many.Orbits

namespace Ober

theorem exception : ¬ OP 3 3 3 3 :=
  Twelve.exclude Twelve.reps Twelve.orbits Twelve.search

end Ober

theorem result : Claim := by
  intro a b c d ha hb hc hd
  constructor
  · rintro h ⟨rfl,rfl,rfl,rfl⟩
    exact Ober.exception h
  exact Ober.Cone.allOrders (a+b+c+d) a b c d ha hb hc hd rfl
