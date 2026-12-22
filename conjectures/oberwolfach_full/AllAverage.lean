import conjectures.oberwolfach_full.Average
import conjectures.oberwolfach_full.RatesA
import conjectures.oberwolfach_full.RatesB
import conjectures.oberwolfach_full.RatesC
import conjectures.oberwolfach_full.RatesD

namespace Ober

open Data

theorem available (n : ℕ) (hn : 23 ≤ n) :
    ∃ A a b B E, Fares A B E ∧ Certified A a b [] ∧ a ≤ B ∧ B+b ≤ 47 ∧
      (a+b)%16=n%16 ∧ a+b ≤ n := by
  by_cases e1 : n%16=1
  · exact ⟨_,_,_,_,_,ratesA1,certA1,by decide,by decide,by omega,by omega⟩
  by_cases e2 : n%16=2
  · exact ⟨_,_,_,_,_,ratesA2,certA2,by decide,by decide,by omega,by omega⟩
  by_cases e3 : n%16=3
  · exact ⟨_,_,_,_,_,ratesA3,certA3,by decide,by decide,by omega,by omega⟩
  by_cases e4 : n%16=4
  · exact ⟨_,_,_,_,_,ratesA4,certA4,by decide,by decide,by omega,by omega⟩
  by_cases e5 : n%16=5
  · exact ⟨_,_,_,_,_,ratesA5,certA5,by decide,by decide,by omega,by omega⟩
  by_cases e6 : n%16=6
  · exact ⟨_,_,_,_,_,ratesA6,certA6,by decide,by decide,by omega,by omega⟩
  by_cases e7 : n%16=7
  · exact ⟨_,_,_,_,_,ratesA7,certA7,by decide,by decide,by omega,by omega⟩
  by_cases e8 : n%16=8
  · exact ⟨_,_,_,_,_,ratesA8,certA8,by decide,by decide,by omega,by omega⟩
  by_cases e9 : n%16=9
  · exact ⟨_,_,_,_,_,ratesA9,certA9,by decide,by decide,by omega,by omega⟩
  by_cases e10 : n%16=10
  · exact ⟨_,_,_,_,_,ratesA10,certA10,by decide,by decide,by omega,by omega⟩
  by_cases e11 : n%16=11
  · exact ⟨_,_,_,_,_,ratesA11,certA11,by decide,by decide,by omega,by omega⟩
  by_cases e12 : n%16=12
  · exact ⟨_,_,_,_,_,ratesA12,certA12,by decide,by decide,by omega,by omega⟩
  by_cases e13 : n%16=13
  · exact ⟨_,_,_,_,_,ratesA13,certA13,by decide,by decide,by omega,by omega⟩
  by_cases e14 : n%16=14
  · exact ⟨_,_,_,_,_,ratesA14,certA14,by decide,by decide,by omega,by omega⟩
  by_cases e15 : n%16=15
  · exact ⟨_,_,_,_,_,ratesA15,certA15,by decide,by decide,by omega,by omega⟩
  by_cases e16 : n%16=0
  · exact ⟨_,_,_,_,_,ratesA16,certA16,by decide,by decide,by omega,by omega⟩
  omega

theorem average44 : Average44 := by
  intro L ne small avg
  have pos := List.length_pos_iff.mpr ne
  obtain ⟨_,_,_,_,_,f,c,ha,hb,e,_⟩ := available L.sum (by omega)
  exact f.average c ha hb ne small avg e

theorem single23 (n : ℕ) (hn : 23 ≤ n) : OP [n] := by
  obtain ⟨_,_,_,_,_,f,c,_,_,e,le⟩ := available n hn
  exact finish c (by simpa using (show 3 ≤ n by omega))
    ((Close.last f.unit (by omega) e).place (List.Perm.refl _))

end Ober
