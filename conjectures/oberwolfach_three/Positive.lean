import conjectures.oberwolfach_three.AllBases

namespace Ober

/-- All orders above the finite range, with no upper bound. -/
theorem large (n : ℕ) (hn : 101 ≤ n) : GoodOrder n := by
  intro a b c ha hab hbc eq _
  have f := region_induction allBases n a b c eq ha hab hbc hn
  simpa using f 0 0 0 (by decide) (by decide) (by omega) (by omega)

end Ober
