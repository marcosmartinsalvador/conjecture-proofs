import conjectures.heawood_empire.Explicit
import conjectures.heawood_empire.Bound

/-! Small facts that would fail if a definition in `Statement.lean` were wrong.  Not used in the proof. -/

namespace HeawoodEmpire
namespace Checks

def t4_1 : Exp := ⟨4, 1, 4, 4,
  0x1470956a23b8,
  0x231130320210,
  0x343123342120,
  0x5210,
  0x112122021000⟩
theorem e4_1 : Best2 1 4 := Exp.best (T := t4_1) (by decide +kernel)

def t7_1 : Exp := ⟨7, 1, 14, 6,
  0x40350d0112923873cb10c2012454c60a75e29297e199c7a365b81661da156a5,
  0x421800451801051831050831010830020060461401441840c50c2102043040,
  0x1461c30422061c81872061c31050c40861050c41461051871461c51871c1080,
  0xb205084040,
  0xc10c50430430c11430451411450c5042082084084102004080104000100000⟩
theorem e7_1 : Best2 1 7 := Exp.best (T := t7_1) (by decide +kernel)

theorem of_best {n : ℕ} {χ : ℤ} (h : Best2 1 n) (h1 : (n : ℤ) * (n - 1) = 6 * (n - χ)) (h2 : χ % 2 = 0) (hn : 1 ≤ n) :
    Possible true χ 1 n := by
  obtain ⟨c, N, hp, hc, ⟨d, hd⟩, hb⟩ := h
  obtain ⟨χ', e, hp'⟩ := hp.possible
  have h3 := hp'.bound
  zify [hn] at hb
  have : χ' = χ := by push_cast at h3; omega
  exact this ▸ hp'

/-- Four countries on the globe can all border one another, and five cannot. -/
theorem globe : Possible true 2 1 4 ∧ ¬ Possible true 2 1 5 :=
  ⟨of_best e4_1 (by norm_num) (by norm_num) (by norm_num), fun h => by have := h.bound; norm_num at this⟩

/-- Seven countries on the torus can all border one another, and eight cannot. -/
theorem torus : Possible true 0 1 7 ∧ ¬ Possible true 0 1 8 :=
  ⟨of_best e7_1 (by norm_num) (by norm_num) (by norm_num), fun h => by have := h.bound; norm_num at this⟩

/-- No map of four countries that all border one another has Euler characteristic 3. -/
theorem globe_top : ¬ Possible true 3 1 4 := fun h => by have := h.bound; norm_num at this

end Checks
end HeawoodEmpire
