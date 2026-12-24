import conjectures.berge_fulkerson_surfaces.RunC3_1
import conjectures.berge_fulkerson_surfaces.SoundE

set_option linter.all false

namespace BFS

def frC3 : Frame 3 3 := ⟨patC3, ![(0, 2), (1, 2), (2, 2)], okC3.symm, by decide +kernel, by decide +kernel⟩
def posC3 : Fin 3 → Fin 3 → ℕ := ![![10, 13, 0], ![10, 16, 1], ![13, 16, 2]]

theorem fitC3 : Fit frC3 cC3 where
  le := by decide
  sym := fun a => symOK_id _
  dm := dm_of 3 _ (by decide +kernel) (by decide +kernel) (by decide)

theorem lstC3 : Lst frC3 cC3 posC3 3 where
  le := by decide
  en := by decide +kernel
  inn := by decide +kernel
  mate := by decide +kernel
  mat := by
    have h : ∀ j < 256, (pmw cC3 j).testBit 9 = true → (∀ p, ∃ i, ∀ j', (pmw cC3 j).testBit (posC3 p j') = true ↔ j' = i) ∧
        (pmw cC3 j) >>> 10 = ∑ t ∈ Finset.range 3, (if (pmw cC3 j).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t := by decide +kernel
    exact fun j hj h9 => ⟨(h j hj h9).1, (h j hj h9).2⟩
  tw := by decide +kernel

theorem allC3 {V : Type} [Finite V] (G : Cubic V) : ∀ j < 16, Good frC3 G (tab cC3.t j) := by
  have h : ∀ j < 0, Good frC3 G (tab cC3.t j) := fun j hj => absurd hj (Nat.not_lt_zero j)
  replace h := exr_sound lstC3 _ _ _ exC3_0 h
  exact h

theorem stC3 {V : Type} [Finite V] (G : Cubic V) :
    Win frC3 G (Nat.lor mk6 (hor [0, 9, 14])) :=
  (show Dn _ goC3 from dn_nx (dn_lf fitC3 16 (allC3 G) _)) _ _ goC3_ok |>.1

theorem red_C3 : patC3.Red delC3 := by
  intro W _ G E S hS hS' h
  obtain ⟨q, hq, r0, r1, r2⟩ := lab_root (F := frC3) E S delC3 okC3 hS hS' (by decide) h 2 (by decide)
  have h0_1 : q 0 1 = 0 := (hq.mate 2 0 0 1 (by decide) (by decide)).trans r0
  have h0_2 : q 0 2 = 0 := (hq.del 0 0 (by decide) 2 1 (by decide) (by decide)).trans h0_1
  have h1_1 : q 1 1 = 9 := (hq.mate 2 1 1 1 (by decide) (by decide)).trans r1
  have h1_2 : q 1 2 = 9 := (hq.del 1 0 (by decide) 2 1 (by decide) (by decide)).trans h1_1
  have w := stC3 G 
  have hl : (List.ofFn fun e : Fin 3 => q (frC3.en e).1 (frC3.en e).2) = [0, 9, 14] := by
    change [q 0 2, q 1 2, q 2 2] = _
    rw [h0_2, h1_2, r2]
  exact hq.fin (by rw [hl]; exact w)

end BFS
