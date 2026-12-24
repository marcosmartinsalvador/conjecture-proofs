import conjectures.berge_fulkerson_surfaces.RunC4_1
import conjectures.berge_fulkerson_surfaces.SoundE

set_option linter.all false

namespace BFS

def frC4 : Frame 4 4 := ⟨patC4, ![(0, 2), (1, 2), (2, 2), (3, 2)], okC4.symm, by decide +kernel, by decide +kernel⟩
def posC4 : Fin 4 → Fin 3 → ℕ := ![![10, 13, 0], ![10, 16, 1], ![16, 19, 2], ![13, 19, 3]]

theorem fitC4 : Fit frC4 cC4 where
  le := by decide
  sym := fun a => symOK_id _
  dm := dm_of 4 _ (by decide +kernel) (by decide +kernel) (by decide)

theorem lstC4 : Lst frC4 cC4 posC4 4 where
  le := by decide
  en := by decide +kernel
  inn := by decide +kernel
  mate := by decide +kernel
  mat := by
    have h : ∀ j < 256, (pmw cC4 j).testBit 9 = true → (∀ p, ∃ i, ∀ j', (pmw cC4 j).testBit (posC4 p j') = true ↔ j' = i) ∧
        (pmw cC4 j) >>> 10 = ∑ t ∈ Finset.range 4, (if (pmw cC4 j).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t := by decide +kernel
    exact fun j hj h9 => ⟨(h j hj h9).1, (h j hj h9).2⟩
  tw := by decide +kernel

theorem allC4 {V : Type} [Finite V] (G : Cubic V) : ∀ j < 20, Good frC4 G (tab cC4.t j) := by
  have h : ∀ j < 0, Good frC4 G (tab cC4.t j) := fun j hj => absurd hj (Nat.not_lt_zero j)
  replace h := exr_sound lstC4 _ _ _ exC4_0 h
  replace h := run_sound fitC4 _ _ _ ruC4_16 h
  exact h

theorem stC4 {V : Type} [Finite V] (G : Cubic V) :
    ∀ x3 x4, tri3 9 x3 x4 = true → Win frC4 G (Nat.lor mk6 (hor [x3, 0, 14, x4])) :=
  (show Dn _ goC4 from dn_nx (dn_sp 9 fun x3 x4 => dn_lf fitC4 20 (allC4 G) _)) _ _ goC4_ok |>.1

theorem red_C4 : patC4.Red delC4 := by
  intro W _ G E S hS hS' h
  obtain ⟨q, hq, r0, r1, r2⟩ := lab_root (F := frC4) E S delC4 okC4 hS hS' (by decide) h 2 (by decide)
  have h3_0 : q 3 0 = (q 0 1) := hq.mate 0 1 3 0 (by decide) (by decide)
  have h0_2 : q 0 2 = (q 0 1) := hq.del 0 0 (by decide) 2 1 (by decide) (by decide)
  have h1_1 : q 1 1 = 0 := (hq.mate 2 0 1 1 (by decide) (by decide)).trans r0
  have h1_2 : q 1 2 = 0 := (hq.del 1 0 (by decide) 2 1 (by decide) (by decide)).trans h1_1
  have h3_1 : q 3 1 = 9 := (hq.mate 2 1 3 1 (by decide) (by decide)).trans r1
  have t3 : tri3 9 (q 0 1) (q 3 2) = true := by
    have := hq.vt 3 (by decide) 1 0 2 (by decide) (by decide) (by decide)
    rw [h3_1, h3_0] at this
    exact this
  have w := stC4 G (q 0 1) (q 3 2) t3
  have hl : (List.ofFn fun e : Fin 4 => q (frC4.en e).1 (frC4.en e).2) = [(q 0 1), 0, 14, (q 3 2)] := by
    change [q 0 2, q 1 2, q 2 2, q 3 2] = _
    rw [h0_2, h1_2, r2]
  exact hq.fin (by rw [hl]; exact w)

end BFS
