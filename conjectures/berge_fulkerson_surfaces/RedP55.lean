import conjectures.berge_fulkerson_surfaces.RunP55_1
import conjectures.berge_fulkerson_surfaces.SoundE

set_option linter.all false

namespace BFS

def frP55 : Frame 8 6 := ⟨patP55, ![(2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2)], okP55.symm, by decide +kernel, by decide +kernel⟩
def posP55 : Fin 8 → Fin 3 → ℕ := ![![10, 13, 16], ![10, 19, 22], ![19, 25, 0], ![25, 28, 1], ![13, 28, 2], ![16, 31, 3], ![31, 34, 4], ![22, 34, 5]]

theorem syP55_1 : SymOK frP55 amP55_1 :=
  symOK_tab frP55 [(0x80200802008020, 0, 5), (0x40100401004010, 0, 3), (0x20080200802008, 0, 1), (0x802008020080200, 0, 0), (0x10040100401004, 1, 0), (0x8020080200802, 3, 0), (0x4010040100401, 5, 0)]
    ![0, 1, 7, 6, 5, 4, 3, 2] ![0, 1, 7, 6, 5, 4, 3, 2]
    ![![0, 2, 1], ![0, 2, 1], ![0, 1, 2], ![1, 0, 2], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2], ![0, 1, 2]] ![5, 4, 3, 2, 1, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem syP55_2 : SymOK frP55 amP55_2 :=
  symOK_tab frP55 [(0x90240902409024, 0, 2), (0x84a1284a1284a12, 0, 0), (0x24090240902409, 2, 0)]
    ![1, 0, 4, 3, 2, 7, 6, 5] ![1, 0, 4, 3, 2, 7, 6, 5]
    ![![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2], ![0, 1, 2]] ![2, 1, 0, 5, 4, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem syP55_3 : SymOK frP55 amP55_3 :=
  symOK_tab frP55 [(0xe0380e0380e038, 0, 3), (0x802008020080200, 0, 0), (0x1c0701c0701c07, 3, 0)]
    ![1, 0, 5, 6, 7, 2, 3, 4] ![1, 0, 5, 6, 7, 2, 3, 4]
    ![![0, 2, 1], ![0, 2, 1], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2]] ![3, 4, 5, 0, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem fitP55 : Fit frP55 cP55 where
  le := by decide
  sym := by
    intro a
    cases a with
    | zero => exact symOK_id _
    | succ a =>
      cases a with
      | zero => exact syP55_1
      | succ a =>
        cases a with
        | zero => exact syP55_2
        | succ a =>
          exact syP55_3
  dm := dm_of 6 _ (by decide +kernel) (by decide +kernel) (by decide)

theorem lstP55 : Lst frP55 cP55 posP55 9 where
  le := by decide
  en := by decide +kernel
  inn := by decide +kernel
  mate := by decide +kernel
  mat := by
    have h : ∀ j < 256, (pmw cP55 j).testBit 9 = true → (∀ p, ∃ i, ∀ j', (pmw cP55 j).testBit (posP55 p j') = true ↔ j' = i) ∧
        (pmw cP55 j) >>> 10 = ∑ t ∈ Finset.range 9, (if (pmw cP55 j).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t := by decide +kernel
    exact fun j hj h9 => ⟨(h j hj h9).1, (h j hj h9).2⟩
  tw := by decide +kernel

theorem allP55 {V : Type} [Finite V] (G : Cubic V) : ∀ j < 66, Good frP55 G (tab cP55.t j) := by
  have h : ∀ j < 0, Good frP55 G (tab cP55.t j) := fun j hj => absurd hj (Nat.not_lt_zero j)
  replace h := exr_sound lstP55 _ _ _ exP55_0 h
  replace h := run_sound fitP55 _ _ _ ruP55_48 h
  exact h

theorem stP55 {V : Type} [Finite V] (G : Cubic V) :
    ∀ x0 < 15, ∀ x1 < 15, ∀ x2 < 15, Win frP55 G (Nat.lor mk6 (hor [x0, x0, x1, x2, x2, x1])) :=
  (show Dn _ goP55 from dn_al fun x0 => dn_nx (dn_al fun x1 => dn_al fun x2 => dn_lf fitP55 66 (allP55 G) _)) _ _ goP55_ok |>.1

theorem red_P55 : patP55.Red delP55 := by
  intro W _ G E S hS hS' h
  obtain ⟨q, hq⟩ := lab_free (F := frP55) E S delP55 okP55 hS hS' (by decide) h
  have h1_0 : q 1 0 = (q 0 0) := hq.mate 0 0 1 0 (by decide) (by decide)
  have h0_1 : q 0 1 = (q 0 0) := hq.del 0 2 (by decide) 1 0 (by decide) (by decide)
  have h1_2 : q 1 2 = (q 0 0) := (hq.del 1 1 (by decide) 2 0 (by decide) (by decide)).trans h1_0
  have h4_0 : q 4 0 = (q 0 0) := (hq.mate 0 1 4 0 (by decide) (by decide)).trans h0_1
  have h7_0 : q 7 0 = (q 0 0) := (hq.mate 1 2 7 0 (by decide) (by decide)).trans h1_2
  have h4_2 : q 4 2 = (q 0 0) := (hq.del 4 1 (by decide) 2 0 (by decide) (by decide)).trans h4_0
  have h7_2 : q 7 2 = (q 0 0) := (hq.del 7 1 (by decide) 2 0 (by decide) (by decide)).trans h7_0
  have h3_0 : q 3 0 = (q 2 1) := hq.mate 2 1 3 0 (by decide) (by decide)
  have h2_2 : q 2 2 = (q 2 1) := hq.del 2 0 (by decide) 2 1 (by decide) (by decide)
  have h3_2 : q 3 2 = (q 2 1) := (hq.del 3 1 (by decide) 2 0 (by decide) (by decide)).trans h3_0
  have h6_0 : q 6 0 = (q 5 1) := hq.mate 5 1 6 0 (by decide) (by decide)
  have h5_2 : q 5 2 = (q 5 1) := hq.del 5 0 (by decide) 2 1 (by decide) (by decide)
  have h6_2 : q 6 2 = (q 5 1) := (hq.del 6 1 (by decide) 2 0 (by decide) (by decide)).trans h6_0
  have w := stP55 G (q 2 1) (hq.lt 2 1 (by decide)) (q 0 0) (hq.lt 0 0 (by decide)) (q 5 1) (hq.lt 5 1 (by decide))
  have hl : (List.ofFn fun e : Fin 6 => q (frP55.en e).1 (frP55.en e).2) = [(q 2 1), (q 2 1), (q 0 0), (q 5 1), (q 5 1), (q 0 0)] := by
    change [q 2 2, q 3 2, q 4 2, q 5 2, q 6 2, q 7 2] = _
    rw [h2_2, h3_2, h4_2, h5_2, h6_2, h7_2]
  exact hq.fin (by rw [hl]; exact w)

end BFS
