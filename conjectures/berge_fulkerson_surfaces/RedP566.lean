import conjectures.berge_fulkerson_surfaces.RunP566_1
import conjectures.berge_fulkerson_surfaces.SoundE

set_option linter.all false

namespace BFS

def frP566 : Frame 12 8 := ⟨patP566, ![(2, 2), (3, 2), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2), (11, 2)], okP566.symm, by decide +kernel, by decide +kernel⟩
def posP566 : Fin 12 → Fin 3 → ℕ := ![![10, 13, 16], ![10, 19, 22], ![19, 25, 0], ![25, 28, 1], ![13, 28, 31], ![16, 34, 37], ![34, 40, 2], ![40, 43, 3], ![22, 43, 4], ![31, 46, 5], ![46, 49, 6], ![37, 49, 7]]

theorem syP566_1 : SymOK frP566 amP566_1 :=
  symOK_tab frP566 [(0x200802008020080, 0, 5), (0x100401004010040, 0, 3), (0x88220882208822, 0, 1), (0x802008020080200, 0, 0), (0x44110441104411, 1, 0), (0x20080200802008, 3, 0), (0x10040100401004, 5, 0)]
    ![0, 4, 3, 2, 1, 5, 11, 10, 9, 8, 7, 6] ![0, 4, 3, 2, 1, 5, 11, 10, 9, 8, 7, 6]
    ![![1, 0, 2], ![0, 1, 2], ![1, 0, 2], ![1, 0, 2], ![0, 1, 2], ![0, 2, 1], ![0, 1, 2], ![1, 0, 2], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2], ![0, 1, 2]] ![1, 0, 7, 6, 5, 4, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem fitP566 : Fit frP566 cP566 where
  le := by decide
  sym := by
    intro a
    cases a with
    | zero => exact symOK_id _
    | succ a =>
      exact syP566_1
  dm := dm_of 8 _ (by decide +kernel) (by decide +kernel) (by decide)

theorem lstP566 : Lst frP566 cP566 posP566 14 where
  le := by decide
  en := by decide +kernel
  inn := by decide +kernel
  mate := by decide +kernel
  mat := by
    have h : ∀ j < 256, (pmw cP566 j).testBit 9 = true → (∀ p, ∃ i, ∀ j', (pmw cP566 j).testBit (posP566 p j') = true ↔ j' = i) ∧
        (pmw cP566 j) >>> 10 = ∑ t ∈ Finset.range 14, (if (pmw cP566 j).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t := by decide +kernel
    exact fun j hj h9 => ⟨(h j hj h9).1, (h j hj h9).2⟩
  tw := by decide +kernel

theorem allP566 {V : Type} [Finite V] (G : Cubic V) : ∀ j < 17837, Good frP566 G (tab cP566.t j) := by
  have h : ∀ j < 0, Good frP566 G (tab cP566.t j) := fun j hj => absurd hj (Nat.not_lt_zero j)
  replace h := exr_sound lstP566 _ _ _ exP566_0 h
  replace h := run_sound fitP566 _ _ _ ruP566_4224 h
  replace h := run_sound fitP566 _ _ _ ruP566_6528 h
  replace h := run_sound fitP566 _ _ _ ruP566_9424 h
  replace h := run_sound fitP566 _ _ _ ruP566_12496 h
  replace h := run_sound fitP566 _ _ _ ruP566_15648 h
  exact h

theorem stP566 {V : Type} [Finite V] (G : Cubic V) :
    ∀ x3 x4, tri3 9 x3 x4 = true → ∀ x5 x6, tri3 x3 x5 x6 = true → ∀ x7 x8, tri3 14 x7 x8 = true → ∀ x9 x10, tri3 x7 x9 x10 = true → ∀ x11, tri3 0 x9 x11 = true → ∀ x12 x13, tri3 x4 x12 x13 = true → ∀ x14 x15, tri3 x12 x14 x15 = true → Win frP566 G (Nat.lor mk6 (hor [x5, x6, x8, x10, x11, x13, x15, x14])) :=
  (show Dn _ goP566 from dn_sp 9 fun x3 x4 => dn_sp x3 fun x5 x6 => dn_nx (dn_sp 14 fun x7 x8 => dn_sp x7 fun x9 x10 => dn_la 0 x9 fun x11 => dn_sp x4 fun x12 x13 => dn_sp x12 fun x14 x15 => dn_lf fitP566 17837 (allP566 G) _)) _ _ goP566_ok |>.1

theorem red_P566 : patP566.Red delP566 := by
  intro W _ G E S hS hS' h
  obtain ⟨q, hq, r0, r1, r2⟩ := lab_root (F := frP566) E S delP566 okP566 hS hS' (by decide) h 0 (by decide)
  have h1_0 : q 1 0 = 0 := (hq.mate 0 0 1 0 (by decide) (by decide)).trans r0
  have h1_2 : q 1 2 = 0 := (hq.del 1 1 (by decide) 2 0 (by decide) (by decide)).trans h1_0
  have h8_0 : q 8 0 = 0 := (hq.mate 1 2 8 0 (by decide) (by decide)).trans h1_2
  have h4_0 : q 4 0 = 9 := (hq.mate 0 1 4 0 (by decide) (by decide)).trans r1
  have h5_0 : q 5 0 = 14 := (hq.mate 0 2 5 0 (by decide) (by decide)).trans r2
  have h5_1 : q 5 1 = 14 := (hq.del 5 2 (by decide) 1 0 (by decide) (by decide)).trans h5_0
  have h6_0 : q 6 0 = 14 := (hq.mate 5 1 6 0 (by decide) (by decide)).trans h5_1
  have h3_0 : q 3 0 = (q 2 1) := hq.mate 2 1 3 0 (by decide) (by decide)
  have h2_2 : q 2 2 = (q 2 1) := hq.del 2 0 (by decide) 2 1 (by decide) (by decide)
  have h4_1 : q 4 1 = (q 3 1) := hq.mate 3 1 4 1 (by decide) (by decide)
  have h9_0 : q 9 0 = (q 4 2) := hq.mate 4 2 9 0 (by decide) (by decide)
  have h7_0 : q 7 0 = (q 6 1) := hq.mate 6 1 7 0 (by decide) (by decide)
  have h8_1 : q 8 1 = (q 7 1) := hq.mate 7 1 8 1 (by decide) (by decide)
  have h10_0 : q 10 0 = (q 9 1) := hq.mate 9 1 10 0 (by decide) (by decide)
  have h11_1 : q 11 1 = (q 10 1) := hq.mate 10 1 11 1 (by decide) (by decide)
  have h11_2 : q 11 2 = (q 10 1) := (hq.del 11 0 (by decide) 2 1 (by decide) (by decide)).trans h11_1
  have t4 : tri3 9 (q 3 1) (q 4 2) = true := by
    have := hq.vt 4 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h4_0, h4_1] at this
    exact this
  have t3 : tri3 (q 3 1) (q 2 1) (q 3 2) = true := by
    have := hq.vt 3 (by decide) 1 0 2 (by decide) (by decide) (by decide)
    rw [h3_0] at this
    exact this
  have t6 : tri3 14 (q 6 1) (q 6 2) = true := by
    have := hq.vt 6 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h6_0] at this
    exact this
  have t7 : tri3 (q 6 1) (q 7 1) (q 7 2) = true := by
    have := hq.vt 7 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h7_0] at this
    exact this
  have t8 : tri3 0 (q 7 1) (q 8 2) = true := by
    have := hq.vt 8 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h8_0, h8_1] at this
    exact this
  have t9 : tri3 (q 4 2) (q 9 1) (q 9 2) = true := by
    have := hq.vt 9 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h9_0] at this
    exact this
  have t10 : tri3 (q 9 1) (q 10 1) (q 10 2) = true := by
    have := hq.vt 10 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h10_0] at this
    exact this
  have w := stP566 G (q 3 1) (q 4 2) t4 (q 2 1) (q 3 2) t3 (q 6 1) (q 6 2) t6 (q 7 1) (q 7 2) t7 (q 8 2) t8 (q 9 1) (q 9 2) t9 (q 10 1) (q 10 2) t10
  have hl : (List.ofFn fun e : Fin 8 => q (frP566.en e).1 (frP566.en e).2) = [(q 2 1), (q 3 2), (q 6 2), (q 7 2), (q 8 2), (q 9 2), (q 10 2), (q 10 1)] := by
    change [q 2 2, q 3 2, q 6 2, q 7 2, q 8 2, q 9 2, q 10 2, q 11 2] = _
    rw [h2_2, h11_2]
  exact hq.fin (by rw [hl]; exact w)

end BFS
