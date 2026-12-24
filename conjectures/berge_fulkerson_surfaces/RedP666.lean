import conjectures.berge_fulkerson_surfaces.RunP666_1
import conjectures.berge_fulkerson_surfaces.RunP666_2
import conjectures.berge_fulkerson_surfaces.RunP666_3
import conjectures.berge_fulkerson_surfaces.RunP666_4
import conjectures.berge_fulkerson_surfaces.RunP666_5
import conjectures.berge_fulkerson_surfaces.SoundE

set_option linter.all false

namespace BFS

def frP666 : Frame 13 9 := ⟨patP666, ![(2, 2), (3, 2), (4, 2), (7, 2), (8, 2), (9, 2), (10, 2), (11, 2), (12, 2)], okP666.symm, by decide +kernel, by decide +kernel⟩
def posP666 : Fin 13 → Fin 3 → ℕ := ![![10, 13, 16], ![10, 19, 22], ![19, 25, 0], ![25, 28, 1], ![28, 31, 2], ![13, 31, 34], ![16, 37, 40], ![37, 43, 3], ![43, 46, 4], ![22, 46, 5], ![34, 49, 6], ![49, 52, 7], ![40, 52, 8]]

theorem syP666_1 : SymOK frP666 amP666_1 :=
  symOK_tab frP666 [(0x80200802008020, 0, 5), (0x40100401004010, 0, 3), (0x401004010040100, 0, 2), (0x20080200802008, 0, 1), (0xa0280a0280a0280, 0, 0), (0x10040100401004, 1, 0), (0x100401004010040, 2, 0), (0x8020080200802, 3, 0), (0x4010040100401, 5, 0)]
    ![0, 1, 9, 8, 7, 6, 5, 4, 3, 2, 12, 11, 10] ![0, 1, 9, 8, 7, 6, 5, 4, 3, 2, 12, 11, 10]
    ![![0, 2, 1], ![0, 2, 1], ![0, 1, 2], ![1, 0, 2], ![1, 0, 2], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2], ![1, 0, 2], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2], ![0, 1, 2]] ![5, 4, 3, 2, 1, 0, 8, 7, 6]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem syP666_2 : SymOK frP666 amP666_2 :=
  symOK_tab frP666 [(0x401004010040100, 0, 5), (0x200802008020080, 0, 3), (0x10040100401004, 0, 2), (0x100401004010040, 0, 1), (0x80a0280a0280a02, 0, 0), (0x80200802008020, 1, 0), (0x4010040100401, 2, 0), (0x40100401004010, 3, 0), (0x20080200802008, 5, 0)]
    ![0, 5, 4, 3, 2, 1, 6, 12, 11, 10, 9, 8, 7] ![0, 5, 4, 3, 2, 1, 6, 12, 11, 10, 9, 8, 7]
    ![![1, 0, 2], ![0, 1, 2], ![1, 0, 2], ![1, 0, 2], ![1, 0, 2], ![0, 1, 2], ![0, 2, 1], ![0, 1, 2], ![1, 0, 2], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2], ![0, 1, 2]] ![2, 1, 0, 8, 7, 6, 5, 4, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem syP666_3 : SymOK frP666 amP666_3 :=
  symOK_tab frP666 [(0x701c0701c0701c0, 0, 6), (0x802008020080200, 0, 0), (0xfc3f0fc3f0fc3f, 3, 0)]
    ![0, 5, 10, 11, 12, 6, 1, 2, 3, 4, 7, 8, 9] ![0, 6, 7, 8, 9, 1, 5, 10, 11, 12, 2, 3, 4]
    ![![1, 2, 0], ![0, 2, 1], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2]] ![6, 7, 8, 0, 1, 2, 3, 4, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem syP666_4 : SymOK frP666 amP666_4 :=
  symOK_tab frP666 [(0x7e1f87e1f87e1f8, 0, 3), (0x802008020080200, 0, 0), (0x1c0701c0701c07, 6, 0)]
    ![0, 6, 7, 8, 9, 1, 5, 10, 11, 12, 2, 3, 4] ![0, 5, 10, 11, 12, 6, 1, 2, 3, 4, 7, 8, 9]
    ![![2, 0, 1], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2], ![0, 2, 1], ![0, 2, 1], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![1, 0, 2]] ![3, 4, 5, 6, 7, 8, 0, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem syP666_5 : SymOK frP666 amP666_5 :=
  symOK_tab frP666 [(0x401004010040100, 0, 8), (0x200802008020080, 0, 6), (0x100401004010040, 0, 4), (0x80200802008020, 0, 2), (0x842108421084210, 0, 0), (0x20080200802008, 2, 0), (0x10040100401004, 4, 0), (0x8020080200802, 6, 0), (0x4010040100401, 8, 0)]
    ![0, 6, 12, 11, 10, 5, 1, 9, 8, 7, 4, 3, 2] ![0, 6, 12, 11, 10, 5, 1, 9, 8, 7, 4, 3, 2]
    ![![2, 1, 0], ![0, 2, 1], ![0, 1, 2], ![1, 0, 2], ![1, 0, 2], ![0, 2, 1], ![0, 2, 1], ![0, 1, 2], ![1, 0, 2], ![0, 1, 2], ![1, 0, 2], ![1, 0, 2], ![0, 1, 2]] ![8, 7, 6, 5, 4, 3, 2, 1, 0]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem fitP666 : Fit frP666 cP666 where
  le := by decide
  sym := by
    intro a
    cases a with
    | zero => exact symOK_id _
    | succ a =>
      cases a with
      | zero => exact syP666_1
      | succ a =>
        cases a with
        | zero => exact syP666_2
        | succ a =>
          cases a with
          | zero => exact syP666_3
          | succ a =>
            cases a with
            | zero => exact syP666_4
            | succ a =>
              exact syP666_5
  dm := dm_of 9 _ (by decide +kernel) (by decide +kernel) (by decide)

theorem lstP666 : Lst frP666 cP666 posP666 15 where
  le := by decide
  en := by decide +kernel
  inn := by decide +kernel
  mate := by decide +kernel
  mat := by
    have h : ∀ j < 256, (pmw cP666 j).testBit 9 = true → (∀ p, ∃ i, ∀ j', (pmw cP666 j).testBit (posP666 p j') = true ↔ j' = i) ∧
        (pmw cP666 j) >>> 10 = ∑ t ∈ Finset.range 15, (if (pmw cP666 j).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t := by decide +kernel
    exact fun j hj h9 => ⟨(h j hj h9).1, (h j hj h9).2⟩
  tw := by decide +kernel

theorem allP666 {V : Type} [Finite V] (G : Cubic V) : ∀ j < 88273, Good frP666 G (tab cP666.t j) := by
  have h : ∀ j < 0, Good frP666 G (tab cP666.t j) := fun j hj => absurd hj (Nat.not_lt_zero j)
  replace h := exr_sound lstP666 _ _ _ exP666_0 h
  replace h := run_sound fitP666 _ _ _ ruP666_7808 h
  replace h := run_sound fitP666 _ _ _ ruP666_9888 h
  replace h := run_sound fitP666 _ _ _ ruP666_11296 h
  replace h := run_sound fitP666 _ _ _ ruP666_12656 h
  replace h := run_sound fitP666 _ _ _ ruP666_14000 h
  replace h := run_sound fitP666 _ _ _ ruP666_15568 h
  replace h := run_sound fitP666 _ _ _ ruP666_17664 h
  replace h := run_sound fitP666 _ _ _ ruP666_19360 h
  replace h := run_sound fitP666 _ _ _ ruP666_20864 h
  replace h := run_sound fitP666 _ _ _ ruP666_22640 h
  replace h := run_sound fitP666 _ _ _ ruP666_24528 h
  replace h := run_sound fitP666 _ _ _ ruP666_26912 h
  replace h := run_sound fitP666 _ _ _ ruP666_29632 h
  replace h := run_sound fitP666 _ _ _ ruP666_32240 h
  replace h := run_sound fitP666 _ _ _ ruP666_34944 h
  replace h := run_sound fitP666 _ _ _ ruP666_37744 h
  replace h := run_sound fitP666 _ _ _ ruP666_40960 h
  replace h := run_sound fitP666 _ _ _ ruP666_43552 h
  replace h := run_sound fitP666 _ _ _ ruP666_46128 h
  replace h := run_sound fitP666 _ _ _ ruP666_48800 h
  replace h := run_sound fitP666 _ _ _ ruP666_51472 h
  replace h := run_sound fitP666 _ _ _ ruP666_53936 h
  replace h := run_sound fitP666 _ _ _ ruP666_56384 h
  replace h := run_sound fitP666 _ _ _ ruP666_59024 h
  replace h := run_sound fitP666 _ _ _ ruP666_61840 h
  replace h := run_sound fitP666 _ _ _ ruP666_64512 h
  replace h := run_sound fitP666 _ _ _ ruP666_67152 h
  replace h := run_sound fitP666 _ _ _ ruP666_69968 h
  replace h := run_sound fitP666 _ _ _ ruP666_72880 h
  replace h := run_sound fitP666 _ _ _ ruP666_75712 h
  replace h := run_sound fitP666 _ _ _ ruP666_78624 h
  replace h := run_sound fitP666 _ _ _ ruP666_81696 h
  replace h := run_sound fitP666 _ _ _ ruP666_84960 h
  exact h

theorem stP666 {V : Type} [Finite V] (G : Cubic V) :
    ∀ x3 x4, tri3 9 x3 x4 = true → ∀ x5 x6, tri3 x3 x5 x6 = true → ∀ x7 x8, tri3 x5 x7 x8 = true → ∀ x9 x10, tri3 14 x9 x10 = true → ∀ x11 x12, tri3 x9 x11 x12 = true → ∀ x13, tri3 0 x11 x13 = true → ∀ x14 x15, tri3 x4 x14 x15 = true → ∀ x16 x17, tri3 x14 x16 x17 = true → Win frP666 G (Nat.lor mk6 (hor [x7, x8, x6, x10, x12, x13, x15, x17, x16])) :=
  (show Dn _ goP666 from dn_sp 9 fun x3 x4 => dn_sp x3 fun x5 x6 => dn_sp x5 fun x7 x8 => dn_nx (dn_sp 14 fun x9 x10 => dn_sp x9 fun x11 x12 => dn_la 0 x11 fun x13 => dn_sp x4 fun x14 x15 => dn_sp x14 fun x16 x17 => dn_lf fitP666 88273 (allP666 G) _)) _ _ goP666_ok |>.1

theorem red_P666 : patP666.Red delP666 := by
  intro W _ G E S hS hS' h
  obtain ⟨q, hq, r0, r1, r2⟩ := lab_root (F := frP666) E S delP666 okP666 hS hS' (by decide) h 0 (by decide)
  have h1_0 : q 1 0 = 0 := (hq.mate 0 0 1 0 (by decide) (by decide)).trans r0
  have h1_2 : q 1 2 = 0 := (hq.del 1 1 (by decide) 2 0 (by decide) (by decide)).trans h1_0
  have h9_0 : q 9 0 = 0 := (hq.mate 1 2 9 0 (by decide) (by decide)).trans h1_2
  have h5_0 : q 5 0 = 9 := (hq.mate 0 1 5 0 (by decide) (by decide)).trans r1
  have h6_0 : q 6 0 = 14 := (hq.mate 0 2 6 0 (by decide) (by decide)).trans r2
  have h6_1 : q 6 1 = 14 := (hq.del 6 2 (by decide) 1 0 (by decide) (by decide)).trans h6_0
  have h7_0 : q 7 0 = 14 := (hq.mate 6 1 7 0 (by decide) (by decide)).trans h6_1
  have h3_0 : q 3 0 = (q 2 1) := hq.mate 2 1 3 0 (by decide) (by decide)
  have h2_2 : q 2 2 = (q 2 1) := hq.del 2 0 (by decide) 2 1 (by decide) (by decide)
  have h4_0 : q 4 0 = (q 3 1) := hq.mate 3 1 4 0 (by decide) (by decide)
  have h5_1 : q 5 1 = (q 4 1) := hq.mate 4 1 5 1 (by decide) (by decide)
  have h10_0 : q 10 0 = (q 5 2) := hq.mate 5 2 10 0 (by decide) (by decide)
  have h8_0 : q 8 0 = (q 7 1) := hq.mate 7 1 8 0 (by decide) (by decide)
  have h9_1 : q 9 1 = (q 8 1) := hq.mate 8 1 9 1 (by decide) (by decide)
  have h11_0 : q 11 0 = (q 10 1) := hq.mate 10 1 11 0 (by decide) (by decide)
  have h12_1 : q 12 1 = (q 11 1) := hq.mate 11 1 12 1 (by decide) (by decide)
  have h12_2 : q 12 2 = (q 11 1) := (hq.del 12 0 (by decide) 2 1 (by decide) (by decide)).trans h12_1
  have t5 : tri3 9 (q 4 1) (q 5 2) = true := by
    have := hq.vt 5 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h5_0, h5_1] at this
    exact this
  have t4 : tri3 (q 4 1) (q 3 1) (q 4 2) = true := by
    have := hq.vt 4 (by decide) 1 0 2 (by decide) (by decide) (by decide)
    rw [h4_0] at this
    exact this
  have t3 : tri3 (q 3 1) (q 2 1) (q 3 2) = true := by
    have := hq.vt 3 (by decide) 1 0 2 (by decide) (by decide) (by decide)
    rw [h3_0] at this
    exact this
  have t7 : tri3 14 (q 7 1) (q 7 2) = true := by
    have := hq.vt 7 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h7_0] at this
    exact this
  have t8 : tri3 (q 7 1) (q 8 1) (q 8 2) = true := by
    have := hq.vt 8 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h8_0] at this
    exact this
  have t9 : tri3 0 (q 8 1) (q 9 2) = true := by
    have := hq.vt 9 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h9_0, h9_1] at this
    exact this
  have t10 : tri3 (q 5 2) (q 10 1) (q 10 2) = true := by
    have := hq.vt 10 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h10_0] at this
    exact this
  have t11 : tri3 (q 10 1) (q 11 1) (q 11 2) = true := by
    have := hq.vt 11 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h11_0] at this
    exact this
  have w := stP666 G (q 4 1) (q 5 2) t5 (q 3 1) (q 4 2) t4 (q 2 1) (q 3 2) t3 (q 7 1) (q 7 2) t7 (q 8 1) (q 8 2) t8 (q 9 2) t9 (q 10 1) (q 10 2) t10 (q 11 1) (q 11 2) t11
  have hl : (List.ofFn fun e : Fin 9 => q (frP666.en e).1 (frP666.en e).2) = [(q 2 1), (q 3 2), (q 4 2), (q 7 2), (q 8 2), (q 9 2), (q 10 2), (q 11 2), (q 11 1)] := by
    change [q 2 2, q 3 2, q 4 2, q 7 2, q 8 2, q 9 2, q 10 2, q 11 2, q 12 2] = _
    rw [h2_2, h12_2]
  exact hq.fin (by rw [hl]; exact w)

end BFS
