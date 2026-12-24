import conjectures.berge_fulkerson_surfaces.RunZ67_1
import conjectures.berge_fulkerson_surfaces.SoundE

set_option linter.all false

namespace BFS

def frZ67 : Frame 9 5 := ⟨patZ67, ![(2, 2), (5, 2), (6, 2), (7, 2), (8, 2)], okZ67.symm, by decide +kernel, by decide +kernel⟩
def posZ67 : Fin 9 → Fin 3 → ℕ := ![![10, 13, 16], ![10, 19, 22], ![19, 25, 0], ![25, 28, 31], ![28, 34, 37], ![13, 34, 1], ![22, 37, 2], ![31, 40, 3], ![16, 40, 4]]

theorem fitZ67 : Fit frZ67 cZ67 where
  le := by decide
  sym := fun a => symOK_id _
  dm := dm_of 5 _ (by decide +kernel) (by decide +kernel) (by decide)

theorem lstZ67 : Lst frZ67 cZ67 posZ67 11 where
  le := by decide
  en := by decide +kernel
  inn := by decide +kernel
  mate := by decide +kernel
  mat := by
    have h : ∀ j < 256, (pmw cZ67 j).testBit 9 = true → (∀ p, ∃ i, ∀ j', (pmw cZ67 j).testBit (posZ67 p j') = true ↔ j' = i) ∧
        (pmw cZ67 j) >>> 10 = ∑ t ∈ Finset.range 11, (if (pmw cZ67 j).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t := by decide +kernel
    exact fun j hj h9 => ⟨(h j hj h9).1, (h j hj h9).2⟩
  tw := by decide +kernel

theorem allZ67 {V : Type} [Finite V] (G : Cubic V) : ∀ j < 45, Good frZ67 G (tab cZ67.t j) := by
  have h : ∀ j < 0, Good frZ67 G (tab cZ67.t j) := fun j hj => absurd hj (Nat.not_lt_zero j)
  replace h := exr_sound lstZ67 _ _ _ exZ67_0 h
  replace h := run_sound fitZ67 _ _ _ ruZ67_32 h
  exact h

theorem stZ67 {V : Type} [Finite V] (G : Cubic V) :
    ∀ x3 x4, tri3 9 x3 x4 = true → ∀ x5 x6, tri3 x3 x5 x6 = true → ∀ x7, tri3 0 x6 x7 = true → ∀ x8 x9, tri3 x5 x8 x9 = true → ∀ x10 x11, tri3 x4 x10 x11 = true → ∀ x12, tri3 x8 x10 x12 = true → Win frZ67 G (Nat.lor mk6 (hor [14, x9, x7, x11, x12])) :=
  (show Dn _ goZ67 from dn_nx (dn_sp 9 fun x3 x4 => dn_sp x3 fun x5 x6 => dn_la 0 x6 fun x7 => dn_sp x5 fun x8 x9 => dn_sp x4 fun x10 x11 => dn_la x8 x10 fun x12 => dn_lf fitZ67 45 (allZ67 G) _)) _ _ goZ67_ok |>.1

theorem red_Z67 : patZ67.Red delZ67 := by
  intro W _ G E S hS hS' h
  obtain ⟨q, hq, r0, r1, r2⟩ := lab_root (F := frZ67) E S delZ67 okZ67 hS hS' (by decide) h 2 (by decide)
  have h5_0 : q 5 0 = (q 0 1) := hq.mate 0 1 5 0 (by decide) (by decide)
  have h0_2 : q 0 2 = (q 0 1) := hq.del 0 0 (by decide) 2 1 (by decide) (by decide)
  have h8_0 : q 8 0 = (q 0 1) := (hq.mate 0 2 8 0 (by decide) (by decide)).trans h0_2
  have h1_1 : q 1 1 = 0 := (hq.mate 2 0 1 1 (by decide) (by decide)).trans r0
  have h1_2 : q 1 2 = 0 := (hq.del 1 0 (by decide) 2 1 (by decide) (by decide)).trans h1_1
  have h6_0 : q 6 0 = 0 := (hq.mate 1 2 6 0 (by decide) (by decide)).trans h1_2
  have h3_0 : q 3 0 = 9 := (hq.mate 2 1 3 0 (by decide) (by decide)).trans r1
  have h4_0 : q 4 0 = (q 3 1) := hq.mate 3 1 4 0 (by decide) (by decide)
  have h7_0 : q 7 0 = (q 3 2) := hq.mate 3 2 7 0 (by decide) (by decide)
  have h5_1 : q 5 1 = (q 4 1) := hq.mate 4 1 5 1 (by decide) (by decide)
  have h6_1 : q 6 1 = (q 4 2) := hq.mate 4 2 6 1 (by decide) (by decide)
  have h8_1 : q 8 1 = (q 7 1) := hq.mate 7 1 8 1 (by decide) (by decide)
  have t3 : tri3 9 (q 3 1) (q 3 2) = true := by
    have := hq.vt 3 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h3_0] at this
    exact this
  have t4 : tri3 (q 3 1) (q 4 1) (q 4 2) = true := by
    have := hq.vt 4 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h4_0] at this
    exact this
  have t6 : tri3 0 (q 4 2) (q 6 2) = true := by
    have := hq.vt 6 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h6_0, h6_1] at this
    exact this
  have t5 : tri3 (q 4 1) (q 0 1) (q 5 2) = true := by
    have := hq.vt 5 (by decide) 1 0 2 (by decide) (by decide) (by decide)
    rw [h5_1, h5_0] at this
    exact this
  have t7 : tri3 (q 3 2) (q 7 1) (q 7 2) = true := by
    have := hq.vt 7 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h7_0] at this
    exact this
  have t8 : tri3 (q 0 1) (q 7 1) (q 8 2) = true := by
    have := hq.vt 8 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h8_0, h8_1] at this
    exact this
  have w := stZ67 G (q 3 1) (q 3 2) t3 (q 4 1) (q 4 2) t4 (q 6 2) t6 (q 0 1) (q 5 2) t5 (q 7 1) (q 7 2) t7 (q 8 2) t8
  have hl : (List.ofFn fun e : Fin 5 => q (frZ67.en e).1 (frZ67.en e).2) = [14, (q 5 2), (q 6 2), (q 7 2), (q 8 2)] := by
    change [q 2 2, q 5 2, q 6 2, q 7 2, q 8 2] = _
    rw [r2]
  exact hq.fin (by rw [hl]; exact w)

end BFS
