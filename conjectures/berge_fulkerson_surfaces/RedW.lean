import conjectures.berge_fulkerson_surfaces.RunW_1
import conjectures.berge_fulkerson_surfaces.SoundE

set_option linter.all false

namespace BFS

def frW : Frame 9 5 := ⟨patW, ![(2, 2), (3, 2), (5, 2), (6, 2), (8, 2)], okW.symm, by decide +kernel, by decide +kernel⟩
def posW : Fin 9 → Fin 3 → ℕ := ![![10, 13, 16], ![10, 19, 22], ![19, 25, 0], ![25, 28, 1], ![13, 28, 31], ![16, 34, 2], ![34, 37, 3], ![22, 37, 40], ![31, 40, 4]]

theorem fitW : Fit frW cW where
  le := by decide
  sym := fun a => symOK_id _
  dm := dm_of 5 _ (by decide +kernel) (by decide +kernel) (by decide)

theorem lstW : Lst frW cW posW 11 where
  le := by decide
  en := by decide +kernel
  inn := by decide +kernel
  mate := by decide +kernel
  mat := by
    have h : ∀ j < 256, (pmw cW j).testBit 9 = true → (∀ p, ∃ i, ∀ j', (pmw cW j).testBit (posW p j') = true ↔ j' = i) ∧
        (pmw cW j) >>> 10 = ∑ t ∈ Finset.range 11, (if (pmw cW j).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t := by decide +kernel
    exact fun j hj h9 => ⟨(h j hj h9).1, (h j hj h9).2⟩
  tw := by decide +kernel

theorem allW {V : Type} [Finite V] (G : Cubic V) : ∀ j < 44, Good frW G (tab cW.t j) := by
  have h : ∀ j < 0, Good frW G (tab cW.t j) := fun j hj => absurd hj (Nat.not_lt_zero j)
  replace h := exr_sound lstW _ _ _ exW_0 h
  replace h := run_sound fitW _ _ _ ruW_32 h
  exact h

theorem stW {V : Type} [Finite V] (G : Cubic V) :
    ∀ x3 x4, tri3 9 x3 x4 = true → ∀ x5 x6, tri3 x3 x5 x6 = true → ∀ x7 x8, tri3 x5 x7 x8 = true → ∀ x9 x10, tri3 x7 x9 x10 = true → ∀ x11, tri3 0 x9 x11 = true → ∀ x12, tri3 x6 x11 x12 = true → Win frW G (Nat.lor mk6 (hor [14, x4, x8, x10, x12])) :=
  (show Dn _ goW from dn_nx (dn_sp 9 fun x3 x4 => dn_sp x3 fun x5 x6 => dn_sp x5 fun x7 x8 => dn_sp x7 fun x9 x10 => dn_la 0 x9 fun x11 => dn_la x6 x11 fun x12 => dn_lf fitW 44 (allW G) _)) _ _ goW_ok |>.1

theorem red_W : patW.Red delW := by
  intro W _ G E S hS hS' h
  obtain ⟨q, hq, r0, r1, r2⟩ := lab_root (F := frW) E S delW okW hS hS' (by decide) h 2 (by decide)
  have h4_0 : q 4 0 = (q 0 1) := hq.mate 0 1 4 0 (by decide) (by decide)
  have h0_2 : q 0 2 = (q 0 1) := hq.del 0 0 (by decide) 2 1 (by decide) (by decide)
  have h5_0 : q 5 0 = (q 0 1) := (hq.mate 0 2 5 0 (by decide) (by decide)).trans h0_2
  have h1_1 : q 1 1 = 0 := (hq.mate 2 0 1 1 (by decide) (by decide)).trans r0
  have h1_2 : q 1 2 = 0 := (hq.del 1 0 (by decide) 2 1 (by decide) (by decide)).trans h1_1
  have h7_0 : q 7 0 = 0 := (hq.mate 1 2 7 0 (by decide) (by decide)).trans h1_2
  have h3_0 : q 3 0 = 9 := (hq.mate 2 1 3 0 (by decide) (by decide)).trans r1
  have h4_1 : q 4 1 = (q 3 1) := hq.mate 3 1 4 1 (by decide) (by decide)
  have h8_0 : q 8 0 = (q 4 2) := hq.mate 4 2 8 0 (by decide) (by decide)
  have h6_0 : q 6 0 = (q 5 1) := hq.mate 5 1 6 0 (by decide) (by decide)
  have h7_1 : q 7 1 = (q 6 1) := hq.mate 6 1 7 1 (by decide) (by decide)
  have h8_1 : q 8 1 = (q 7 2) := hq.mate 7 2 8 1 (by decide) (by decide)
  have t3 : tri3 9 (q 3 1) (q 3 2) = true := by
    have := hq.vt 3 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h3_0] at this
    exact this
  have t4 : tri3 (q 3 1) (q 0 1) (q 4 2) = true := by
    have := hq.vt 4 (by decide) 1 0 2 (by decide) (by decide) (by decide)
    rw [h4_1, h4_0] at this
    exact this
  have t5 : tri3 (q 0 1) (q 5 1) (q 5 2) = true := by
    have := hq.vt 5 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h5_0] at this
    exact this
  have t6 : tri3 (q 5 1) (q 6 1) (q 6 2) = true := by
    have := hq.vt 6 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h6_0] at this
    exact this
  have t7 : tri3 0 (q 6 1) (q 7 2) = true := by
    have := hq.vt 7 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h7_0, h7_1] at this
    exact this
  have t8 : tri3 (q 4 2) (q 7 2) (q 8 2) = true := by
    have := hq.vt 8 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h8_0, h8_1] at this
    exact this
  have w := stW G (q 3 1) (q 3 2) t3 (q 0 1) (q 4 2) t4 (q 5 1) (q 5 2) t5 (q 6 1) (q 6 2) t6 (q 7 2) t7 (q 8 2) t8
  have hl : (List.ofFn fun e : Fin 5 => q (frW.en e).1 (frW.en e).2) = [14, (q 3 2), (q 5 2), (q 6 2), (q 8 2)] := by
    change [q 2 2, q 3 2, q 5 2, q 6 2, q 8 2] = _
    rw [r2]
  exact hq.fin (by rw [hl]; exact w)

end BFS
