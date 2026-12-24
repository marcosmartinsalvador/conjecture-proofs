import conjectures.berge_fulkerson_surfaces.RunZ66_1
import conjectures.berge_fulkerson_surfaces.SoundE

set_option linter.all false

namespace BFS

def frZ66 : Frame 8 4 := ⟨patZ66, ![(2, 2), (5, 2), (6, 2), (7, 2)], okZ66.symm, by decide +kernel, by decide +kernel⟩
def posZ66 : Fin 8 → Fin 3 → ℕ := ![![10, 13, 16], ![10, 19, 22], ![19, 25, 0], ![25, 28, 31], ![28, 34, 37], ![13, 34, 1], ![22, 37, 2], ![16, 31, 3]]

theorem fitZ66 : Fit frZ66 cZ66 where
  le := by decide
  sym := fun a => symOK_id _
  dm := dm_of 4 _ (by decide +kernel) (by decide +kernel) (by decide)

theorem lstZ66 : Lst frZ66 cZ66 posZ66 10 where
  le := by decide
  en := by decide +kernel
  inn := by decide +kernel
  mate := by decide +kernel
  mat := by
    have h : ∀ j < 256, (pmw cZ66 j).testBit 9 = true → (∀ p, ∃ i, ∀ j', (pmw cZ66 j).testBit (posZ66 p j') = true ↔ j' = i) ∧
        (pmw cZ66 j) >>> 10 = ∑ t ∈ Finset.range 10, (if (pmw cZ66 j).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t := by decide +kernel
    exact fun j hj h9 => ⟨(h j hj h9).1, (h j hj h9).2⟩
  tw := by decide +kernel

theorem allZ66 {V : Type} [Finite V] (G : Cubic V) : ∀ j < 18, Good frZ66 G (tab cZ66.t j) := by
  have h : ∀ j < 0, Good frZ66 G (tab cZ66.t j) := fun j hj => absurd hj (Nat.not_lt_zero j)
  replace h := exr_sound lstZ66 _ _ _ exZ66_0 h
  replace h := run_sound fitZ66 _ _ _ ruZ66_16 h
  exact h

theorem stZ66 {V : Type} [Finite V] (G : Cubic V) :
    ∀ x3 x4, tri3 9 x3 x4 = true → ∀ x5 x6, tri3 x3 x5 x6 = true → ∀ x7, tri3 0 x6 x7 = true → ∀ x8 x9, tri3 x5 x8 x9 = true → ∀ x10, tri3 x8 x4 x10 = true → Win frZ66 G (Nat.lor mk6 (hor [14, x9, x7, x10])) :=
  (show Dn _ goZ66 from dn_nx (dn_sp 9 fun x3 x4 => dn_sp x3 fun x5 x6 => dn_la 0 x6 fun x7 => dn_sp x5 fun x8 x9 => dn_la x8 x4 fun x10 => dn_lf fitZ66 18 (allZ66 G) _)) _ _ goZ66_ok |>.1

theorem red_Z66 : patZ66.Red delZ66 := by
  intro W _ G E S hS hS' h
  obtain ⟨q, hq, r0, r1, r2⟩ := lab_root (F := frZ66) E S delZ66 okZ66 hS hS' (by decide) h 2 (by decide)
  have h5_0 : q 5 0 = (q 0 1) := hq.mate 0 1 5 0 (by decide) (by decide)
  have h0_2 : q 0 2 = (q 0 1) := hq.del 0 0 (by decide) 2 1 (by decide) (by decide)
  have h7_0 : q 7 0 = (q 0 1) := (hq.mate 0 2 7 0 (by decide) (by decide)).trans h0_2
  have h1_1 : q 1 1 = 0 := (hq.mate 2 0 1 1 (by decide) (by decide)).trans r0
  have h1_2 : q 1 2 = 0 := (hq.del 1 0 (by decide) 2 1 (by decide) (by decide)).trans h1_1
  have h6_0 : q 6 0 = 0 := (hq.mate 1 2 6 0 (by decide) (by decide)).trans h1_2
  have h3_0 : q 3 0 = 9 := (hq.mate 2 1 3 0 (by decide) (by decide)).trans r1
  have h4_0 : q 4 0 = (q 3 1) := hq.mate 3 1 4 0 (by decide) (by decide)
  have h7_1 : q 7 1 = (q 3 2) := hq.mate 3 2 7 1 (by decide) (by decide)
  have h5_1 : q 5 1 = (q 4 1) := hq.mate 4 1 5 1 (by decide) (by decide)
  have h6_1 : q 6 1 = (q 4 2) := hq.mate 4 2 6 1 (by decide) (by decide)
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
  have t7 : tri3 (q 0 1) (q 3 2) (q 7 2) = true := by
    have := hq.vt 7 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h7_0, h7_1] at this
    exact this
  have w := stZ66 G (q 3 1) (q 3 2) t3 (q 4 1) (q 4 2) t4 (q 6 2) t6 (q 0 1) (q 5 2) t5 (q 7 2) t7
  have hl : (List.ofFn fun e : Fin 4 => q (frZ66.en e).1 (frZ66.en e).2) = [14, (q 5 2), (q 6 2), (q 7 2)] := by
    change [q 2 2, q 5 2, q 6 2, q 7 2] = _
    rw [r2]
  exact hq.fin (by rw [hl]; exact w)

end BFS
