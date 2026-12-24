import conjectures.berge_fulkerson_surfaces.RunP567_1
import conjectures.berge_fulkerson_surfaces.RunP567_2
import conjectures.berge_fulkerson_surfaces.RunP567_3
import conjectures.berge_fulkerson_surfaces.RunP567_4
import conjectures.berge_fulkerson_surfaces.RunP567_5
import conjectures.berge_fulkerson_surfaces.RunP567_6
import conjectures.berge_fulkerson_surfaces.RunP567_7
import conjectures.berge_fulkerson_surfaces.RunP567_8
import conjectures.berge_fulkerson_surfaces.RunP567_9
import conjectures.berge_fulkerson_surfaces.RunP567_10
import conjectures.berge_fulkerson_surfaces.RunP567_11
import conjectures.berge_fulkerson_surfaces.RunP567_12
import conjectures.berge_fulkerson_surfaces.SoundE

set_option linter.all false

namespace BFS

def frP567 : Frame 13 9 := ⟨patP567, ![(2, 2), (3, 2), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2), (11, 2), (12, 2)], okP567.symm, by decide +kernel, by decide +kernel⟩
def posP567 : Fin 13 → Fin 3 → ℕ := ![![10, 13, 16], ![10, 19, 22], ![19, 25, 0], ![25, 28, 1], ![13, 28, 31], ![16, 34, 37], ![34, 40, 2], ![40, 43, 3], ![22, 43, 4], ![31, 46, 5], ![46, 49, 6], ![49, 52, 7], ![37, 52, 8]]

theorem fitP567 : Fit frP567 cP567 where
  le := by decide
  sym := fun a => symOK_id _
  dm := dm_of 9 _ (by decide +kernel) (by decide +kernel) (by decide)

theorem lstP567 : Lst frP567 cP567 posP567 15 where
  le := by decide
  en := by decide +kernel
  inn := by decide +kernel
  mate := by decide +kernel
  mat := by
    have h : ∀ j < 256, (pmw cP567 j).testBit 9 = true → (∀ p, ∃ i, ∀ j', (pmw cP567 j).testBit (posP567 p j') = true ↔ j' = i) ∧
        (pmw cP567 j) >>> 10 = ∑ t ∈ Finset.range 15, (if (pmw cP567 j).testBit (10 + 3 * t) then 1 else 0) * 8 ^ t := by decide +kernel
    exact fun j hj h9 => ⟨(h j hj h9).1, (h j hj h9).2⟩
  tw := by decide +kernel

theorem allP567 {V : Type} [Finite V] (G : Cubic V) : ∀ j < 226624, Good frP567 G (tab cP567.t j) := by
  have h : ∀ j < 0, Good frP567 G (tab cP567.t j) := fun j hj => absurd hj (Nat.not_lt_zero j)
  replace h := exr_sound lstP567 _ _ _ exP567_0 h
  replace h := exr_sound lstP567 _ _ _ exP567_16000 h
  replace h := exr_sound lstP567 _ _ _ exP567_32000 h
  replace h := exr_sound lstP567 _ _ _ exP567_48000 h
  replace h := run_sound fitP567 _ _ _ ruP567_55696 h
  replace h := run_sound fitP567 _ _ _ ruP567_57536 h
  replace h := run_sound fitP567 _ _ _ ruP567_58848 h
  replace h := run_sound fitP567 _ _ _ ruP567_60288 h
  replace h := run_sound fitP567 _ _ _ ruP567_61552 h
  replace h := run_sound fitP567 _ _ _ ruP567_63376 h
  replace h := run_sound fitP567 _ _ _ ruP567_65232 h
  replace h := run_sound fitP567 _ _ _ ruP567_66768 h
  replace h := run_sound fitP567 _ _ _ ruP567_68640 h
  replace h := run_sound fitP567 _ _ _ ruP567_71088 h
  replace h := run_sound fitP567 _ _ _ ruP567_73392 h
  replace h := run_sound fitP567 _ _ _ ruP567_75104 h
  replace h := run_sound fitP567 _ _ _ ruP567_76608 h
  replace h := run_sound fitP567 _ _ _ ruP567_78384 h
  replace h := run_sound fitP567 _ _ _ ruP567_80720 h
  replace h := run_sound fitP567 _ _ _ ruP567_82800 h
  replace h := run_sound fitP567 _ _ _ ruP567_84704 h
  replace h := run_sound fitP567 _ _ _ ruP567_86288 h
  replace h := run_sound fitP567 _ _ _ ruP567_87920 h
  replace h := run_sound fitP567 _ _ _ ruP567_89440 h
  replace h := run_sound fitP567 _ _ _ ruP567_91664 h
  replace h := run_sound fitP567 _ _ _ ruP567_93936 h
  replace h := run_sound fitP567 _ _ _ ruP567_96128 h
  replace h := run_sound fitP567 _ _ _ ruP567_98656 h
  replace h := run_sound fitP567 _ _ _ ruP567_101520 h
  replace h := run_sound fitP567 _ _ _ ruP567_103712 h
  replace h := run_sound fitP567 _ _ _ ruP567_105920 h
  replace h := run_sound fitP567 _ _ _ ruP567_108304 h
  replace h := run_sound fitP567 _ _ _ ruP567_110672 h
  replace h := run_sound fitP567 _ _ _ ruP567_113104 h
  replace h := run_sound fitP567 _ _ _ ruP567_115472 h
  replace h := run_sound fitP567 _ _ _ ruP567_117808 h
  replace h := run_sound fitP567 _ _ _ ruP567_119840 h
  replace h := run_sound fitP567 _ _ _ ruP567_121808 h
  replace h := run_sound fitP567 _ _ _ ruP567_123680 h
  replace h := run_sound fitP567 _ _ _ ruP567_125904 h
  replace h := run_sound fitP567 _ _ _ ruP567_128304 h
  replace h := run_sound fitP567 _ _ _ ruP567_130624 h
  replace h := run_sound fitP567 _ _ _ ruP567_133056 h
  replace h := run_sound fitP567 _ _ _ ruP567_135568 h
  replace h := run_sound fitP567 _ _ _ ruP567_138112 h
  replace h := run_sound fitP567 _ _ _ ruP567_140864 h
  replace h := run_sound fitP567 _ _ _ ruP567_143152 h
  replace h := run_sound fitP567 _ _ _ ruP567_145648 h
  replace h := run_sound fitP567 _ _ _ ruP567_147760 h
  replace h := run_sound fitP567 _ _ _ ruP567_150160 h
  replace h := run_sound fitP567 _ _ _ ruP567_152304 h
  replace h := run_sound fitP567 _ _ _ ruP567_154576 h
  replace h := run_sound fitP567 _ _ _ ruP567_156976 h
  replace h := run_sound fitP567 _ _ _ ruP567_159392 h
  replace h := run_sound fitP567 _ _ _ ruP567_161760 h
  replace h := run_sound fitP567 _ _ _ ruP567_164464 h
  replace h := run_sound fitP567 _ _ _ ruP567_166992 h
  replace h := run_sound fitP567 _ _ _ ruP567_169376 h
  replace h := run_sound fitP567 _ _ _ ruP567_171584 h
  replace h := run_sound fitP567 _ _ _ ruP567_173856 h
  replace h := run_sound fitP567 _ _ _ ruP567_176032 h
  replace h := run_sound fitP567 _ _ _ ruP567_178176 h
  replace h := run_sound fitP567 _ _ _ ruP567_180672 h
  replace h := run_sound fitP567 _ _ _ ruP567_183152 h
  replace h := run_sound fitP567 _ _ _ ruP567_185632 h
  replace h := run_sound fitP567 _ _ _ ruP567_188240 h
  replace h := run_sound fitP567 _ _ _ ruP567_190544 h
  replace h := run_sound fitP567 _ _ _ ruP567_192832 h
  replace h := run_sound fitP567 _ _ _ ruP567_195312 h
  replace h := run_sound fitP567 _ _ _ ruP567_197824 h
  replace h := run_sound fitP567 _ _ _ ruP567_200416 h
  replace h := run_sound fitP567 _ _ _ ruP567_202960 h
  replace h := run_sound fitP567 _ _ _ ruP567_205328 h
  replace h := run_sound fitP567 _ _ _ ruP567_207776 h
  replace h := run_sound fitP567 _ _ _ ruP567_210304 h
  replace h := run_sound fitP567 _ _ _ ruP567_212928 h
  replace h := run_sound fitP567 _ _ _ ruP567_215312 h
  replace h := run_sound fitP567 _ _ _ ruP567_217968 h
  replace h := run_sound fitP567 _ _ _ ruP567_220496 h
  replace h := run_sound fitP567 _ _ _ ruP567_223200 h
  replace h := run_sound fitP567 _ _ _ ruP567_226048 h
  exact h

theorem stP567 {V : Type} [Finite V] (G : Cubic V) :
    ∀ x3 x4, tri3 9 x3 x4 = true → ∀ x5, tri3 0 x3 x5 = true → ∀ x6 x7, tri3 x5 x6 x7 = true → ∀ x8 x9, tri3 x6 x8 x9 = true → ∀ x10 x11, tri3 x8 x10 x11 = true → ∀ x12 x13, tri3 x10 x12 x13 = true → ∀ x14 x15, tri3 x12 x14 x15 = true → ∀ x16 x17, tri3 x14 x16 x17 = true → Win frP567 G (Nat.lor mk6 (hor [14, x4, x15, x17, x16, x7, x9, x11, x13])) :=
  (show Dn _ goP567 from dn_sp 9 fun x3 x4 => dn_la 0 x3 fun x5 => dn_sp x5 fun x6 x7 => dn_nx (dn_sp x6 fun x8 x9 => dn_sp x8 fun x10 x11 => dn_sp x10 fun x12 x13 => dn_sp x12 fun x14 x15 => dn_sp x14 fun x16 x17 => dn_lf fitP567 226624 (allP567 G) _)) _ _ goP567_ok |>.1

theorem red_P567 : patP567.Red delP567 := by
  intro W _ G E S hS hS' h
  obtain ⟨q, hq, r0, r1, r2⟩ := lab_root (F := frP567) E S delP567 okP567 hS hS' (by decide) h 2 (by decide)
  have h1_1 : q 1 1 = 0 := (hq.mate 2 0 1 1 (by decide) (by decide)).trans r0
  have h1_0 : q 1 0 = 0 := (hq.del 1 2 (by decide) 0 1 (by decide) (by decide)).trans h1_1
  have h0_0 : q 0 0 = 0 := (hq.mate 1 0 0 0 (by decide) (by decide)).trans h1_0
  have h0_1 : q 0 1 = 0 := (hq.del 0 2 (by decide) 1 0 (by decide) (by decide)).trans h0_0
  have h4_0 : q 4 0 = 0 := (hq.mate 0 1 4 0 (by decide) (by decide)).trans h0_1
  have h3_0 : q 3 0 = 9 := (hq.mate 2 1 3 0 (by decide) (by decide)).trans r1
  have h4_1 : q 4 1 = (q 3 1) := hq.mate 3 1 4 1 (by decide) (by decide)
  have h9_0 : q 9 0 = (q 4 2) := hq.mate 4 2 9 0 (by decide) (by decide)
  have h6_0 : q 6 0 = (q 5 1) := hq.mate 5 1 6 0 (by decide) (by decide)
  have h5_2 : q 5 2 = (q 5 1) := hq.del 5 0 (by decide) 2 1 (by decide) (by decide)
  have h12_0 : q 12 0 = (q 5 1) := (hq.mate 5 2 12 0 (by decide) (by decide)).trans h5_2
  have h7_0 : q 7 0 = (q 6 1) := hq.mate 6 1 7 0 (by decide) (by decide)
  have h8_1 : q 8 1 = (q 7 1) := hq.mate 7 1 8 1 (by decide) (by decide)
  have h8_2 : q 8 2 = (q 7 1) := (hq.del 8 0 (by decide) 2 1 (by decide) (by decide)).trans h8_1
  have h10_0 : q 10 0 = (q 9 1) := hq.mate 9 1 10 0 (by decide) (by decide)
  have h11_0 : q 11 0 = (q 10 1) := hq.mate 10 1 11 0 (by decide) (by decide)
  have h12_1 : q 12 1 = (q 11 1) := hq.mate 11 1 12 1 (by decide) (by decide)
  have t3 : tri3 9 (q 3 1) (q 3 2) = true := by
    have := hq.vt 3 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h3_0] at this
    exact this
  have t4 : tri3 0 (q 3 1) (q 4 2) = true := by
    have := hq.vt 4 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h4_0, h4_1] at this
    exact this
  have t9 : tri3 (q 4 2) (q 9 1) (q 9 2) = true := by
    have := hq.vt 9 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h9_0] at this
    exact this
  have t10 : tri3 (q 9 1) (q 10 1) (q 10 2) = true := by
    have := hq.vt 10 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h10_0] at this
    exact this
  have t11 : tri3 (q 10 1) (q 11 1) (q 11 2) = true := by
    have := hq.vt 11 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h11_0] at this
    exact this
  have t12 : tri3 (q 11 1) (q 5 1) (q 12 2) = true := by
    have := hq.vt 12 (by decide) 1 0 2 (by decide) (by decide) (by decide)
    rw [h12_1, h12_0] at this
    exact this
  have t6 : tri3 (q 5 1) (q 6 1) (q 6 2) = true := by
    have := hq.vt 6 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h6_0] at this
    exact this
  have t7 : tri3 (q 6 1) (q 7 1) (q 7 2) = true := by
    have := hq.vt 7 (by decide) 0 1 2 (by decide) (by decide) (by decide)
    rw [h7_0] at this
    exact this
  have w := stP567 G (q 3 1) (q 3 2) t3 (q 4 2) t4 (q 9 1) (q 9 2) t9 (q 10 1) (q 10 2) t10 (q 11 1) (q 11 2) t11 (q 5 1) (q 12 2) t12 (q 6 1) (q 6 2) t6 (q 7 1) (q 7 2) t7
  have hl : (List.ofFn fun e : Fin 9 => q (frP567.en e).1 (frP567.en e).2) = [14, (q 3 2), (q 6 2), (q 7 2), (q 7 1), (q 9 2), (q 10 2), (q 11 2), (q 12 2)] := by
    change [q 2 2, q 3 2, q 6 2, q 7 2, q 8 2, q 9 2, q 10 2, q 11 2, q 12 2] = _
    rw [r2, h8_2]
  exact hq.fin (by rw [hl]; exact w)

end BFS
