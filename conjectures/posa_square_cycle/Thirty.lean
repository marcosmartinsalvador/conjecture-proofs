import conjectures.posa_square_cycle.Lk
import conjectures.posa_square_cycle.Thresh
import conjectures.posa_square_cycle.S30a_top
import conjectures.posa_square_cycle.S30b_top

/-!
**`n = 30`**: with a square cycle on 17 points or more by the main argument, without one by the
certificates `S30a`, `S30b`.
-/

namespace Posa

open Finset Classical

theorem longAt_ten : LongAt 10 := by
  intro IH V _ G hV hdeg
  refine small_of_noRoundL (L := 16) (s1 := 2) (s2 := 1) (by omega) (by omega) (by omega)
    (Cert.S30a.noRound10 Cert.S30b.noRound10) Cert.S30b.noRound10 ?_ IH V G hV hdeg
  intro V _ G hV hdeg hno hl
  obtain ⟨l, hl, hl'⟩ := hl
  obtain ⟨c, f, hO, -⟩ := exists_opt hl
  have h1 := hO.longest l hl
  have h2 := hno _ (hO.toCycF.toList 0)
  rw [seg_length] at h2
  have hcard := card_out hO.toCycF
  rw [hV] at hcard
  exact Side.false_ten (k := 10) (u := 2 * 10 + 1 - c) (c := c) (f := f)
    ⟨hO, fun v => by simp, hcard, by omega, by omega, hV, hdeg, IH⟩ le_rfl (by omega)

end Posa
