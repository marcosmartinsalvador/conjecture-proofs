import conjectures.shuffle_sorting.Shuf
import conjectures.shuffle_sorting.LowNet

/-! The fewest perfect shuffles that sort `2 ^ d` items: `d ^ 2 / log d`, up to a constant. -/

theorem result : Claim := by
  refine ⟨2000000, fun d hd => ⟨?_, fun net hs => (ShuffleSort.steps_lower hd hs).trans (Nat.mul_le_mul_right _ (by norm_num))⟩⟩
  obtain ⟨T, hT, hl⟩ := ShuffleSort.srt_all d (by omega)
  obtain ⟨net, h1, h2⟩ := ShuffleSort.sorts_of_srt hT
  refine ⟨net, h2, ?_⟩
  calc net.length * Nat.log 2 d = d * (T * Nat.log 2 d) := by rw [h1]; ring
    _ ≤ d * (2000000 * d) := Nat.mul_le_mul_left _ hl
    _ = 2000000 * d ^ 2 := by ring
