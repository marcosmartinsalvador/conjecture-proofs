import conjectures.posa_square_cycle.F1def

/-! The finite check for the lemma on two heavy edges, see `F1def.lean`. -/

namespace Posa.F1

theorem fin_true : ((List.range 12).all fun k => (List.range 12).all fun u =>
    Nat.blt (k + 10 + 3) (2 * (u + 1)) || Nat.blt 32 (2 * (k + 10) + 1 - (u + 1)) ||
    Nat.blt (2 * (k + 10) + 1 - (u + 1)) 17 ||
    (List.range ((k + 10 + (u + 1) - 3) / 3 + 1)).all fun m1 => (List.range (m1 + 1)).all fun m2 =>
      (List.range (m1 + 1)).all fun m3 => (List.range (m3 + 1)).all fun m4 =>
        fin (k + 10) (u + 1) m1 m2 m3 m4) = true := by decide +kernel

theorem fin_ok {k u m1 m2 m3 m4 : ℕ} (hk : 10 ≤ k) (hk' : k ≤ 21) (hu : 1 ≤ u) (hu' : 2 * u ≤ k + 3)
    (hc : 2 * k + 1 ≤ 32 + u) (hc' : 17 + u ≤ 2 * k + 1) (h1 : 3 * m1 + 3 ≤ k + u) (h2 : m2 ≤ m1)
    (h3 : m3 ≤ m1) (h4 : m4 ≤ m3) : fin k u m1 m2 m3 m4 = true := by
  have h := fin_true
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.blt_eq] at h
  have := h (k - 10) (by omega) (u - 1) (by omega)
  rw [show k - 10 + 10 = k by omega, show u - 1 + 1 = u by omega] at this
  rcases this with ((h5 | h5) | h5) | h5
  · omega
  · omega
  · omega
  · exact h5 m1 (by omega) m2 (by omega) m3 (by omega) m4 (by omega)

end Posa.F1
