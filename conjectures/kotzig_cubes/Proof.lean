import conjectures.kotzig_cubes.Statement
import conjectures.kotzig_cubes.Glue

namespace Kotzig

theorem dec_all {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) (h1 : d ∣ n - 1)
    (h2 : d * 2 ^ d ∣ n * (n - 1)) : Dec d (⊤ : SimpleGraph (Fin n)) := by
  have hc : Nat.Coprime n (n - 1) := by
    have := Nat.coprime_self_add_right (m := n - 1) (n := 1)
    have h : n - 1 + 1 = n := by omega
    rw [← h]; simp
  have hcd : Nat.Coprime d n := (Nat.Coprime.coprime_dvd_right h1 hc).symm
  rcases Nat.even_or_odd n with hev | hodd
  · -- `n` even, so `d` is odd
    have hod : d % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one d with h | h
      · exfalso
        have h3 : 2 ∣ n - 1 := (Nat.dvd_of_mod_eq_zero h).trans h1
        have h4 := hev.two_dvd
        omega
      · exact h
    obtain rfl | hd3 : d = 1 ∨ 3 ≤ d := by omega
    · exact dec_one n
    have h3 : 2 ^ d ∣ n := by
      have h4 : Nat.Coprime (2 ^ d) (n - 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.coprime_two_left]
        obtain ⟨k, hk⟩ := hev
        exact ⟨k - 1, by omega⟩
      exact h4.dvd_of_dvd_mul_right ((Dvd.intro_left d rfl).trans h2)
    obtain ⟨t, rfl⟩ := h3
    have hdm := Nat.div_add_mod t d
    have hdp := Nat.div_add_mod (2 ^ d) d
    -- the parameters
    have key : (d : ℤ) ∣ (t % d : ℕ) * (2 ^ d % d : ℕ) - 1 := by
      obtain ⟨a, ha⟩ := h1
      have e1 : (2 ^ d * t : ℤ) = d * a + 1 := by
        have : 2 ^ d * t = d * a + 1 := by omega
        exact_mod_cast this
      have e2 : (d : ℤ) * (t / d : ℕ) + (t % d : ℕ) = t := by exact_mod_cast hdm
      have e3 : (d : ℤ) * (2 ^ d / d : ℕ) + (2 ^ d % d : ℕ) = 2 ^ d := by exact_mod_cast hdp
      refine ⟨a - (2 ^ d / d : ℕ) * t - (t / d : ℕ) * (2 ^ d % d : ℕ), ?_⟩
      linear_combination e1 + t * e3 + (2 ^ d % d : ℕ) * e2
    have hd0 : ∀ a b : ℕ, (d : ℤ) ∣ a * b - 1 → 0 < a ∧ 0 < b := by
      intro a b h
      constructor <;> by_contra hz
      · have : a = 0 := by omega
        subst this
        have := Int.le_of_dvd one_pos (by simpa using h)
        omega
      · have : b = 0 := by omega
        subst this
        have := Int.le_of_dvd one_pos (by simpa using h)
        omega
    have hP : Par d (2 ^ d % d) (t % d) :=
      { hd := hd3
        odd := hod
        r0 := (hd0 _ _ key).2
        rd := Nat.mod_lt _ (by omega)
        t0 := (hd0 _ _ key).1
        td := Nat.mod_lt _ (by omega)
        hr := ⟨(2 ^ d / d : ℕ), by
          have e3 : (d : ℤ) * (2 ^ d / d : ℕ) + (2 ^ d % d : ℕ) = 2 ^ d := by exact_mod_cast hdp
          linear_combination -e3⟩
        ht := key }
    have ht : t = t % d + d * (t / d) := by omega
    obtain rfl | h5 : d = 3 ∨ 5 ≤ d := by omega
    · have h2t : t % 3 = 2 := by
        have := hP.ht
        have := hP.td
        have := hP.t0
        norm_num at *
        omega
      have := dec_even3 (t / 3)
      rw [ht, h2t]
      exact this
    · rw [ht]
      have := dec_even hP h5 (t / d)
      convert this using 6 <;> simp [Nat.add_mul_mod_self_left]
  · -- `n` odd
    have h3 : d * 2 ^ d ∣ n - 1 := by
      refine Nat.Coprime.dvd_of_dvd_mul_left ?_ h2
      exact Nat.Coprime.mul_left hcd (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd))
    obtain ⟨x, hx⟩ := h3
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hN : 2 * ((m + 1) * 2 ^ m) * x + 1 = n := by
      have : (m + 1) * 2 ^ (m + 1) * x = 2 * ((m + 1) * 2 ^ m) * x := by rw [pow_succ]; ring
      omega
    have : NeZero (2 * ((m + 1) * 2 ^ m) * x + 1) := ⟨by omega⟩
    exact (dec_odd m x).top_card (by rw [ZMod.card, Fintype.card_fin, hN])

end Kotzig

open Kotzig in
/-- Kotzig's problem on cubes, for every dimension and every number of vertices. -/
theorem result : Claim := by
  intro d n hd hn
  rw [cubesSplit_iff hd]
  exact ⟨fun h => ⟨h.le_card hn, h.dvd_degree (by omega), h.dvd_edges⟩,
    fun h => dec_all hd hn h.2.1 h.2.2⟩
