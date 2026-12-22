import conjectures.outerthickness_complete_graphs.PartB
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The Corollary of PROOF.md (upper bound), from part (4) and the case `3 ∣ m`

For `m ≥ 22` not a prime, not twice a prime and not a power of 2: if `3 ∣ m` the case
`m = 3 j` (the claim on `K_{12j+3}`, given as hypothesis `hA`); otherwise `m = u d` with
`u ≥ 4`, `u ≠ 6`, `d ≥ 5` odd (proof of the Corollary in PROOF.md):
- `4 ∣ m`: `m = 2^a v` with `v` odd; `u = 2^a`, `d = v`;
- `m` odd: `d` = least prime factor of `m`, `u = m / d`;
- `m ≡ 2 (mod 4)`: `d` = least prime factor of `m / 2`, `u = 2 (m / 2) / d`.
-/

namespace OTG

theorem prime_ge5 {x n : ℕ} (hx : x.Prime) (hxn : x ∣ n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    5 ≤ x ∧ x % 2 = 1 := by
  have h2' : x ≠ 2 := by rintro rfl; exact h2 hxn
  have h3' : x ≠ 3 := by rintro rfl; exact h3 hxn
  have h4' : x ≠ 4 := by
    rintro rfl
    rcases hx.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> omega
  have := hx.two_le
  have hodd : x % 2 = 1 := Nat.odd_iff.mp (hx.odd_of_ne_two h2')
  omega

theorem odd_case
    (hB : ∀ u d : ℕ, 4 ≤ u → u ≠ 6 → 5 ≤ d → d % 2 = 1 →
      Outerthickness.CoveredByCircular (4 * (u * d) + 3) (u * d + 1))
    {m : ℕ} (hm : 22 ≤ m) (hp : ¬ m.Prime) (h3 : ¬ 3 ∣ m) (hm2 : ¬ 2 ∣ m) :
    Outerthickness.CoveredByCircular (4 * m + 3) (m + 1) := by
  have hx := Nat.minFac_prime (n := m) (by omega)
  have hxd := Nat.minFac_dvd m
  obtain ⟨h5, hxo⟩ := prime_ge5 hx hxd hm2 h3
  have hsq := Nat.minFac_sq_le_self (n := m) (by omega) hp
  generalize m.minFac = x at hx hxd h5 hxo hsq
  obtain ⟨u, hu⟩ := hxd
  have hxu : x ≤ u := by
    by_contra h
    have : x * u < x * x := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [sq] at hsq; omega
  have huo : u % 2 = 1 := by
    by_contra h
    apply hm2
    rw [hu]
    exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero (by omega)) _
  exact cov_eq (hB u x (by omega) (by omega) h5 hxo) (by rw [hu]; ring) (by rw [hu]; ring)

theorem partC
    (hA : ∀ j : ℕ, 1 ≤ j → Outerthickness.CoveredByCircular (12 * j + 3) (3 * j + 1)) :
    ∀ m : ℕ, 22 ≤ m → ¬ m.Prime → (∀ p, p.Prime → m ≠ 2 * p) → (∀ k, m ≠ 2 ^ k) →
      Outerthickness.CoveredByCircular (4 * m + 3) (m + 1) := by
  intro m hm hp h2p hpow
  by_cases h3 : 3 ∣ m
  · obtain ⟨j, rfl⟩ := h3
    exact cov_eq (hA j (by omega)) (by ring) (by ring)
  have hr : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r, hr'⟩ : ∃ r, r = m % 4 := ⟨_, rfl⟩
  rw [← hr'] at hr
  interval_cases r
  · -- 4 ∣ m
    obtain ⟨a, v, hv, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
    have hv2 : v % 2 = 1 := Nat.odd_iff.mp hv
    have hv1 : v ≠ 1 := by rintro rfl; exact hpow a (by ring)
    have hv3 : v ≠ 3 := by rintro rfl; exact h3 (Dvd.intro_left _ rfl)
    have ha : 2 ≤ a := by
      rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with h | h | h
      · subst h; simp at hr'; omega
      · subst h; simp at hr'; omega
      · exact h
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
    have hp4 : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
    have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    exact partB (2 ^ (b + 2)) v (by omega) (by omega) (by omega) hv2
  · -- m odd
    exact odd_case partB hm hp h3 (by omega)
  · -- m ≡ 2 (mod 4)
    obtain ⟨v, rfl⟩ : ∃ v, m = 2 * v := ⟨m / 2, by omega⟩
    have hv2 : ¬ 2 ∣ v := by omega
    have hv3 : ¬ 3 ∣ v := fun h => h3 (Dvd.dvd.mul_left h 2)
    have hvp : ¬ v.Prime := fun h => h2p v h rfl
    have hx := Nat.minFac_prime (n := v) (by omega)
    have hxd := Nat.minFac_dvd v
    obtain ⟨h5, hxo⟩ := prime_ge5 hx hxd hv2 hv3
    have hsq := Nat.minFac_sq_le_self (n := v) (by omega) hvp
    generalize v.minFac = x at hx hxd h5 hxo hsq
    obtain ⟨w, hw⟩ := hxd
    have hxw : x ≤ w := by
      by_contra h
      have : x * w < x * x := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      rw [sq] at hsq; omega
    have := partB (2 * w) x (by omega) (by omega) h5 hxo
    exact cov_eq this (by rw [hw]; ring) (by rw [hw]; ring)
  · -- m ≡ 3 (mod 4): odd as well
    exact odd_case partB hm hp h3 (by omega)

end OTG
