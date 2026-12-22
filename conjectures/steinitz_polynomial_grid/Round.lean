import conjectures.steinitz_polynomial_grid.Lift

/-! End of section 8 of `PROOF.md`: the lifted corners are rounded to whole numbers. -/

namespace PolyhedraGrid

open Finset

theorem prod3 {a b c a' b' c' L e : ℝ} (he : e ≤ L) (ha : |a| ≤ L) (hb : |b| ≤ L) (hc : |c| ≤ L) (ha' : |a' - a| ≤ e)
    (hb' : |b' - b| ≤ e) (hc' : |c' - c| ≤ e) : |a' * (b' * c') - a * (b * c)| ≤ 7 * (e * L ^ 2) := by
  have h0 : 0 ≤ e := (abs_nonneg _).trans ha'
  have hL : 0 ≤ L := h0.trans he
  have hb2 : |b'| ≤ 2 * L := by
    have := abs_add_le (b' - b) b; rw [sub_add_cancel] at this; linarith
  have hc2 : |c'| ≤ 2 * L := by
    have := abs_add_le (c' - c) c; rw [sub_add_cancel] at this; linarith
  have e1 : a' * (b' * c') - a * (b * c) = (a' - a) * (b' * c') + a * ((b' - b) * c') + a * (b * (c' - c)) := by ring
  have m : ∀ {x y z X Y Z : ℝ}, |x| ≤ X → |y| ≤ Y → |z| ≤ Z → |x * (y * z)| ≤ X * (Y * Z) := by
    intro x y z X Y Z hx hy hz
    rw [abs_mul, abs_mul]
    exact mul_le_mul hx (mul_le_mul hy hz (abs_nonneg _) ((abs_nonneg _).trans hy)) (by positivity) ((abs_nonneg _).trans hx)
  rw [e1]
  refine (abs_add_three _ _ _).trans ?_
  have := m ha' hb2 hc2; have := m ha hb' hc2; have := m ha hb hc'
  calc _ ≤ e * (2 * L * (2 * L)) + L * (e * (2 * L)) + L * (L * e) := by linarith
    _ = _ := by ring

namespace Sphere

variable {V : Type}

theorem vol_near {p q : V → Fin 3 → ℝ} {R e : ℝ} (he : e ≤ R) (hp : ∀ x k, |p x k| ≤ R) (hq : ∀ x k, |q x k - p x k| ≤ e)
    (x y z w : V) : vol p x y z w - 336 * (e * R ^ 2) ≤ vol q x y z w := by
  have d1 : ∀ u k, |p u k - p x k| ≤ 2 * R := fun u k => (abs_sub _ _).trans (by linarith [hp u k, hp x k])
  have d2 : ∀ u k, |(q u k - q x k) - (p u k - p x k)| ≤ 2 * e := fun u k => by
    rw [show (q u k - q x k) - (p u k - p x k) = (q u k - p u k) - (q x k - p x k) by ring]
    exact (abs_sub _ _).trans (by linarith [hq u k, hq x k])
  have t : ∀ i j k, |(q y i - q x i) * ((q z j - q x j) * (q w k - q x k)) - (p y i - p x i) * ((p z j - p x j) * (p w k - p x k))| ≤
      7 * (2 * e * (2 * R) ^ 2) := fun i j k => prod3 (by linarith) (d1 _ _) (d1 _ _) (d1 _ _) (d2 _ _) (d2 _ _) (d2 _ _)
  have h1 := abs_le.1 (t 0 1 2); have h2 := abs_le.1 (t 0 2 1); have h3 := abs_le.1 (t 1 0 2)
  have h4 := abs_le.1 (t 1 2 0); have h5 := abs_le.1 (t 2 0 1); have h6 := abs_le.1 (t 2 1 0)
  unfold vol
  linarith [h1.1, h2.2, h3.2, h4.1, h5.1, h6.2]

theorem vol_mul {R : Type*} [CommRing R] (p : V → Fin 3 → R) (K : R) (x y z w : V) :
    vol (fun v k => K * p v k) x y z w = K ^ 3 * vol p x y z w := by unfold vol; ring

theorem vol_add {R : Type*} [CommRing R] (p : V → Fin 3 → R) (K : R) (x y z w : V) :
    vol (fun v k => p v k + K) x y z w = vol p x y z w := by unfold vol; ring

theorem vol_cast (p : V → Fin 3 → ℤ) (x y z w : V) : vol (fun v k => (p v k : ℝ)) x y z w = ((vol p x y z w : ℤ) : ℝ) := by
  unfold vol; push_cast; ring

/-- whole-number corners, bounded by a fixed power of the number of corners -/
theorem exists_grid [Fintype V] {S : Sphere V} {a : Fin 3 → V} (hT : S.T (a 0) (a 1) (a 2)) (hi : ∃ x, Inner a x) :
    ∃ q : V → Fin 3 → ℤ, (∀ x k, 0 ≤ q x k ∧ q x k ≤ (Fintype.card V : ℤ) ^ 2281) ∧
      ∀ x y z w, S.T x y z → w ≠ x → w ≠ y → w ≠ z → 0 < vol q x y z w := by
  have h3 : 3 ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective a (a_inj hT); simpa using this
  obtain ⟨p, hp, hv⟩ := exists_lift hT hi
  generalize Fintype.card V = m at h3 hp hv ⊢
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (m : ℝ) := ⟨_, rfl⟩
  rw [← hn] at hp hv
  have hn3 : (3 : ℝ) ≤ n := by rw [hn]; exact_mod_cast h3
  have hn0 : 0 < n := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = n ^ 2206 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = n ^ 74 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / n ^ 2052 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ (by linarith)
  have hR1 : 1 ≤ R := by rw [hR]; exact one_le_pow₀ (by linarith)
  have hK0 : 0 < K := by linarith
  have hsmall : 336 * (1 / K * R ^ 2) < η := by
    have e1 : (336 : ℝ) < n ^ 6 := by
      have : (3 : ℝ) ^ 6 ≤ n ^ 6 := pow_le_pow_left₀ (by norm_num) hn3 6
      linarith [show (3 : ℝ) ^ 6 = 729 by norm_num]
    have e2 : η = n ^ 6 * (1 / K * R ^ 2) := by
      rw [hη, hK, hR, ← pow_mul, show 2206 = 2052 + (6 + 74 * 2) by norm_num, pow_add n 2052, pow_add n 6]
      field_simp
    rw [e2]; exact mul_lt_mul_of_pos_right e1 (by positivity)
  rw [← hR] at hp; rw [← hη] at hv
  let f : V → Fin 3 → ℤ := fun x k => ⌊K * p x k⌋
  have hf : ∀ x k, |(1 / K) * (f x k : ℝ) - p x k| ≤ 1 / K := by
    intro x k
    have e1 : (1 / K) * (f x k : ℝ) - p x k = (1 / K) * ((f x k : ℝ) - K * p x k) := by field_simp
    rw [e1, abs_mul, abs_of_pos (by positivity : 0 < 1 / K)]
    refine mul_le_of_le_one_right (by positivity) ?_
    have h1 := Int.floor_le (K * p x k); have h2 := Int.lt_floor_add_one (K * p x k)
    rw [abs_le]; exact ⟨by show -1 ≤ ((⌊K * p x k⌋ : ℤ) : ℝ) - _; linarith, by show ((⌊K * p x k⌋ : ℤ) : ℝ) - _ ≤ 1; linarith⟩
  have hKR : K * R = n ^ 2280 := by rw [hK, hR, ← pow_add]
  refine ⟨fun x k => f x k + (m : ℤ) ^ 2280, fun x k => ?_, fun x y z w h h1 h2 h3 => ?_⟩
  · have h1 := abs_le.1 (hp x k)
    have e1 : -(n ^ 2280) ≤ K * p x k := by rw [← hKR]; have := mul_le_mul_of_nonneg_left h1.1 hK0.le; linarith
    have e2 : K * p x k ≤ n ^ 2280 := by rw [← hKR]; exact mul_le_mul_of_nonneg_left h1.2 hK0.le
    have e3 : -((m : ℤ) ^ 2280) ≤ f x k := Int.le_floor.2 (by push_cast; rw [← hn]; exact e1)
    have e4 : f x k ≤ (m : ℤ) ^ 2280 := by
      have : ((f x k : ℤ) : ℝ) ≤ (((m : ℤ) ^ 2280 : ℤ) : ℝ) := by push_cast; rw [← hn]; exact (Int.floor_le _).trans e2
      exact_mod_cast this
    have e5 : 2 * (m : ℤ) ^ 2280 ≤ (m : ℤ) ^ 2281 := by
      rw [pow_succ' (m : ℤ) 2280]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ m)) (by positivity)
    generalize (m : ℤ) ^ 2280 = P at *
    generalize (m : ℤ) ^ 2281 = Q at *
    exact ⟨by linarith, by linarith⟩
  · rw [vol_add]
    have e1 := vol_near (p := p) (q := fun x k => (1 / K) * (f x k : ℝ)) (e := 1 / K) (R := R)
      ((div_le_one hK0).2 hK1 |>.trans hR1) hp hf x y z w
    rw [vol_mul, vol_cast] at e1
    have e2 := hv x y z w h h1 h2 h3
    have e3 : 0 < (1 / K) ^ 3 * ((vol f x y z w : ℤ) : ℝ) := by linarith
    have := (pos_iff_pos_of_mul_pos e3).1 (by positivity)
    exact_mod_cast this

end Sphere

end PolyhedraGrid
