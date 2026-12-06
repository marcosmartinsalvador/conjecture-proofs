import conjectures.tilted_r_polynomial_comparison.AfCox

/-!
# Reflections of the affine symmetric group and the length change under them (Theorem B job)

* `isAffRefl_iff`: the reflections (conjugates of simple reflections) are exactly the affine
  transpositions `affRefl n a b`, `a ≢ b (mod n)`.
* `affWord_strong_exchange`: the strong exchange condition for `affRefl n a b`, `a < b`.
* `affLen_mul_affRefl_lt_iff`: for `a < b`, `a ≢ b`, `ℓ(w t_{a,b}) < ℓ(w) ↔ w b < w a`
  (Björner-Brenti Prop. 8.3.6 in this model).
-/

namespace TiltedCore

open Finset

/-! ## Reflections are affine transpositions -/

theorem affRefl_conj_simple {n : ℕ} (hn : 2 ≤ n) (d : ℕ) : ∀ a b : ℤ, b - a = d + 1 →
    ¬ a % (n : ℤ) = b % (n : ℤ) → ∃ g, IsAff n g ∧ ∃ i : ℤ, affRefl n a b = g * affSimple n i * g⁻¹ := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a b hd hab
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0
    refine ⟨1, isAff_one n, a, ?_⟩
    rw [one_mul, inv_one, mul_one, affSimple_eq_affRefl hn, show a + 1 = b by push_cast at hd; omega]
  set c := b - 1 with hc
  set t := affSimple n c with ht
  have htb : t b = b - 1 := by
    rw [ht, show b = c + 1 by omega, affSimple_apply_succ hn]; omega
  have hconj : t * affRefl n a b * t⁻¹ = affRefl n (t a) (t b) :=
    (isAff_affSimple n c).per.conj_affRefl a b
  have hab' : ¬ t a % (n : ℤ) = t b % (n : ℤ) := by
    rwa [(isAff_affSimple n c).per.emod_eq_iff]
  obtain ⟨d', hd'lt, hd'⟩ : ∃ d' : ℕ, d' < d ∧ t b - t a = d' + 1 := by
    by_cases hac : a % (n : ℤ) = c % (n : ℤ)
    · have hta : t a = a + 1 := by
        rw [ht, affSimple_apply hn]; unfold affSimpleFun; rw [ite_eq_left hac]
      obtain ⟨k, hk⟩ : (n : ℤ) ∣ c - a := Int.ModEq.dvd hac
      have hk1 : 1 ≤ k := by
        by_contra hk1
        have : k ≤ 0 := by omega
        have : (n : ℤ) * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) this
        omega
      have : (n : ℤ) ≤ (n : ℤ) * k := le_mul_of_one_le_right (by omega) hk1
      refine ⟨d - 2, by omega, ?_⟩
      rw [hta, htb]; omega
    · have hta : t a = a := by
        apply affSimple_fix hn hac
        rw [← hc] at *; rw [show c + 1 = b by omega]; exact hab
      refine ⟨d - 1, by omega, ?_⟩
      rw [hta, htb]; omega
  obtain ⟨g', hg', i, hi⟩ := ih d' hd'lt (t a) (t b) hd' hab'
  refine ⟨t * g', (isAff_affSimple n c).mul hg', i, ?_⟩
  have e : affRefl n a b = t⁻¹ * affRefl n (t a) (t b) * t := by
    rw [← hconj]; group
  rw [e, hi, ht, affSimple_inv, mul_inv_rev, affSimple_inv]
  group

/-- the reflections are exactly the affine transpositions -/
theorem isAffRefl_iff {n : ℕ} (hn : 2 ≤ n) (t : Equiv.Perm ℤ) :
    IsAffRefl n t ↔ ∃ a b : ℤ, ¬ a ≡ b [ZMOD n] ∧ t = affRefl n a b := by
  constructor
  · rintro ⟨g, hg, i, rfl⟩
    refine ⟨g i, g (i + 1), ?_, ?_⟩
    · show ¬ g i % (n : ℤ) = g (i + 1) % (n : ℤ)
      rw [hg.per.emod_eq_iff]; exact emod_add_one_ne hn i
    · rw [affSimple_eq_affRefl hn, hg.per.conj_affRefl]
  · rintro ⟨a, b, hab, rfl⟩
    have hab' : ¬ a % (n : ℤ) = b % (n : ℤ) := hab
    rcases lt_trichotomy a b with h | h | h
    · obtain ⟨g, hg, i, e⟩ := affRefl_conj_simple hn (b - a - 1).toNat a b (by omega) hab'
      exact ⟨g, hg, i, e⟩
    · exact absurd (h ▸ rfl) hab'
    · obtain ⟨g, hg, i, e⟩ := affRefl_conj_simple hn (a - b - 1).toNat b a (by omega)
        (fun h' => hab' h'.symm)
      exact ⟨g, hg, i, by rw [affRefl_comm, e]⟩

theorem isAffRefl_affRefl {n : ℕ} (hn : 2 ≤ n) {a b : ℤ} (hab : ¬ a ≡ b [ZMOD n]) :
    IsAffRefl n (affRefl n a b) := (isAffRefl_iff hn _).2 ⟨a, b, hab, rfl⟩

theorem IsAffRefl.isAff {n : ℕ} {t : Equiv.Perm ℤ} (h : IsAffRefl n t) : IsAff n t := by
  obtain ⟨g, hg, i, rfl⟩ := h
  exact (hg.mul (isAff_affSimple n i)).mul hg.inv

/-! ## Strong exchange and the length change under `t_{a,b}` -/

theorem affRefl_apply_left {n : ℕ} {a b : ℤ} (hab : ¬ a % (n : ℤ) = b % (n : ℤ)) :
    affRefl n a b a = b := by
  rw [affRefl_apply hab]; unfold affReflFun; rw [ite_eq_left rfl]; ring

theorem affRefl_apply_right {n : ℕ} {a b : ℤ} (hab : ¬ a % (n : ℤ) = b % (n : ℤ)) :
    affRefl n a b b = a := by
  rw [affRefl_comm, affRefl_apply_left (fun h => hab h.symm)]

/-- strong exchange: if `a < b` and the product of `ω` reverses them, deleting one letter of `ω`
gives the product times `t_{a,b}` -/
theorem affWord_strong_exchange {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n)) {a b : ℤ} (hab : a < b)
    (h : affWord n ω b < affWord n ω a) :
    ∃ j < ω.length, affWord n (ω.eraseIdx j) = affWord n ω * affRefl n a b := by
  classical
  let P : ℕ → Prop := fun m => affWord n (ω.drop m) b < affWord n (ω.drop m) a
  have hex : ∃ m, ¬ P m := ⟨ω.length, by simp [P, affWord_nil]; omega⟩
  set m0 := Nat.find hex with hm0
  have hP0 : P 0 := by simpa [P] using h
  have hm0pos : m0 ≠ 0 := by
    intro h0; exact (Nat.find_spec hex) (by rw [← hm0, h0]; exact hP0)
  have hm0le : m0 ≤ ω.length := Nat.find_min' hex (by simp [P, affWord_nil]; omega)
  obtain ⟨j, hj⟩ : ∃ j, m0 = j + 1 := ⟨m0 - 1, by omega⟩
  have hjlt : j < ω.length := by omega
  have hPj : P j := by
    have := Nat.find_min hex (show j < m0 by omega)
    simpa using this
  have hPj1 : ¬ P (j + 1) := by rw [← hj, hm0]; exact Nat.find_spec hex
  set x := affWord n (ω.drop (j + 1)) with hx
  have hdrop : ω.drop j = ω[j] :: ω.drop (j + 1) := List.drop_eq_getElem_cons hjlt
  have hvj : affWord n (ω.drop j) = affS n ω[j] * x := by rw [hdrop, affWord_cons]
  have hlt : x a < x b := by
    have h1 : ¬ x b < x a := hPj1
    have h2 : x a ≠ x b := fun e => by have := x.injective e; omega
    omega
  have hflip := affSimple_flip hn hlt (by
    have : P j := hPj
    simp only [P, hvj, Equiv.Perm.mul_apply] at this
    exact this)
  have hconj : affS n ω[j] * x = x * affRefl n a b := by
    have e1 : affS n ω[j] = affRefl n (x a) (x b) := by
      rw [affS, affSimple_congr hflip.2.symm, affSimple_eq_affRefl hn, ← hflip.1]
    rw [e1, ← (isAff_affWord n _).per.conj_affRefl, mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨j, hjlt, ?_⟩
  have hω : affWord n ω = affWord n (ω.take j) * (affS n ω[j] * x) := by
    rw [← hvj, ← affWord_append, List.take_append_drop]
  rw [List.eraseIdx_eq_take_drop_succ, affWord_append, hω, hconj, ← hx, mul_assoc, mul_assoc,
    affRefl_mul_self, mul_one]

/-- `ℓ(w t_{a,b}) < ℓ(w)` when `a < b` and `w b < w a` -/
theorem affLen_mul_affRefl_lt {n : ℕ} (hn : 2 ≤ n) {w : Equiv.Perm ℤ} (hw : IsAff n w) {a b : ℤ}
    (hab : a < b) (h : w b < w a) : affLen n (w * affRefl n a b) < affLen n w := by
  obtain ⟨ω, hω, hl⟩ := exists_affWord hn hw
  subst hω
  obtain ⟨j, hj, e⟩ := affWord_strong_exchange hn ω hab h
  rw [← e]
  have := affLen_affWord_le hn (ω.eraseIdx j)
  rw [List.length_eraseIdx_of_lt hj] at this
  omega

/-- `ℓ(w) < ℓ(w t_{a,b})` when `a < b`, `a ≢ b` and `w a < w b` -/
theorem affLen_lt_mul_affRefl {n : ℕ} (hn : 2 ≤ n) {w : Equiv.Perm ℤ} (hw : IsAff n w) {a b : ℤ}
    (hab : a < b) (hab' : ¬ a ≡ b [ZMOD n]) (h : w a < w b) :
    affLen n w < affLen n (w * affRefl n a b) := by
  have h' : (w * affRefl n a b) b < (w * affRefl n a b) a := by
    simp only [Equiv.Perm.mul_apply]
    rw [affRefl_apply_left hab', affRefl_apply_right hab']; exact h
  have := affLen_mul_affRefl_lt hn (hw.mul (isAff_affRefl n a b)) hab h'
  rwa [mul_assoc, affRefl_mul_self, mul_one] at this

/-- for `a < b`, `a ≢ b (mod n)`: `ℓ(w t_{a,b}) < ℓ(w) ↔ w b < w a` -/
theorem affLen_mul_affRefl_lt_iff {n : ℕ} (hn : 2 ≤ n) {w : Equiv.Perm ℤ} (hw : IsAff n w)
    {a b : ℤ} (hab : a < b) (hab' : ¬ a ≡ b [ZMOD n]) :
    affLen n (w * affRefl n a b) < affLen n w ↔ w b < w a := by
  refine ⟨fun h => ?_, affLen_mul_affRefl_lt hn hw hab⟩
  by_contra h'
  have hne : w a ≠ w b := fun e => by have := w.injective e; omega
  have := affLen_lt_mul_affRefl hn hw hab hab' (by omega)
  omega

end TiltedCore
