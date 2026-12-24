import Mathlib

/-! Section 5 of `PROOF.md`, the choice of one number: `avoid`. A number below `B` at which finitely many cubic polynomials are
not zero, and finitely many others are not zero modulo a given big prime. -/

namespace PolyhedraGrid

open Finset

/-- a cubic polynomial, given by its four coefficients -/
def ev {R : Type*} [CommRing R] (c : Fin 4 → R) (r : R) : R := c 0 + c 1 * r + c 2 * r ^ 2 + c 3 * r ^ 3

theorem ev_roots {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] {c : Fin 4 → R} (hc : ∃ i, c i ≠ 0) :
    ∃ s : Finset R, #s ≤ 3 ∧ ∀ r, ev c r = 0 → r ∈ s := by
  open Polynomial in
  let f : R[X] := C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 3) * X ^ 3
  have hf : f = C (c 3) * X ^ 3 + C (c 2) * X ^ 2 + C (c 1) * X + C (c 0) := by simp only [f]; ring
  have h0 : f ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hc
    have e : ∀ j, f.coeff j = 0 := fun j => by rw [h, Polynomial.coeff_zero]
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
    simp [f, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_C] at e0 e1 e2 e3
    fin_cases i <;> simp_all
  refine ⟨f.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans ?_), fun r hr => ?_⟩
  · rw [hf]; exact Polynomial.natDegree_cubic_le
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot.def]
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    exact hr

theorem ev_cast {R : Type*} [CommRing R] (c : Fin 4 → ℤ) (r : ℤ) : ((ev c r : ℤ) : R) = ev (fun i => (c i : R)) (r : R) := by
  unfold ev; push_cast; ring

theorem count_zero {c : Fin 4 → ℤ} (hc : ∃ i, c i ≠ 0) (B : ℕ) : #((range B).filter fun r : ℕ => ev c (r : ℤ) = 0) ≤ 3 := by
  obtain ⟨s, hs, h⟩ := ev_roots hc
  refine (card_le_card_of_injOn (fun r : ℕ => (r : ℤ)) (fun r hr => ?_) (fun a _ b _ hab => Int.ofNat.inj hab)).trans hs
  exact h _ (mem_filter.1 hr).2

theorem count_mod {p : ℕ} (hp : p.Prime) {c : Fin 4 → ℤ} (hc : ∃ i, ¬(p : ℤ) ∣ c i) (B : ℕ) :
    #((range B).filter fun r : ℕ => (p : ℤ) ∣ ev c (r : ℤ)) ≤ 3 * (B / p + 1) := by
  haveI := Fact.mk hp
  obtain ⟨s, hs, h⟩ := ev_roots (c := fun i => (c i : ZMod p))
    (by obtain ⟨i, hi⟩ := hc; exact ⟨i, fun h => hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)⟩)
  have h1 : ((range B).filter fun r : ℕ => (p : ℤ) ∣ ev c (r : ℤ)) ⊆ s.biUnion fun a => {r ∈ range B | r ≡ a.val [MOD p]} := by
    intro r hr
    rw [mem_filter] at hr
    rw [mem_biUnion]
    refine ⟨(r : ZMod p), h _ ?_, mem_filter.2 ⟨hr.1, ?_⟩⟩
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hr.2
      rw [ev_cast] at this; simpa using this
    · rw [ZMod.val_natCast]; exact (Nat.mod_modEq _ _).symm
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  calc ∑ a ∈ s, #{r ∈ range B | r ≡ a.val [MOD p]} ≤ ∑ _a ∈ s, (B / p + 1) := by
        refine sum_le_sum fun a _ => ?_
        rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hp.pos]
        split_ifs <;> omega
    _ ≤ 3 * (B / p + 1) := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hs

theorem avoid {ι κ : Type*} {Y B : ℕ} (hY : 0 < Y) (s : Finset ι) (c : ι → Fin 4 → ℤ) (hs : ∀ i ∈ s, ∃ j, c i j ≠ 0)
    (t : Finset κ) (p : κ → ℕ) (c' : κ → Fin 4 → ℤ) (hp : ∀ i ∈ t, (p i).Prime ∧ Y < p i ∧ ∃ j, ¬(p i : ℤ) ∣ c' i j)
    (hB : 3 * #s + 3 * #t * (B / Y + 1) < B) :
    ∃ r < B, (∀ i ∈ s, ev (c i) (r : ℤ) ≠ 0) ∧ ∀ i ∈ t, ¬(p i : ℤ) ∣ ev (c' i) (r : ℤ) := by
  classical
  let bad : Finset ℕ := (s.biUnion fun i => (range B).filter fun r : ℕ => ev (c i) (r : ℤ) = 0) ∪
    t.biUnion fun i => (range B).filter fun r : ℕ => (p i : ℤ) ∣ ev (c' i) (r : ℤ)
  have h1 : #bad ≤ 3 * #s + 3 * #t * (B / Y + 1) := by
    refine (card_union_le _ _).trans (add_le_add ?_ ?_)
    · refine card_biUnion_le.trans ?_
      calc _ ≤ ∑ _i ∈ s, 3 := sum_le_sum fun i hi => count_zero (hs i hi) B
        _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
    · refine card_biUnion_le.trans ?_
      calc _ ≤ ∑ _i ∈ t, 3 * (B / Y + 1) := by
            refine sum_le_sum fun i hi => (count_mod (hp i hi).1 (hp i hi).2.2 B).trans ?_
            have := Nat.div_le_div_left (a := B) (hp i hi).2.1.le hY
            omega
        _ = _ := by rw [sum_const, smul_eq_mul]; ring
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ range B, r ∉ bad := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (show range B ⊆ bad from hcon)
    rw [card_range] at this; omega
  refine ⟨r, mem_range.1 hr, fun i hi h => hr' ?_, fun i hi h => hr' ?_⟩
  · exact mem_union_left _ (mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hr, h⟩⟩)
  · exact mem_union_right _ (mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hr, h⟩⟩)

/-- few big primes divide a number that is not huge -/
theorem few_primes {Y k X : ℕ} (hY : 0 < Y) (h : X < Y ^ (k + 1)) {z : ℤ} (hz : z ≠ 0) (hX : |z| ≤ X) :
    #{p ∈ z.natAbs.primeFactors | Y < p} ≤ k := by
  by_contra hcon
  push Not at hcon
  have h1 : ∏ p ∈ z.natAbs.primeFactors with Y < p, p ∣ z.natAbs :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hz) h1
  have h3 : Y ^ #{p ∈ z.natAbs.primeFactors | Y < p} ≤ ∏ p ∈ z.natAbs.primeFactors with Y < p, p := by
    rw [← prod_const]; exact prod_le_prod' fun p hp => (mem_filter.1 hp).2.le
  have h4 : Y ^ (k + 1) ≤ Y ^ #{p ∈ z.natAbs.primeFactors | Y < p} := Nat.pow_le_pow_right hY hcon
  have h5 : z.natAbs ≤ X := by have := Int.natCast_natAbs z; omega
  omega

end PolyhedraGrid
