import conjectures.tilted_r_polynomial_comparison.Recurrence
import conjectures.tilted_r_polynomial_comparison.Induct
import conjectures.tilted_r_polynomial_comparison.Exist

/-!
# A minimal-weight increasing path of length `ℓ(u,v)` exists

`P(u, v)` has a term `z^{Lfun u v}` (in fact its leading coefficient is `1`; only `≥ 1` is
needed). This is what gives a shortest path of the quantum Bruhat graph of length `Lfun u v`
(`Interval.lean`), so that `qdist = Lfun`; the proof does not use Postnikov's lemma (C1).

Proof: choose `a` with `u ≲_a v` (`exists_lessA`) and apply `lessA_induction` with the motive
"some `S` has `walk L S u = (v, d(u,v))` and `|S| = Lfun u v`" (it does not depend on `a`):
* `u = v`: `S = ∅` (`walk_empty`, `depthVec_self`, `Lfun_self`);
* `k ∈ Des_a(v)`: work in `ℤ[X]` with `z = X` and read coefficients with `coeff_pathSum`
  (all coefficients are counts, so `≥ 0`). If `k ∈ Des_a(u)`: `prop8_D`, `Lfun_D`, and the
  induction hypothesis for `(us, vs)` (`lessA_ss`). If `k ∈ Asc_a(u)`: the induction hypothesis
  for `(u, vs)` (`lift`) gives a coefficient `≥ 1` at `X^{Lfun u vs}` of `P(u, vs)`, hence at
  `X^{Lfun u v}` of `P(u, v)` by `prop8_A1`/`prop8_A2` and `Lfun_Avs`;
* `Des_a(v) = ∅`: the motive does not depend on `a`.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- A positive count means a label set exists. -/
theorem incCount_pos_iff_tc (L : List (PosRoot n)) (x y : Perm n) (lam : Fin n → ℤ) (m : ℕ) :
    0 < incCount L x y lam m ↔
      ∃ S : Finset (PosRoot n), walk L S x = (y, lam) ∧ S.card = m := by
  unfold incCount
  rw [Finset.card_pos, Finset.filter_nonempty_iff]
  simp

/-- At `z = X`, a positive coefficient of `X^m` gives a label set with `m` elements. -/
theorem exists_of_coeff_pos_tc {L : List (PosRoot n)} (hL : IsReflOrd L) {x y : Perm n}
    {lam : Fin n → ℤ} {m : ℕ}
    (hc : 0 < (pathSum (Polynomial.X : Polynomial ℤ) L x y lam).coeff m) :
    ∃ S : Finset (PosRoot n), walk L S x = (y, lam) ∧ S.card = m := by
  rw [coeff_pathSum hL] at hc
  exact (incCount_pos_iff_tc L x y lam m).1 (by exact_mod_cast hc)

/-- Conversely, a label set with `m` elements makes the coefficient of `X^m` positive. -/
theorem coeff_pos_of_exists_tc {L : List (PosRoot n)} (hL : IsReflOrd L) {x y : Perm n}
    {lam : Fin n → ℤ} {m : ℕ}
    (hS : ∃ S : Finset (PosRoot n), walk L S x = (y, lam) ∧ S.card = m) :
    0 < (pathSum (Polynomial.X : Polynomial ℤ) L x y lam).coeff m := by
  rw [coeff_pathSum hL]
  exact_mod_cast (incCount_pos_iff_tc L x y lam m).2 hS

/-- All coefficients at `z = X` are counts, hence `≥ 0`. -/
theorem coeff_pathSum_nonneg_tc {L : List (PosRoot n)} (hL : IsReflOrd L) (x y : Perm n)
    (lam : Fin n → ℤ) (m : ℕ) :
    0 ≤ (pathSum (Polynomial.X : Polynomial ℤ) L x y lam).coeff m := by
  rw [coeff_pathSum hL]
  exact Int.natCast_nonneg _

/-- For every `u, v` there is an `L`-increasing path from `u` to `v` of weight `d(u,v)` with
`Lfun u v` edges. -/
theorem exists_minWalk (h3 : Lemma3 n) {L : List (PosRoot n)} (hL : IsReflOrd L)
    (u v : Perm n) :
    ∃ S : Finset (PosRoot n), walk L S u = (v, depthVec u v) ∧ (S.card : ℤ) = Lfun u v := by
  obtain ⟨a, ha⟩ := exists_lessA u v
  refine lessA_induction (motive := fun u v _ => ∃ S : Finset (PosRoot n),
      walk L S u = (v, depthVec u v) ∧ (S.card : ℤ) = Lfun u v) ?_ ?_ ?_ u v a ha
  · intro u _
    refine ⟨∅, ?_, ?_⟩
    · rw [walk_empty, depthVec_self]
    · rw [Lfun_self]
      simp
  · intro u v a k h huv _ hv ih
    rcases des_or_asc hv.1 u with hu | hu
    · -- `k ∈ Des_a(u)`: `P(u, v) = P(us, vs)` and `ℓ(us, vs) = ℓ(u, v)`.
      obtain ⟨S', hS', hc'⟩ := ih _ (lessA_ss huv hu)
      have hpos := coeff_pos_of_exists_tc hL ⟨S', hS', rfl⟩
      rw [← prop8_D h3 hL huv hv hu (Polynomial.X : Polynomial ℤ)] at hpos
      obtain ⟨S, hS, hc⟩ := exists_of_coeff_pos_tc hL hpos
      refine ⟨S, hS, ?_⟩
      rw [hc, hc', Lfun_D huv hv hu]
    · -- `k ∈ Asc_a(u)`: the coefficient of `X^{ℓ(u, vs)}` in `P(u, vs)` moves to
      -- `X^{ℓ(u, vs) + 1}` in `P(u, v)`.
      obtain ⟨S', hS', hc'⟩ := ih u (lift huv hv hu).2
      have hpos := coeff_pos_of_exists_tc hL ⟨S', hS', rfl⟩
      have hpos' : 0 < (pathSum (Polynomial.X : Polynomial ℤ) L u v
          (depthVec u v)).coeff (S'.card + 1) := by
        by_cases hss : lessA a (mulRefl u (simple k h)) (mulRefl v (simple k h))
        · rw [prop8_A1 h3 hL huv hv hu hss, Polynomial.coeff_add, Polynomial.coeff_X_mul]
          have := coeff_pathSum_nonneg_tc hL (mulRefl u (simple k h)) (mulRefl v (simple k h))
            (depthVec (mulRefl u (simple k h)) (mulRefl v (simple k h))) (S'.card + 1)
          omega
        · rw [prop8_A2 h3 hL huv hv hu hss, Polynomial.coeff_X_mul]
          exact hpos
      obtain ⟨S, hS, hc⟩ := exists_of_coeff_pos_tc hL hpos'
      refine ⟨S, hS, ?_⟩
      have hm := Lfun_Avs huv hv hu
      rw [hc]
      push_cast
      omega
  · intro u v a _ _ _ _ hm
    exact hm

end TiltedCore
