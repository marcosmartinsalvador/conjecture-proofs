import conjectures.tilted_r_polynomial_comparison.Interval

/-!
# Assembly: proof of `CoreClaim` under `Lemma3` (PROOF.md §4)

* `pathFamily_rules`: the path formula satisfies GGG's rules (1)-(4) (PROOF.md §4, "`T`
  satisfies (1) to (4)"), from Prop. 8 (`prop8_D`, `prop8_A1`, `prop8_A2`), the length shifts
  (`Lfun_D`, `Lfun_A1`, `Lfun_Avs`, with `qdist_eq`) and `igSum_eq`.
* `rules_unique`: two families satisfying the rules agree (PROOF.md §4, "(1) to (4)
  determine the family"), by `lessA_induction`.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- Two families satisfying GGG's rules (1)-(4) are equal. -/
theorem rules_unique {K : Type} [CommRing K] (t : Kˣ)
    {R R' : Perm n → Perm n → (Fin n → Fin n) → K}
    (hR : GGGRules t R) (hR' : GGGRules t R') : R = R' := by
  have key : ∀ u v a, lessA a u v → R u v a = R' u v a := by
    apply lessA_induction (motive := fun u v a => R u v a = R' u v a)
    · intro u a
      rw [hR.1, hR'.1]
    · intro u v a k h huv _ hv ih
      have hak : a k = a ⟨k.val + 1, h⟩ := hv.1
      rcases des_or_asc hak u with hu | hu
      · rw [(hR.2.2.1 u v a huv k h hv).1 hu, (hR'.2.2.1 u v a huv k h hv).1 hu]
        exact ih _ (lessA_ss huv hu)
      · rw [(hR.2.2.1 u v a huv k h hv).2 hu, (hR'.2.2.1 u v a huv k h hv).2 hu]
        have h1 : R u (mulRefl v (simple k h)) a = R' u (mulRefl v (simple k h)) a :=
          ih _ (lift huv hv hu).2
        have h2 : R (mulRefl u (simple k h)) (mulRefl v (simple k h)) a =
            R' (mulRefl u (simple k h)) (mulRefl v (simple k h)) a := by
          by_cases hss : lessA a (mulRefl u (simple k h)) (mulRefl v (simple k h))
          · exact ih _ hss
          · rw [hR.2.1 _ _ _ hss, hR'.2.1 _ _ _ hss]
        rw [h1, h2]
    · intro u v a huv _ hv _ ih
      rw [hR.2.2.2 u v a huv hv, hR'.2.2.2 u v a huv hv]
      exact ih
  funext u v a
  by_cases huv : lessA a u v
  · exact key u v a huv
  · rw [hR.2.1 u v a huv, hR'.2.1 u v a huv]

/-- The path formula of GGG Conj. 6.23 satisfies GGG's rules (1)-(4). -/
theorem pathFamily_rules (h3 : Lemma3 n) {K : Type} [CommRing K] (t : Kˣ)
    {L : List (PosRoot n)} (hL : IsReflOrd L) : GGGRules t (pathFamily t L) := by
  set z : K := (t : K) - ((t⁻¹ : Kˣ) : K) with hz
  have hts : (t : K) * ((t⁻¹ : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hval : ∀ u v a, lessA a u v →
      pathFamily t L u v a = (t : K) ^ qdist u v * pathSum z L u v (depthVec u v) := by
    intro u v a huv
    simp only [pathFamily, huv, ↓reduceIte, igSum_eq h3 hL t u v, hz]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u a
    have hq : qdist u u = 0 := by
      have e1 := qdist_eq h3 hL u u
      rw [Lfun_self] at e1
      omega
    rw [hval u u a (lessA_refl a u), pathSum_self hL, hq, pow_zero, one_mul]
  · intro u v a huv
    simp only [pathFamily, huv, ↓reduceIte]
  · intro u v a huv k h hv
    constructor
    · intro hu
      have hss := lessA_ss huv hu
      rw [hval _ _ _ huv, hval _ _ _ hss, prop8_D h3 hL huv hv hu]
      have hq : qdist (mulRefl u (simple k h)) (mulRefl v (simple k h)) = qdist u v := by
        have e1 := qdist_eq h3 hL u v
        have e2 := qdist_eq h3 hL (mulRefl u (simple k h)) (mulRefl v (simple k h))
        have e3 := Lfun_D huv hv hu
        omega
      rw [hq]
    · intro hu
      have hl := lift huv hv hu
      have hq1 : qdist u v = qdist u (mulRefl v (simple k h)) + 1 := by
        have e1 := qdist_eq h3 hL u v
        have e2 := qdist_eq h3 hL u (mulRefl v (simple k h))
        have e3 := Lfun_Avs huv hv hu
        omega
      rw [hval _ _ _ huv, hval _ _ _ hl.2]
      by_cases hss : lessA a (mulRefl u (simple k h)) (mulRefl v (simple k h))
      · have hq2 : qdist u (mulRefl v (simple k h)) =
            qdist (mulRefl u (simple k h)) (mulRefl v (simple k h)) + 1 := by
          have e1 := qdist_eq h3 hL u v
          have e2 := qdist_eq h3 hL u (mulRefl v (simple k h))
          have e3 := qdist_eq h3 hL (mulRefl u (simple k h)) (mulRefl v (simple k h))
          have e4 := Lfun_A1 huv hv hu hss
          have e5 := Lfun_Avs huv hv hu
          omega
        rw [hval _ _ _ hss, prop8_A1 h3 hL huv hv hu hss, hq1, hq2]
        set p := qdist (mulRefl u (simple k h)) (mulRefl v (simple k h))
        set P1 := pathSum z L (mulRefl u (simple k h)) (mulRefl v (simple k h))
          (depthVec (mulRefl u (simple k h)) (mulRefl v (simple k h)))
        set P2 := pathSum z L u (mulRefl v (simple k h)) (depthVec u (mulRefl v (simple k h)))
        rw [hz]
        linear_combination (-(P2 * (t : K) ^ (p + 1))) * hts
      · have h0 : pathFamily t L (mulRefl u (simple k h)) (mulRefl v (simple k h)) a = 0 := by
          simp only [pathFamily, hss, ↓reduceIte]
        rw [h0, prop8_A2 h3 hL huv hv hu hss, hq1]
        set m := qdist u (mulRefl v (simple k h))
        set P2 := pathSum z L u (mulRefl v (simple k h)) (depthVec u (mulRefl v (simple k h)))
        rw [hz]
        linear_combination (-(P2 * (t : K) ^ m)) * hts
  · intro u v a huv hv
    rw [hval _ _ _ huv, hval _ _ _ (lessA_flatten huv hv)]

end TiltedCore

open TiltedCore

/-- The core under the hypothesis `Lemma3 n` (the form of `CoreClaim` before `Lemma3` was
proved; `Proof.lean` discharges the hypothesis with `markedInv_holds` and
`lemma3_of_markedInv`). -/
theorem main_of_lemma3 : ∀ n : ℕ, Lemma3 n →
    (∀ u v : Perm n, ∃ a : Fin n → Fin n, lessA a u v) ∧
    ∀ (K : Type) [CommRing K] (t : Kˣ) (L : List (PosRoot n)), IsReflOrd L →
      GGGRules t (pathFamily t L) ∧
      ∀ R : Perm n → Perm n → (Fin n → Fin n) → K, GGGRules t R → R = pathFamily t L := by
  intro n h3
  refine ⟨fun u v => exists_lessA u v, ?_⟩
  intro K _ t L hL
  exact ⟨pathFamily_rules h3 t hL, fun R hR => rules_unique t hR (pathFamily_rules h3 t hL)⟩
