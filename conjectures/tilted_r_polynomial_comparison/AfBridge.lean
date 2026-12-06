import conjectures.tilted_r_polynomial_comparison.OaiRight
import conjectures.tilted_r_polynomial_comparison.AfLen2
import conjectures.tilted_r_polynomial_comparison.Statement

/-!
# Bridge: the ported Coxeter library for `affCox n hn` in plain terms (Theorem B job)

For `cs := affCox n hn` (`2 ≤ n`) on the subgroup `affPerm n` of `Equiv.Perm ℤ`:

* `affCox_isReflection_iff`: reflections of `cs` are the `IsAffRefl` elements;
* `rightBruhatStep_affCox_iff`, `rightBruhatLE_affCox_iff`, `bruhatLE_affCox_iff`: the library's
  Bruhat orders are `affBruhatStep` / `affBruhat`; `IsAff.of_affBruhat`: an `affBruhat` chain
  starting at an affine element stays affine;
* `hyRulesCox_of_hyRules`, `hyRules_eq_rightR`: a family satisfying `HYRules n` restricts to one
  satisfying `HYRulesCox cs`, hence equals `rightR cs` on affine pairs;
* `theoremBExists`: `TheoremBExists` (all `n`, including `n = 0, 1`).

Dyer's formula in plain terms is in `AfBridge2.lean`.
-/

namespace TiltedCore

open OAI.KLInvariance

variable {n : ℕ}

/-! ## Simple reflections indexed by `ℤ` -/

/-- the residue of `i` as an index of the Coxeter system's simple reflections -/
theorem affCox_simple_affRes (hn : 2 ≤ n) (i : ℤ) :
    (((affCox n hn).simple (affRes n (by omega) i) : affPerm n) : Equiv.Perm ℤ) =
      affSimple n i := by
  rw [affCox_simple]
  apply affSimple_congr
  rw [affRes_val, Int.emod_emod_of_dvd _ (dvd_refl _)]

theorem affCox_simple_coe (hn : 2 ≤ n) (i : Fin n) :
    (((affCox n hn).simple i : affPerm n) : Equiv.Perm ℤ) = affSimple n ((i : ℕ) : ℤ) := by
  rw [affCox_simple]

/-! ## 1. Reflections -/

theorem affCox_isReflection_iff (hn : 2 ≤ n) (w : affPerm n) :
    (affCox n hn).IsReflection w ↔ IsAffRefl n (w : Equiv.Perm ℤ) := by
  constructor
  · rintro ⟨g, i, rfl⟩
    refine ⟨g, g.2, ((i : ℕ) : ℤ), ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, affCox_simple_coe, Subgroup.coe_inv]
  · rintro ⟨g, hg, i, h⟩
    refine ⟨⟨g, hg⟩, affRes n (by omega) i, Subtype.ext ?_⟩
    rw [h, Subgroup.coe_mul, Subgroup.coe_mul, affCox_simple_affRes, Subgroup.coe_inv]

/-! ## 2. Bruhat order -/

theorem rightBruhatStep_affCox_iff (hn : 2 ≤ n) (x y : affPerm n) :
    RightBruhatStep (affCox n hn) x y ↔ affBruhatStep n x y := by
  constructor
  · rintro ⟨t, ht, rfl, hl⟩
    refine ⟨t, (affCox_isReflection_iff hn t).1 ht, by rw [Subgroup.coe_mul], ?_⟩
    rwa [affCox_length, affCox_length] at hl
  · rintro ⟨t, ht, hv, hl⟩
    refine ⟨⟨t, ht.isAff⟩, (affCox_isReflection_iff hn _).2 ht, Subtype.ext hv, ?_⟩
    rwa [affCox_length, affCox_length]

/-- a step from an affine element ends at an affine element -/
theorem IsAff.of_affBruhatStep {u v : Equiv.Perm ℤ} (hu : IsAff n u) (h : affBruhatStep n u v) :
    IsAff n v := by
  obtain ⟨t, ht, rfl, -⟩ := h
  exact hu.mul ht.isAff

/-- along an `affBruhat` chain starting at an affine element every element is affine -/
theorem IsAff.of_affBruhat {u v : Equiv.Perm ℤ} (hu : IsAff n u) (h : affBruhat n u v) :
    IsAff n v := by
  induction h with
  | refl => exact hu
  | tail _ hs ih => exact ih.of_affBruhatStep hs

theorem rightBruhatLE_affCox_iff (hn : 2 ≤ n) (x y : affPerm n) :
    RightBruhatLE (affCox n hn) x y ↔ affBruhat n x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((rightBruhatStep_affCox_iff hn _ _).1 hs)
  · intro h
    obtain ⟨y, hy⟩ := y
    change affBruhat n x y at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hxb hbc ih =>
      have hb : IsAff n b := x.2.of_affBruhat hxb
      exact (ih hb).tail ((rightBruhatStep_affCox_iff hn ⟨b, hb⟩ ⟨c, hy⟩).2 hbc)

theorem bruhatLE_affCox_iff (hn : 2 ≤ n) (x y : affPerm n) :
    BruhatLE (affCox n hn) x y ↔ affBruhat n x y := by
  rw [bruhatLE_iff_right, rightBruhatLE_affCox_iff]

/-- the same three statements for affine permutations given with proofs -/
theorem rightBruhatStep_affCox_iff' (hn : 2 ≤ n) {u v : Equiv.Perm ℤ} (hu : IsAff n u)
    (hv : IsAff n v) :
    RightBruhatStep (affCox n hn) (⟨u, hu⟩ : affPerm n) ⟨v, hv⟩ ↔ affBruhatStep n u v :=
  rightBruhatStep_affCox_iff hn _ _

theorem rightBruhatLE_affCox_iff' (hn : 2 ≤ n) {u v : Equiv.Perm ℤ} (hu : IsAff n u)
    (hv : IsAff n v) :
    RightBruhatLE (affCox n hn) (⟨u, hu⟩ : affPerm n) ⟨v, hv⟩ ↔ affBruhat n u v :=
  rightBruhatLE_affCox_iff hn _ _

theorem bruhatLE_affCox_iff' (hn : 2 ≤ n) {u v : Equiv.Perm ℤ} (hu : IsAff n u)
    (hv : IsAff n v) :
    BruhatLE (affCox n hn) (⟨u, hu⟩ : affPerm n) ⟨v, hv⟩ ↔ affBruhat n u v :=
  bruhatLE_affCox_iff hn _ _

/-! ## 3. Rules -/

/-- `HYRules n R` restricted to `affPerm n` is `HYRulesCox (affCox n hn)` -/
theorem hyRulesCox_of_hyRules (hn : 2 ≤ n) {R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ}
    (hR : HYRules n R) :
    HYRulesCox (affCox n hn) (fun u v : affPerm n => R u v) := by
  obtain ⟨h0, h1, h2⟩ := hR
  refine ⟨fun u v h => ?_, fun u => h1 u u.2, fun u v i hi => ?_⟩
  · exact h0 u v u.2 v.2 (fun h' => h ((rightBruhatLE_affCox_iff hn u v).2 h'))
  · simp only [affCox_length, Subgroup.coe_mul, affCox_simple_coe] at hi ⊢
    exact h2 u v _ u.2 v.2 hi

/-- any family satisfying He-Yu's rules is `rightR (affCox n hn)` on affine pairs -/
theorem hyRules_eq_rightR (hn : 2 ≤ n) {R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ}
    (hR : HYRules n R) {u v : Equiv.Perm ℤ} (hu : IsAff n u) (hv : IsAff n v) :
    R u v = rightR (affCox n hn) ⟨u, hu⟩ ⟨v, hv⟩ := by
  have := congrFun (congrFun (hyRules_unique (affCox n hn) (hyRulesCox_of_hyRules hn hR))
    ⟨u, hu⟩) ⟨v, hv⟩
  exact this

/-! ## 4. Existence -/

/-- `rightR (affCox n hn)` extended by `0` to non-affine pairs -/
noncomputable def affRExt (n : ℕ) (hn : 2 ≤ n) (u v : Equiv.Perm ℤ) : Polynomial ℤ :=
  open Classical in
  if h : IsAff n u ∧ IsAff n v then rightR (affCox n hn) ⟨u, h.1⟩ ⟨v, h.2⟩ else 0

theorem affRExt_apply (hn : 2 ≤ n) {u v : Equiv.Perm ℤ} (hu : IsAff n u) (hv : IsAff n v) :
    affRExt n hn u v = rightR (affCox n hn) ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold affRExt
  rw [dite_eq_left_of_eq_true (eq_true ⟨hu, hv⟩)]

theorem hyRules_affRExt (hn : 2 ≤ n) : HYRules n (affRExt n hn) := by
  obtain ⟨h0, h1, h2⟩ := rightR_hyRules (affCox n hn)
  refine ⟨fun u v hu hv h => ?_, fun u hu => ?_, fun u v i hu hv hi => ?_⟩
  · rw [affRExt_apply hn hu hv]
    exact h0 _ _ (fun h' => h ((rightBruhatLE_affCox_iff' hn hu hv).1 h'))
  · rw [affRExt_apply hn hu hu]; exact h1 _
  · set j := affRes n (by omega) i
    have hs : affSimple n i = (((affCox n hn).simple j : affPerm n) : Equiv.Perm ℤ) :=
      (affCox_simple_affRes hn i).symm
    have hus : IsAff n (u * affSimple n i) := hu.mul (isAff_affSimple n i)
    have hvs : IsAff n (v * affSimple n i) := hv.mul (isAff_affSimple n i)
    have eu : (⟨u * affSimple n i, hus⟩ : affPerm n) = ⟨u, hu⟩ * (affCox n hn).simple j :=
      Subtype.ext (by rw [Subgroup.coe_mul, ← hs])
    have ev : (⟨v * affSimple n i, hvs⟩ : affPerm n) = ⟨v, hv⟩ * (affCox n hn).simple j :=
      Subtype.ext (by rw [Subgroup.coe_mul, ← hs])
    have lu : affLen n (u * affSimple n i) = (affCox n hn).length (⟨u, hu⟩ * (affCox n hn).simple j) := by
      rw [← eu, affCox_length]
    have lv : affLen n (v * affSimple n i) = (affCox n hn).length (⟨v, hv⟩ * (affCox n hn).simple j) := by
      rw [← ev, affCox_length]
    have lu0 : affLen n u = (affCox n hn).length ⟨u, hu⟩ := (affCox_length n hn ⟨u, hu⟩).symm
    have lv0 : affLen n v = (affCox n hn).length ⟨v, hv⟩ := (affCox_length n hn ⟨v, hv⟩).symm
    rw [lv, lv0] at hi
    rw [affRExt_apply hn hu hv, affRExt_apply hn hus hvs, affRExt_apply hn hu hvs, eu, ev, lu, lu0]
    exact h2 _ _ j hi

open Classical in
theorem hyRules_small (hn : n < 2) :
    HYRules n (fun u v => if u = v then (1 : Polynomial ℤ) else 0) := by
  refine ⟨fun u v _ _ h => ?_, fun u _ => by simp, fun u v i _ _ hi => ?_⟩
  · have hne : u ≠ v := by
      rintro rfl; exact h Relation.ReflTransGen.refl
    simp only [hne, ite_false]
  · rw [affSimple_of_lt hn, mul_one] at hi
    exact absurd hi (lt_irrefl _)

/-- He-Yu's rules are satisfiable for every `n` -/
theorem theoremBExists : TheoremBExists := by
  intro n
  by_cases hn : 2 ≤ n
  · exact ⟨affRExt n hn, hyRules_affRExt hn⟩
  · exact ⟨_, hyRules_small (by omega)⟩

end TiltedCore
