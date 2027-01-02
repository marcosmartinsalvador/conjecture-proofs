import conjectures.cone_fixed_point_growth.Paradox
import conjectures.cone_fixed_point_growth.OnlyIf
import conjectures.cone_fixed_point_growth.If

/-! The groups with the fixed-point property for cones are the subexponential groups. -/

namespace ConeFixedPoint

open Filter Topology
open scoped Pointwise

universe u v

theorem subexponential_of_property {G : Type u} [Group G]
    (h : FixedPointPropertyForCones.{u, u} G) : Subexponential G := by
  classical
  by_contra hG
  obtain ⟨T, q, f, c, hq, hf, hf1, h1, hc, hs, hp⟩ := exists_paradox hG
  exact not_property hq hf hf1 h1 hc hs hp h

theorem property_iff (G : Type u) [Group G] :
    FixedPointPropertyForCones.{u, u} G ↔ Subexponential G :=
  ⟨subexponential_of_property, property_of_subexponential⟩

/-- It does not matter in which universe the cones live. -/
theorem property_all_universes {G : Type u} [Group G] (h : FixedPointPropertyForCones.{u, u} G) :
    FixedPointPropertyForCones.{u, v} G :=
  property_of_subexponential (subexponential_of_property h)

theorem Subexponential.prod {G H : Type*} [Group G] [Group H] (hG : Subexponential G)
    (hH : Subexponential H) : Subexponential (G × H) := by
  classical
  intro S hS
  have h := (hG _ (hS.image Prod.fst)).mul (hH _ (hS.image Prod.snd))
  rw [one_mul] at h
  simp only [← Finset.coe_pow, Set.ncard_coe_finset] at h ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => ?_) fun n => ?_
  · refine Real.one_le_rpow ?_ (by positivity)
    exact_mod_cast hS.pow.card_pos
  · show _ ≤ (_ : ℝ) ^ _ * (_ : ℝ) ^ _
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have e1 : (S ^ n).image Prod.fst = (S.image Prod.fst) ^ n :=
      Finset.image_pow (MonoidHom.fst G H) S n
    have e2 : (S ^ n).image Prod.snd = (S.image Prod.snd) ^ n :=
      Finset.image_pow (MonoidHom.snd G H) S n
    rw [← e1, ← e2, ← Nat.cast_mul, ← Finset.card_product]
    exact_mod_cast Finset.card_le_card (Finset.subset_product (s := S ^ n))

end ConeFixedPoint

open ConeFixedPoint in
/-- Problems 43 and 44 of Monod (2017): no group of exponential growth has the fixed-point property
for cones, and the property passes to products. -/
theorem result : Claim :=
  ⟨fun G _ => property_iff G, fun G H _ _ hG hH =>
    (property_iff _).2 (((property_iff G).1 hG).prod ((property_iff H).1 hH))⟩
