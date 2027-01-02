import conjectures.cone_fixed_point_growth.Proof
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Int.Interval

/-! Two checks of the definitions: the integers have the fixed-point property for cones, and the free
group on two generators does not. -/

namespace ConeFixedPoint

open Filter Topology
open scoped Pointwise

theorem subexponential_int : Subexponential (Multiplicative ℤ) := by
  classical
  intro S hS
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ S, |x.toAdd| ≤ M :=
    ⟨S.sup fun x => x.toAdd.natAbs, fun x hx => by
      have := Finset.le_sup (f := fun x : Multiplicative ℤ => x.toAdd.natAbs) hx
      rw [Int.abs_eq_natAbs]; exact_mod_cast this⟩
  have h1 : ∀ n : ℕ, ∀ x ∈ S ^ n, |x.toAdd| ≤ n * M := by
    intro n
    induction n with
    | zero => intro x hx; simp at hx; simp [hx]
    | succ n ih =>
      intro x hx
      rw [pow_succ, Finset.mem_mul] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      rw [toAdd_mul]
      have := abs_add_le y.toAdd z.toAdd
      have := ih y hy
      have := hM z hz
      push_cast; linarith
  have h2 : ∀ n : ℕ, 1 ≤ n → ((S ^ n).card : ℝ) ≤ (2 * M + 1) * n := by
    intro n hn
    have h3 : (S ^ n).card ≤ (Finset.Icc (-(n * M : ℤ)) (n * M)).card := by
      refine Finset.card_le_card_of_injOn (fun x => x.toAdd) (fun x hx => ?_)
        (Multiplicative.toAdd.injective.injOn)
      exact Finset.mem_coe.2 (Finset.mem_Icc.2 (abs_le.1 (h1 n x hx)))
    rw [Int.card_Icc] at h3
    have h4 : ((n * M + 1 - -(n * M) : ℤ).toNat : ℤ) = 2 * (n * M) + 1 := by
      have : (0 : ℤ) ≤ n * M := by positivity
      rw [Int.toNat_of_nonneg (by linarith)]; ring
    have h5 : ((S ^ n).card : ℤ) ≤ 2 * (n * M) + 1 := by rw [← h4]; exact_mod_cast h3
    have h6 : ((S ^ n).card : ℝ) ≤ 2 * (n * M) + 1 := by exact_mod_cast h5
    have h7 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h3 : Tendsto (fun n : ℕ => (2 * M + 1 : ℝ) ^ (1 / (n : ℝ)) * (n : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 1) := by
    have a1 := Filter.Tendsto.rpow (tendsto_const_nhds (x := (2 * M + 1 : ℝ)))
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl (by positivity))
    have a2 := tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using a1.mul a2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun n => ?_) ((eventually_ge_atTop 1).mono fun n hn => ?_)
  · rw [← Finset.coe_pow, Set.ncard_coe_finset]
    exact Real.one_le_rpow (by exact_mod_cast hS.pow.card_pos) (by positivity)
  · rw [← Finset.coe_pow, Set.ncard_coe_finset, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (h2 n hn) (by positivity)

/-- The positive word of a list of letters. -/
def posWord (l : List Bool) : FreeGroup Bool := FreeGroup.mk (l.map fun b => (b, true))

theorem reduce_pos : ∀ l : List Bool,
    FreeGroup.reduce (l.map fun b => (b, true)) = l.map fun b => (b, true)
  | [] => rfl
  | b :: l => by
    rw [List.map_cons, FreeGroup.reduce.cons, reduce_pos l]
    cases l <;> simp

theorem posWord_injective : Function.Injective posWord := by
  intro l l' h
  have h1 := congrArg FreeGroup.toWord h
  simp only [posWord, FreeGroup.toWord_mk, reduce_pos] at h1
  exact List.map_injective_iff.2 (fun a b h => congrArg Prod.fst h) h1

theorem not_subexponential_freeGroup : ¬ Subexponential (FreeGroup Bool) := by
  classical
  intro h
  let S : Finset (FreeGroup Bool) := Finset.univ.image FreeGroup.of
  have h1 : ∀ n, ∀ l : List Bool, l.length = n → posWord l ∈ S ^ n := by
    intro n
    induction n with
    | zero => intro l hl; rw [List.length_eq_zero_iff.1 hl]; simp [posWord, FreeGroup.one_eq_mk]
    | succ n ih =>
      intro l hl
      obtain ⟨b, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      rw [pow_succ', Finset.mem_mul]
      refine ⟨FreeGroup.of b, Finset.mem_image_of_mem _ (Finset.mem_univ b), posWord l, ih l (by simpa using hl), ?_⟩
      simp [posWord, FreeGroup.of]
  have h2 : ∀ n, 2 ^ n ≤ (S ^ n).card := by
    intro n
    have : (Finset.univ : Finset (List.Vector Bool n)).card = 2 ^ n := by simp
    rw [← this]
    exact Finset.card_le_card_of_injOn (fun v => posWord v.1) (fun v _ => h1 n v.1 v.2)
      fun a _ b _ h => Subtype.ext (posWord_injective h)
  have h3 := h S (by simp [S])
  have h4 : (2 : ℝ) ≤ 1 := by
    refine ge_of_tendsto h3 ((eventually_ge_atTop 1).mono fun n hn => ?_)
    rw [← Finset.coe_pow, Set.ncard_coe_finset]
    calc (2 : ℝ) = ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) (by omega)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2 n) (by positivity)
  norm_num at h4

theorem int_has_property : FixedPointPropertyForCones.{0, 0} (Multiplicative ℤ) :=
  (property_iff _).2 subexponential_int

theorem freeGroup_lacks_property : ¬ FixedPointPropertyForCones.{0, 0} (FreeGroup Bool) :=
  fun h => not_subexponential_freeGroup ((property_iff _).1 h)

end ConeFixedPoint
