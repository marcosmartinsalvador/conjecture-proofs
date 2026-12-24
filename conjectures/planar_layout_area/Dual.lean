import Mathlib

/-! Euler's formula: a current that is balanced at all nodes comes from numbers on the faces. -/

noncomputable section

namespace PlanarLayout

open Classical Module

variable {D : Type*} [Fintype D]

/-- number of orbits -/
def orb (H : Subgroup (Equiv.Perm D)) : ℕ := Nat.card (MulAction.orbitRel.Quotient H D)

omit [Fintype D] in
/-- functions that `σ` and `α` do not change are constant on the orbits of both -/
theorem inv_closure {σ α : Equiv.Perm D} {u : D → ℚ} (h1 : ∀ d, u (σ d) = u d) (h2 : ∀ d, u (α d) = u d) {τ : Equiv.Perm D} (hτ : τ ∈ Subgroup.closure {σ, α}) (d : D) : u (τ d) = u d := by
  revert d
  induction hτ using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl <;> assumption
  | one => intro d; rfl
  | mul x y _ _ hx hy => intro d; rw [Equiv.Perm.mul_apply, hx, hy]
  | inv x _ hx => intro d; have := hx (x⁻¹ d); rw [show x (x⁻¹ d) = d from x.apply_symm_apply d] at this; exact this.symm

/-- the common invariant functions -/
def WC (σ α : Equiv.Perm D) : Submodule ℚ (D → ℚ) where
  carrier := {u | (∀ d, u (σ d) = u d) ∧ ∀ d, u (α d) = u d}
  add_mem' h h' := ⟨fun d => by simp only [Pi.add_apply, h.1, h'.1], fun d => by simp only [Pi.add_apply, h.2, h'.2]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' t u h := ⟨fun d => by simp only [Pi.smul_apply, h.1], fun d => by simp only [Pi.smul_apply, h.2]⟩

theorem WC_le (σ α : Equiv.Perm D) : finrank ℚ (WC σ α) ≤ orb (Subgroup.closure {σ, α}) := by
  let H := Subgroup.closure {σ, α}
  letI : Fintype (MulAction.orbitRel.Quotient H D) := Fintype.ofFinite _
  let f : (MulAction.orbitRel.Quotient H D → ℚ) →ₗ[ℚ] (D → ℚ) := LinearMap.funLeft ℚ ℚ (Quotient.mk (MulAction.orbitRel H D))
  have h1 : WC σ α ≤ LinearMap.range f := by
    intro u hu
    refine ⟨Quotient.lift u fun a b hab => ?_, rfl⟩
    obtain ⟨g, hg⟩ := hab
    rw [← hg]
    exact inv_closure hu.1 hu.2 g.2 b
  refine (Submodule.finrank_mono h1).trans ((LinearMap.finrank_range_le f).trans (le_of_eq ?_))
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]; rfl

/-- an orbit function -/
def om (H : Subgroup (Equiv.Perm D)) (d : D) : MulAction.orbitRel.Quotient H D := Quotient.mk (MulAction.orbitRel H D) d

omit [Fintype D] in
theorem om_z (σ : Equiv.Perm D) (d : D) : om (Subgroup.zpowers σ) (σ d) = om (Subgroup.zpowers σ) d := Quotient.sound ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩

/-- **Balanced currents come from the faces.** -/
theorem dual_ex {σ α : Equiv.Perm D} (hα : ∀ d, α (α d) = d) (euler : orb (Subgroup.zpowers σ) + orb (Subgroup.zpowers α) + orb (Subgroup.zpowers (σ * α)) = Fintype.card D + 2 * orb (Subgroup.closure {σ, α}))
    {B Γ : D → ℚ} (h : ∀ d, B d - B (σ⁻¹ d) + (Γ d - Γ (α d)) = 0) :
    ∃ f g q : D → ℚ, (∀ d, f (σ d) = f d) ∧ (∀ d, g (α d) = g d) ∧ (∀ d, q (σ d) = q (α d)) ∧ (∀ d, B d = q (α d) - f d) ∧ ∀ d, Γ d = g d - q (α d) := by
  let H1 := Subgroup.zpowers σ
  let H2 := Subgroup.zpowers α
  let H3 := Subgroup.zpowers (σ * α)
  letI : Fintype (MulAction.orbitRel.Quotient H1 D) := Fintype.ofFinite _
  letI : Fintype (MulAction.orbitRel.Quotient H2 D) := Fintype.ofFinite _
  letI : Fintype (MulAction.orbitRel.Quotient H3 D) := Fintype.ofFinite _
  let Φ : ((MulAction.orbitRel.Quotient H1 D → ℚ) × (MulAction.orbitRel.Quotient H2 D → ℚ) × (MulAction.orbitRel.Quotient H3 D → ℚ)) →ₗ[ℚ] (D → ℚ) × (D → ℚ) :=
    { toFun := fun a => (fun d => a.2.2 (om H3 (α d)) - a.1 (om H1 d), fun d => a.2.1 (om H2 d) - a.2.2 (om H3 (α d)))
      map_add' := fun a b => by ext d <;> simp <;> ring
      map_smul' := fun t a => by ext d <;> simp <;> ring }
  let Ψ : (D → ℚ) × (D → ℚ) →ₗ[ℚ] (D → ℚ) :=
    { toFun := fun a d => a.1 d - a.1 (σ⁻¹ d) + (a.2 d - a.2 (α d))
      map_add' := fun a b => by ext d; simp; ring
      map_smul' := fun t a => by ext d; simp; ring }
  have q3 : ∀ d, om H3 (σ d) = om H3 (α d) := fun d => by
    have := om_z (σ * α) (α d)
    rw [Equiv.Perm.mul_apply, hα] at this; exact this
  have le : LinearMap.range Φ ≤ LinearMap.ker Ψ := by
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    funext d
    change (a.2.2 (om H3 (α d)) - a.1 (om H1 d)) - (a.2.2 (om H3 (α (σ⁻¹ d))) - a.1 (om H1 (σ⁻¹ d))) + ((a.2.1 (om H2 d) - a.2.2 (om H3 (α d))) - (a.2.1 (om H2 (α d)) - a.2.2 (om H3 (α (α d))))) = 0
    have e1 := q3 (σ⁻¹ d)
    have e2 := om_z σ (σ⁻¹ d)
    rw [show σ (σ⁻¹ d) = d from σ.apply_symm_apply d] at e1 e2
    have e3 := om_z α d
    rw [← e1, hα, ← e2, e3]; ring
  -- the kernel of `Φ`
  have k1 : finrank ℚ (LinearMap.ker Φ) ≤ finrank ℚ (WC σ α) := by
    let ι : ((MulAction.orbitRel.Quotient H1 D → ℚ) × (MulAction.orbitRel.Quotient H2 D → ℚ) × (MulAction.orbitRel.Quotient H3 D → ℚ)) →ₗ[ℚ] (D → ℚ) :=
      { toFun := fun a d => a.1 (om H1 d)
        map_add' := fun a b => rfl
        map_smul' := fun t a => rfl }
    have hk : ∀ a ∈ LinearMap.ker Φ, (∀ d, a.2.2 (om H3 (α d)) = a.1 (om H1 d)) ∧ ∀ d, a.2.1 (om H2 d) = a.1 (om H1 d) := by
      intro a ha
      have h0 : Φ a = 0 := LinearMap.mem_ker.1 ha
      have h1 : ∀ d, a.2.2 (om H3 (α d)) - a.1 (om H1 d) = 0 := fun d => congrFun (congrArg Prod.fst h0) d
      have h2 : ∀ d, a.2.1 (om H2 d) - a.2.2 (om H3 (α d)) = 0 := fun d => congrFun (congrArg Prod.snd h0) d
      exact ⟨fun d => by linarith [h1 d], fun d => by linarith [h1 d, h2 d]⟩
    refine LinearMap.finrank_le_finrank_of_injective (f := (ι.domRestrict (LinearMap.ker Φ)).codRestrict (WC σ α) fun a => ?_) ?_
    · obtain ⟨h1, h2⟩ := hk a.1 a.2
      refine ⟨fun d => ?_, fun d => ?_⟩
      · change a.1.1 (om H1 (σ d)) = a.1.1 (om H1 d); rw [om_z σ]
      · change a.1.1 (om H1 (α d)) = a.1.1 (om H1 d); rw [← h2, ← h2, om_z α]
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      obtain ⟨h1, h2⟩ := hk a.1 a.2
      have h3 : ∀ d, a.1.1 (om H1 d) = 0 := fun d => congrFun (congrArg Subtype.val ha) d
      apply Subtype.ext
      refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
      · obtain ⟨d, rfl⟩ := Quotient.exists_rep x; exact h3 d
      · obtain ⟨d, rfl⟩ := Quotient.exists_rep x; exact (h2 d).trans (h3 d)
      · obtain ⟨d, rfl⟩ := Quotient.exists_rep x
        have := (h1 (α d)).trans (h3 _)
        rw [hα] at this; exact this
  -- the range of `Ψ`
  have k2 : finrank ℚ (LinearMap.range Ψ).dualAnnihilator ≤ finrank ℚ (WC σ α) := by
    let ι : Dual ℚ (D → ℚ) →ₗ[ℚ] (D → ℚ) :=
      { toFun := fun φ d => φ (Pi.single d 1)
        map_add' := fun a b => rfl
        map_smul' := fun t a => rfl }
    have hsum : ∀ (φ : Dual ℚ (D → ℚ)) (b : D → ℚ), φ b = ∑ x, ι φ x * b x := by
      intro φ b
      conv_lhs => rw [← Finset.univ_sum_single b, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : (Pi.single x (b x) : D → ℚ) = b x • Pi.single x 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]; rfl
    refine LinearMap.finrank_le_finrank_of_injective (f := (ι.domRestrict (LinearMap.range Ψ).dualAnnihilator).codRestrict (WC σ α) fun φ => ?_) ?_
    · have h1 : ∀ a, φ.1 (Ψ a) = 0 := fun a => (Submodule.mem_dualAnnihilator _).1 φ.2 _ ⟨a, rfl⟩
      refine ⟨fun d => ?_, fun d => ?_⟩
      · have := h1 (Pi.single d 1, 0)
        rw [hsum] at this
        have e : ∀ x, ι φ.1 x * Ψ (Pi.single d 1, 0) x = (if x = d then ι φ.1 x else 0) - (if x = σ d then ι φ.1 x else 0) := by
          intro x
          change ι φ.1 x * ((Pi.single d (1 : ℚ) : D → ℚ) x - (Pi.single d (1 : ℚ) : D → ℚ) (σ⁻¹ x) + ((0 : D → ℚ) x - (0 : D → ℚ) (α x))) = _
          have e1 : σ⁻¹ x = d ↔ x = σ d := by rw [Equiv.Perm.inv_eq_iff_eq]
          simp only [Pi.single_apply, e1, Pi.zero_apply]
          split_ifs <;> ring
        simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
        change ι φ.1 (σ d) = ι φ.1 d
        linarith
      · have := h1 (0, Pi.single d 1)
        rw [hsum] at this
        have e : ∀ x, ι φ.1 x * Ψ (0, Pi.single d 1) x = (if x = d then ι φ.1 x else 0) - (if x = α d then ι φ.1 x else 0) := by
          intro x
          change ι φ.1 x * ((0 : D → ℚ) x - (0 : D → ℚ) (σ⁻¹ x) + ((Pi.single d (1 : ℚ) : D → ℚ) x - (Pi.single d (1 : ℚ) : D → ℚ) (α x))) = _
          have e1 : α x = d ↔ x = α d := ⟨fun h => by rw [← h, hα], fun h => by rw [h, hα]⟩
          simp only [Pi.single_apply, e1, Pi.zero_apply]
          split_ifs <;> ring
        simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
        change ι φ.1 (α d) = ι φ.1 d
        linarith
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro φ hφ
      have h3 : ∀ d, ι φ.1 d = 0 := fun d => congrFun (congrArg Subtype.val hφ) d
      apply Subtype.ext
      refine LinearMap.ext fun b => ?_
      rw [hsum]; simp [h3]
  have d1 : finrank ℚ (LinearMap.range Φ) + finrank ℚ (LinearMap.ker Φ) = orb H1 + (orb H2 + orb H3) := by
    rw [LinearMap.finrank_range_add_finrank_ker Φ]
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, orb]
  have d2 := LinearMap.finrank_range_add_finrank_ker Ψ
  have d3 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range Ψ)
  have d4 := WC_le σ α
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at d2 d3
  rw [← Nat.card_eq_fintype_card] at euler
  change orb H1 + orb H2 + orb H3 = _ at euler
  have d5 := Submodule.finrank_mono le
  have eq : LinearMap.range Φ = LinearMap.ker Ψ := Submodule.eq_of_le_of_finrank_le le (by omega)
  have mem : (B, Γ) ∈ LinearMap.ker Ψ := by rw [LinearMap.mem_ker]; exact funext h
  rw [← eq] at mem
  obtain ⟨a, ha⟩ := mem
  refine ⟨fun d => a.1 (om H1 d), fun d => a.2.1 (om H2 d), fun d => a.2.2 (om H3 d), fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_⟩
  · change a.1 (om H1 (σ d)) = _; rw [om_z σ]
  · change a.2.1 (om H2 (α d)) = _; rw [om_z α]
  · change a.2.2 (om H3 (σ d)) = _; rw [q3]
  · exact (congrFun (congrArg Prod.fst ha) d).symm
  · exact (congrFun (congrArg Prod.snd ha) d).symm

end PlanarLayout
