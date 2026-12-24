import conjectures.evasiveness_general_bound.Chain
import conjectures.evasiveness_general_bound.OliverAb

/-!
The base case (Rivest and Vuillemin 1976, Kahn, Saks and Sturtevant 1984): on a prime number `q`
of vertices every nontrivial increasing invariant property needs all `q(q-1)/2` questions.
From `OliverAb` with the affine maps `x ↦ a x + b` of `ZMod q`: the translations are a normal
subgroup, commutative and of exponent `q`, the quotient is cyclic, and the group is transitive on pairs, so the sum
has one orbit and equals `1`.
-/

namespace Evasive

open SimpleGraph

theorem perm_apply_inv {X : Type} (α : Equiv.Perm X) (x : X) : α (α⁻¹ x) = x := by
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- The affine map `x ↦ c x + d` of `ZMod q`, `c ≠ 0`. -/
def aff {q : ℕ} [Fact q.Prime] (c d : ZMod q) (hc : c ≠ 0) : Equiv.Perm (ZMod q) where
  toFun x := c * x + d
  invFun y := c⁻¹ * (y - d)
  left_inv x := by field_simp; ring
  right_inv y := by field_simp; ring

/-- Multiplication by a unit. -/
def unitPerm {q : ℕ} : (ZMod q)ˣ →* Equiv.Perm (ZMod q) where
  toFun u :=
    { toFun := fun x => (u : ZMod q) * x
      invFun := fun x => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * x
      left_inv := fun x => Units.inv_mul_cancel_left u x
      right_inv := fun x => Units.mul_inv_cancel_left u x }
  map_one' := Equiv.ext fun x => by
    show ((1 : (ZMod q)ˣ) : ZMod q) * x = x
    rw [Units.val_one, one_mul]
  map_mul' u v := Equiv.ext fun x => by
    show ((u * v : (ZMod q)ˣ) : ZMod q) * x = (u : ZMod q) * ((v : ZMod q) * x)
    rw [Units.val_mul, mul_assoc]

theorem unitPerm_inv_apply {q : ℕ} (u : (ZMod q)ˣ) (x : ZMod q) :
    (unitPerm u)⁻¹ x = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * x := by
  rw [← map_inv]; rfl

/-- The affine group. -/
def affGroup (q : ℕ) [Fact q.Prime] : Subgroup (Equiv.Perm (ZMod q)) where
  carrier := {α | ∃ a b : ZMod q, a ≠ 0 ∧ ∀ x, α x = a * x + b}
  one_mem' := ⟨1, 0, one_ne_zero, fun x => by simp⟩
  mul_mem' := by
    rintro α β ⟨a, b, ha, hα⟩ ⟨a', b', ha', hβ⟩
    exact ⟨a * a', a * b' + b, mul_ne_zero ha ha', fun x => by
      rw [Equiv.Perm.mul_apply, hβ, hα]; ring⟩
  inv_mem' := by
    rintro α ⟨a, b, ha, hα⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun x => ?_⟩
    have h := hα (α⁻¹ x)
    rw [perm_apply_inv] at h
    calc α⁻¹ x = a⁻¹ * (a * α⁻¹ x) := by field_simp
      _ = a⁻¹ * (x - b) := by congr 1; linear_combination (-1 : ZMod q) * h
      _ = a⁻¹ * x + -(a⁻¹ * b) := by ring

/-- The translation by `1`. -/
def tau (q : ℕ) : Equiv.Perm (ZMod q) := Equiv.addRight 1

theorem tau_pow {q : ℕ} (n : ℕ) : tau q ^ n = Equiv.addRight (n : ZMod q) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext x
    simp only [tau, Equiv.Perm.mul_apply, Equiv.coe_addRight, Nat.cast_succ]
    ring

theorem addRight_mem_zpowers {q : ℕ} [Fact q.Prime] (c : ZMod q) : Equiv.addRight c ∈ Subgroup.zpowers (tau q) := by
  have h := tau_pow (q := q) c.val
  rw [ZMod.natCast_zmod_val] at h
  rw [← h]
  exact Subgroup.npow_mem_zpowers _ _

/-- The vertices `Fin q` as `ZMod q`. -/
def finZ (q : ℕ) [Fact q.Prime] : Fin q ≃ ZMod q :=
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  (ZMod.finEquiv q).toEquiv

/-- From permutations of `ZMod q` to permutations of the pairs of `Fin q`. -/
def affHom (q : ℕ) [Fact q.Prime] : Equiv.Perm (ZMod q) →* Equiv.Perm (Pair q) :=
  (liftHom q).comp (Equiv.permCongrHom (finZ q).symm).toMonoidHom

theorem affHom_eq {q : ℕ} [Fact q.Prime] (α : Equiv.Perm (ZMod q)) :
    affHom q α = liftHom q ((finZ q).symm.permCongr α) := rfl

theorem permCongr_apply' {q : ℕ} [Fact q.Prime] (α : Equiv.Perm (ZMod q)) (u : Fin q) :
    (finZ q).symm.permCongr α u = (finZ q).symm (α (finZ q u)) := by
  rw [Equiv.permCongr_apply]
  simp

theorem affHom_mk {q : ℕ} [Fact q.Prime] (α : Equiv.Perm (ZMod q)) (u v : Fin q) (h : ¬ (s(u, v) : Sym2 (Fin q)).IsDiag) :
    (affHom q α ⟨s(u, v), h⟩).1 =
      s((finZ q).symm (α (finZ q u)), (finZ q).symm (α (finZ q v))) := by
  rw [affHom_eq, liftHom_mk, permCongr_apply', permCongr_apply']

/-- The affine group is transitive on pairs. -/
theorem aff_transitive {q : ℕ} [Fact q.Prime] (a b : Pair q) :
    ∃ α ∈ affGroup q, affHom q α a = b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  induction a using Sym2.ind with
  | h u v =>
  induction b using Sym2.ind with
  | h u' v' =>
  have huv : finZ q u ≠ finZ q v := fun e => ha (Sym2.mk_isDiag_iff.mpr ((finZ q).injective e))
  have huv' : finZ q u' ≠ finZ q v' :=
    fun e => hb (Sym2.mk_isDiag_iff.mpr ((finZ q).injective e))
  set U := finZ q u
  set V := finZ q v
  set U' := finZ q u'
  set V' := finZ q v'
  have hVU : V - U ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have hc : (V' - U') / (V - U) ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm huv')) hVU
  refine ⟨aff ((V' - U') / (V - U)) (U' - (V' - U') / (V - U) * U) hc,
    ⟨_, _, hc, fun x => rfl⟩, Subtype.ext ?_⟩
  rw [affHom_mk]
  have e1 : aff ((V' - U') / (V - U)) (U' - (V' - U') / (V - U) * U) hc U = U' := by
    show (V' - U') / (V - U) * U + (U' - (V' - U') / (V - U) * U) = U'
    ring
  have e2 : aff ((V' - U') / (V - U)) (U' - (V' - U') / (V - U) * U) hc V = V' := by
    show (V' - U') / (V - U) * V + (U' - (V' - U') / (V - U) * U) = V'
    field_simp
    ring
  rw [e1, e2]
  simp [U', V']

theorem affGroup_conj_tau {q : ℕ} [Fact q.Prime] (α : Equiv.Perm (ZMod q)) (hα : α ∈ affGroup q) :
    α * tau q * α⁻¹ ∈ Subgroup.zpowers (tau q) := by
  obtain ⟨a, b, _, hα⟩ := hα
  have : α * tau q * α⁻¹ = Equiv.addRight a := by
    ext x
    have h := hα (α⁻¹ x)
    rw [perm_apply_inv] at h
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hα]
    simp only [tau, Equiv.coe_addRight]
    linear_combination (-1 : ZMod q) * h
  rw [this]
  exact addRight_mem_zpowers a

/-- **The base case.** -/
theorem prime_base {q : ℕ} (hO : OliverAb) (hqp : q.Prime) (P : SimpleGraph (Fin q) → Prop)
    (hP : IsGood P) (t : DTree (Pair q)) (ht : Computes t P) : q.choose 2 ≤ t.depth := by
  classical
  haveI : Fact q.Prime := ⟨hqp⟩
  by_contra hlt
  push_neg at hlt
  have hcard : Fintype.card (Pair q) = q.choose 2 := by
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
  let g : Finset (Pair q) → Prop := fun U => P (graphFin U)
  have hmono : ∀ U V : Finset (Pair q), U ⊆ V → g U → g V := by
    intro U V hUV hU
    refine hP.1 _ _ ?_ hU
    intro u v huv
    rw [graphFin, graphOf_adj] at huv ⊢
    obtain ⟨h, hx⟩ := huv
    exact ⟨h, by simpa using hUV (by simpa using hx)⟩
  have hempty : graphFin (∅ : Finset (Pair q)) = ⊥ := by
    ext u v; simp [graphFin, graphOf_adj]
  have huniv : graphFin (Finset.univ : Finset (Pair q)) = ⊤ := by
    ext u v; simp [graphFin, graphOf_adj]
  have hg0 : ¬ g ∅ := by
    show ¬ P (graphFin ∅); rw [hempty]; exact hP.not_bot
  have hg1 : g Finset.univ := by
    show P (graphFin Finset.univ); rw [huniv]; exact hP.top
  let Γ := (affGroup q).map (affHom q)
  let Pt := (Subgroup.zpowers (tau q)).map (affHom q)
  have hPΓ : Pt ≤ Γ := Subgroup.map_mono (Subgroup.zpowers_le.mpr ⟨1, 1, one_ne_zero, fun x => by
    show x + 1 = 1 * x + 1; ring⟩)
  have hnormal : ∀ γ ∈ Γ, ∀ π ∈ Pt, γ * π * γ⁻¹ ∈ Pt := by
    rintro γ ⟨α, hα, rfl⟩ π ⟨β, hβ, rfl⟩
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hβ
    refine ⟨α * tau q ^ j * α⁻¹, ?_, by rw [map_mul, map_mul, map_inv]⟩
    have : α * tau q ^ j * α⁻¹ = (α * tau q * α⁻¹) ^ j := by
      rw [conj_zpow]
    rw [this]
    exact Subgroup.zpow_mem _ (affGroup_conj_tau α hα) j
  have hmap : Pt = Subgroup.zpowers (affHom q (tau q)) := MonoidHom.map_zpowers _ _
  have hpow : affHom q (tau q) ^ q = 1 := by
    rw [← map_pow, tau_pow, ZMod.natCast_self]
    have : (Equiv.addRight (0 : ZMod q)) = 1 := by ext x; simp
    rw [this, map_one]
  have hexpP : ∀ π ∈ Pt, π ^ q = 1 := by
    intro π hπ
    rw [hmap] at hπ
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hπ
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hpow, one_zpow]
  have hcommP : ∀ π ∈ Pt, ∀ π' ∈ Pt, π * π' = π' * π := by
    intro π hπ π' hπ'
    rw [hmap] at hπ hπ'
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hπ
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hπ'
    exact (Commute.zpow_zpow_self _ a b).eq
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hcyc : ∃ φ ∈ Γ, ∀ γ ∈ Γ, ∃ k : ℤ, γ * (φ ^ k)⁻¹ ∈ Pt := by
    refine ⟨affHom q (unitPerm gen), ⟨unitPerm gen, ⟨gen, 0, gen.ne_zero, fun x => by
      show (gen : ZMod q) * x = gen * x + 0; rw [add_zero]⟩, rfl⟩, ?_⟩
    rintro γ ⟨α, ⟨a, b, ha, hα⟩, rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen (Units.mk0 a ha))
    refine ⟨k, Equiv.addRight b, addRight_mem_zpowers b, ?_⟩
    have e1 : (affHom q (unitPerm gen)) ^ k = affHom q (unitPerm (gen ^ k)) := by
      rw [map_zpow, map_zpow]
    rw [e1, hk, ← map_inv, ← map_mul]
    congr 1
    ext x
    rw [Equiv.Perm.mul_apply, hα, unitPerm_inv_apply, Units.val_inv_eq_inv_val, Units.val_mk0,
      ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    rfl
  have hinv : ∀ γ ∈ Γ, ∀ U : Finset (Pair q), g (U.map γ.toEmbedding) ↔ g U := by
    rintro γ ⟨α, _, rfl⟩ U
    show P (graphFin (U.map (affHom q α).toEmbedding)) ↔ P (graphFin U)
    rw [affHom_eq, graphFin_map]
    exact hP.2.1 _ _
  have htree : ∃ t : DTree (Pair q), (∀ x : Pair q → Bool,
      t.eval x = true ↔ g (Finset.univ.filter (fun a => x a = true))) ∧
      t.depth < Fintype.card (Pair q) := by
    refine ⟨t, fun x => ?_, by rw [hcard]; exact hlt⟩
    rw [ht x]
    show P (graphOf x) ↔ P (graphFin _)
    congr! 2
    simp [graphFin]
  have hsum := hO (Pair q) q hqp g hmono hg0 hg1 Γ Pt hPΓ hnormal hexpP hcommP hcyc hinv (decidedIn_of_tree htree)
  -- every orbit is the whole set of pairs
  have horb : ∀ a : Pair q,
      Finset.univ.filter (fun b : Pair q => ∃ γ ∈ Γ, γ a = b) = Finset.univ := by
    intro a
    apply Finset.eq_univ_of_forall
    intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨α, hα, h⟩ := aff_transitive a b
    exact ⟨affHom q α, ⟨α, hα, rfl⟩, h⟩
  have hq2 : 2 ≤ q := hqp.two_le
  have hne : (Finset.univ : Finset (Pair q)).Nonempty := by
    have h01 : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact ⟨⟨s(_, _), pair_ne h01⟩, Finset.mem_univ _⟩
  have himg : Finset.univ.image
      (fun a : Pair q => Finset.univ.filter (fun b : Pair q => ∃ γ ∈ Γ, γ a = b)) =
      {Finset.univ} := by
    rw [Finset.image_congr (g := fun _ => Finset.univ) (fun a _ => horb a)]
    exact Finset.image_const hne _
  rw [himg] at hsum
  have hps : ({Finset.univ} : Finset (Finset (Pair q))).powerset = {∅, {Finset.univ}} := by
    ext W
    simp [Finset.subset_singleton_iff]
  rw [hps, Finset.sum_pair (Finset.singleton_ne_empty _).symm] at hsum
  simp only [Finset.biUnion_empty, Finset.card_empty, pow_zero, Finset.singleton_biUnion, id,
    Finset.card_singleton] at hsum
  simp [hg0, hg1] at hsum

end Evasive
