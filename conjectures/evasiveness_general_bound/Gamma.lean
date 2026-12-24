import conjectures.evasiveness_general_bound.World

/-!
# The group of a test

Translations of the four groups (`Tr`), and `φ = ωσ`: `V i x ↦ V (σ i) (μ x)` with `μ` a generator of
`(ZMod p)ˣ`. The group `Γ₀ = Tr ⟨φ⟩` (as permutations of the points). The number theory that makes
`Γ₀` transitive on the pairs inside a group: for `p ≡ 11 (mod 12)` every nonzero element is
`± μ^(24 m)`.
-/

namespace Evasive.W

open SimpleGraph Evasive.Fin20

variable {p r : ℕ}

/-! ## Number theory -/

theorem neg_one_eq_pow_half [Fact p.Prime] (μ : (ZMod p)ˣ) (hμ : ∀ x, x ∈ Subgroup.zpowers μ)
    (hp2 : p ≠ 2) : ((μ : ZMod p)) ^ ((p - 1) / 2) = -1 := by
  have hp := (Fact.out : p.Prime)
  have hord : orderOf μ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hμ, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have h2le := hp.two_le
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h1 : (μ ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega, ← hord, pow_orderOf_eq_one]
  have h2 : μ ^ ((p - 1) / 2) ≠ 1 := by
    intro h
    have := orderOf_le_of_pow_eq_one (by omega : 0 < (p - 1) / 2) h
    omega
  have h3 : ((μ : ZMod p) ^ ((p - 1) / 2)) * ((μ : ZMod p) ^ ((p - 1) / 2)) = 1 := by
    rw [← pow_two, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
  have h4 : (μ : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
    intro h; apply h2; ext; rw [Units.val_pow_eq_pow_val, h, Units.val_one]
  rcases mul_self_eq_one_iff.mp h3 with h | h
  · exact absurd h h4
  · exact h

/-- Every nonzero element is `± μ^(24 m)`, for `p ≡ 11 (mod 12)`. -/
theorem pm_pow24 [Fact p.Prime] (hp12 : p % 12 = 11) (μ : (ZMod p)ˣ)
    (hμ : ∀ x, x ∈ Subgroup.zpowers μ) (a : ZMod p) (ha : a ≠ 0) :
    ∃ m : ℕ, a = (μ : ZMod p) ^ (24 * m) ∨ a = -((μ : ZMod p) ^ (24 * m)) := by
  have hp := (Fact.out : p.Prime)
  have hord : orderOf μ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hμ, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  set q := (p - 1) / 2 with hq
  have hpq : p - 1 = 2 * q := by omega
  have hneg : (μ : ZMod p) ^ q = -1 := neg_one_eq_pow_half μ hμ (by omega)
  have hpow1 : (μ : ZMod p) ^ (2 * q) = 1 := by
    rw [← hpq, ← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  -- a = μ ^ e
  obtain ⟨e, he⟩ : ∃ e : ℕ, (μ : ZMod p) ^ e = a := by
    have hmem : Units.mk0 a ha ∈ Submonoid.powers μ := by
      rw [mem_powers_iff_mem_zpowers]; exact hμ _
    obtain ⟨e, he⟩ := hmem
    have he' : μ ^ e = Units.mk0 a ha := he
    exact ⟨e, by rw [← Units.val_pow_eq_pow_val, he', Units.val_mk0]⟩
  -- 12 is invertible mod q
  have hcop : Nat.Coprime 12 q := by
    rw [Nat.Coprime, Nat.gcd_rec]
    have : q % 12 = 5 ∨ q % 12 = 11 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  have hq1 : 1 < q := by omega
  obtain ⟨m0, -, hm0⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hq1
  -- f with 2 f = e or 2 f = e + q
  have key : ∀ f : ℕ, ∃ m : ℕ, (μ : ZMod p) ^ (24 * m) = (μ : ZMod p) ^ (2 * f) := by
    intro f
    refine ⟨m0 * f, ?_⟩
    have h12 : 12 * (m0 * f) % q = f % q := by
      rw [← mul_assoc, Nat.mul_mod, hm0, one_mul, Nat.mod_mod]
    have hdiv := Nat.div_add_mod (12 * (m0 * f)) q
    have hdiv' := Nat.div_add_mod f q
    rw [h12] at hdiv
    have e1 : 24 * (m0 * f) = 2 * (f % q) + 2 * q * (12 * (m0 * f) / q) := by
      calc 24 * (m0 * f) = 2 * (12 * (m0 * f)) := by ring
        _ = 2 * (q * (12 * (m0 * f) / q) + f % q) := by rw [hdiv]
        _ = _ := by ring
    have e2 : 2 * f = 2 * (f % q) + 2 * q * (f / q) := by
      calc 2 * f = 2 * (q * (f / q) + f % q) := by rw [hdiv']
        _ = _ := by ring
    rw [e1, e2, pow_add, pow_add, pow_mul _ (2 * q), pow_mul _ (2 * q), hpow1, one_pow, one_pow]
  rcases Nat.even_or_odd e with ⟨f, hf⟩ | ⟨f, hf⟩
  · obtain ⟨m, hm⟩ := key f
    exact ⟨m, Or.inl (by rw [hm, ← he, hf, two_mul])⟩
  · -- e + q is even
    have hqo : q % 2 = 1 := by omega
    obtain ⟨m, hm⟩ := key (f + (q + 1) / 2)
    refine ⟨m, Or.inr ?_⟩
    rw [hm, show 2 * (f + (q + 1) / 2) = e + q by omega, pow_add, hneg, he]
    ring

/-! ## Multiplication by a unit, translations, φ -/

/-- Multiplication by a unit. -/
def mulU (u : (ZMod p)ˣ) : Equiv.Perm (ZMod p) where
  toFun x := (u : ZMod p) * x
  invFun x := ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * x
  left_inv x := Units.inv_mul_cancel_left u x
  right_inv x := Units.mul_inv_cancel_left u x

/-- The translation by `t i` in group `i`. -/
def trPt (t : Fin 4 → ZMod p) : Equiv.Perm (Pt p r) := liftPt 1 (fun i => Equiv.addRight (t i))

@[simp] theorem trPt_v (t : Fin 4 → ZMod p) : trPt (r := r) t .v = .v := rfl
@[simp] theorem trPt_R (t : Fin 4 → ZMod p) (j : Fin r) : trPt t (.R j) = .R j := rfl
@[simp] theorem trPt_V (t : Fin 4 → ZMod p) (i : Fin 4) (x : ZMod p) :
    trPt (r := r) t (.V i x) = .V i (x + t i) := rfl

theorem trPt_mul (t t' : Fin 4 → ZMod p) :
    trPt (r := r) t * trPt t' = trPt (t' + t) := by
  ext a; cases a <;> simp [add_assoc]

theorem trPt_zero : trPt (p := p) (r := r) 0 = 1 := by
  ext a; cases a <;> simp

theorem trPt_inv (t : Fin 4 → ZMod p) : (trPt (r := r) t)⁻¹ = trPt (-t) := by
  rw [inv_eq_iff_mul_eq_one, trPt_mul, neg_add_cancel, trPt_zero]

/-- The translations. -/
def Tr : Subgroup (Equiv.Perm (Pt p r)) where
  carrier := {π | ∃ t, π = trPt t}
  one_mem' := ⟨0, trPt_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨t, rfl⟩ ⟨t', rfl⟩
    exact ⟨t' + t, trPt_mul t t'⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    exact ⟨-t, trPt_inv t⟩

theorem trPt_mem (t : Fin 4 → ZMod p) : trPt t ∈ (Tr : Subgroup (Equiv.Perm (Pt p r))) := ⟨t, rfl⟩

/-- `φ = ωσ`. -/
def phiPt (σ : Equiv.Perm (Fin 4)) (μ : (ZMod p)ˣ) : Equiv.Perm (Pt p r) :=
  liftPt σ (fun _ => mulU μ)

theorem phiPt_pow_apply (σ : Equiv.Perm (Fin 4)) (μ : (ZMod p)ˣ) (n : ℕ) (a : Pt p r) :
    (phiPt σ μ ^ n) a = liftPt (σ ^ n) (fun _ => mulU (μ ^ n)) a := by
  induction n generalizing a with
  | zero => cases a <;> simp [liftPt, mulU]
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    cases a <;> simp [phiPt, liftPt, mulU, pow_succ, Equiv.Perm.mul_apply, mul_assoc]

theorem phiPt_conj_tr (σ : Equiv.Perm (Fin 4)) (μ : (ZMod p)ˣ) (t : Fin 4 → ZMod p) :
    phiPt σ μ * trPt (r := r) t * (phiPt σ μ)⁻¹ =
      trPt (fun i => (μ : ZMod p) * t (σ.symm i)) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext a
  cases a <;> simp [phiPt, liftPt, trPt, mulU, Equiv.Perm.mul_apply, mul_add]

theorem phiPt_inv_conj_tr (σ : Equiv.Perm (Fin 4)) (μ : (ZMod p)ˣ) (t : Fin 4 → ZMod p) :
    (phiPt σ μ)⁻¹ * trPt (r := r) t * phiPt σ μ =
      trPt (fun i => ((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * t (σ i)) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  ext a
  cases a <;> simp [phiPt, liftPt, trPt, mulU, Equiv.Perm.mul_apply, mul_add]

/-- The normalizer of the translations. -/
abbrev NTr : Subgroup (Equiv.Perm (Pt p r)) :=
  Subgroup.normalizer ((Tr : Subgroup (Equiv.Perm (Pt p r))) : Set (Equiv.Perm (Pt p r)))

theorem phiPt_mem_normalizer (σ : Equiv.Perm (Fin 4)) (μ : (ZMod p)ˣ) :
    phiPt σ μ ∈ (NTr : Subgroup (Equiv.Perm (Pt p r))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · rintro ⟨t, rfl⟩
    rw [phiPt_conj_tr]; exact trPt_mem _
  · rintro ⟨t, ht⟩
    have : h = (phiPt σ μ)⁻¹ * trPt t * phiPt σ μ := by
      rw [← ht]; group
    rw [this, phiPt_inv_conj_tr]; exact trPt_mem _

/-! ## The group `Γ₀ = Tr ⟨φ⟩` -/

/-- `Γ₀`: the permutations `γ` with `γ φ^(-k) ∈ Tr` for some `k`. -/
def Gam0 (φ : Equiv.Perm (Pt p r)) (hφ : φ ∈ NTr) :
    Subgroup (Equiv.Perm (Pt p r)) where
  carrier := {γ | ∃ k : ℤ, γ * (φ ^ k)⁻¹ ∈ Tr}
  one_mem' := ⟨0, by simp [Subgroup.one_mem]⟩
  mul_mem' := by
    rintro γ₁ γ₂ ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    have hn : φ ^ k₁ ∈ NTr := Subgroup.zpow_mem _ hφ _
    have hc := (Subgroup.mem_normalizer_iff.mp hn _).mp h₂
    have e : γ₁ * γ₂ * (φ ^ (k₁ + k₂))⁻¹ =
        (γ₁ * (φ ^ k₁)⁻¹) * (φ ^ k₁ * (γ₂ * (φ ^ k₂)⁻¹) * (φ ^ k₁)⁻¹) := by
      rw [zpow_add]; group
    rw [e]
    exact Subgroup.mul_mem _ h₁ hc
  inv_mem' := by
    rintro γ ⟨k, h⟩
    refine ⟨-k, ?_⟩
    have hn : φ ^ (-k) ∈ NTr :=
      Subgroup.zpow_mem _ hφ _
    have hc := (Subgroup.mem_normalizer_iff.mp hn _).mp (Subgroup.inv_mem _ h)
    have e : γ⁻¹ * (φ ^ (-k))⁻¹ = φ ^ (-k) * (γ * (φ ^ k)⁻¹)⁻¹ * (φ ^ (-k))⁻¹ := by
      group
    rw [e]; exact hc

theorem Tr_le_Gam0 (φ : Equiv.Perm (Pt p r)) (hφ) : Tr ≤ Gam0 φ hφ := by
  intro t ht
  exact ⟨0, by simpa using ht⟩

theorem phi_mem_Gam0 (φ : Equiv.Perm (Pt p r)) (hφ) : φ ∈ Gam0 φ hφ :=
  ⟨1, by simp [Subgroup.one_mem]⟩

theorem Gam0_le_normalizer (φ : Equiv.Perm (Pt p r)) (hφ) :
    Gam0 φ hφ ≤ NTr := by
  rintro γ ⟨k, h⟩
  have : γ = (γ * (φ ^ k)⁻¹) * φ ^ k := by group
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.le_normalizer h) (Subgroup.zpow_mem _ hφ _)

/-- The permutations that keep a function of the class. -/
def Pres {β : Type} (K : ℕ → β) : Subgroup (Equiv.Perm (Pt p r)) where
  carrier := {γ | ∀ a b, K (cls (γ a) (γ b)) = K (cls a b)}
  one_mem' := fun a b => rfl
  mul_mem' := by
    intro γ δ hγ hδ a b
    simp only [Equiv.Perm.mul_apply]
    rw [hγ, hδ]
  inv_mem' := by
    intro γ hγ a b
    have := hγ (γ⁻¹ a) (γ⁻¹ b)
    have e : ∀ x, γ (γ⁻¹ x) = x := fun x => by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [e, e] at this
    exact this.symm

theorem cls_liftPt_one (α : Fin 4 → Equiv.Perm (ZMod p)) (a b : Pt p r) :
    cls (liftPt 1 α a) (liftPt 1 α b) = cls a b := by
  cases a <;> cases b <;> simp [cls]

theorem Tr_le_Pres {β : Type} (K : ℕ → β) : (Tr : Subgroup (Equiv.Perm (Pt p r))) ≤ Pres K := by
  rintro _ ⟨t, rfl⟩ a b
  simp only [trPt]
  rw [cls_liftPt_one]

theorem Gam0_le_Pres {β : Type} (K : ℕ → β) (φ : Equiv.Perm (Pt p r)) (hφ)
    (hK : φ ∈ Pres (r := r) K) : Gam0 φ hφ ≤ Pres K := by
  rintro γ ⟨k, h⟩
  have : γ = (γ * (φ ^ k)⁻¹) * φ ^ k := by group
  rw [this]
  exact Subgroup.mul_mem _ (Tr_le_Pres K h) (Subgroup.zpow_mem _ hK _)

theorem cls_le (a b : Pt p r) : cls a b ≤ 20 := by
  cases a <;> cases b <;> simp only [cls] <;> try omega
  rename_i i x j y
  split_ifs with h
  · omega
  · have := bIdx_lt i j h; omega

theorem phiPt_mem_Pres {β : Type} (K : ℕ → β) {g : List ℕ} (hg : g ∈ syms) (μ : (ZMod p)ˣ)
    (hK : ∀ j ≤ 20, K (classImg g j) = K j) : phiPt (r := r) (gPerm g hg) μ ∈ Pres K := by
  intro a b
  simp only [phiPt]
  rw [cls_liftPt hg]
  exact hK _ (cls_le a b)

end Evasive.W
