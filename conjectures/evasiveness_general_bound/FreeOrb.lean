import conjectures.evasiveness_general_bound.Gamma
import conjectures.evasiveness_general_bound.TestSum

/-!
# Free pairs: representatives, and transitivity of `Γ₀` on the pairs of one class
-/

namespace Evasive.W

open SimpleGraph Evasive.Fin20

variable {p r : ℕ}

/-- The class of a pair between groups `i` and `j`. -/
def clsV (i j : Fin 4) : ℕ := if i = j then 4 + i else bIdx i j

theorem cls_VV (i j : Fin 4) (x y : ZMod p) :
    cls (r := r) (.V i x) (.V j y) = clsV i j := rfl

theorem clsV_inj : ∀ i j i' j' : Fin 4, i ≤ j → i' ≤ j' → clsV i j = clsV i' j' →
    i = i' ∧ j = j' := by decide

/-- The insides and the blocks. -/
def FreeC (c : ℕ) : Prop := (4 ≤ c ∧ c < 8) ∨ (12 ≤ c ∧ c < 18)

theorem freeC_exists : ∀ c < 20, FreeC c → ∃ i j : Fin 4, i ≤ j ∧ clsV i j = c := by
  unfold FreeC; decide

/-- A pair of a free class is a pair between two groups or inside one. -/
theorem exists_rep (e : Sym2 (Pt p r)) (he : ¬ e.IsDiag) (hf : FreeC (cls2 e)) :
    ∃ (i j : Fin 4) (x y : ZMod p), i ≤ j ∧ e = s(.V i x, .V j y) ∧ (i = j → x ≠ y) := by
  induction e using Sym2.ind with
  | h a b =>
  rw [cls2_mk] at hf
  have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.mpr h)
  cases a <;> cases b <;> simp only [cls, FreeC] at hf <;> try (exfalso; omega)
  rename_i i x j y
  rcases le_total i j with h | h
  · exact ⟨i, j, x, y, h, rfl, fun e he => hab (by rw [e, he])⟩
  · exact ⟨j, i, y, x, h, Sym2.eq_swap, fun e he => hab (by rw [e, he])⟩

theorem gPerm_pow24 {g : List ℕ} (hg : g ∈ syms) (m : ℕ) : (gPerm g hg) ^ (24 * m) = 1 := by
  have h : (gPerm g hg) ^ 24 = 1 := by
    have := pow_card_eq_one (x := gPerm g hg)
    rwa [Fintype.card_perm, Fintype.card_fin, show Nat.factorial 4 = 24 from rfl] at this
  rw [pow_mul, h, one_pow]

/-- `φ^(24 m)` multiplies every coordinate by `μ^(24 m)`. -/
theorem phiPt_pow24 {g : List ℕ} (hg : g ∈ syms) (μ : (ZMod p)ˣ) (m : ℕ) (i : Fin 4)
    (x : ZMod p) :
    (phiPt (r := r) (gPerm g hg) μ ^ (24 * m)) (.V i x) = .V i ((μ : ZMod p) ^ (24 * m) * x) := by
  rw [phiPt_pow_apply, gPerm_pow24]
  simp [mulU]

/-- `Γ₀` is transitive on the pairs of a free class. -/
theorem same_class [Fact p.Prime] (hp12 : p % 12 = 11) {g : List ℕ} (hg : g ∈ syms)
    (μ : (ZMod p)ˣ) (hμ : ∀ x, x ∈ Subgroup.zpowers μ) (a b : Sym2 (Pt p r))
    (ha : ¬ a.IsDiag) (hb : ¬ b.IsDiag) (hf : FreeC (cls2 a)) (hab : cls2 a = cls2 b) :
    ∃ γ ∈ Gam0 (phiPt (r := r) (gPerm g hg) μ) (phiPt_mem_normalizer _ _), Sym2.map γ a = b := by
  obtain ⟨i, j, x, y, hij, rfl, hxy⟩ := exists_rep a ha hf
  obtain ⟨i', j', x', y', hij', rfl, hxy'⟩ := exists_rep b hb (hab ▸ hf)
  rw [cls2_mk, cls2_mk, cls_VV, cls_VV] at hab
  obtain ⟨rfl, rfl⟩ := clsV_inj _ _ _ _ hij hij' hab
  by_cases h : i = j
  · subst h
    have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (hxy rfl))
    have hd' : y' - x' ≠ 0 := sub_ne_zero.mpr (Ne.symm (hxy' rfl))
    obtain ⟨m, hm⟩ := pm_pow24 hp12 μ hμ ((y' - x') / (y - x)) (div_ne_zero hd' hd)
    set M := (μ : ZMod p) ^ (24 * m) with hM
    rcases hm with hm | hm
    · have hm' : y' - x' = M * (y - x) := by rw [← hm]; field_simp
      refine ⟨trPt (fun _ => x' - M * x) * phiPt (gPerm g hg) μ ^ (24 * m),
        Subgroup.mul_mem _ (Tr_le_Gam0 _ _ (trPt_mem _))
          (Subgroup.pow_mem _ (phi_mem_Gam0 _ _) _), ?_⟩
      rw [Sym2.map_mk]
      simp only [Equiv.Perm.mul_apply, phiPt_pow24, trPt_V]
      rw [← hM, show M * x + (x' - M * x) = x' by ring,
        show M * y + (x' - M * x) = y' by linear_combination -hm']
    · have hm' : y' - x' = -(M * (y - x)) := by rw [← neg_mul, ← hm]; field_simp
      refine ⟨trPt (fun _ => y' - M * x) * phiPt (gPerm g hg) μ ^ (24 * m),
        Subgroup.mul_mem _ (Tr_le_Gam0 _ _ (trPt_mem _))
          (Subgroup.pow_mem _ (phi_mem_Gam0 _ _) _), ?_⟩
      rw [Sym2.map_mk]
      simp only [Equiv.Perm.mul_apply, phiPt_pow24, trPt_V]
      rw [← hM, show M * x + (y' - M * x) = y' by ring,
        show M * y + (y' - M * x) = x' by linear_combination hm']
      exact Sym2.eq_swap
  · refine ⟨trPt (fun k => if k = i then x' - x else y' - y), Tr_le_Gam0 _ _ (trPt_mem _), ?_⟩
    rw [Sym2.map_mk, trPt_V, trPt_V, if_pos rfl, if_neg (Ne.symm h)]
    congr 2 <;> congr 1 <;> ring

/-- Every free class is occupied. -/
theorem occupied [Fact p.Prime] (c : ℕ) (hc : c < 20) (hf : FreeC c) :
    ∃ e : Sym2 (Pt p r), ¬ e.IsDiag ∧ cls2 e = c := by
  obtain ⟨i, j, _, rfl⟩ := freeC_exists c hc hf
  refine ⟨s(.V i 0, .V j 1), ?_, by rw [cls2_mk, cls_VV]⟩
  rw [Sym2.mk_isDiag_iff]
  intro h
  injection h with _ h
  exact zero_ne_one h

/-- `φ` maps class `c` to class `classImg g c`. -/
theorem cls2_phi {g : List ℕ} (hg : g ∈ syms) (μ : (ZMod p)ˣ) (e : Sym2 (Pt p r)) :
    cls2 (Sym2.map (phiPt (gPerm g hg) μ) e) = classImg g (cls2 e) := by
  induction e using Sym2.ind with
  | h a b => rw [Sym2.map_mk, cls2_mk, cls2_mk]; exact cls_liftPt hg _ a b

theorem cls2_pres {β : Type} (K : ℕ → β) {γ : Equiv.Perm (Pt p r)} (hγ : γ ∈ Pres K)
    (e : Sym2 (Pt p r)) : K (cls2 (Sym2.map γ e)) = K (cls2 e) := by
  induction e using Sym2.ind with
  | h a b => exact hγ a b

theorem isDiag_map {X : Type} (γ : Equiv.Perm X) (e : Sym2 X) :
    (Sym2.map γ e).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with
  | h a b => rw [Sym2.map_mk, Sym2.mk_isDiag_iff, Sym2.mk_isDiag_iff, γ.injective.eq_iff]

theorem cls2_le (e : Sym2 (Pt p r)) : cls2 e ≤ 20 := by
  induction e using Sym2.ind with
  | h a b => exact cls_le a b

/-- The orbits of `Γ₀` on free pairs are the orbits of `g` on the classes. -/
theorem orbit_iff [Fact p.Prime] (hp12 : p % 12 = 11) {g : List ℕ} (hg : g ∈ syms)
    (μ : (ZMod p)ˣ) (hμ : ∀ x, x ∈ Subgroup.zpowers μ) (a b : Sym2 (Pt p r))
    (ha : ¬ a.IsDiag) (hb : ¬ b.IsDiag) (hf : FreeC (cls2 b)) :
    (∃ γ ∈ Gam0 (phiPt (r := r) (gPerm g hg) μ) (phiPt_mem_normalizer _ _), Sym2.map γ a = b) ↔
      (orbit g (cls2 a)).testBit (cls2 b) = true := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have hP := Gam0_le_Pres (orbit g) (phiPt (r := r) (gPerm g hg) μ) (phiPt_mem_normalizer _ _)
      (phiPt_mem_Pres _ hg μ (orbit_classImg g hg)) hγ
    rw [← cls2_pres _ hP a, testBit_orbit]
    exact Or.inl rfl
  · intro h
    set φ := phiPt (r := r) (gPerm g hg) μ with hφ
    have key : ∀ δ ∈ Gam0 φ (phiPt_mem_normalizer _ _), cls2 (Sym2.map δ a) = cls2 b →
        ∃ γ ∈ Gam0 φ (phiPt_mem_normalizer _ _), Sym2.map γ a = b := by
      intro δ hδ hc
      obtain ⟨γ, hγ, h'⟩ := same_class hp12 hg μ hμ (Sym2.map δ a) b
        (by rwa [isDiag_map]) hb (by rwa [hc]) hc
      refine ⟨γ * δ, Subgroup.mul_mem _ hγ hδ, ?_⟩
      rw [← h', Sym2.map_map]; rfl
    have hφm := phi_mem_Gam0 φ (phiPt_mem_normalizer _ _)
    rcases (testBit_orbit _ _ _).mp h with h | h | h | h
    · exact key 1 (Subgroup.one_mem _) (by
        rw [h]; congr 1; exact congrFun Sym2.map_id a)
    · exact key φ hφm (by rw [h, hφ, cls2_phi])
    · refine key (φ * φ) (Subgroup.mul_mem _ hφm hφm) ?_
      rw [h, ← cls2_phi hg μ, ← cls2_phi hg μ, Sym2.map_map]; rfl
    · refine key (φ * (φ * φ)) (Subgroup.mul_mem _ hφm (Subgroup.mul_mem _ hφm hφm)) ?_
      rw [h, ← cls2_phi hg μ, ← cls2_phi hg μ, ← cls2_phi hg μ, Sym2.map_map, Sym2.map_map]; rfl

end Evasive.W
