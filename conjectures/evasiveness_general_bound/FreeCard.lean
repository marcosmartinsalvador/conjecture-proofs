import conjectures.evasiveness_general_bound.FreeOrb

/-!
# Counting the free pairs: at least `6p² − 2p` when the free weight is at least 6
-/

namespace Evasive.W

open SimpleGraph Evasive.Fin20

variable {p r : ℕ}

/-- The free pairs for the free classes `D`. -/
abbrev FP (p r D : ℕ) := {e : Sym2 (Pt p r) // ¬ e.IsDiag ∧ D.testBit (cls2 e) = true}

noncomputable instance [NeZero p] (D : ℕ) : Fintype (FP p r D) := by
  classical exact Fintype.ofFinite _

/-- The number of free pairs of class `c`. -/
noncomputable def cnt [NeZero p] (D c : ℕ) : ℕ :=
  (Finset.univ.filter (fun e : FP p r D => cls2 e.1 = c)).card

theorem cnt_inside [Fact p.Prime] (D : ℕ) (i : Fin 4) (hD : D.testBit (4 + i) = true) :
    p.choose 2 ≤ cnt (p := p) (r := r) D (4 + i) := by
  classical
  have hcls : ∀ d : Sym2 (ZMod p), cls2 (r := r) (Sym2.map (Pt.V i) d) = 4 + i := by
    intro d
    induction d using Sym2.ind with
    | h x y => rw [Sym2.map_mk, cls2_mk]; simp [cls]
  have hVi : Function.Injective (Pt.V (p := p) (r := r) i) := fun x y h => by injection h
  have hdiag : ∀ d : Sym2 (ZMod p), ¬ d.IsDiag → ¬ (Sym2.map (Pt.V (r := r) i) d).IsDiag := by
    intro d
    induction d using Sym2.ind with
    | h x y =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff, Sym2.mk_isDiag_iff, hVi.eq_iff]; exact id
  have hcard : Fintype.card {d : Sym2 (ZMod p) // ¬ d.IsDiag} = p.choose 2 := by
    rw [Sym2.card_subtype_not_diag, ZMod.card]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun d => (⟨Sym2.map (Pt.V i) d.1, hdiag _ d.2, by rw [hcls]; exact hD⟩ : FP p r D)) ?_ ?_
  · intro d _
    simp [hcls]
  · intro d _ d' _ h
    apply Subtype.ext
    exact Sym2.map.injective hVi (congrArg Subtype.val h)

theorem cnt_block [Fact p.Prime] (D : ℕ) (i j : Fin 4) (hij : i ≠ j)
    (hD : D.testBit (bIdx i j) = true) :
    p ^ 2 ≤ cnt (p := p) (r := r) D (bIdx i j) := by
  classical
  have hcls : ∀ x y : ZMod p, cls (r := r) (.V i x) (.V j y) = bIdx i j := by
    intro x y; simp [cls, hij]
  have hcard : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, pow_two]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun q => (⟨s(.V i q.1, .V j q.2), by
      rw [Sym2.mk_isDiag_iff]; intro h; injection h with h; exact hij h, by
      rw [cls2_mk, hcls]; exact hD⟩ : FP p r D)) ?_ ?_
  · rintro ⟨x, y⟩ _
    simp [hcls]
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    have h := congrArg Subtype.val h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · injection h1 with _ h1; injection h2 with _ h2; rw [h1, h2]
    · injection h1 with h1; exact absurd h1 hij

theorem freeC_cases : ∀ c < 20, FreeC c →
    (c < 12 ∧ 4 ≤ c ∧ c < 8 ∧ ∃ i : Fin 4, c = 4 + i) ∨
    (12 ≤ c ∧ ∃ i j : Fin 4, i ≠ j ∧ c = bIdx i j) := by
  unfold FreeC; decide

/-- **The count.** -/
theorem card_FP [Fact p.Prime] (D : ℕ) (hfree : ∀ c < 20, D.testBit c = true → FreeC c)
    (hw : 12 ≤ weight2 D) : 6 * p ^ 2 - 2 * p ≤ Fintype.card (FP p r D) := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have hsum : Fintype.card (FP p r D) = ∑ c ∈ Finset.range 20, cnt (p := p) (r := r) D c := by
    rw [← Finset.card_univ]
    refine Finset.card_eq_sum_card_fiberwise (f := fun e : FP p r D => cls2 e.1) ?_
    intro e _
    obtain ⟨e, he, _⟩ := e
    simp only [Finset.coe_range, Set.mem_Iio]
    induction e using Sym2.ind with
    | h a b => exact cls_lt (fun h => he (Sym2.mk_isDiag_iff.mpr h))
  have hch : 2 * p.choose 2 + p = p ^ 2 := by
    have h1 : p.choose 2 = p * (p - 1) / 2 := Nat.choose_two_right p
    have h2 : 2 ∣ p * (p - 1) := (Nat.even_mul_pred_self p).two_dvd
    have h3 : p * (p - 1) + p = p ^ 2 := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
      rw [show 2 + q - 1 = q + 1 by omega]; ring
    omega
  -- termwise
  have hterm : ∀ c ∈ Finset.range 20,
      (if D.testBit c then (if c < 12 then 1 else 2) else 0) * p ^ 2 ≤
        2 * cnt (p := p) (r := r) D c + (if 4 ≤ c ∧ c < 8 then p else 0) := by
    intro c hc
    rw [Finset.mem_range] at hc
    by_cases hb : D.testBit c = true
    · rw [if_pos hb]
      rcases freeC_cases c hc (hfree c hc hb) with ⟨h12, h4, h8, i, rfl⟩ | ⟨h12, i, j, hij, rfl⟩
      · have := cnt_inside (p := p) (r := r) D i hb
        rw [if_pos h12, if_pos ⟨h4, h8⟩]
        omega
      · have := cnt_block (p := p) (r := r) D i j hij hb
        rw [if_neg (by omega)]
        omega
    · rw [if_neg hb]; simp
  have h1 := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul, ← weight2_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum] at h1
  have h4 : ∑ c ∈ Finset.range 20, (if 4 ≤ c ∧ c < 8 then p else 0) = 4 * p := by
    simp [Finset.sum_range_succ]; ring
  rw [h4] at h1
  have h5 : 12 * p ^ 2 ≤ weight2 D * p ^ 2 := Nat.mul_le_mul_right _ hw
  omega

end Evasive.W
