import conjectures.evasiveness_general_bound.FreeCard
import conjectures.evasiveness_general_bound.Fix
import conjectures.evasiveness_general_bound.Restrict

/-!
# The tests, from Oliver's theorem

For a test `(A, B, g)`: the free pairs `D` are those with class in `B \ A`; `U ⊆ D` stands for the
graph `WG A` plus the pairs of `U`; the group is `Γ₀` acting on `D`. If the decision tree is
shallower than `6p² − 2p ≤ |D|`, `OliverAb` gives the sum of the test.
-/

namespace Evasive.W

open SimpleGraph Evasive.Fin20

variable {p r : ℕ}

/-! ## From permutations of points to permutations of free pairs -/

/-- The pairs (permutation of free pairs, permutation of points that induces it). -/
def IndS (p r D : ℕ) : Subgroup (Equiv.Perm (FP p r D) × Equiv.Perm (Pt p r)) where
  carrier := {x | ∀ e, (x.1 e).1 = Sym2.map x.2 e.1}
  one_mem' := fun e => (congrFun Sym2.map_id e.1).symm
  mul_mem' := by
    intro x y hx hy e
    show (x.1 (y.1 e)).1 = _
    rw [hx, hy, Sym2.map_map]; rfl
  inv_mem' := by
    intro x hx e
    have h := hx (x.1⁻¹ e)
    have e1 : x.1 (x.1⁻¹ e) = e := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [e1] at h
    show (x.1⁻¹ e).1 = Sym2.map (x.2⁻¹ : Equiv.Perm (Pt p r)) e.1
    rw [h, Sym2.map_map, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one, Sym2.map_id, id]

/-- The permutations of free pairs induced by a group of permutations of the points. -/
def down (D : ℕ) (H : Subgroup (Equiv.Perm (Pt p r))) : Subgroup (Equiv.Perm (FP p r D)) :=
  (IndS p r D ⊓ H.comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _)

theorem mem_down {D : ℕ} {H : Subgroup (Equiv.Perm (Pt p r))} {δ : Equiv.Perm (FP p r D)} :
    δ ∈ down D H ↔ ∃ γ ∈ H, (δ, γ) ∈ IndS p r D := by
  constructor
  · rintro ⟨⟨δ', γ⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨γ, h2, h1⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨(δ, γ), ⟨h, hγ⟩, rfl⟩

/-- The permutation of the unordered pairs. -/
def sym2Perm {X : Type} (γ : Equiv.Perm X) : Equiv.Perm (Sym2 X) where
  toFun := Sym2.map γ
  invFun := Sym2.map γ.symm
  left_inv e := by rw [Sym2.map_map]; simp
  right_inv e := by rw [Sym2.map_map]; simp

theorem exists_ind (D : ℕ) {γ : Equiv.Perm (Pt p r)} (hγ : γ ∈ Pres D.testBit) :
    ∃ δ : Equiv.Perm (FP p r D), (δ, γ) ∈ IndS p r D := by
  refine ⟨Equiv.Perm.subtypePerm (sym2Perm γ) (fun e => ?_), fun e => rfl⟩
  show (¬ (Sym2.map γ e).IsDiag ∧ D.testBit (cls2 (Sym2.map γ e)) = true) ↔ _
  rw [isDiag_map, cls2_pres _ hγ]

theorem ind_unique {D : ℕ} {γ : Equiv.Perm (Pt p r)} {δ δ' : Equiv.Perm (FP p r D)}
    (h : (δ, γ) ∈ IndS p r D) (h' : (δ', γ) ∈ IndS p r D) : δ = δ' := by
  ext e : 1
  exact Subtype.ext ((h e).trans (h' e).symm)

theorem trPt_pow (t : Fin 4 → ZMod p) (n : ℕ) :
    trPt (r := r) t ^ n = trPt (fun i => (n : ZMod p) * t i) := by
  induction n with
  | zero => rw [pow_zero]; ext a; cases a <;> simp
  | succ n ih =>
    rw [pow_succ, ih, trPt_mul]
    congr 1; ext i; simp only [Pi.add_apply]; push_cast; ring

/-- The group induced by the translations has exponent `p`. -/
theorem pow_down_Tr [Fact p.Prime] (D : ℕ) :
    ∀ δ ∈ down (p := p) (r := r) D Tr, δ ^ p = 1 := by
  intro δ hδ
  obtain ⟨γ, ⟨t, rfl⟩, h⟩ := mem_down.mp hδ
  have h2 := Subgroup.pow_mem _ h p
  rw [Prod.pow_mk, trPt_pow] at h2
  have h3 : trPt (p := p) (r := r) (fun i => ((p : ℕ) : ZMod p) * t i) = 1 := by
    rw [← trPt_zero]; congr 1; ext i; simp
  rw [h3] at h2
  exact ind_unique h2 (Subgroup.one_mem (IndS p r D))

/-- The group induced by the translations is commutative. -/
theorem comm_down_Tr (D : ℕ) :
    ∀ δ ∈ down (p := p) (r := r) D Tr, ∀ δ' ∈ down (p := p) (r := r) D Tr, δ * δ' = δ' * δ := by
  intro δ hδ δ' hδ'
  obtain ⟨γ, ⟨t, rfl⟩, h⟩ := mem_down.mp hδ
  obtain ⟨γ', ⟨t', rfl⟩, h'⟩ := mem_down.mp hδ'
  have e1 := Subgroup.mul_mem _ h h'
  have e2 := Subgroup.mul_mem _ h' h
  rw [Prod.mk_mul_mk, trPt_mul] at e1 e2
  rw [add_comm] at e2
  exact ind_unique e1 e2

/-! ## The graph of a set of free pairs -/

/-- `WG A` plus the pairs of `U`. -/
def grU (A : ℕ) {D : ℕ} (U : Finset (FP p r D)) : SimpleGraph (Pt p r) :=
  SimpleGraph.fromEdgeSet {e | A.testBit (cls2 e) = true ∨ ∃ h, (⟨e, h⟩ : FP p r D) ∈ U}

theorem grU_adj (A : ℕ) {D : ℕ} (U : Finset (FP p r D)) (a b : Pt p r) :
    (grU A U).Adj a b ↔
      (A.testBit (cls a b) = true ∨ ∃ h, (⟨s(a, b), h⟩ : FP p r D) ∈ U) ∧ a ≠ b := by
  simp only [grU, fromEdgeSet_adj, Set.mem_ofPred_eq, cls2_mk]

theorem grU_mono (A : ℕ) {D : ℕ} {U V : Finset (FP p r D)} (h : U ⊆ V) : grU A U ≤ grU A V := by
  intro a b hab
  rw [grU_adj] at hab ⊢
  exact ⟨hab.1.imp id (fun ⟨h', hU⟩ => ⟨h', h hU⟩), hab.2⟩

/-- `U` a union of classes: a world graph. -/
theorem grU_pick [NeZero p] (A D M : ℕ) (hM : M &&& D = M) :
    grU A (pick (fun e : FP p r D => cls2 e.1) M) = WG (A ||| M) := by
  ext a b
  rw [grU_adj, WG_adj, and_comm]
  refine and_congr_right fun hab => ?_
  rw [Nat.testBit_or, Bool.or_eq_true]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨h, hU⟩; exact (mem_pick (fun e : FP p r D => cls2 e.1) M ⟨s(a, b), h⟩).mp hU
  · intro h
    refine ⟨⟨fun hd => hab (Sym2.mk_isDiag_iff.mp hd), ?_⟩, (mem_pick _ _ _).mpr h⟩
    rw [← hM, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2

theorem grU_map (A : ℕ) {D : ℕ} (U : Finset (FP p r D)) {γ : Equiv.Perm (Pt p r)}
    {δ : Equiv.Perm (FP p r D)} (h : (δ, γ) ∈ IndS p r D) (hγ : γ ∈ Pres A.testBit) :
    (grU A U).map γ.toEmbedding = grU A (U.map δ.toEmbedding) := by
  apply map_eq_of
  intro a b
  rw [grU_adj, grU_adj, hγ a b, γ.injective.ne_iff]
  refine and_congr_left fun hab => or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨h', hU⟩
    rw [Finset.mem_map] at hU
    obtain ⟨e, he, hee⟩ := hU
    have h1 : Sym2.map γ e.1 = s(γ a, γ b) := by
      rw [← h e]; exact congrArg Subtype.val hee
    have h2 : e.1 = s(a, b) := by
      apply Sym2.map.injective γ.injective
      rw [h1, Sym2.map_mk]
    refine ⟨h2 ▸ e.2, ?_⟩
    have h3 : (⟨s(a, b), h2 ▸ e.2⟩ : FP p r D) = e := Subtype.ext h2.symm
    rw [h3]; exact he
  · rintro ⟨h', hU⟩
    have h1 : (δ ⟨s(a, b), h'⟩).1 = s(γ a, γ b) := by
      rw [h ⟨s(a, b), h'⟩, Sym2.map_mk]
    refine ⟨h1 ▸ (δ ⟨s(a, b), h'⟩).2, ?_⟩
    rw [Finset.mem_map]
    exact ⟨⟨s(a, b), h'⟩, hU, Subtype.ext h1⟩

/-! ## The tree -/

section Tree

variable {n : ℕ} (E : Pt p r ≃ Fin n)

open Classical in
/-- Fixed pairs get their fixed answer, free pairs are asked. -/
noncomputable def fix (A D : ℕ) (e : Pair n) : Bool ⊕ FP p r D :=
  if h : ¬ (Sym2.map E.symm e.1).IsDiag ∧ D.testBit (cls2 (Sym2.map E.symm e.1)) = true
  then .inr ⟨_, h⟩ else .inl (A.testBit (cls2 (Sym2.map E.symm e.1)))

theorem graphOf_combine [NeZero p] (A D : ℕ) (hAD : A &&& D = 0) (y : FP p r D → Bool) :
    graphOf (combine (fix E A D) y) =
      (grU A (Finset.univ.filter (fun a => y a = true))).map E.toEmbedding := by
  symm
  apply map_eq_of_equiv
  intro a b
  rw [graphOf_adj, grU_adj]
  have hne : E a ≠ E b ↔ a ≠ b := E.injective.ne_iff
  have key : ∀ h : a ≠ b, combine (fix E A D) y ⟨s(E a, E b), pair_ne (hne.mpr h)⟩ = true ↔
      (A.testBit (cls a b) = true ∨
        ∃ h, (⟨s(a, b), h⟩ : FP p r D) ∈ Finset.univ.filter (fun a => y a = true)) := by
    intro h
    have e1 : Sym2.map E.symm s(E a, E b) = s(a, b) := by simp
    have hnd : ¬ (s(a, b) : Sym2 (Pt p r)).IsDiag := fun hd => h (Sym2.mk_isDiag_iff.mp hd)
    by_cases hD : D.testBit (cls a b) = true
    · have hA : ¬ A.testBit (cls a b) = true := by
        intro hA
        have := congrArg (fun z => z.testBit (cls a b)) hAD
        simp [Nat.testBit_and, hA, hD] at this
      have hh : ¬ (Sym2.map E.symm s(E a, E b)).IsDiag ∧
          D.testBit (cls2 (Sym2.map E.symm s(E a, E b))) = true := by
        rw [e1]; exact ⟨hnd, hD⟩
      have h2 : fix E A D ⟨s(E a, E b), pair_ne (hne.mpr h)⟩ =
          .inr ⟨s(a, b), ⟨hnd, hD⟩⟩ := by
        unfold fix
        rw [dif_pos hh]
        congr 1
        exact Subtype.ext e1
      simp only [combine, h2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy; exact Or.inr ⟨⟨hnd, hD⟩, hy⟩
      · rintro (h' | ⟨_, hy⟩)
        · exact absurd h' hA
        · exact hy
    · have hh : ¬ (¬ (Sym2.map E.symm s(E a, E b)).IsDiag ∧
          D.testBit (cls2 (Sym2.map E.symm s(E a, E b))) = true) := by
        rw [e1]; exact fun hx => hD hx.2
      have h2 : fix E A D ⟨s(E a, E b), pair_ne (hne.mpr h)⟩ = .inl (A.testBit (cls a b)) := by
        unfold fix
        rw [dif_neg hh, e1, cls2_mk]
      simp only [combine, h2]
      constructor
      · intro hA; exact Or.inl hA
      · rintro (h' | ⟨hx, _⟩)
        · exact h'
        · exact absurd hx.2 hD
  constructor
  · rintro ⟨h, hx⟩; exact ⟨(key (hne.mp h)).mp hx, hne.mp h⟩
  · rintro ⟨hx, h⟩; exact ⟨hne.mpr h, (key h).mpr hx⟩

end Tree

end Evasive.W
