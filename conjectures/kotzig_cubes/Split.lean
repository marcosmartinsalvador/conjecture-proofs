import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

/-! Splitting a family of vectors into independent parts (Rado, Horn, Edmonds), and what it
gives for large sets of nonzero vectors over the field with two elements. -/

namespace Kotzig

open Module Submodule

section
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {ι : Type*} [DecidableEq ι]

/-- The dimension of a subspace, as a function of the subspace. -/
noncomputable def dm (U : Submodule K V) : ℕ := finrank K U

omit [DecidableEq ι] in
theorem finrank_sup_le (U : Submodule K V) (f : ι → V) (s : Finset ι) :
    dm (U ⊔ span K (f '' s)) ≤ dm U + s.card := by
  classical
  unfold dm
  have h1 := Submodule.finrank_add_le_finrank_add_finrank U (span K (f '' s))
  have h2 : finrank K (span K (f '' (s : Set ι))) ≤ s.card := by
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  omega

theorem dm_mono {U U' : Submodule K V} (h : U ≤ U') : dm U ≤ dm U' := Submodule.finrank_mono h

theorem dm_lt {U U' : Submodule K V} (h : U < U') : dm U < dm U' :=
  Submodule.finrank_lt_finrank_of_lt h

theorem dm_eq {U U' : Submodule K V} (h : U ≤ U') (h' : dm U = dm U') : U = U' :=
  Submodule.eq_of_le_of_finrank_eq h h'

omit [FiniteDimensional K V] in
theorem sup_span_union (U : Submodule K V) (f : ι → V) (s t : Finset ι) :
    U ⊔ span K (f '' (s ∪ t : Finset ι)) = U ⊔ span K (f '' s) ⊔ span K (f '' t) := by
  rw [Finset.coe_union, Set.image_union, span_union, sup_assoc]

/-- Rado's theorem for independence modulo subspaces, with independence written as a dimension. -/
theorem rado {k : ℕ} (f : ι → V) : ∀ (n : ℕ) (s : Finset ι), s.card = n →
    ∀ U : Fin k → Submodule K V,
    (∀ J ⊆ s, J.card + ∑ i, dm (U i) ≤ ∑ i, dm (U i ⊔ span K (f '' J))) →
    ∃ P : Fin k → Finset ι, (∀ i, P i ⊆ s) ∧ (∀ x ∈ s, ∃! i, x ∈ P i) ∧
      ∀ i, dm (U i ⊔ span K (f '' (P i))) = dm (U i) + (P i).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs U hU
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, by simp, by simp, fun i => by simp⟩
  by_cases hT : ∃ J ⊆ s, J.Nonempty ∧ J ≠ s ∧
      J.card + ∑ i, dm (U i) = ∑ i, dm (U i ⊔ span K (f '' J))
  · obtain ⟨J, hJs, hJne, hJ, hJe⟩ := hT
    have hJc : J.card < n := by
      rw [← hs]; exact Finset.card_lt_card (hJs.ssubset_of_ne hJ)
    obtain ⟨P, hP1, hP2, hP3⟩ := ih _ hJc J rfl U (fun J' h => hU J' (h.trans hJs))
    have hdc : (s \ J).card < n := by
      rw [Finset.card_sdiff_of_subset hJs, hs]
      have := hJne.card_pos
      omega
    obtain ⟨Q, hQ1, hQ2, hQ3⟩ := ih _ hdc (s \ J) rfl (fun i => U i ⊔ span K (f '' J)) (by
      intro L hL
      have hd : Disjoint J L := by
        rw [Finset.disjoint_left]; intro x hx hx'
        exact (Finset.mem_sdiff.1 (hL hx')).2 hx
      have h1 := hU (J ∪ L) (Finset.union_subset hJs (hL.trans Finset.sdiff_subset))
      rw [Finset.card_union_of_disjoint hd] at h1
      simp only [sup_span_union] at h1
      rw [← hJe]; omega)
    -- the parts of `J` span everything that `J` spans
    have hsum : ∑ i, (P i).card = J.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hP1 i hi, fun hx => (hP2 x hx).exists⟩
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx hx'
        exact hij ((hP2 x (hP1 i hx)).unique hx hx')
    have hle : ∀ i, U i ⊔ span K (f '' (P i)) ≤ U i ⊔ span K (f '' J) := fun i =>
      sup_le_sup_left (span_mono (Set.image_mono (by exact_mod_cast hP1 i))) _
    have heq : ∀ i, U i ⊔ span K (f '' (P i)) = U i ⊔ span K (f '' J) := by
      have h1 : ∑ i, dm (U i ⊔ span K (f '' (P i)))
          = ∑ i, dm (U i ⊔ span K (f '' J)) := by
        rw [← hJe, Finset.sum_congr rfl fun i _ => hP3 i, Finset.sum_add_distrib, hsum, add_comm]
      have h2 := (Finset.sum_eq_sum_iff_of_le
        (fun i _ => dm_mono (hle i))).1 h1
      exact fun i => dm_eq (hle i) (h2 i (Finset.mem_univ i))
    refine ⟨fun i => P i ∪ Q i, fun i => Finset.union_subset ((hP1 i).trans hJs)
      ((hQ1 i).trans Finset.sdiff_subset), ?_, ?_⟩
    · intro x hx
      by_cases hxJ : x ∈ J
      · obtain ⟨i, hi, hi'⟩ := hP2 x hxJ
        refine ⟨i, Finset.mem_union_left _ hi, fun j hj => ?_⟩
        rcases Finset.mem_union.1 hj with h | h
        · exact hi' j h
        · exact absurd hxJ (Finset.mem_sdiff.1 (hQ1 j h)).2
      · obtain ⟨i, hi, hi'⟩ := hQ2 x (Finset.mem_sdiff.2 ⟨hx, hxJ⟩)
        refine ⟨i, Finset.mem_union_right _ hi, fun j hj => ?_⟩
        rcases Finset.mem_union.1 hj with h | h
        · exact absurd (hP1 j h) hxJ
        · exact hi' j h
    · intro i
      have hd : Disjoint (P i) (Q i) := by
        rw [Finset.disjoint_left]; intro x hx hx'
        exact (Finset.mem_sdiff.1 (hQ1 i hx')).2 (hP1 i hx)
      have h1 := hP3 i
      have h2 := hQ3 i
      rw [heq] at h1
      simp only [sup_span_union]
      rw [Finset.card_union_of_disjoint hd, heq, h2, h1]
      ring
  · push Not at hT
    obtain ⟨a, ha⟩ := hne
    -- some `U i₀` does not contain `f a`
    have h0 : ∃ i₀, f a ∉ U i₀ := by
      by_contra hcon
      push Not at hcon
      have h1 := hU {a} (by simpa using ha)
      have h2 : ∀ i, U i ⊔ span K (f '' (({a} : Finset ι) : Set ι)) = U i := by
        intro i
        rw [sup_eq_left, span_le]
        rintro _ ⟨x, hx, rfl⟩
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
        subst hx; exact hcon i
      simp only [h2, Finset.card_singleton] at h1
      omega
    obtain ⟨i₀, hi₀⟩ := h0
    let U' : Fin k → Submodule K V := fun i => if i = i₀ then U i ⊔ span K {f a} else U i
    have hU'0 : dm (U i₀ ⊔ span K {f a}) = dm (U i₀) + 1 := by
      apply le_antisymm
      · have := finrank_sup_le (U i₀) f {a}
        simpa using this
      · have : U i₀ < U i₀ ⊔ span K {f a} := by
          refine lt_of_le_of_ne le_sup_left fun h => hi₀ ?_
          rw [h]; exact (le_sup_right : _ ≤ U i₀ ⊔ span K {f a}) (mem_span_singleton_self _)
        exact dm_lt this
    have hU'le : ∀ i, U i ≤ U' i := by
      intro i; by_cases h : i = i₀ <;> simp [U', h]
    have hU's : ∑ i, dm (U' i) = ∑ i, dm (U i) + 1 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
        ← Finset.sum_erase_add (f := fun i => dm (U i)) _ (Finset.mem_univ i₀)]
      have h1 : ∑ i ∈ Finset.univ.erase i₀, dm (U' i)
          = ∑ i ∈ Finset.univ.erase i₀, dm (U i) :=
        Finset.sum_congr rfl fun i hi => by simp [U', (Finset.mem_erase.1 hi).1]
      rw [h1]
      simp only [U', ite_true, hU'0]
      ring
    have hec : (s.erase a).card < n := by
      rw [Finset.card_erase_of_mem ha, hs]
      have := Finset.card_pos.2 ⟨a, ha⟩
      omega
    obtain ⟨P, hP1, hP2, hP3⟩ := ih _ hec (s.erase a) rfl U' (by
      intro J hJ
      rcases J.eq_empty_or_nonempty with rfl | hJne
      · simp
      · have hJs : J ⊆ s := hJ.trans (Finset.erase_subset _ _)
        have hJn : J ≠ s := by rintro rfl; exact Finset.notMem_erase a _ (hJ ha)
        have h1 := lt_of_le_of_ne (hU J hJs) (hT J hJs hJne hJn)
        have h2 : ∑ i, dm (U i ⊔ span K (f '' J))
            ≤ ∑ i, dm (U' i ⊔ span K (f '' J)) :=
          Finset.sum_le_sum fun i _ => dm_mono (sup_le_sup_right (hU'le i) _)
        omega)
    have haP : ∀ i, a ∉ P i := fun i h => Finset.notMem_erase a s (hP1 i h)
    refine ⟨fun i => if i = i₀ then insert a (P i) else P i, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = i₀
      · simp only [h, ite_true]
        exact Finset.insert_subset ha ((hP1 _).trans (Finset.erase_subset _ _))
      · simp only [h, ite_false]
        exact (hP1 _).trans (Finset.erase_subset _ _)
    · intro x hx
      by_cases hxa : x = a
      · subst hxa
        refine ⟨i₀, by simp, fun j hj => ?_⟩
        by_contra h
        simp only [h, ite_false] at hj
        exact haP j hj
      · obtain ⟨i, hi, hi'⟩ := hP2 x (Finset.mem_erase.2 ⟨hxa, hx⟩)
        have h3 : ∀ j, x ∈ (if j = i₀ then insert a (P j) else P j) ↔ x ∈ P j := by
          intro j; by_cases h : j = i₀ <;> simp [h, hxa]
        exact ⟨i, (h3 i).2 hi, fun j hj => hi' j ((h3 j).1 hj)⟩
    · intro i
      by_cases h : i = i₀
      · subst h
        have h1 := hP3 i
        simp only [U', ite_true] at h1
        simp only [ite_true]
        rw [Finset.card_insert_of_notMem (haP i), Finset.coe_insert, Set.image_insert_eq,
          span_insert, ← sup_assoc, h1, hU'0]
        ring
      · have h1 := hP3 i
        simp only [U', h, ite_false] at h1
        simp only [h, ite_false]
        exact h1

/-- Splitting into independent parts. -/
theorem exists_independent_parts {k : ℕ} (f : ι → V) (s : Finset ι)
    (hU : ∀ J ⊆ s, J.card ≤ k * finrank K (span K (f '' J))) :
    ∃ P : Fin k → Finset ι, (∀ i, P i ⊆ s) ∧ (∀ x ∈ s, ∃! i, x ∈ P i) ∧
      ∀ i, LinearIndependent K (fun x : P i => f x) := by
  obtain ⟨P, h1, h2, h3⟩ := rado (K := K) f _ s rfl (fun _ : Fin k => ⊥) (by
    intro J hJ
    rw [bot_sup_eq]
    simpa [dm] using hU J hJ)
  refine ⟨P, h1, h2, fun i => ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span]
  have := h3 i
  rw [bot_sup_eq] at this
  simp only [dm, finrank_bot, zero_add] at this
  have hr : Set.range (fun x : P i => f x) = f '' (P i) := by ext x; simp
  rw [Set.finrank, Fintype.card_coe, hr, ← this]

end

/-! ### Large sets of nonzero vectors over the field with two elements -/

theorem two_pow_sub_one_le {d k : ℕ} (hk : 2 ^ d ≤ k * d + 1) : ∀ j ≤ d, 1 ≤ j → 2 ^ j ≤ k * j + 1 := by
  -- `(2 ^ j - 1) / j` grows
  have step : ∀ j, 1 ≤ j → 2 ^ (j + 1) ≤ k * (j + 1) + 1 → 2 ^ j ≤ k * j + 1 := by
    intro j hj h
    by_contra hcon
    push Not at hcon
    rw [pow_succ] at h
    have h1 : k * j + 2 ≤ 2 ^ j := hcon
    have h2 : k * j + 3 ≤ k := by nlinarith
    nlinarith
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => intro _; exact hk
  | of_succ j _ ih => intro h; exact step j h (ih (by omega))

theorem card_span {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (J : Finset V) (h0 : (0 : V) ∉ J) :
    J.card + 1 ≤ 2 ^ finrank (ZMod 2) (span (ZMod 2) (J : Set V)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := span (ZMod 2) (J : Set V))
  rw [ZMod.card] at h1
  rw [← h1, ← Finset.card_insert_of_notMem h0, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective
    (fun x => (⟨x.1, ?_⟩ : span (ZMod 2) (J : Set V))) ?_
  · rcases Finset.mem_insert.1 x.2 with h | h
    · rw [h]; exact Submodule.zero_mem _
    · exact subset_span h
  · intro x y hxy
    exact Subtype.ext (congrArg (fun z : span (ZMod 2) (J : Set V) => (z : V)) hxy)

/-- **The splitting lemma.** A set of `k * (m+1)` nonzero vectors of a space of dimension `m+1`
splits into `k` bases, if it is large. -/
theorem split_bases {m k : ℕ} (S : Finset (Fin (m + 1) → ZMod 2)) (h0 : 0 ∉ S)
    (hS : S.card = k * (m + 1)) (hk : 2 ^ m ≤ k * m + 1) :
    ∃ D : Fin k → Fin (m + 1) → (Fin (m + 1) → ZMod 2),
      (∀ j, LinearIndependent (ZMod 2) (D j)) ∧ (∀ j i, D j i ∈ S) ∧
      ∀ u ∈ S, ∃! j, ∃ i, D j i = u := by
  classical
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_independent_parts (K := ZMod 2) (k := k) (fun x => x) S (by
    intro J hJ
    have h1 := card_span J (fun h => h0 (hJ h))
    rw [Set.image_id']
    set r := finrank (ZMod 2) (span (ZMod 2) (J : Set (Fin (m + 1) → ZMod 2))) with hr
    have hrle : r ≤ m + 1 := by
      have := Submodule.finrank_le (span (ZMod 2) (J : Set (Fin (m + 1) → ZMod 2)))
      simpa using this
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at h1 ⊢; simpa using h1
    rcases hrle.eq_or_lt with h2 | h2
    · rw [h2, ← hS]; exact Finset.card_le_card hJ
    · have := two_pow_sub_one_le hk r (by omega) h
      omega)
  -- each part has at most `m+1` elements, so exactly that many
  have hle : ∀ i, (P i).card ≤ m + 1 := by
    intro i
    have := (hP3 i).fintype_card_le_finrank
    simpa using this
  have hsum : ∑ i, (P i).card = k * (m + 1) := by
    rw [← hS, ← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hP1 i hi, fun hx => (hP2 x hx).exists⟩
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      exact hij ((hP2 x (hP1 i hx)).unique hx hx')
  have hcard : ∀ i, (P i).card = m + 1 := by
    have h1 : ∑ i, (P i).card = ∑ _i : Fin k, (m + 1) := by rw [hsum]; simp
    have h2 := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).1 h1
    exact fun i => h2 i (Finset.mem_univ i)
  let E : ∀ i, Fin (m + 1) ≃ P i := fun i => (Finset.equivFinOfCardEq (hcard i)).symm
  refine ⟨fun j i => E j i, fun j => (hP3 j).comp (E j) (E j).injective, fun j i => hP1 j (E j i).2, ?_⟩
  intro u hu
  obtain ⟨j, hj, hj'⟩ := hP2 u hu
  refine ⟨j, ⟨(E j).symm ⟨u, hj⟩, by simp⟩, ?_⟩
  rintro j2 ⟨i, hi⟩
  exact hj' j2 (by rw [← hi]; exact (E j2 i).2)

end Kotzig
