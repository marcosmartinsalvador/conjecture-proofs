import conjectures.round_sorting.Pick
import conjectures.round_sorting.Fam

/-!
One round for the adversary. Level `u` of the first side is put next to level `u + v` of the second side, for a good shift `v`.
Then the pairs of `cell` become the new blocks.
-/

namespace Rounds

open Finset

variable {n : ℕ} {L : Type} [LinearOrder L]

open Classical in
/-- In the blocks `I` each side has `2 V` levels of size `a`. -/
def Shape (b : Fin n → L) (sd : Fin n → Bool) (lv : Fin n → ℕ) (I : Finset L) (V a : ℕ) : Prop :=
  ∀ β ∈ I, ∀ s : Bool, ∀ l < 2 * V, #{x | b x = β ∧ sd x = s ∧ lv x = l} = a

open Classical in
/-- The questions between the two sides after a shift by `v`. -/
noncomputable def Cross (H : SimpleGraph (Fin n)) (b : Fin n → L) (sd : Fin n → Bool) (lv : Fin n → ℕ) (V v : ℕ) :
    Finset (Fin n × Fin n) :=
  {p | H.Adj p.1 p.2 ∧ sd p.1 = false ∧ sd p.2 = true ∧ b p.1 = b p.2 ∧ lv p.1 < V ∧ lv p.2 = lv p.1 + v}

/-- Some shift is good. -/
lemma good_shift (H : SimpleGraph (Fin n)) (b : Fin n → L) (sd : Fin n → Bool) (lv : Fin n → ℕ) {V : ℕ} (hV : 0 < V) :
    ∃ v, v < V ∧ V * #(Cross H b sd lv V v) ≤ H.edgeSet.ncard := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∑ v ∈ range V, #(Cross H b sd lv V v) ≤ H.edgeSet.ncard := by
    rw [← card_biUnion]
    · rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun p => s(p.1, p.2)) ?_ ?_ (Set.toFinite _)
      · intro p hp
        simp only [coe_biUnion, Set.mem_iUnion, mem_coe, Cross, mem_filter, mem_univ, true_and] at hp
        obtain ⟨v, _, hp⟩ := hp
        exact (SimpleGraph.mem_edgeSet _).mpr hp.1
      · intro p hp q hq h
        simp only [coe_biUnion, Set.mem_iUnion, mem_coe, Cross, mem_filter, mem_univ, true_and] at hp hq
        obtain ⟨v, _, hp⟩ := hp
        obtain ⟨w, _, hq⟩ := hq
        simp only [Sym2.eq_iff] at h
        rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact Prod.ext h h'
        · have := hp.2.1; rw [h, hq.2.2.1] at this; exact absurd this (by simp)
    · intro v _ w _ hvw
      rw [Function.onFun, disjoint_left]
      intro p hp hq
      simp only [Cross, mem_filter, mem_univ, true_and] at hp hq
      have := hp.2.2.2.2.2; have := hq.2.2.2.2.2; omega
  have h2 : ∑ _v ∈ range V, H.edgeSet.ncard < ∑ v ∈ range V, V * #(Cross H b sd lv V v) :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hV⟩ fun v hv => hcon v (mem_range.mp hv)
  rw [← mul_sum, sum_const, card_range, smul_eq_mul] at h2
  exact absurd (Nat.lt_of_mul_lt_mul_left h2) (not_lt.mpr h1)

open Classical in
/-- Few things have many neighbours. -/
lemma few_high (P : Finset (Fin n × Fin n)) (δ : ℕ) : δ * #{y | δ < #{x | (x, y) ∈ P}} ≤ #P := by
  have h1 : ∑ y, #{x | (x, y) ∈ P} = #P := by
    have e : #P = #{p : Fin n × Fin n | p ∈ P} := by simp
    rw [e, card_filter, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun y _ => card_filter _ _
  calc δ * #{y | δ < #{x | (x, y) ∈ P}} = ∑ y with δ < #{x | (x, y) ∈ P}, δ := by simp [mul_comm]
    _ ≤ ∑ y with δ < #{x | (x, y) ∈ P}, #{x | (x, y) ∈ P} := sum_le_sum fun y hy => (mem_filter.mp hy).2.le
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    _ = _ := h1

open Classical in
lemma all_pairs_card (H : SimpleGraph (Fin n)) : #{p : Fin n × Fin n | H.Adj p.1 p.2} = 2 * H.edgeSet.ncard := by
  have h2 := H.sum_degrees_eq_twice_card_edges
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h2
  rw [← h2, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter]
  congr 1; ext x; simp

open Classical in
theorem refine_step {b : Fin n → L} {sd : Fin n → Bool} {lv : Fin n → ℕ} {I : Finset L} {V a : ℕ}
    (hS : Shape b sd lv I V a) (H : SimpleGraph (Fin n)) {Δ δ g V' a' K J : ℕ} (hV : 0 < V) (ha : 0 < a)
    (hδ0 : 0 < δ) (hΔ0 : 0 < Δ) (hδ : δ < g)
    (he1 : 16 * H.edgeSet.ncard ≤ V * δ * (#I * V * a)) (he2 : 32 * H.edgeSet.ncard ≤ Δ * (#I * V * a))
    (hK : g ^ (2 * V' * a') ≤ K * (g - δ) ^ (2 * V' * a'))
    (hA : 4 * (J * (2 * V' * a') + (g + 2 * V' * a' + a' * Δ)) ≤ 3 * a)
    (hB : 4 * (J * (2 * V' * a') + K * (1 + 2 * V' * a' + a' * Δ)) ≤ 3 * a) :
    ∃ (b' : Fin n → L ×ₗ ℕ ×ₗ ℕ) (lv' : Fin n → ℕ) (I' : Finset (L ×ₗ ℕ ×ₗ ℕ)), Shape b' sd lv' I' V' a' ∧
      #I * V * J ≤ 2 * #I' ∧ (∀ x y, b x < b y → b' x < b' y) ∧
      (∀ x y, b x = b y → sd x = sd y → lv x < lv y → b' x < b' y) ∧
      ∀ x y, H.Adj x y → b' x = b' y → sd x = sd y ∧ lv' x ≠ lv' y := by
  obtain ⟨v, hv, hvE⟩ := good_shift H b sd lv hV
  set P := Cross H b sd lv V v with hP
  set μ := #I * V * a with hμ
  -- things with many neighbours
  set bad1 : Finset (Fin n) := {y | δ < #{x | (x, y) ∈ P}} with hbad1
  set bad2 : Finset (Fin n) := {y | Δ < #{x | (x, y) ∈ ({p | H.Adj p.1 p.2} : Finset (Fin n × Fin n))}} with hbad2
  have hb1 : 16 * #bad1 ≤ μ := by
    have a1 := few_high P δ
    have a2 : (V * δ) * (16 * #bad1) ≤ (V * δ) * μ := by
      calc (V * δ) * (16 * #bad1) = 16 * (V * (δ * #bad1)) := by ring
        _ ≤ 16 * (V * #P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a1)
        _ ≤ 16 * H.edgeSet.ncard := Nat.mul_le_mul_left _ hvE
        _ ≤ _ := he1
    exact Nat.le_of_mul_le_mul_left a2 (by positivity)
  have hb2 : 16 * #bad2 ≤ μ := by
    have a1 := few_high ({p | H.Adj p.1 p.2} : Finset (Fin n × Fin n)) Δ
    rw [all_pairs_card] at a1
    have a2 : Δ * (16 * #bad2) ≤ Δ * μ := by
      calc Δ * (16 * #bad2) = 16 * (Δ * #bad2) := by ring
        _ ≤ 16 * (2 * H.edgeSet.ncard) := Nat.mul_le_mul_left _ a1
        _ = 32 * H.edgeSet.ncard := by ring
        _ ≤ _ := he2
    exact Nat.le_of_mul_le_mul_left a2 hΔ0
  set bad := bad1 ∪ bad2 with hbad
  have hb : 8 * #bad ≤ μ := by have := card_union_le bad1 bad2; rw [hbad]; omega
  -- the cells
  set p : Fin n → ℕ := fun x => if sd x then lv x else lv x + v with hp
  set A : L × ℕ → Finset (Fin n) := fun c => {x | b x = c.1 ∧ sd x = false ∧ lv x + v = c.2} with hAdef
  set B : L × ℕ → Finset (Fin n) := fun c => {x | b x = c.1 ∧ sd x = true ∧ lv x = c.2} with hBdef
  have hAB : ∀ c x, x ∈ A c ∪ B c ↔ (b x, p x) = c := by
    rintro ⟨β, w⟩ x
    simp only [hAdef, hBdef, hp, mem_union, mem_filter, mem_univ, true_and, Prod.mk.injEq]
    rcases sd x <;> simp
  set cells : Finset (L × ℕ) := I ×ˢ Ico v (v + V) with hcells
  have hcells_card : #cells = #I * V := by rw [hcells, card_product, Nat.card_Ico]; congr 1; omega
  have hAc : ∀ c ∈ cells, #(A c) = a := by
    rintro ⟨β, w⟩ hc
    rw [hcells, mem_product, mem_Ico] at hc
    rw [← hS β hc.1 false (w - v) (by have := hc.2; simp only at this; omega)]
    congr 1; ext x
    simp only [hAdef, mem_filter, mem_univ, true_and]
    have := hc.2; simp only at this
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    omega
  have hBc : ∀ c ∈ cells, #(B c) = a := by
    rintro ⟨β, w⟩ hc
    rw [hcells, mem_product, mem_Ico] at hc
    exact hS β hc.1 true w (by have := hc.2; simp only at this; omega)
  set GC : Finset (L × ℕ) := {c ∈ cells | 4 * #{x ∈ A c ∪ B c | x ∈ bad} ≤ a} with hGC
  have hGCc : #I * V ≤ 2 * #GC := by
    have a1 : #GC + #{c ∈ cells | ¬ 4 * #{x ∈ A c ∪ B c | x ∈ bad} ≤ a} = #cells :=
      card_filter_add_card_filter_not (s := cells) (fun c => 4 * #{x ∈ A c ∪ B c | x ∈ bad} ≤ a)
    have a2 : ∑ c ∈ cells, #{x ∈ A c ∪ B c | x ∈ bad} ≤ #bad := by
      rw [← card_biUnion]
      · refine card_le_card fun x hx => ?_
        obtain ⟨c, _, hx⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp hx).2
      · intro c _ c' _ hcc
        rw [Function.onFun, disjoint_left]
        intro x hx hx'
        exact hcc (((hAB c x).mp (mem_filter.mp hx).1).symm.trans ((hAB c' x).mp (mem_filter.mp hx').1))
    have a3 : #{c ∈ cells | ¬ 4 * #{x ∈ A c ∪ B c | x ∈ bad} ≤ a} * a ≤ 4 * #bad := by
      calc _ = ∑ _c ∈ cells with ¬ 4 * #{x ∈ A _c ∪ B _c | x ∈ bad} ≤ a, a := by simp
        _ ≤ ∑ c ∈ cells with ¬ 4 * #{x ∈ A c ∪ B c | x ∈ bad} ≤ a, 4 * #{x ∈ A c ∪ B c | x ∈ bad} :=
            sum_le_sum fun c hc => (not_le.mp (mem_filter.mp hc).2).le
        _ ≤ ∑ c ∈ cells, 4 * #{x ∈ A c ∪ B c | x ∈ bad} := sum_le_sum_of_subset (filter_subset _ _)
        _ = 4 * ∑ c ∈ cells, #{x ∈ A c ∪ B c | x ∈ bad} := (mul_sum _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ a2
    have a4 : (2 * #{c ∈ cells | ¬ 4 * #{x ∈ A c ∪ B c | x ∈ bad} ≤ a}) * a ≤ (#I * V) * a := by
      rw [mul_assoc]; rw [hμ] at hb; omega
    have a5 := Nat.le_of_mul_le_mul_right a4 ha
    rw [hcells_card] at a1
    omega
  -- the new pairs in each cell
  have hex : ∀ c, ∃ jf lf : Fin n → ℕ, c ∈ GC →
      (∀ j < J, ∀ l < 2 * V', #{x ∈ A c \ bad | jf x = j ∧ lf x = l} = a' ∧ #{x ∈ B c \ bad | jf x = j ∧ lf x = l} = a') ∧
      ∀ x ∈ (A c \ bad) ∪ (B c \ bad), ∀ y ∈ (A c \ bad) ∪ (B c \ bad), H.Adj x y → jf x = jf y → jf x < J →
        (x ∈ A c \ bad ↔ y ∈ A c \ bad) ∧ lf x ≠ lf y := by
    intro c
    by_cases hc : c ∈ GC
    swap
    · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hc⟩
    have hc1 := mem_filter.mp hc
    have hdis : Disjoint (A c) (B c) := by
      rw [disjoint_left]; intro x hx hx'
      simp only [hAdef, hBdef, mem_filter, mem_univ, true_and] at hx hx'
      have := hx.2.1; rw [hx'.2.1] at this; exact absurd this (by simp)
    have hbig : ∀ X ⊆ A c ∪ B c, #X = a → 3 * a ≤ 4 * #(X \ bad) := by
      intro X hX hXa
      have a1 : #(X \ bad) + #{x ∈ X | x ∈ bad} = a := by
        rw [← hXa, ← card_filter_add_card_filter_not (s := X) (fun x => x ∈ bad), add_comm, sdiff_eq_filter]
      have a2 : #{x ∈ X | x ∈ bad} ≤ #{x ∈ A c ∪ B c | x ∈ bad} := card_le_card (filter_subset_filter _ hX)
      have := hc1.2
      omega
    have hinner : ∀ X : Finset (Fin n), ∀ x ∈ X \ bad, #{y ∈ X \ bad | H.Adj x y} ≤ Δ := by
      intro X x hx
      have a1 : x ∉ bad2 := fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)
      simp only [hbad2, mem_filter, mem_univ, true_and, not_lt] at a1
      refine (card_le_card fun y hy => ?_).trans a1
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact hy.2.symm
    have hA3 := hbig (A c) subset_union_left (hAc c hc1.1)
    have hB3 := hbig (B c) subset_union_right (hBc c hc1.1)
    have hcr : ∀ y ∈ B c \ bad, #{x ∈ A c \ bad | H.Adj x y} ≤ δ := by
      intro y hy
      have a1 : y ∉ bad1 := fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h)
      simp only [hbad1, mem_filter, mem_univ, true_and, not_lt] at a1
      refine (card_le_card fun x hx => ?_).trans a1
      have hc2 := hc1.1
      rw [hcells, mem_product, mem_Ico] at hc2
      simp only [mem_filter, mem_sdiff, hAdef, mem_univ, true_and] at hx
      simp only [mem_sdiff, hBdef, mem_filter, mem_univ, true_and] at hy
      simp only [mem_filter, mem_univ, true_and, hP, Cross]
      obtain ⟨⟨⟨e1, e2, e3⟩, _⟩, e4⟩ := hx
      obtain ⟨⟨e5, e6, e7⟩, _⟩ := hy
      exact ⟨e4, e2, e6, e1.trans e5.symm, by omega, by omega⟩
    obtain ⟨jf, lf, _, _, h3, h4⟩ := cell H (A c \ bad) (B c \ bad) (hdis.mono sdiff_subset sdiff_subset) Δ δ g
      (2 * V') a' K (by omega) hδ (hinner _) (hinner _) hcr hK J (by omega) (by omega)
    exact ⟨jf, lf, fun _ => ⟨h3, h4⟩⟩
  choose jf lf hjl using hex
  -- the new blocks
  set ok : Fin n → Prop := fun x => (b x, p x) ∈ GC ∧ x ∉ bad ∧ jf (b x, p x) x < J with hok
  set jj : Fin n → ℕ := fun x => if ok x then jf (b x, p x) x else J + x with hjj
  have hjok : ∀ x, jj x < J ↔ ok x := by
    intro x; simp only [hjj]; split_ifs with h
    · simp only [h, iff_true]; exact h.2.2
    · simp only [h, iff_false]; omega
  have hmem : ∀ c x, x ∈ (A c \ bad) ∪ (B c \ bad) ↔ (b x, p x) = c ∧ x ∉ bad := by
    intro c x
    rw [← union_sdiff_distrib, mem_sdiff, hAB]
  have hside : ∀ c x, x ∈ (A c \ bad) ∪ (B c \ bad) → (x ∈ A c \ bad ↔ sd x = false) := by
    intro c x hx
    simp only [hAdef, hBdef, mem_union, mem_sdiff, mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with ⟨⟨h1, h2, h3⟩, h4⟩ | ⟨⟨h1, h2, h3⟩, h4⟩ <;> simp [h1, h2, h3, h4]
  refine ⟨fun x => toLex (b x, toLex (p x, jj x)), fun x => lf (b x, p x) x,
    (GC ×ˢ range J).image fun t => toLex (t.1.1, toLex (t.1.2, t.2)), ?_, ?_, ?_, ?_, ?_⟩
  · intro β' hβ' s l hl
    obtain ⟨⟨⟨β, w⟩, j⟩, hc, rfl⟩ := mem_image.mp hβ'
    rw [mem_product, mem_range] at hc
    obtain ⟨hc, hj⟩ := hc
    simp only at hc hj
    have h3 := (hjl _ hc).1 j hj l hl
    have key : ∀ x, toLex (b x, toLex (p x, jj x)) = toLex (β, toLex (w, j)) ↔
        x ∈ (A (β, w) \ bad) ∪ (B (β, w) \ bad) ∧ jf (β, w) x = j := by
      intro x
      rw [hmem]
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h4 := (hjok x).mp (h3 ▸ hj)
        have h5 : jj x = jf (b x, p x) x := by simp only [hjj, h4, ite_true]
        rw [h5, h1, h2] at h3
        exact ⟨⟨⟨h1, h2⟩, h4.2.1⟩, h3⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        have h5 : ok x := by simp only [hok, h1, h2]; exact ⟨hc, h3, h4 ▸ hj⟩
        refine ⟨h1, h2, ?_⟩
        simp only [hjj, h5, ite_true, h1, h2, h4]
    simp only
    rcases s with _ | _
    · rw [← h3.1]; congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, key]
      constructor
      · rintro ⟨⟨h1, h2⟩, h4, h5⟩
        have h6 := (hmem _ _).mp h1
        rw [h6.1] at h5
        exact ⟨(hside _ _ h1).mpr h4, h2, h5⟩
      · rintro ⟨h1, h2, h4⟩
        have h5 : x ∈ (A (β, w) \ bad) ∪ (B (β, w) \ bad) := mem_union_left _ h1
        have h6 := (hmem _ _).mp h5
        rw [h6.1]
        exact ⟨⟨h5, h2⟩, (hside _ _ h5).mp h1, h4⟩
    · rw [← h3.2]; congr 1; ext x
      simp only [mem_filter, mem_univ, true_and, key]
      constructor
      · rintro ⟨⟨h1, h2⟩, h4, h5⟩
        have h6 := (hmem _ _).mp h1
        rw [h6.1] at h5
        have h7 : x ∉ A (β, w) \ bad := fun h => by
          have := (hside _ _ h1).mp h; rw [h4] at this; exact absurd this (by simp)
        exact ⟨(mem_union.mp h1).resolve_left h7, h2, h5⟩
      · rintro ⟨h1, h2, h4⟩
        have h5 : x ∈ (A (β, w) \ bad) ∪ (B (β, w) \ bad) := mem_union_right _ h1
        have h6 := (hmem _ _).mp h5
        rw [h6.1]
        refine ⟨⟨h5, h2⟩, ?_, h4⟩
        have := (mem_sdiff.mp h1).1
        simp only [hBdef, mem_filter, mem_univ, true_and] at this
        exact this.2.1
  · rw [card_image_of_injective, card_product, card_range]
    · calc #I * V * J ≤ 2 * #GC * J := Nat.mul_le_mul_right _ hGCc
        _ = _ := by ring
    · rintro ⟨⟨β, w⟩, j⟩ ⟨⟨β', w'⟩, j'⟩ h
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      simp only [Prod.mk.injEq]; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · intro x y h
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  · intro x y h1 h2 h3
    refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h1, Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)⟩)
    simp only [hp, h2]; split_ifs <;> omega
  · intro x y hxy h
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    by_cases hx : ok x
    · have hy : ok y := (hjok y).mp (h3 ▸ (hjok x).mpr hx)
      have e1 : jj x = jf (b x, p x) x := by simp only [hjj, hx, ite_true]
      have e2 : jj y = jf (b x, p x) y := by simp only [hjj, hy, ite_true, h1, h2]
      have mx : x ∈ (A (b x, p x) \ bad) ∪ (B (b x, p x) \ bad) := (hmem _ _).mpr ⟨rfl, hx.2.1⟩
      have my : y ∈ (A (b x, p x) \ bad) ∪ (B (b x, p x) \ bad) := (hmem _ _).mpr ⟨by rw [h1, h2], hy.2.1⟩
      obtain ⟨f1, f2⟩ := (hjl _ hx.1).2 x mx y my hxy (e1.symm.trans (h3.trans e2)) hx.2.2
      rw [hside _ _ mx, hside _ _ my] at f1
      refine ⟨by clear * - f1; revert f1; cases sd x <;> cases sd y <;> simp, ?_⟩
      show lf (b x, p x) x ≠ lf (b y, p y) y
      rw [← h1, ← h2]; exact f2
    · have hy : ¬ ok y := fun hy => hx ((hjok x).mp (h3 ▸ (hjok y).mpr hy))
      simp only [hjj, hx, hy, ite_false] at h3
      exact absurd (Fin.ext (by omega) : x = y) hxy.ne

end Rounds
