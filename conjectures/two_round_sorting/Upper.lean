import conjectures.two_round_sorting.Statement
import conjectures.two_round_sorting.Core
import conjectures.two_round_sorting.Colour
import conjectures.two_round_sorting.Rand

/-!
The two rounds. Round one asks two things that share a colour, and the pairs of a short list `T`.
Round two asks every pair that is still undecided.
-/

namespace TwoRound

open Finset

variable {n r N : ℕ}

/-- The questions of round one. -/
def G1 (c : Fin r → Fin n → Fin N) (T : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => (∃ j, c j x = c j y) ∨ (x, y) ∈ T

/-- An answer of round one. -/
def Ans (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) (x y : Fin n) : Prop := G.Adj x y ∧ σ x < σ y

/-- The questions of round two: the pairs that the answers leave undecided. -/
def G2 (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => ¬ Relation.TransGen (Ans G σ) x y ∧ ¬ Relation.TransGen (Ans G σ) y x

lemma ans_eq {G : SimpleGraph (Fin n)} {σ τ : Equiv.Perm (Fin n)} (h : SameAnswers G σ τ) : Ans G σ = Ans G τ := by
  funext x y
  exact propext (and_congr_right fun hxy => h x y hxy)

lemma ans_lt {G : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : Relation.TransGen (Ans G σ) x y) : σ x < σ y := by
  induction h with
  | single h => exact h.2
  | tail _ h ih => exact ih.trans h.2

lemma eq_of_lt_iff {σ τ : Equiv.Perm (Fin n)} (h : ∀ x y, σ x < σ y ↔ τ x < τ y) : σ = τ := by
  have h1 : ∀ σ : Equiv.Perm (Fin n), ∀ x, #{z | σ z < σ x} = (σ x : ℕ) := by
    intro σ x
    calc #{z | σ z < σ x} = #(({z | σ z < σ x} : Finset (Fin n)).map σ.toEmbedding) := (card_map _).symm
      _ = #(Iio (σ x)) := by
          congr 1; ext z
          simp only [mem_map_equiv, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply, mem_Iio]
      _ = _ := Fin.card_Iio _
  ext x
  rw [← h1 σ x, ← h1 τ x]
  simp only [h]

lemma g2_sorts (G : SimpleGraph (Fin n)) (σ τ : Equiv.Perm (Fin n)) (h1 : SameAnswers G σ τ)
    (h2 : SameAnswers (G2 G σ) σ τ) : σ = τ := by
  refine eq_of_lt_iff fun x y => ?_
  rcases eq_or_ne x y with rfl | hne
  · simp
  by_cases a1 : Relation.TransGen (Ans G σ) x y
  · exact ⟨fun _ => ans_lt (ans_eq h1 ▸ a1), fun _ => ans_lt a1⟩
  by_cases a2 : Relation.TransGen (Ans G σ) y x
  · exact ⟨fun h => absurd h (ans_lt a2).asymm, fun h => absurd h (ans_lt (ans_eq h1 ▸ a2)).asymm⟩
  exact h2 x y ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨a1, a2⟩⟩)

open Classical in
lemma g1_edges (c : Fin r → Fin n → Fin N) (T : Finset (Fin n × Fin n)) :
    (G1 c T).edgeSet.ncard ≤ #(Same c) + #T := by
  have h : (G1 c T).edgeSet ⊆ (((Same c).image fun t => s(t.2.1, t.2.2)) ∪ T.image fun t => s(t.1, t.2) :
      Finset (Sym2 (Fin n))) := by
    intro e
    induction e using Sym2.ind with | _ x y => ?_
    intro he
    rw [SimpleGraph.mem_edgeSet, G1, SimpleGraph.fromRel_adj] at he
    rw [mem_coe, mem_union, mem_image, mem_image]
    obtain ⟨hne, (⟨j, hj⟩ | hT) | (⟨j, hj⟩ | hT)⟩ := he
    · left
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(j, y, x), by simp [Same, h, hj], Sym2.eq_swap⟩
      · exact ⟨(j, x, y), by simp [Same, h, hj], rfl⟩
    · right; exact ⟨(x, y), hT, rfl⟩
    · left
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(j, y, x), by simp [Same, h, hj], Sym2.eq_swap⟩
      · exact ⟨(j, x, y), by simp [Same, h, hj], rfl⟩
    · right; exact ⟨(y, x), hT, Sym2.eq_swap⟩
  calc (G1 c T).edgeSet.ncard ≤ _ := Set.ncard_le_ncard h (Finset.finite_toSet _)
    _ = _ := Set.ncard_coe_finset _
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

/-- The colours seen from the places. -/
def cs (c : Fin r → Fin n → Fin N) (σ : Equiv.Perm (Fin n)) (j : Fin r) (p : Fin n) : Fin N := c j (σ.symm p)

lemma cs_few {c : Fin r → Fin n → Fin N} {E : ℕ} (h : FewRepeats c E) (σ : Equiv.Perm (Fin n)) :
    FewRepeats (cs c σ) E := by
  classical
  intro V hV
  have h1 := h (V.image σ.symm) (card_image_le.trans hV)
  rw [card_image_of_injective _ σ.symm.injective] at h1
  simp only [image_image] at h1
  exact h1

open Classical in
/-- The pairs of things that meet the list: what the lists of `R` look like from the things. -/
noncomputable def Un (c : Fin r → Fin n → Fin N) (l : ℕ) (σ : Equiv.Perm (Fin n)) (F : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n) :=
  (F.biUnion (R (up (cs c σ)) (dn (cs c σ)) l)).image fun q => (σ.symm q.1, σ.symm q.2)

open Classical in
lemma un_card (c : Fin r → Fin n → Fin N) (l : ℕ) (σ : Equiv.Perm (Fin n)) (F : Finset (Fin n × Fin n)) :
    #(Un c l σ F) = #(F.biUnion (R (up (cs c σ)) (dn (cs c σ)) l)) := by
  refine card_image_of_injective _ fun p q h => ?_
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  exact Prod.ext h.1 h.2

open Classical in
/-- A short list that meets every large union. -/
lemma list_exists (c : Fin r → Fin n → Fin N) (l τ t : ℕ) (hn : 0 < n) (hτ : 0 < τ)
    (h : n ^ (3 * n) * (n * n - n * τ) ^ t < (n * n) ^ t) :
    ∃ T : Finset (Fin n × Fin n), #T ≤ t ∧ ∀ (σ : Equiv.Perm (Fin n)) (F : Finset (Fin n × Fin n)), #F ≤ n →
      n * τ ≤ #(Un c l σ F) → ¬ Disjoint (Un c l σ F) T := by
  set U : Finset (Finset (Fin n × Fin n)) :=
    ((univ : Finset (Equiv.Perm (Fin n) × (Fin n → Fin n × Fin n))).image fun s => Un c l s.1 (univ.image s.2)).filter
      fun S => n * τ ≤ #S with hU
  have hUc : #U ≤ n ^ (3 * n) := by
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    calc n.factorial * (n * n) ^ n ≤ n ^ n * (n * n) ^ n := Nat.mul_le_mul_right _ (Nat.factorial_le_pow n)
      _ = n ^ (3 * n) := by rw [← sq, ← pow_mul, ← pow_add]; congr 1; ring
  have hα : Fintype.card (Fin n × Fin n) = n * n := by simp
  obtain ⟨T, hT, hall⟩ := hitting_all U (n * τ) (fun S hS => (mem_filter.mp hS).2) t (by
    rw [hα]
    exact (Nat.mul_le_mul_right _ hUc).trans_lt h)
  refine ⟨T, hT, fun σ F hF hbig => hall _ (mem_filter.mpr ⟨?_, hbig⟩)⟩
  -- a short list is the image of a function on `Fin n`
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp only [Un, biUnion_empty, image_empty, card_empty, Nat.le_zero, Nat.mul_eq_zero] at hbig
    omega
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → Fin n × Fin n, univ.image φ = F := by
    have : Nonempty F := hne.to_subtype
    have hc : Fintype.card F ≤ Fintype.card (Fin n) := by simpa using hF
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨fun i => (Function.invFun g i : F), ?_⟩
    ext p
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (Function.invFun g i).2
    · intro hp
      exact ⟨g ⟨p, hp⟩, by rw [Function.leftInverse_invFun g.injective]⟩
  exact mem_image.mpr ⟨(σ, φ), mem_univ _, by rw [hφ]⟩

lemma step_ans {c : Fin r → Fin n → Fin N} {T : Finset (Fin n × Fin n)} {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (h : Relation.ReflTransGen (CStep (cs c σ)) a b) :
    Relation.ReflTransGen (Ans (G1 c T) σ) (σ.symm a) (σ.symm b) := by
  refine Relation.ReflTransGen.lift σ.symm (fun x y hxy => ?_) _ _ h
  obtain ⟨hlt, j, hj⟩ := hxy
  refine ⟨(SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hlt.ne (σ.symm.injective h), Or.inl (Or.inl ⟨j, hj⟩)⟩, ?_⟩
  simpa using hlt

/-- A pair left undecided reaches nothing in the list. -/
lemma undecided {c : Fin r → Fin n → Fin N} {T : Finset (Fin n × Fin n)} {σ : Equiv.Perm (Fin n)} {l : ℕ}
    {p q : Fin n × Fin n} (hp : ¬ Relation.TransGen (Ans (G1 c T) σ) (σ.symm p.1) (σ.symm p.2))
    (hq : q ∈ R (up (cs c σ)) (dn (cs c σ)) l p) : (σ.symm q.1, σ.symm q.2) ∉ T := by
  classical
  intro hT
  simp only [R, mem_filter, mem_univ, true_and] at hq
  have h1 := step_ans (T := T) (up_path l p.1 q.1 hq.1.1)
  have h2 := step_ans (T := T) (dn_path l p.2 q.2 hq.2.1)
  have hlt : q.1 < q.2 := by
    rw [Fin.lt_def]; have := hq.1.2; have := hq.2.2; omega
  have h3 : Ans (G1 c T) σ (σ.symm q.1) (σ.symm q.2) :=
    ⟨(SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hlt.ne (σ.symm.injective h), Or.inl (Or.inr hT)⟩, by simpa using hlt⟩
  exact hp ((Relation.TransGen.tail' h1 h3).trans_left h2)

/-- The upper bound with all numbers left free. -/
theorem upper_comb {E l τ t : ℕ} (hn : 0 < n) (hN : 0 < N) (hr : 1 ≤ r) (hτ0 : 0 < τ)
    (ha : 8 * n * 2 ^ r * E ^ 6 ≤ N ^ 6) (hb : 2 * r ^ l ≤ E) (hc : 16 * τ * 24 ^ (2 * l) ≤ r ^ (2 * l))
    (hd : n ^ (3 * n) * (n * n - n * τ) ^ t < (n * n) ^ t) :
    ∃ S : ℕ, S * N ≤ 2 * (r * (n * n)) ∧
      SortsInTwoRounds n ((S + t + (32 * l * (2 * N * n) + 2 * (n * τ)) : ℕ) : ℝ) := by
  classical
  obtain ⟨c, hfew, hsame⟩ := colour_exists (r := r) (N := N) E hn hN ha
  obtain ⟨T, hT, hhit⟩ := list_exists c l τ t hn hτ0 hd
  refine ⟨#(Same c), hsame, G1 c T, G2 (G1 c T), fun σ τ h => ?_, g2_sorts _, fun σ => ?_⟩
  · simp only [G2, ans_eq h]
  set f := up (cs c σ) with hf
  set g := dn (cs c σ) with hg
  set Q : Finset (Fin n × Fin n) :=
    {p | p.1 < p.2 ∧ ¬ Relation.TransGen (Ans (G1 c T) σ) (σ.symm p.1) (σ.symm p.2)} with hQ
  have h1 : #Q ≤ 32 * l * (2 * N * n) + 2 * (n * τ) := by
    refine core (up_inj _) (dn_inj _) (up_sparse (cs_few hfew σ)) (dn_sparse (cs_few hfew σ)) hb hr hc
      (fun j => ?_) (fun j => ?_) Q (fun F hF hFn => ?_) fun p hp => (mem_filter.mp hp).2.1
    · push_cast; exact up_gap _ j
    · push_cast; exact dn_gap _ j
    · by_contra hcon
      push Not at hcon
      rw [← un_card] at hcon
      refine hhit σ F hFn hcon (disjoint_left.mpr fun q hq hqT => ?_)
      obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
      obtain ⟨p, hp, hpq⟩ := mem_biUnion.mp hq'
      exact undecided (mem_filter.mp (hF hp)).2.2 hpq hqT
  have h2 : (G2 (G1 c T) σ).edgeSet.ncard ≤ #Q := by
    have a1 : (G2 (G1 c T) σ).edgeSet ⊆ (Q.image fun p => s(σ.symm p.1, σ.symm p.2) : Finset (Sym2 (Fin n))) := by
      intro e
      induction e using Sym2.ind with | _ x y => ?_
      intro he
      rw [SimpleGraph.mem_edgeSet, G2, SimpleGraph.fromRel_adj] at he
      rw [mem_coe, mem_image]
      have a2 : ¬ Relation.TransGen (Ans (G1 c T) σ) x y ∧ ¬ Relation.TransGen (Ans (G1 c T) σ) y x := by
        rcases he.2 with h | h
        · exact h
        · exact ⟨h.2, h.1⟩
      rcases lt_or_gt_of_ne (fun h => he.1 (σ.injective h) : σ x ≠ σ y) with h | h
      · exact ⟨(σ x, σ y), by simp [hQ, h, a2.1], by simp⟩
      · exact ⟨(σ y, σ x), by simp [hQ, h, a2.2], by simp [Sym2.eq_swap]⟩
    calc _ ≤ _ := Set.ncard_le_ncard a1 (Finset.finite_toSet _)
      _ = _ := Set.ncard_coe_finset _
      _ ≤ _ := card_image_le
  have h3 := g1_edges c T
  exact_mod_cast (by omega : (G1 c T).edgeSet.ncard + (G2 (G1 c T) σ).edgeSet.ncard ≤
    #(Same c) + t + (32 * l * (2 * N * n) + 2 * (n * τ)))

end TwoRound
