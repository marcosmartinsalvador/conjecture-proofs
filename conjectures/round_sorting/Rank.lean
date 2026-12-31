import Mathlib

/-!
If in every set of things few pairs are undecided, then few things can stand at a given place.
`K` is what is known, `s` is the true order.
-/

namespace Rounds

open Finset

variable {n B : ℕ}

open Classical in
/-- Few things above `D` are known to be above fewer than `#D` things. -/
lemma far_few {K : Fin n → Fin n → Prop} (hK : ∀ x y z, K x y → K y z → K x z) (s : Fin n → ℤ)
    (hs : Function.Injective s)
    (hB : ∀ W : Finset (Fin n), #{p ∈ W ×ˢ W | s p.1 < s p.2 ∧ ¬ K p.1 p.2} ≤ #W * B)
    (D X : Finset (Fin n)) (hD : ∀ a ∈ D, ∀ b, b ∉ D → s a < s b) (hX : ∀ x ∈ X, x ∉ D ∧ #{y | K y x} < #D) :
    #X ≤ 6 * B + 1 := by
  -- a thing of `X` is known to be above few things outside `D`
  have h1 : ∀ x ∈ X, #{y | K y x ∧ y ∉ D} ≤ 2 * B := by
    intro x hx
    obtain ⟨hxD, hc⟩ := hX x hx
    set V : Finset (Fin n) := {y | K y x ∧ y ∉ D} with hV
    set U : Finset (Fin n) := {y ∈ D | ¬ K y x} with hU
    have a1 : #{y ∈ D | K y x} + #U = #D := card_filter_add_card_filter_not _
    have a2 : #{y | K y x} = #{y ∈ D | K y x} + #V := by
      rw [← card_union_of_disjoint]
      · congr 1; ext y; simp only [hV, mem_filter, mem_univ, true_and, mem_union]; tauto
      · rw [disjoint_left]; intro y hy hy'
        simp only [hV, mem_filter, mem_univ, true_and] at hy hy'; exact hy'.2 hy.1
    obtain ⟨U', hU', hcard⟩ := exists_subset_card_eq (show #V ≤ #U by omega)
    have hdis : Disjoint U' V := by
      rw [disjoint_left]; intro y hy hy'
      exact (mem_filter.mp hy').2.2 (mem_filter.mp (hU' hy)).1
    have a3 := hB (U' ∪ V)
    rw [card_union_of_disjoint hdis, hcard] at a3
    have a4 : #V * #V ≤ #{p ∈ (U' ∪ V) ×ˢ (U' ∪ V) | s p.1 < s p.2 ∧ ¬ K p.1 p.2} := by
      calc #V * #V = #(U' ×ˢ V) := by rw [card_product, hcard]
        _ ≤ _ := by
          refine card_le_card fun p hp => ?_
          rw [mem_product] at hp
          have b1 := mem_filter.mp (hU' hp.1)
          have b2 := (mem_filter.mp hp.2).2
          refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_union_left _ hp.1, mem_union_right _ hp.2⟩,
            hD _ b1.1 _ b2.2, fun h => b1.2 (hK _ _ _ h b2.1)⟩
    have a5 : #V * #V ≤ #V * (2 * B) := by
      refine (a4.trans a3).trans (le_of_eq ?_); ring
    rcases Nat.eq_zero_or_pos #V with h | h
    · omega
    · exact Nat.le_of_mul_le_mul_left a5 h
  -- pairs inside `X`
  have h2 : #{p ∈ X ×ˢ X | s p.1 < s p.2} ≤ #X * (3 * B) := by
    have a1 : #{p ∈ X ×ˢ X | s p.1 < s p.2} ≤ #{p ∈ X ×ˢ X | s p.1 < s p.2 ∧ ¬ K p.1 p.2} +
        #{p ∈ X ×ˢ X | K p.1 p.2} := by
      refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
      simp only [mem_filter, mem_union] at hp ⊢; tauto
    have a2 : #{p ∈ X ×ˢ X | K p.1 p.2} ≤ #X * (2 * B) := by
      have : #{p ∈ X ×ˢ X | K p.1 p.2} ≤ ∑ x ∈ X, #{y | K y x ∧ y ∉ D} := by
        calc _ ≤ #(X.sigma fun x => ({y | K y x ∧ y ∉ D} : Finset (Fin n))) := by
              refine card_le_card_of_injOn (fun p => ⟨p.2, p.1⟩) (fun p hp => ?_) ?_
              · simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
                simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and]
                exact ⟨hp.1.2, hp.2, (hX _ hp.1.1).1⟩
              · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
                simp only [Sigma.mk.injEq, heq_eq_eq] at h
                rw [h.1, h.2]
          _ = _ := card_sigma _ _
      refine this.trans ((sum_le_sum h1).trans (le_of_eq ?_))
      rw [sum_const, smul_eq_mul]
    have a3 := hB X
    have : #X * (3 * B) = #X * B + #X * (2 * B) := by ring
    omega
  have h3 : #X * #X ≤ 2 * #{p ∈ X ×ˢ X | s p.1 < s p.2} + #X := by
    have a1 : #{p ∈ X ×ˢ X | s p.2 < s p.1} ≤ #{p ∈ X ×ˢ X | s p.1 < s p.2} := by
      refine card_le_card_of_injOn Prod.swap (fun p hp => ?_) (Prod.swap_injective.injOn)
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    have a2 : X ×ˢ X ⊆ ({p ∈ X ×ˢ X | s p.1 < s p.2} ∪ {p ∈ X ×ˢ X | s p.2 < s p.1}) ∪ X.image fun x => (x, x) := by
      intro p hp
      simp only [mem_union, mem_filter, mem_image]
      rcases lt_trichotomy (s p.1) (s p.2) with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨p.1, (mem_product.mp hp).1, Prod.ext rfl (hs h)⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
    have a3 := (card_le_card a2).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le))
    rw [card_product] at a3
    omega
  rcases Nat.eq_zero_or_pos #X with h | h
  · omega
  · refine Nat.le_of_mul_le_mul_left ?_ h
    calc #X * #X ≤ 2 * (#X * (3 * B)) + #X := h3.trans (by omega)
      _ = _ := by ring

open Classical in
/-- The things that can stand at a place from `t0` to `t1 - 1`, as far as `K` tells. -/
noncomputable def Cand (K : Fin n → Fin n → Prop) (t0 t1 : ℕ) : Finset (Fin n) :=
  {x | #{y | K y x} < t1 ∧ #{y | K x y} < n - t0}

lemma card_below (σ : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n) : #{y | (σ y : ℕ) < t} = t := by
  calc #{y | (σ y : ℕ) < t} = #(({y | (σ y : ℕ) < t} : Finset (Fin n)).map σ.toEmbedding) := (card_map _).symm
    _ = #({z | (z : ℕ) < t} : Finset (Fin n)) := by
        congr 1; ext z
        simp only [mem_map_equiv, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
    _ = _ := by rw [Fin.card_filter_val_lt]; omega

lemma mem_cand {K : Fin n → Fin n → Prop} {σ : Equiv.Perm (Fin n)} (hKs : ∀ x y, K x y → σ x < σ y) {t0 t1 : ℕ}
    {x : Fin n} (h0 : t0 ≤ σ x) (h1 : σ x < t1) : x ∈ Cand K t0 t1 := by
  classical
  have hx := (σ x).isLt
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · calc _ ≤ #{y | (σ y : ℕ) < σ x} := card_le_card fun y hy => by
          simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hKs _ _ hy
      _ = σ x := card_below σ _ hx.le
      _ < _ := h1
  · have a1 : #{y | (σ y : ℕ) < σ x + 1} + #{y | ¬ (σ y : ℕ) < σ x + 1} = n := by
      rw [card_filter_add_card_filter_not]; simp
    rw [card_below σ _ hx] at a1
    have a2 : #{y | K x y} ≤ #{y | ¬ (σ y : ℕ) < σ x + 1} := card_le_card fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      have := Fin.lt_def.mp (hKs _ _ hy); omega
    omega

open Classical in
lemma cand_card {K : Fin n → Fin n → Prop} (hK : ∀ x y z, K x y → K y z → K x z) (σ : Equiv.Perm (Fin n))
    (hB : ∀ W : Finset (Fin n), #{p ∈ W ×ˢ W | σ p.1 < σ p.2 ∧ ¬ K p.1 p.2} ≤ #W * B) (t0 m : ℕ) :
    #(Cand K t0 (t0 + m)) ≤ m + 12 * B + 2 := by
  have hinj : Function.Injective fun x => ((σ x : ℕ) : ℤ) := fun x y h => by
    simp only [Nat.cast_inj] at h; exact σ.injective (Fin.ext h)
  -- the middle
  have h1 : #{x ∈ Cand K t0 (t0 + m) | t0 ≤ (σ x : ℕ) ∧ (σ x : ℕ) < t0 + m} ≤ m := by
    calc _ ≤ #(Ico t0 (t0 + m)) := by
          refine card_le_card_of_injOn (fun x => (σ x : ℕ)) (fun x hx => ?_) fun x _ y _ h => σ.injective (Fin.ext h)
          simp only [coe_filter, Set.mem_ofPred_eq] at hx
          simpa using hx.2
      _ = m := by simp
  -- too high
  have h2 : #{x ∈ Cand K t0 (t0 + m) | t0 + m ≤ (σ x : ℕ)} ≤ 6 * B + 1 := by
    refine far_few hK (fun x => ((σ x : ℕ) : ℤ)) hinj (fun W => ?_)
      {y | (σ y : ℕ) < t0 + m} _ (fun a ha b hb => ?_) fun x hx => ?_
    · simpa using hB W
    · simp only [mem_filter, mem_univ, true_and] at ha hb; push Not at hb; exact_mod_cast ha.trans_le hb
    · simp only [mem_filter, Cand, mem_univ, true_and] at hx ⊢
      have := (σ x).isLt
      rw [card_below σ _ (by omega)]
      exact ⟨by omega, hx.1.1⟩
  -- too low
  have h3 : #{x ∈ Cand K t0 (t0 + m) | (σ x : ℕ) < t0} ≤ 6 * B + 1 := by
    refine far_few (K := fun x y => K y x) (fun x y z h h' => hK _ _ _ h' h) (fun x => -((σ x : ℕ) : ℤ))
      (fun x y h => hinj (neg_injective h)) (fun W => ?_)
      {y | ¬ (σ y : ℕ) < t0} _ (fun a ha b hb => ?_) fun x hx => ?_
    · refine le_trans ?_ (hB W)
      refine card_le_card_of_injOn Prod.swap (fun p hp => ?_) (Prod.swap_injective.injOn)
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
      refine ⟨⟨hp.1.2, hp.1.1⟩, ?_, hp.2.2⟩
      rw [Fin.lt_def]; have := hp.2.1; omega
    · simp only [mem_filter, mem_univ, true_and, not_not] at ha hb; omega
    · simp only [mem_filter, Cand, mem_univ, true_and, not_not] at hx ⊢
      have a0 := (σ x).isLt
      have a1 : #{y | (σ y : ℕ) < t0} + #{y | ¬ (σ y : ℕ) < t0} = n := by
        rw [card_filter_add_card_filter_not]; simp
      rw [card_below σ _ (by omega)] at a1
      exact ⟨hx.2, by omega⟩
  have h4 : Cand K t0 (t0 + m) ⊆ ({x ∈ Cand K t0 (t0 + m) | t0 ≤ (σ x : ℕ) ∧ (σ x : ℕ) < t0 + m} ∪
      {x ∈ Cand K t0 (t0 + m) | t0 + m ≤ (σ x : ℕ)}) ∪ {x ∈ Cand K t0 (t0 + m) | (σ x : ℕ) < t0} := by
    intro x hx
    simp only [mem_union, mem_filter, hx, true_and]; omega
  have := (card_le_card h4).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  omega

end Rounds
