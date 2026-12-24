import Mathlib

/-!
The local lemma in counting form (after Rosenfeld, Wanless and Wood): every point takes a value in a
finite set, an event looks at the values of a few points, and if the events at every point are
rare enough some assignment avoids all of them.
-/

open Finset Function

namespace AngRes

section Splice

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

/-- Two sets of assignments that look at disjoint sets of points are independent. -/
theorem card_inter_mul (T : Finset V) (A B : (V → Ω) → Prop)
    {_ : DecidablePred A} {_ : DecidablePred B} {_ : DecidablePred fun f => A f ∧ B f}
    (hA : ∀ f g : V → Ω, (∀ v, v ∉ T → f v = g v) → A f → A g)
    (hB : ∀ f g : V → Ω, (∀ v ∈ T, f v = g v) → B f → B g) :
    #{f : V → Ω | A f ∧ B f} * Fintype.card (V → Ω)
      = #{f : V → Ω | A f} * #{f : V → Ω | B f} := by
  rw [← Finset.card_univ, ← Finset.card_product, ← Finset.card_product]
  let σ : (V → Ω) × (V → Ω) → (V → Ω) × (V → Ω) := fun p =>
    (fun v => if v ∈ T then p.2 v else p.1 v, fun v => if v ∈ T then p.1 v else p.2 v)
  have hσ : ∀ p, σ (σ p) = p := by
    intro p
    refine Prod.ext ?_ ?_ <;> funext v <;> by_cases h : v ∈ T <;> simp [σ, h]
  refine Finset.card_bij' (fun p _ => σ p) (fun p _ => σ p) ?_ ?_ (fun p _ => hσ p) (fun p _ => hσ p)
  · rintro p hp
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
    refine ⟨hA p.1 _ ?_ hp.1, hB p.1 _ ?_ hp.2⟩
    · intro v hv; simp [σ, hv]
    · intro v hv; simp [σ, hv]
  · rintro p hp
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
    refine ⟨hA p.1 _ ?_ hp.1, hB p.2 _ ?_ hp.2⟩
    · intro v hv; simp [σ, hv]
    · intro v hv; simp [σ, hv]

end Splice

section LocalLemma

variable {V Ω ι : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [Nonempty Ω] [Fintype ι]
  (supp : ι → Finset V) (bad : ι → (V → Ω) → Prop)

open Classical in
/-- Number of assignments that avoid every event whose points all lie in `S`. -/
noncomputable def avoid (S : Finset V) : ℕ :=
  #{f : V → Ω | ∀ i, supp i ⊆ S → ¬ bad i f}

variable (P : ι → ℝ)

open Classical in
theorem avoid_step
    (hdep : ∀ i (f g : V → Ω), (∀ v ∈ supp i, f v = g v) → bad i f → bad i g)
    (hP : ∀ i, (#{f : V → Ω | bad i f} : ℝ) ≤ P i * Fintype.card (V → Ω))
    (hsum : ∀ v, ∑ i with v ∈ supp i, P i * 2 ^ #(supp i) ≤ 1) :
    ∀ n : ℕ, ∀ S : Finset V, #S = n → ∀ v, v ∉ S →
      (avoid supp bad S : ℝ) ≤ 2 * avoid supp bad (insert v S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS v hv
  -- taking away k points multiplies the count by at most 2^k
  have hdrop : ∀ T : Finset V, T ⊆ S →
      (avoid supp bad (S \ T) : ℝ) ≤ 2 ^ #T * avoid supp bad S := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha iT =>
      intro hT
      have haS : a ∈ S := hT (mem_insert_self _ _)
      have hTS : T ⊆ S := (subset_insert _ _).trans hT
      have h1 : S \ T = insert a (S \ insert a T) := by
        ext x; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨h, h'⟩; by_cases hx : x = a
          · exact Or.inl hx
          · exact Or.inr ⟨h, by simp [hx, h']⟩
        · rintro (h | ⟨h, h'⟩)
          · subst h; exact ⟨haS, ha⟩
          · exact ⟨h, fun h2 => h' (Or.inr h2)⟩
      have h2 : #(S \ insert a T) < n := by
        rw [← hS]
        refine Finset.card_lt_card ⟨sdiff_subset, fun h => ?_⟩
        have := h haS
        simp at this
      have h3 := ih _ h2 (S \ insert a T) rfl a (by simp)
      rw [← h1] at h3
      calc (avoid supp bad (S \ insert a T) : ℝ) ≤ 2 * avoid supp bad (S \ T) := h3
        _ ≤ 2 * (2 ^ #T * avoid supp bad S) := by linarith [iT hTS]
        _ = 2 ^ #(insert a T) * avoid supp bad S := by
            rw [card_insert_of_notMem ha, pow_succ]; ring
  -- the assignments lost when v is added
  have hcov : ({f : V → Ω | ∀ i, supp i ⊆ S → ¬ bad i f} : Finset (V → Ω)) ⊆
      ({f : V → Ω | ∀ i, supp i ⊆ insert v S → ¬ bad i f} : Finset (V → Ω)) ∪
      ({i | v ∈ supp i} : Finset ι).biUnion (fun i =>
        if supp i ⊆ insert v S then
          ({f : V → Ω | (∀ j, supp j ⊆ insert v S \ supp i → ¬ bad j f) ∧ bad i f} :
            Finset (V → Ω)) else ∅) := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion] at hf ⊢
    by_cases h : ∀ i, supp i ⊆ insert v S → ¬ bad i f
    · exact Or.inl h
    · push Not at h
      obtain ⟨i, hi, hbi⟩ := h
      refine Or.inr ⟨i, ?_, ?_⟩
      · by_contra hvi
        exact hf i (fun x hx => (mem_insert.1 (hi hx)).resolve_left (fun h => hvi (h ▸ hx))) hbi
      · rw [ite_eq_left hi]
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun j hj => hf j ?_, hbi⟩
        intro x hx
        have h1 := hj hx
        simp only [mem_sdiff, mem_insert] at h1
        rcases h1.1 with h2 | h2
        · exfalso
          subst h2
          by_contra
          apply h1.2
          by_contra hvi
          exact hf i (fun y hy => (mem_insert.1 (hi hy)).resolve_left (fun h => hvi (h ▸ hy))) hbi
        · exact h2
  have hcardpos : (0 : ℝ) < Fintype.card (V → Ω) := by exact_mod_cast Fintype.card_pos
  have hone : ∀ i ∈ ({i | v ∈ supp i} : Finset ι),
      ((#(if supp i ⊆ insert v S then
          ({f : V → Ω | (∀ j, supp j ⊆ insert v S \ supp i → ¬ bad j f) ∧ bad i f} :
            Finset (V → Ω)) else ∅) : ℕ) : ℝ)
        ≤ P i * 2 ^ #(supp i) * (avoid supp bad S / 2) := by
    intro i hi
    have hvi : v ∈ supp i := by simpa using hi
    have hPi : 0 ≤ P i := by
      by_contra hneg
      push Not at hneg
      have := hP i
      have h2 : P i * (Fintype.card (V → Ω) : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hcardpos
      have h3 : (0 : ℝ) ≤ #{f : V → Ω | bad i f} := by positivity
      linarith
    by_cases hi2 : supp i ⊆ insert v S
    · rw [ite_eq_left hi2]
      have h1 : #{f : V → Ω | (∀ j, supp j ⊆ insert v S \ supp i → ¬ bad j f) ∧ bad i f}
          * Fintype.card (V → Ω) = avoid supp bad (insert v S \ supp i) *
            #{f : V → Ω | bad i f} := by
        unfold avoid
        refine card_inter_mul (supp i)
          (fun f : V → Ω => ∀ j, supp j ⊆ insert v S \ supp i → ¬ bad j f) (fun f => bad i f)
          ?_ (fun f g hfg => hdep i f g hfg)
        intro f g hfg hf j hj hbj
        refine hf j hj (hdep j g f (fun x hx => (hfg x ?_).symm) hbj)
        have := hj hx
        simp only [mem_sdiff] at this
        exact this.2
      have h2 : insert v S \ supp i = S \ (supp i).erase v := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨h | h, h'⟩
          · subst h; exact absurd hvi h'
          · exact ⟨h, fun h2 => h' h2.2⟩
        · rintro ⟨h, h'⟩
          refine ⟨Or.inr h, fun h2 => h' ⟨?_, h2⟩⟩
          rintro rfl; exact hv h
      have h3 := hdrop ((supp i).erase v) (by
        intro x hx
        rw [mem_erase] at hx
        exact (mem_insert.1 (hi2 hx.2)).resolve_left hx.1)
      rw [← h2] at h3
      have h4 : (2 : ℝ) ^ #((supp i).erase v) = 2 ^ #(supp i) / 2 := by
        rw [card_erase_of_mem hvi]
        have : 0 < #(supp i) := card_pos.2 ⟨v, hvi⟩
        obtain ⟨k, hk⟩ : ∃ k, #(supp i) = k + 1 := ⟨#(supp i) - 1, by omega⟩
        rw [hk]; simp [pow_succ]
      rw [h4] at h3
      have h5 : (#{f : V → Ω | (∀ j, supp j ⊆ insert v S \ supp i → ¬ bad j f) ∧ bad i f} : ℝ)
          * Fintype.card (V → Ω) ≤ (avoid supp bad (insert v S \ supp i) : ℝ) *
            (P i * Fintype.card (V → Ω)) := by
        have : (#{f : V → Ω | (∀ j, supp j ⊆ insert v S \ supp i → ¬ bad j f) ∧ bad i f} : ℝ)
          * Fintype.card (V → Ω) = (avoid supp bad (insert v S \ supp i) : ℝ) *
            #{f : V → Ω | bad i f} := by
          exact_mod_cast h1
        rw [this]
        exact mul_le_mul_of_nonneg_left (hP i) (by positivity)
      have h6 : (#{f : V → Ω | (∀ j, supp j ⊆ insert v S \ supp i → ¬ bad j f) ∧ bad i f} : ℝ)
          ≤ (avoid supp bad (insert v S \ supp i) : ℝ) * P i := by
        rw [← mul_assoc] at h5
        exact le_of_mul_le_mul_right h5 hcardpos
      refine h6.trans ?_
      calc (avoid supp bad (insert v S \ supp i) : ℝ) * P i
          ≤ (2 ^ #(supp i) / 2 * avoid supp bad S) * P i :=
            mul_le_mul_of_nonneg_right h3 hPi
        _ = _ := by ring
    · rw [ite_eq_right hi2]
      simp only [card_empty, Nat.cast_zero]
      positivity
  have hcard : (avoid supp bad S : ℝ) ≤ avoid supp bad (insert v S) +
      ∑ i with v ∈ supp i, P i * 2 ^ #(supp i) * (avoid supp bad S / 2) := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := h1.trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h3 : (avoid supp bad S : ℝ) ≤ avoid supp bad (insert v S) +
      ∑ i with v ∈ supp i, ((#(if supp i ⊆ insert v S then
          ({f : V → Ω | (∀ j, supp j ⊆ insert v S \ supp i → ¬ bad j f) ∧ bad i f} :
            Finset (V → Ω)) else ∅) : ℕ) : ℝ) := by
      unfold avoid; exact_mod_cast h2
    exact h3.trans (add_le_add_right (Finset.sum_le_sum hone) _)
  rw [← Finset.sum_mul] at hcard
  have h7 := mul_le_mul_of_nonneg_right (hsum v)
    (by positivity : (0 : ℝ) ≤ (avoid supp bad S : ℝ) / 2)
  linarith

open Classical in
/-- **Local lemma, counting form.** -/
theorem local_lemma
    (hdep : ∀ i (f g : V → Ω), (∀ v ∈ supp i, f v = g v) → bad i f → bad i g)
    (hne : ∀ i, (supp i).Nonempty)
    (hP : ∀ i, (#{f : V → Ω | bad i f} : ℝ) ≤ P i * Fintype.card (V → Ω))
    (hsum : ∀ v, ∑ i with v ∈ supp i, P i * 2 ^ #(supp i) ≤ 1) :
    ∃ f : V → Ω, ∀ i, ¬ bad i f := by
  have hpos : ∀ S : Finset V, 0 < avoid supp bad S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      unfold avoid
      rw [card_pos]
      obtain ⟨ω⟩ := ‹Nonempty Ω›
      refine ⟨fun _ => ω, ?_⟩
      simp only [mem_filter, mem_univ, true_and]
      intro i hi
      obtain ⟨x, hx⟩ := hne i
      exact absurd (hi hx) (by simp)
    | insert v S hv iS =>
      have h := avoid_step supp bad P hdep hP hsum _ S rfl v hv
      have h2 : (0 : ℝ) < avoid supp bad S := by exact_mod_cast iS
      have h3 : (0 : ℝ) < avoid supp bad (insert v S) := by linarith
      exact_mod_cast h3
  have h := hpos univ
  unfold avoid at h
  rw [card_pos] at h
  obtain ⟨f, hf⟩ := h
  simp only [mem_filter, mem_univ, true_and] at hf
  exact ⟨f, fun i => hf i (subset_univ _)⟩

end LocalLemma

end AngRes
