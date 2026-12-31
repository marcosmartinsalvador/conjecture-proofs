import conjectures.two_round_sorting.Kernel

/-!
Words spread: the number of pairs of words of length `i` from `u` with the same end is at most `(24 r) ^ i`.
-/

namespace TwoRound

open Finset

variable {n r : ℕ}

/-- One step, for a function with small support. -/
lemma step_sq {s : Fin r → Fin n → Option (Fin n)} (hs : Inj s) {E : ℕ} (hE : Sparse s E)
    (f : Fin n → ℕ) (hf : (r + 1) * #{y | f y ≠ 0} ≤ E) :
    ∑ x, (∑ j, ∑ y, if s j y = some x then f y else 0) ^ 2 ≤ 24 * r * ∑ y, f y ^ 2 := by
  classical
  set Y : Finset (Fin n) := {y | f y ≠ 0} with hY
  -- the edges, with their heads
  set Ed : Finset ((Fin r × Fin n) × Fin n) := {e | f e.1.2 ≠ 0 ∧ s e.1.1 e.1.2 = some e.2} with hEd
  set V : Finset (Fin n) := Y ∪ Ed.image Prod.snd with hV
  have hinj1 : Set.InjOn (Prod.fst : (Fin r × Fin n) × Fin n → Fin r × Fin n) Ed := by
    rintro ⟨e, x⟩ h ⟨e', x'⟩ h' (rfl : e = e')
    simp only [hEd, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h h'
    simp only [Prod.mk.injEq, true_and]
    exact Option.some_injective _ (h.2.symm.trans h'.2)
  have hEdc : #Ed ≤ r * #Y := by
    rw [← card_image_of_injOn hinj1]
    calc #(Ed.image Prod.fst) ≤ #((univ : Finset (Fin r)) ×ˢ Y) := by
          refine card_le_card ?_
          intro e he
          obtain ⟨e', he', rfl⟩ := mem_image.mp he
          simp only [hEd, mem_filter, mem_univ, true_and] at he'
          simp [hY, he'.1]
      _ = r * #Y := by simp
  have hVc : #V ≤ E := by
    calc #V ≤ #Y + #(Ed.image Prod.snd) := card_union_le _ _
      _ ≤ #Y + r * #Y := by gcongr; exact card_image_le.trans hEdc
      _ = (r + 1) * #Y := by ring
      _ ≤ E := hf
  -- Hall's theorem hands each edge to one of its ends, six at most to each
  obtain ⟨φ, hφi, hφ⟩ : ∃ φ : Ed → Fin n × Fin 6, Function.Injective φ ∧
      ∀ e, φ e ∈ (({e.1.1.2, e.1.2} : Finset (Fin n)) ×ˢ (univ : Finset (Fin 6))) := by
    refine (all_card_le_biUnion_card_iff_exists_injective
      (fun e : Ed => (({e.1.1.2, e.1.2} : Finset (Fin n)) ×ˢ (univ : Finset (Fin 6))))).mp fun S => ?_
    set VS : Finset (Fin n) := S.biUnion fun e => {e.1.1.2, e.1.2} with hVS
    have e1 : (S.biUnion fun e : Ed => (({e.1.1.2, e.1.2} : Finset (Fin n)) ×ˢ (univ : Finset (Fin 6)))) =
        VS ×ˢ univ := by
      ext ⟨a, b⟩; simp [hVS]
    rw [e1, card_product, card_univ, Fintype.card_fin]
    have hVSV : VS ⊆ V := by
      intro x hx
      simp only [hVS, mem_biUnion, mem_insert, mem_singleton] at hx
      obtain ⟨⟨e, he⟩, _, h | h⟩ := hx
      · subst h
        have := he
        simp only [hEd, mem_filter, mem_univ, true_and] at this
        exact mem_union_left _ (by simp [hY, this.1])
      · subst h
        exact mem_union_right _ (mem_image_of_mem _ he)
    have h1 := hE VS ((card_le_card hVSV).trans hVc)
    refine le_trans ?_ (h1.trans (mul_comm _ _).le)
    have h2 : Set.InjOn (fun e : Ed => e.1.1) S := by
      intro e _ e' _ h
      exact Subtype.ext (hinj1 e.2 e'.2 h)
    rw [← card_image_of_injOn h2]
    refine card_le_card ?_
    intro p hp
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    have := e.2
    simp only [hEd, mem_filter, mem_univ, true_and] at this
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨mem_biUnion.mpr ⟨e, he, by simp⟩, e.1.2, mem_biUnion.mpr ⟨e, he, by simp⟩, this.2⟩
  -- the two kinds of edges
  have hsum : ∀ x, ∑ j, ∑ y, (if s j y = some x then f y else 0) =
      ∑ e : Ed with e.1.2 = x ∧ (φ e).1 = x, f e.1.1.2 + ∑ e : Ed with e.1.2 = x ∧ (φ e).1 ≠ x, f e.1.1.2 := by
    intro x
    have e1 : ∑ e : Ed with e.1.2 = x, f e.1.1.2 =
        ∑ e : Ed with e.1.2 = x ∧ (φ e).1 = x, f e.1.1.2 + ∑ e : Ed with e.1.2 = x ∧ (φ e).1 ≠ x, f e.1.1.2 := by
      rw [← sum_filter_add_sum_filter_not ({e : Ed | e.1.2 = x} : Finset Ed) (fun e => (φ e).1 = x),
        filter_filter, filter_filter]
    rw [← e1, ← Fintype.sum_prod_type']
    have e2 : ∑ e : Ed with e.1.2 = x, f e.1.1.2 = ∑ e ∈ Ed, if e.2 = x then f e.1.2 else 0 := by
      rw [sum_filter]
      exact sum_coe_sort Ed (fun e => if e.2 = x then f e.1.2 else 0)
    rw [e2, hEd, sum_filter, Fintype.sum_prod_type (f := fun e : (Fin r × Fin n) × Fin n =>
      if f e.1.2 ≠ 0 ∧ s e.1.1 e.1.2 = some e.2 then (if e.2 = x then f e.1.2 else 0) else 0)]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single x]
    · by_cases h0 : f p.2 = 0
      · simp [h0]
      · by_cases h : s p.1 p.2 = some x
        · rw [ite_eq_left h, ite_eq_left ⟨h0, h⟩, ite_eq_left rfl]
        · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
    · intro b _ hb
      simp [hb]
    · simp
  have htail : ∑ e : Ed, f e.1.1.2 ^ 2 ≤ r * ∑ y, f y ^ 2 := by
    rw [sum_coe_sort Ed (fun e => f e.1.2 ^ 2)]
    calc ∑ e ∈ Ed, f e.1.2 ^ 2 = ∑ p ∈ Ed.image Prod.fst, f p.2 ^ 2 := by rw [sum_image hinj1]
      _ ≤ ∑ p : Fin r × Fin n, f p.2 ^ 2 := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = r * ∑ y, f y ^ 2 := by rw [Fintype.sum_prod_type]; simp
  have hhead : ∀ x, #{e : Ed | e.1.2 = x ∧ (φ e).1 = x} ≤ 6 := by
    intro x
    calc #{e : Ed | e.1.2 = x ∧ (φ e).1 = x} ≤ #(({x} : Finset (Fin n)) ×ˢ (univ : Finset (Fin 6))) := by
          refine card_le_card_of_injOn φ ?_ hφi.injOn
          intro e he
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
          exact mem_coe.mpr (mem_product.mpr ⟨mem_singleton.mpr he.2, mem_univ _⟩)
      _ = 6 := by simp
  have hhead' : ∀ x, #{e : Ed | e.1.2 = x ∧ (φ e).1 ≠ x} ≤ r := by
    intro x
    calc #{e : Ed | e.1.2 = x ∧ (φ e).1 ≠ x} ≤ #(univ : Finset (Fin r)) := by
          refine card_le_card_of_injOn (fun e => e.1.1.1) (fun _ _ => mem_univ _) ?_
          intro e he e' he' h
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
          have h1 := e.2
          have h2 := e'.2
          simp only [hEd, mem_filter, mem_univ, true_and] at h1 h2
          simp only at h
          have h3 : e.1.1.2 = e'.1.1.2 := by
            refine hs e.1.1.1 _ _ x ?_ ?_
            · rw [h1.2, he.1]
            · rw [h, h2.2, he'.1]
          refine Subtype.ext (Prod.ext (Prod.ext h h3) (he.1.trans he'.1.symm))
      _ = r := by simp
  have htl : ∑ e : Ed with (φ e).1 ≠ e.1.2, f e.1.1.2 ^ 2 ≤ 6 * ∑ y, f y ^ 2 := by
    have h1 : ∀ e ∈ ({e : Ed | (φ e).1 ≠ e.1.2} : Finset Ed), (φ e).1 = e.1.1.2 := by
      intro e he
      have h2 := hφ e
      simp only [mem_filter, mem_univ, true_and] at he
      simp only [mem_product, mem_insert, mem_singleton, mem_univ, and_true] at h2
      exact h2.resolve_right he
    calc ∑ e : Ed with (φ e).1 ≠ e.1.2, f e.1.1.2 ^ 2
        = ∑ e : Ed with (φ e).1 ≠ e.1.2, f (φ e).1 ^ 2 := sum_congr rfl fun e he => by rw [h1 e he]
      _ = ∑ p ∈ ({e : Ed | (φ e).1 ≠ e.1.2} : Finset Ed).image φ, f p.1 ^ 2 := by rw [sum_image hφi.injOn]
      _ ≤ ∑ p : Fin n × Fin 6, f p.1 ^ 2 := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 6 * ∑ y, f y ^ 2 := by rw [Fintype.sum_prod_type]; simp [mul_sum]
  calc ∑ x, (∑ j, ∑ y, if s j y = some x then f y else 0) ^ 2
      ≤ ∑ x, (2 * (6 * ∑ e : Ed with e.1.2 = x, f e.1.1.2 ^ 2) +
          2 * (r * ∑ e : Ed with e.1.2 = x ∧ (φ e).1 ≠ x, f e.1.1.2 ^ 2)) := by
        refine sum_le_sum fun x _ => ?_
        rw [hsum x]
        have h1 : (∑ e : Ed with e.1.2 = x ∧ (φ e).1 = x, f e.1.1.2) ^ 2 ≤
            6 * ∑ e : Ed with e.1.2 = x, f e.1.1.2 ^ 2 := by
          refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul (hhead x) ?_)
          exact sum_le_sum_of_subset fun e he => by
            simp only [mem_filter, mem_univ, true_and] at he ⊢; exact he.1
        have h2 : (∑ e : Ed with e.1.2 = x ∧ (φ e).1 ≠ x, f e.1.1.2) ^ 2 ≤
            r * ∑ e : Ed with e.1.2 = x ∧ (φ e).1 ≠ x, f e.1.1.2 ^ 2 :=
          sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_right _ (hhead' x))
        have h3 := add_sq_le (a := ∑ e : Ed with e.1.2 = x ∧ (φ e).1 = x, f e.1.1.2)
          (b := ∑ e : Ed with e.1.2 = x ∧ (φ e).1 ≠ x, f e.1.1.2)
        linarith
    _ = 2 * (6 * ∑ e : Ed, f e.1.1.2 ^ 2) + 2 * (r * ∑ e : Ed with (φ e).1 ≠ e.1.2, f e.1.1.2 ^ 2) := by
        have g1 : ∑ x, ∑ e : Ed with e.1.2 = x, f e.1.1.2 ^ 2 = ∑ e : Ed, f e.1.1.2 ^ 2 :=
          sum_fiberwise _ _ _
        have g2 : ∑ x, ∑ e : Ed with e.1.2 = x ∧ (φ e).1 ≠ x, f e.1.1.2 ^ 2 =
            ∑ e : Ed with (φ e).1 ≠ e.1.2, f e.1.1.2 ^ 2 := by
          rw [← sum_fiberwise ({e : Ed | (φ e).1 ≠ e.1.2} : Finset Ed) (fun e => e.1.2)]
          refine sum_congr rfl fun x _ => ?_
          refine sum_congr ?_ fun _ _ => rfl
          ext e
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨h, h'⟩; exact ⟨by rw [h]; exact h', h⟩
          · rintro ⟨h, h'⟩; exact ⟨h', by rw [← h']; exact h⟩
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, g1, g2]
    _ ≤ 2 * (6 * (r * ∑ y, f y ^ 2)) + 2 * (r * (6 * ∑ y, f y ^ 2)) := by gcongr
    _ = 24 * r * ∑ y, f y ^ 2 := by ring

lemma W_support (s : Fin r → Fin n → Option (Fin n)) (i : ℕ) (u : Fin n) :
    #{x | W s i u x ≠ 0} ≤ r ^ i := by
  refine le_trans ?_ (W_row s i u)
  rw [card_filter]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h
  · exact Nat.one_le_iff_ne_zero.mpr h
  · exact Nat.zero_le _

lemma W_sq {s : Fin r → Fin n → Option (Fin n)} (hs : Inj s) {E : ℕ} (hE : Sparse s E) (hr : 1 ≤ r)
    (u : Fin n) (i : ℕ) (hi : 2 * r ^ i ≤ E) :
    ∑ x, W s i u x ^ 2 ≤ (24 * r) ^ i := by
  induction i with
  | zero => simp [W]
  | succ i ih =>
    have h1 : 2 * r ^ i ≤ E := by
      refine le_trans ?_ hi
      gcongr
      omega
    have h2 : (r + 1) * #{y | W s i u y ≠ 0} ≤ E := by
      calc (r + 1) * #{y | W s i u y ≠ 0} ≤ (r + 1) * r ^ i := by gcongr; exact W_support s i u
        _ ≤ 2 * r ^ (i + 1) := by rw [pow_succ]; nlinarith [Nat.one_le_pow i r hr]
        _ ≤ E := hi
    calc ∑ x, W s (i + 1) u x ^ 2 ≤ 24 * r * ∑ y, W s i u y ^ 2 := step_sq hs hE _ h2
      _ ≤ 24 * r * (24 * r) ^ i := by gcongr; exact ih h1
      _ = _ := by rw [pow_succ]; ring

end TwoRound
