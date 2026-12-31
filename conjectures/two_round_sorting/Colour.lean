import conjectures.two_round_sorting.Next

/-!
Colourings with few repeats, by counting.
-/

namespace TwoRound

open Finset

section count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {N : ℕ}

/-- Every place in `S` repeats the colour of an earlier place in its list. -/
def Rep (B : ι → Finset ι) (S : Finset ι) (c : ι → Fin N) : Prop := ∀ i ∈ S, ∃ i' ∈ B i, c i = c i'

lemma rep_count (B : ι → Finset ι) (hB : ∀ i, ∀ i' ∈ B i, i' < i) (b : ℕ) (hb : ∀ i, #(B i) ≤ b) (S : Finset ι) :
    (open Classical in #{c : ι → Fin N | Rep B S c}) * N ^ #S ≤ b ^ #S * N ^ Fintype.card ι := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp [Rep]
  | insert m S hm ih =>
    have hmS : m ∉ S := fun h => lt_irrefl _ (hm m h)
    set X : Finset (ι → Fin N) := {c | Rep B S c} with hX
    have h1 : ({c | Rep B (insert m S) c} : Finset (ι → Fin N)) ⊆ (B m).biUnion fun i' => {c ∈ X | c m = c i'} := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      obtain ⟨i', hi', he⟩ := hc m (mem_insert_self _ _)
      simp only [mem_biUnion, mem_filter, hX, mem_univ, true_and]
      exact ⟨i', hi', fun i hi => hc i (mem_insert_of_mem hi), he⟩
    have h2 : ∀ i' ∈ B m, #{c ∈ X | c m = c i'} * N ≤ #X := by
      intro i' hi'
      have hne : i' ≠ m := (hB m i' hi').ne
      calc #{c ∈ X | c m = c i'} * N = #(({c ∈ X | c m = c i'} : Finset (ι → Fin N)) ×ˢ (univ : Finset (Fin N))) := by
            simp [card_product]
        _ ≤ #X := by
            refine card_le_card_of_injOn (fun p => Function.update p.1 m p.2) ?_ ?_
            · rintro ⟨c, k⟩ hc
              simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, hX, mem_univ, true_and, and_true] at hc ⊢
              intro i hi
              obtain ⟨i1, hi1, he⟩ := hc.1 i hi
              have a1 : i ≠ m := (hm i hi).ne
              have a2 : i1 ≠ m := ((hB i i1 hi1).trans (hm i hi)).ne
              exact ⟨i1, hi1, by simp only [Function.update_of_ne a1, Function.update_of_ne a2, he]⟩
            · rintro ⟨c, k⟩ hc ⟨c', k'⟩ hc' he
              simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, hX, mem_univ, true_and, and_true] at hc hc'
              simp only at he
              have a1 : k = k' := by have := congrFun he m; simpa using this
              have a2 : ∀ i, i ≠ m → c i = c' i := fun i hi => by
                have := congrFun he i; simpa [Function.update_of_ne hi] using this
              have a3 : c = c' := by
                funext i
                by_cases hi : i = m
                · subst hi; rw [hc.2, hc'.2, a2 i' hne]
                · exact a2 i hi
              rw [a1, a3]
    have h3 : #({c | Rep B (insert m S) c} : Finset (ι → Fin N)) * N ≤ b * #X := by
      calc #({c | Rep B (insert m S) c} : Finset (ι → Fin N)) * N
          ≤ (∑ i' ∈ B m, #{c ∈ X | c m = c i'}) * N :=
            Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
        _ = ∑ i' ∈ B m, #{c ∈ X | c m = c i'} * N := sum_mul _ _ _
        _ ≤ ∑ _i' ∈ B m, #X := sum_le_sum h2
        _ = #(B m) * #X := by simp
        _ ≤ b * #X := Nat.mul_le_mul_right _ (hb m)
    rw [card_insert_of_notMem hmS]
    calc #({c | Rep B (insert m S) c} : Finset (ι → Fin N)) * N ^ (#S + 1)
        = (#({c | Rep B (insert m S) c} : Finset (ι → Fin N)) * N) * N ^ #S := by ring
      _ ≤ (b * #X) * N ^ #S := Nat.mul_le_mul_right _ h3
      _ = b * (#X * N ^ #S) := by ring
      _ ≤ b * (b ^ #S * N ^ Fintype.card ι) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

end count

variable {n r N : ℕ}

/-- The places of `V` whose colour has been used before in `V`. -/
def Again (c : Fin n → Fin N) (V : Finset (Fin n)) : Finset (Fin n) := {x ∈ V | ∃ x' ∈ V, x' < x ∧ c x = c x'}

lemma card_le_again (c : Fin n → Fin N) (V : Finset (Fin n)) : #V ≤ #(V.image c) + #(Again c V) := by
  classical
  have h1 := card_filter_add_card_filter_not (s := V) (fun x => ∃ x' ∈ V, x' < x ∧ c x = c x')
  have h2 : #{x ∈ V | ¬ ∃ x' ∈ V, x' < x ∧ c x = c x'} ≤ #(V.image c) := by
    refine card_le_card_of_injOn c (fun x hx => ?_) ?_
    · exact mem_coe.mpr (mem_image_of_mem _ (mem_filter.mp (mem_coe.mp hx)).1)
    · intro x hx y hy h
      simp only [coe_filter, Set.mem_ofPred_eq, not_exists, not_and] at hx hy
      rcases lt_trichotomy x y with a | a | a
      · exact absurd h.symm (hy.2 x hx.1 a)
      · exact a
      · exact absurd h (hx.2 y hy.1 a)
  have : #(Again c V) = #{x ∈ V | ∃ x' ∈ V, x' < x ∧ c x = c x'} := rfl
  omega

/-- The earlier places of `V`, with the number of the colouring. -/
def Bef (V : Finset (Fin n)) (i : Fin r ×ₗ Fin n) : Finset (Fin r ×ₗ Fin n) :=
  ({x' ∈ V | x' < (ofLex i).2}).image fun x' => toLex ((ofLex i).1, x')

lemma bef_lt (V : Finset (Fin n)) (i : Fin r ×ₗ Fin n) : ∀ i' ∈ Bef V i, i' < i := by
  intro i' h
  obtain ⟨x', hx', rfl⟩ := mem_image.mp h
  have h1 : toLex ((ofLex i).1, x') < toLex ((ofLex i).1, (ofLex i).2) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, (mem_filter.mp hx').2⟩)
  simpa using h1

/-- One colouring from a function on pairs. -/
def col (f : Fin r ×ₗ Fin n → Fin N) (j : Fin r) (x : Fin n) : Fin N := f (toLex (j, x))

open Classical in
/-- Few colourings have many repeats in `V`. -/
lemma bad_count (V : Finset (Fin n)) (E : ℕ) (hV : #V ≤ E) (hN : 0 < N)
    (h : 8 * n * 2 ^ r * E ^ 6 ≤ N ^ 6) :
    #{f : Fin r ×ₗ Fin n → Fin N | ¬ r * #V ≤ ∑ j, #(V.image (col f j)) + 6 * #V} * (8 * n) ^ #V ≤ N ^ (r * n) := by
  set e := #V with he
  set Ss : Finset (Finset (Fin r ×ₗ Fin n)) :=
    ((univ : Finset (Fin r)) ×ˢ V).powerset.image (fun S => S.image toLex) with hSs
  have h1 : ({f : Fin r ×ₗ Fin n → Fin N | ¬ r * e ≤ ∑ j, #(V.image (col f j)) + 6 * e} : Finset _) ⊆
      (Ss.filter fun S => #S = 6 * e).biUnion fun S => {f | Rep (Bef V) S f} := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and, not_le] at hf
    have a1 : r * e ≤ ∑ j, #(V.image (col f j)) + ∑ j, #(Again (col f j) V) := by
      rw [← sum_add_distrib]
      calc r * e = ∑ _j : Fin r, e := by simp
        _ ≤ _ := sum_le_sum fun j _ => card_le_again (col f j) V
    set S0 : Finset (Fin r × Fin n) := {p | p.2 ∈ Again (col f p.1) V} with hS0
    have a2 : #S0 = ∑ j, #(Again (col f j) V) := by
      rw [hS0, card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [← card_filter]; congr 1; ext x; simp
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (show 6 * e ≤ #S0 by omega)
    rw [mem_biUnion]
    refine ⟨S.image toLex, mem_filter.mpr ⟨mem_image.mpr ⟨S, mem_powerset.mpr fun p hp => ?_, rfl⟩, ?_⟩, ?_⟩
    · have := hS hp
      simp only [hS0, mem_filter, mem_univ, true_and, Again] at this
      simp [this.1]
    · rw [card_image_of_injective _ toLex.injective, hSc]
    · simp only [mem_filter, mem_univ, true_and]
      intro i hi
      obtain ⟨⟨j, x⟩, hp, rfl⟩ := mem_image.mp hi
      have := hS hp
      simp only [hS0, mem_filter, mem_univ, true_and, Again] at this
      obtain ⟨-, x', hx', hlt, hc⟩ := this
      exact ⟨toLex (j, x'), mem_image.mpr ⟨x', mem_filter.mpr ⟨hx', hlt⟩, rfl⟩, hc⟩
  have h2 : ∀ S ∈ Ss.filter fun S => #S = 6 * e,
      #{f : Fin r ×ₗ Fin n → Fin N | Rep (Bef V) S f} * N ^ (6 * e) ≤ E ^ (6 * e) * N ^ (r * n) := by
    intro S hS
    have a1 := rep_count (N := N) (Bef V) (bef_lt V) E (fun i => ?_) S
    · rw [(mem_filter.mp hS).2] at a1
      have a2 : Fintype.card (Fin r ×ₗ Fin n) = r * n := by
        rw [Fintype.card_lex]; simp
      rw [a2] at a1
      convert a1
    · exact card_image_le.trans ((card_filter_le _ _).trans hV)
  have h3 : #(Ss.filter fun S => #S = 6 * e) ≤ 2 ^ (r * e) := by
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_powerset, card_product]; simp [he]
  have h4 : #{f : Fin r ×ₗ Fin n → Fin N | ¬ r * e ≤ ∑ j, #(V.image (col f j)) + 6 * e} * N ^ (6 * e) ≤
      2 ^ (r * e) * (E ^ (6 * e) * N ^ (r * n)) := by
    calc _ ≤ (∑ S ∈ Ss.filter fun S => #S = 6 * e, #{f : Fin r ×ₗ Fin n → Fin N | Rep (Bef V) S f}) * N ^ (6 * e) :=
          Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
      _ = ∑ S ∈ Ss.filter fun S => #S = 6 * e, #{f : Fin r ×ₗ Fin n → Fin N | Rep (Bef V) S f} * N ^ (6 * e) :=
          sum_mul _ _ _
      _ ≤ ∑ _S ∈ Ss.filter fun S => #S = 6 * e, E ^ (6 * e) * N ^ (r * n) := sum_le_sum h2
      _ = #(Ss.filter fun S => #S = 6 * e) * (E ^ (6 * e) * N ^ (r * n)) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ h3
  have h5 : (8 * n) ^ e * (2 ^ (r * e) * E ^ (6 * e)) ≤ N ^ (6 * e) := by
    calc (8 * n) ^ e * (2 ^ (r * e) * E ^ (6 * e)) = (8 * n * 2 ^ r * E ^ 6) ^ e := by
          rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]; ring_nf
      _ ≤ (N ^ 6) ^ e := Nat.pow_le_pow_left h e
      _ = _ := (pow_mul _ _ _).symm
  refine Nat.le_of_mul_le_mul_right (c := N ^ (6 * e)) ?_ (by positivity)
  calc _ = (#{f : Fin r ×ₗ Fin n → Fin N | ¬ r * e ≤ ∑ j, #(V.image (col f j)) + 6 * e} * N ^ (6 * e)) * (8 * n) ^ e := by ring
    _ ≤ (2 ^ (r * e) * (E ^ (6 * e) * N ^ (r * n))) * (8 * n) ^ e := Nat.mul_le_mul_right _ h4
    _ = ((8 * n) ^ e * (2 ^ (r * e) * E ^ (6 * e))) * N ^ (r * n) := by ring
    _ ≤ N ^ (6 * e) * N ^ (r * n) := Nat.mul_le_mul_right _ h5
    _ = _ := mul_comm _ _

/-- The pairs with a common colour, once for each colouring. -/
def Same (c : Fin r → Fin n → Fin N) : Finset (Fin r × Fin n × Fin n) :=
  {t | t.2.2 < t.2.1 ∧ c t.1 t.2.1 = c t.1 t.2.2}

open Classical in
lemma same_count : (∑ f : Fin r ×ₗ Fin n → Fin N, #(Same (col f))) * N ≤ r * (n * n) * N ^ (r * n) := by
  have h1 : ∑ f : Fin r ×ₗ Fin n → Fin N, #(Same (col f)) =
      ∑ t : Fin r × Fin n × Fin n, #{f : Fin r ×ₗ Fin n → Fin N | t.2.2 < t.2.1 ∧ col f t.1 t.2.1 = col f t.1 t.2.2} := by
    simp only [Same, card_filter]; exact sum_comm
  rw [h1, sum_mul]
  calc _ ≤ ∑ _t : Fin r × Fin n × Fin n, N ^ (r * n) := by
        refine sum_le_sum fun t _ => ?_
        obtain ⟨j, x, x'⟩ := t
        by_cases hlt : x' < x
        swap
        · simp [hlt]
        have a1 := rep_count (N := N) (fun i : Fin r ×ₗ Fin n => if i = toLex (j, x) then {toLex (j, x')} else ∅)
          (fun i i' hi' => by
            split_ifs at hi' with h
            · rw [mem_singleton.mp hi', h]
              exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hlt⟩)
            · simp at hi') 1 (fun i => by split_ifs <;> simp) {toLex (j, x)}
        have a2 : Fintype.card (Fin r ×ₗ Fin n) = r * n := by rw [Fintype.card_lex]; simp
        rw [a2, card_singleton, pow_one, one_pow, one_mul] at a1
        refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun f hf => ?_)) a1
        simp only [mem_filter, mem_univ, true_and] at hf ⊢
        intro i hi
        rw [mem_singleton] at hi
        subst hi
        exact ⟨toLex (j, x'), by simp, hf.2⟩
    _ = _ := by simp

open Classical in
/-- A colouring with few repeats and few pairs of one colour. -/
theorem colour_exists (E : ℕ) (hn : 0 < n) (hN : 0 < N) (h : 8 * n * 2 ^ r * E ^ 6 ≤ N ^ 6) :
    ∃ c : Fin r → Fin n → Fin N, FewRepeats c E ∧ #(Same c) * N ≤ 2 * (r * (n * n)) := by
  set M : ℕ := N ^ (r * n) with hM
  have hM0 : 0 < M := by positivity
  have hcard : Fintype.card (Fin r ×ₗ Fin n → Fin N) = M := by
    rw [Fintype.card_fun, Fintype.card_lex]; simp [hM]
  -- the colourings with many repeats
  set X : Finset (Fin r ×ₗ Fin n → Fin N) := {f | ¬ FewRepeats (col f) E} with hX
  set Y : Finset (Fin r ×ₗ Fin n → Fin N) := {f | ¬ #(Same (col f)) * N ≤ 2 * (r * (n * n))} with hY
  have hXc : 2 * #X < M := by
    have a1 : X ⊆ ((univ : Finset (Finset (Fin n))).filter fun V => V ≠ ∅ ∧ #V ≤ E).biUnion fun V =>
        {f | ¬ r * #V ≤ ∑ j, #(V.image (col f j)) + 6 * #V} := by
      intro f hf
      simp only [hX, mem_filter, mem_univ, true_and, FewRepeats, not_forall] at hf
      obtain ⟨V, hV, hf⟩ := hf
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      refine ⟨V, ⟨?_, hV⟩, hf⟩
      rintro rfl; simp at hf
    have a2 : (#X : ℝ) ≤ ∑ V ∈ (univ : Finset (Finset (Fin n))).filter (fun V => V ≠ ∅ ∧ #V ≤ E),
        (M : ℝ) * (1 / (8 * n)) ^ #V := by
      have b1 := (card_le_card a1).trans card_biUnion_le
      refine (Nat.cast_le.mpr b1).trans ?_
      rw [Nat.cast_sum]
      refine sum_le_sum fun V hV => ?_
      have b2 := bad_count (r := r) (N := N) V E (mem_filter.mp hV).2.2 hN h
      have b3 : ((#{f : Fin r ×ₗ Fin n → Fin N | ¬ r * #V ≤ ∑ j, #(V.image (col f j)) + 6 * #V} : ℕ) : ℝ) *
          (8 * n) ^ #V ≤ M := by exact_mod_cast b2
      have b4 : (0 : ℝ) < (8 * n) ^ #V := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ b4]
      exact b3
    have a3 : ∑ V ∈ (univ : Finset (Finset (Fin n))).filter (fun V => V ≠ ∅ ∧ #V ≤ E),
        (M : ℝ) * (1 / (8 * n)) ^ #V ≤ M * ((1 + 1 / (8 * n)) ^ n - 1) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have b1 : ∑ V : Finset (Fin n), (1 / (8 * n) : ℝ) ^ #V = (1 + 1 / (8 * n)) ^ n := by
        have := Finset.sum_pow_mul_eq_add_pow (1 / (8 * n) : ℝ) 1 (univ : Finset (Fin n))
        simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at this
        rw [this, add_comm]
      rw [← b1, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
      simp only [card_empty, pow_zero, add_sub_cancel_left]
      refine sum_le_sum_of_subset_of_nonneg (fun V hV => ?_) fun _ _ _ => by positivity
      exact mem_erase.mpr ⟨(mem_filter.mp hV).2.1, mem_univ _⟩
    have a4 : (1 + 1 / (8 * n : ℝ)) ^ n ≤ Real.exp (1 / 8) := by
      have b1 : 1 + 1 / (8 * n : ℝ) ≤ Real.exp (1 / (8 * n)) := by
        have := Real.add_one_le_exp (1 / (8 * n : ℝ)); linarith
      calc (1 + 1 / (8 * n : ℝ)) ^ n ≤ Real.exp (1 / (8 * n)) ^ n := pow_le_pow_left₀ (by positivity) b1 n
        _ = Real.exp (1 / 8) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
    have a5 : Real.exp (1 / 8) < 3 / 2 := by
      have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 8) (by norm_num) (by norm_num)
      refine this.trans_lt (by norm_num)
    have a6 : (2 * #X : ℝ) < M := by
      have b1 : (0 : ℝ) < M := by exact_mod_cast hM0
      have b2 := a2.trans a3
      nlinarith
    exact_mod_cast a6
  have hYc : 2 * #Y ≤ M := by
    by_cases hr : r * (n * n) = 0
    · have : Y = ∅ := by
        rw [hY, filter_eq_empty_iff]
        intro f _
        have b1 : #(Same (col f)) = 0 := by
          have : #(Same (col f)) ≤ #(univ : Finset (Fin r × Fin n × Fin n)) := card_le_card (subset_univ _)
          simp only [card_univ, Fintype.card_prod, Fintype.card_fin, hr] at this
          omega
        simp [b1]
      rw [this]; simp
    have a1 : #Y * (2 * (r * (n * n))) ≤ (∑ f : Fin r ×ₗ Fin n → Fin N, #(Same (col f))) * N := by
      calc #Y * (2 * (r * (n * n))) = ∑ _f ∈ Y, 2 * (r * (n * n)) := by simp
        _ ≤ ∑ f ∈ Y, #(Same (col f)) * N := by
          refine sum_le_sum fun f hf => ?_
          have := (mem_filter.mp hf).2; omega
        _ ≤ ∑ f, #(Same (col f)) * N := sum_le_sum_of_subset (subset_univ _)
        _ = _ := (sum_mul _ _ _).symm
    have a2 := a1.trans same_count
    refine Nat.le_of_mul_le_mul_right (c := r * (n * n)) ?_ (Nat.pos_of_ne_zero hr)
    calc 2 * #Y * (r * (n * n)) = #Y * (2 * (r * (n * n))) := by ring
      _ ≤ r * (n * n) * M := a2
      _ = _ := mul_comm _ _
  obtain ⟨f, hf⟩ : ∃ f, f ∉ X ∪ Y := by
    by_contra hcon
    push Not at hcon
    have : #(univ : Finset (Fin r ×ₗ Fin n → Fin N)) ≤ #(X ∪ Y) := card_le_card fun f _ => hcon f
    rw [card_univ, hcard] at this
    have := card_union_le X Y
    omega
  simp only [hX, hY, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hf
  exact ⟨col f, hf⟩

end TwoRound
