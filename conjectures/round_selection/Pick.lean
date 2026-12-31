import Mathlib

/-!
Two sets of things with few edges: take out many pairs of sets with no edge between them,
each cut into levels with no edge inside a level.
-/

namespace Rounds

open Finset

variable {n : ℕ}

lemma level_count {a l q : ℕ} (hl : l < q) : #{i ∈ range (q * a) | i / a = l} = a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have : {i ∈ range (q * a) | i / a = l} = Ico (l * a) (l * a + a) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico, Nat.div_eq_iff ha]
    have h1 : (l + 1) * a ≤ q * a := Nat.mul_le_mul_right _ hl
    rw [add_mul, one_mul] at h1
    constructor
    · rintro ⟨_, h2, h3⟩; exact ⟨by omega, by omega⟩
    · rintro ⟨h2, h3⟩; exact ⟨by omega, by omega, by omega⟩
  rw [this, Nat.card_Ico]; omega

open Classical in
/-- Choose the members of the first side one by one, not next to a member of the same level,
each with few neighbours in what is left of the second side. -/
lemma pick (G : SimpleGraph (Fin n)) (C B0 : Finset (Fin n)) (Δ δ c q a : ℕ) (hc : 0 < c)
    (hin : ∀ x ∈ C, #{y ∈ C | G.Adj x y} ≤ Δ) (hB : ∀ y ∈ B0, #{x ∈ C | G.Adj x y} ≤ δ)
    (hC : c + q * a + a * Δ ≤ #C) (t : ℕ) (ht : t ≤ q * a) :
    ∃ X ⊆ C, ∃ f : Fin n → ℕ, ∃ B ⊆ B0, #X = t ∧ (∀ l, #{x ∈ X | f x = l} = #{i ∈ range t | i / a = l}) ∧
      (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → f x ≠ f y) ∧ (∀ x ∈ X, ∀ y ∈ B, ¬ G.Adj x y) ∧
      #B0 * (c - δ) ^ t ≤ #B * c ^ t := by
  induction t with
  | zero => exact ⟨∅, by simp, fun _ => 0, B0, Subset.rfl, by simp⟩
  | succ t ih =>
    obtain ⟨X, hX, f, B, hB', hcard, hlev, hprop, hno, hsize⟩ := ih (by omega)
    -- the members of the present level and their neighbours
    set Y : Finset (Fin n) := {x ∈ X | f x = t / a} with hY
    have hYa : #Y ≤ a := by
      rw [hY, hlev]
      have ha : 0 < a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h; omega
        · exact h
      have hl : t / a < q := by rw [Nat.div_lt_iff_lt_mul ha]; omega
      calc _ ≤ #{i ∈ range (q * a) | i / a = t / a} :=
            card_le_card (filter_subset_filter _ (range_subset_range.mpr (by omega)))
        _ = a := level_count hl
    set Z : Finset (Fin n) := Y.biUnion fun x => {y ∈ C | G.Adj x y} with hZ
    have hZc : #Z ≤ a * Δ := by
      refine card_biUnion_le.trans ?_
      calc _ ≤ ∑ _x ∈ Y, Δ := sum_le_sum fun x hx => hin x (hX (mem_filter.mp hx).1)
        _ = #Y * Δ := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hYa
    set P := C \ (X ∪ Z) with hP
    have h1 : c ≤ #P := by
      have a1 := le_card_sdiff (X ∪ Z) C
      have a2 := card_union_le X Z
      rw [hP]; omega
    obtain ⟨x, hx, hxB⟩ : ∃ x ∈ P, c * #{y ∈ B | G.Adj x y} ≤ δ * #B := by
      by_contra hcon
      push Not at hcon
      have h2 : ∑ x ∈ P, #{y ∈ B | G.Adj x y} ≤ δ * #B := by
        simp only [card_filter]
        rw [sum_comm]
        calc ∑ y ∈ B, ∑ x ∈ P, (if G.Adj x y then 1 else 0) ≤ ∑ _y ∈ B, δ := by
              refine sum_le_sum fun y hy => le_trans ?_ (hB y (hB' hy))
              rw [card_filter]
              exact sum_le_sum_of_subset sdiff_subset
          _ = δ * #B := by simp [mul_comm]
      have h3 : ∑ _x ∈ P, δ * #B < ∑ x ∈ P, c * #{y ∈ B | G.Adj x y} :=
        sum_lt_sum_of_nonempty (card_pos.mp (by omega)) hcon
      rw [sum_const, smul_eq_mul, ← mul_sum] at h3
      have h4 := Nat.mul_le_mul_left c h2
      have h5 := Nat.mul_le_mul_right (δ * #B) h1
      omega
    rw [hP, mem_sdiff, mem_union, not_or] at hx
    obtain ⟨hxC, hxX, hxZ⟩ := hx
    have hne : ∀ y ∈ X, y ≠ x := fun y hy h => hxX (h ▸ hy)
    refine ⟨insert x X, insert_subset hxC hX, Function.update f x (t / a), {y ∈ B | ¬ G.Adj x y},
      (filter_subset _ _).trans hB', ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hxX, hcard]
    · intro l
      have e1 : {y ∈ X | Function.update f x (t / a) y = l} = {y ∈ X | f y = l} :=
        filter_congr fun y hy => by rw [Function.update_of_ne (hne y hy)]
      rw [filter_insert, range_add_one, filter_insert, Function.update_self, e1]
      split_ifs with h
      · rw [card_insert_of_notMem (fun h' => hxX (mem_filter.mp h').1), card_insert_of_notMem (by simp), hlev]
      · exact hlev l
    · have key : ∀ y ∈ X, G.Adj x y → t / a ≠ f y := by
        intro y hy hadj h
        refine hxZ (mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hy, h.symm⟩, mem_filter.mpr ⟨hxC, hadj.symm⟩⟩)
      intro y hy z hz hadj
      rcases mem_insert.mp hy with h1 | h1 <;> rcases mem_insert.mp hz with h2 | h2
      · exact absurd (h1.trans h2.symm) hadj.ne
      · rw [h1, Function.update_self, Function.update_of_ne (hne z h2)]; exact key z h2 (h1 ▸ hadj)
      · rw [h2, Function.update_self, Function.update_of_ne (hne y h1)]; exact (key y h1 (h2 ▸ hadj).symm).symm
      · rw [Function.update_of_ne (hne y h1), Function.update_of_ne (hne z h2)]; exact hprop y h1 z h2 hadj
    · intro y hy z hz
      rw [mem_filter] at hz
      rcases mem_insert.mp hy with rfl | hy
      · exact hz.2
      · exact hno y hy z hz.1
    · have h2 := card_filter_add_card_filter_not (s := B) (fun y => G.Adj x y)
      have h3 : #B * (c - δ) ≤ #{y ∈ B | ¬ G.Adj x y} * c := by
        rw [Nat.mul_sub, ← h2, add_mul]
        have : (#{y ∈ B | G.Adj x y} + #{y ∈ B | ¬ G.Adj x y}) * δ = δ * #B := by rw [h2, mul_comm]
        rw [this]
        have : #{y ∈ B | G.Adj x y} * c = c * #{y ∈ B | G.Adj x y} := mul_comm _ _
        omega
      calc #B0 * (c - δ) ^ (t + 1) = (#B0 * (c - δ) ^ t) * (c - δ) := by ring
        _ ≤ (#B * c ^ t) * (c - δ) := Nat.mul_le_mul_right _ hsize
        _ = (#B * (c - δ)) * c ^ t := by ring
        _ ≤ (#{y ∈ B | ¬ G.Adj x y} * c) * c ^ t := Nat.mul_le_mul_right _ h3
        _ = _ := by ring

open Classical in
/-- One pair of sets with no edge between them, each with `q` levels of size `a`. -/
lemma extract (G : SimpleGraph (Fin n)) (C B0 : Finset (Fin n)) (Δ δ c q a K : ℕ) (hc : 0 < c) (hδ : δ < c)
    (hin : ∀ x ∈ C, #{y ∈ C | G.Adj x y} ≤ Δ) (hin' : ∀ x ∈ B0, #{y ∈ B0 | G.Adj x y} ≤ Δ)
    (hB : ∀ y ∈ B0, #{x ∈ C | G.Adj x y} ≤ δ)
    (hC : c + q * a + a * Δ ≤ #C) (hB0 : K * (1 + q * a + a * Δ) ≤ #B0) (hK : c ^ (q * a) ≤ K * (c - δ) ^ (q * a)) :
    ∃ X ⊆ C, ∃ Y ⊆ B0, ∃ f g : Fin n → ℕ, #X = q * a ∧ #Y = q * a ∧ (∀ l < q, #{x ∈ X | f x = l} = a) ∧
      (∀ l < q, #{x ∈ Y | g x = l} = a) ∧ (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, G.Adj x y → g x ≠ g y) ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y := by
  obtain ⟨X, hX, f, B, hBB, hXc, hf, hfp, hno, hsize⟩ := pick G C B0 Δ δ c q a hc hin hB hC _ le_rfl
  have h1 : 1 + q * a + a * Δ ≤ #B := by
    have a0 : 0 < c - δ := by omega
    have a1 : K * (1 + q * a + a * Δ) * (c - δ) ^ (q * a) ≤ #B * K * (c - δ) ^ (q * a) := by
      calc _ ≤ #B0 * (c - δ) ^ (q * a) := Nat.mul_le_mul_right _ hB0
        _ ≤ #B * c ^ (q * a) := hsize
        _ ≤ #B * (K * (c - δ) ^ (q * a)) := Nat.mul_le_mul_left _ hK
        _ = _ := by ring
    have a2 := Nat.le_of_mul_le_mul_right a1 (by positivity)
    rw [mul_comm #B K] at a2
    have a3 : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · subst h
        have : 0 < c ^ (q * a) := by positivity
        omega
      · exact h
    exact Nat.le_of_mul_le_mul_left a2 a3
  obtain ⟨Y, hY, g, _, _, hYc, hg, hgp, _, _⟩ := pick G B ∅ Δ 0 1 q a one_pos
    (fun x hx => (card_le_card (filter_subset_filter _ hBB)).trans (hin' x (hBB hx))) (by simp) h1 _ le_rfl
  exact ⟨X, hX, Y, hY.trans hBB, f, g, hXc, hYc, fun l hl => (hf l).trans (level_count hl),
    fun l hl => (hg l).trans (level_count hl), hfp, hgp, fun x hx y hy => hno x hx y (hY hy)⟩

open Classical in
/-- `J` such pairs, one after the other: `jf` is the number of the pair and `lf` the level. -/
lemma cell (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (hdis : Disjoint A B) (Δ δ c q a K : ℕ) (hc : 0 < c)
    (hδ : δ < c) (hinA : ∀ x ∈ A, #{y ∈ A | G.Adj x y} ≤ Δ) (hinB : ∀ x ∈ B, #{y ∈ B | G.Adj x y} ≤ Δ)
    (hcr : ∀ y ∈ B, #{x ∈ A | G.Adj x y} ≤ δ) (hK : c ^ (q * a) ≤ K * (c - δ) ^ (q * a)) (J : ℕ)
    (hA : J * (q * a) + (c + q * a + a * Δ) ≤ #A) (hB : J * (q * a) + K * (1 + q * a + a * Δ) ≤ #B) :
    ∃ jf lf : Fin n → ℕ, #{x ∈ A | jf x < J} ≤ J * (q * a) ∧ #{x ∈ B | jf x < J} ≤ J * (q * a) ∧
      (∀ j < J, ∀ l < q, #{x ∈ A | jf x = j ∧ lf x = l} = a ∧ #{x ∈ B | jf x = j ∧ lf x = l} = a) ∧
      ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, G.Adj x y → jf x = jf y → jf x < J → (x ∈ A ↔ y ∈ A) ∧ lf x ≠ lf y := by
  induction J with
  | zero => exact ⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp, by simp⟩
  | succ J ih =>
    rw [add_mul, one_mul] at hA hB
    obtain ⟨jf, lf, hcA, hcB, hlev, hadj⟩ := ih (by omega) (by omega)
    have e1 := card_filter_add_card_filter_not (s := A) (fun x => jf x < J)
    have e2 := card_filter_add_card_filter_not (s := B) (fun x => jf x < J)
    obtain ⟨X, hX, Y, hY, f, g, hXc, hYc, hf, hg, hfp, hgp, hno⟩ := extract G {x ∈ A | ¬ jf x < J} {x ∈ B | ¬ jf x < J}
      Δ δ c q a K hc hδ
      (fun x hx => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hinA x (mem_filter.mp hx).1))
      (fun x hx => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hinB x (mem_filter.mp hx).1))
      (fun x hx => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hcr x (mem_filter.mp hx).1))
      (by omega) (by omega) hK
    have hXA : ∀ x ∈ X, x ∈ A ∧ ¬ jf x < J := fun x hx => mem_filter.mp (hX hx)
    have hYB : ∀ x ∈ Y, x ∈ B ∧ ¬ jf x < J := fun x hx => mem_filter.mp (hY hx)
    have hAB : ∀ x ∈ A, x ∉ B := fun x hx h => disjoint_left.mp hdis hx h
    set jf' : Fin n → ℕ := fun x => if x ∈ X ∨ x ∈ Y then J else if jf x < J then jf x else J + 1 with hjf
    set lf' : Fin n → ℕ := fun x => if x ∈ X then f x else if x ∈ Y then g x else lf x with hlf
    have hold : ∀ x j, j < J → (jf' x = j ↔ jf x = j) := by
      intro x j hj
      simp only [hjf]
      split_ifs with h h'
      · have : ¬ jf x < J := by
          rcases h with h | h
          · exact (hXA x h).2
          · exact (hYB x h).2
        omega
      · rfl
      · omega
    have hnew : ∀ x, jf' x = J ↔ x ∈ X ∨ x ∈ Y := by
      intro x
      simp only [hjf]
      split_ifs with h h'
      · simp [h]
      · simp only [h, iff_false]; omega
      · simp only [h, iff_false]; omega
    have hlold : ∀ x, jf x < J → lf' x = lf x := by
      intro x hx
      have a1 : x ∉ X := fun h => (hXA x h).2 hx
      have a2 : x ∉ Y := fun h => (hYB x h).2 hx
      simp only [hlf, a1, a2, ite_false]
    refine ⟨jf', lf', ?_, ?_, fun j hj l hl => ?_, ?_⟩
    · have : {x ∈ A | jf' x < J + 1} ⊆ {x ∈ A | jf x < J} ∪ X := by
        intro x hx
        rw [mem_filter] at hx
        rw [mem_union, mem_filter]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx.2 with h | h
        · left; exact ⟨hx.1, ((hold x _ h).mp rfl) ▸ h⟩
        · rcases (hnew x).mp h with h | h
          · exact Or.inr h
          · exact absurd (hYB x h).1 (hAB x hx.1)
      have := (card_le_card this).trans (card_union_le _ _)
      rw [add_mul, one_mul]; omega
    · have : {x ∈ B | jf' x < J + 1} ⊆ {x ∈ B | jf x < J} ∪ Y := by
        intro x hx
        rw [mem_filter] at hx
        rw [mem_union, mem_filter]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx.2 with h | h
        · left; exact ⟨hx.1, ((hold x _ h).mp rfl) ▸ h⟩
        · rcases (hnew x).mp h with h | h
          · exact absurd hx.1 (hAB x (hXA x h).1)
          · exact Or.inr h
      have := (card_le_card this).trans (card_union_le _ _)
      rw [add_mul, one_mul]; omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · have key : ∀ x, (jf' x = j ∧ lf' x = l) ↔ (jf x = j ∧ lf x = l) := by
          intro x
          rw [hold x j h]
          refine and_congr_right fun hx => ?_
          rw [hlold x (hx ▸ h)]
        simp only [key]
        exact hlev j h l hl
      · constructor
        · rw [← hf l hl]; congr 1; ext x
          simp only [mem_filter, hnew]
          constructor
          · rintro ⟨hx, h | h, h'⟩
            · exact ⟨h, by simpa [hlf, h] using h'⟩
            · exact absurd (hYB x h).1 (hAB x hx)
          · rintro ⟨h, h'⟩; exact ⟨(hXA x h).1, Or.inl h, by simpa [hlf, h] using h'⟩
        · rw [← hg l hl]; congr 1; ext x
          simp only [mem_filter, hnew]
          constructor
          · rintro ⟨hx, h | h, h'⟩
            · exact absurd hx (hAB x (hXA x h).1)
            · have : x ∉ X := fun h'' => hAB x (hXA x h'').1 hx
              exact ⟨h, by simpa [hlf, h, this] using h'⟩
          · rintro ⟨h, h'⟩
            have : x ∉ X := fun h'' => hAB x (hXA x h'').1 (hYB x h).1
            exact ⟨(hYB x h).1, Or.inr h, by simpa [hlf, h, this] using h'⟩
    · intro x hx y hy hxy hj hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · have a1 := (hold x _ h).mp rfl
        have a2 := (hold y _ h).mp hj.symm
        rw [hlold x (a1 ▸ h), hlold y (a2 ▸ h)]
        exact hadj x hx y hy hxy (a1.trans a2.symm) (a1 ▸ h)
      · have a1 := (hnew x).mp h
        have a2 := (hnew y).mp (hj ▸ h)
        rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
        · refine ⟨by simp [(hXA x a1).1, (hXA y a2).1], ?_⟩
          simp only [hlf, a1, a2, ite_true]; exact hfp x a1 y a2 hxy
        · exact absurd hxy (hno x a1 y a2)
        · exact absurd hxy.symm (hno y a2 x a1)
        · have b1 : x ∉ A := fun h => hAB x h (hYB x a1).1
          have b2 : y ∉ A := fun h => hAB y h (hYB y a2).1
          have b3 : x ∉ X := fun h => b1 (hXA x h).1
          have b4 : y ∉ X := fun h => b2 (hXA y h).1
          refine ⟨by simp [b1, b2], ?_⟩
          simp only [hlf, a1, a2, b3, b4, ite_true, ite_false]; exact hgp x a1 y a2 hxy

end Rounds
