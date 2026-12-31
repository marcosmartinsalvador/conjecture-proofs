import conjectures.two_round_sorting.Lower

/-!
Finding the blocks in a graph with few edges.
-/

namespace TwoRound

open Finset

variable {n : ℕ}

open Classical in
/-- Choose the members of the first side one by one, each with few neighbours in what is left of the second. -/
lemma pick (G : SimpleGraph (Fin n)) (C B0 : Finset (Fin n)) (Δ q s : ℕ) (hq : 0 < q)
    (hB : ∀ y ∈ B0, #{x | G.Adj x y} ≤ Δ) (hC : q + s ≤ #C) (t : ℕ) (ht : t ≤ s) :
    ∃ A ⊆ C, ∃ B ⊆ B0, #A = t ∧ (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∧ #B0 * (q - Δ) ^ t ≤ #B * q ^ t := by
  induction t with
  | zero => exact ⟨∅, by simp, B0, Subset.rfl, by simp⟩
  | succ t ih =>
    obtain ⟨A, hA, B, hB', hcard, hno, hsize⟩ := ih (by omega)
    have h1 : q ≤ #(C \ A) := by
      have := le_card_sdiff A C; omega
    obtain ⟨a, ha, haB⟩ : ∃ a ∈ C \ A, q * #{y ∈ B | G.Adj a y} ≤ Δ * #B := by
      by_contra hcon
      push Not at hcon
      have h2 : ∑ a ∈ C \ A, #{y ∈ B | G.Adj a y} ≤ Δ * #B := by
        simp only [card_filter]
        rw [sum_comm]
        calc ∑ y ∈ B, ∑ a ∈ C \ A, (if G.Adj a y then 1 else 0) ≤ ∑ _y ∈ B, Δ := by
              refine sum_le_sum fun y hy => le_trans ?_ (hB y (hB' hy))
              rw [card_filter]
              exact sum_le_sum_of_subset (subset_univ _)
          _ = Δ * #B := by simp [mul_comm]
      have h3 : ∑ _a ∈ C \ A, Δ * #B < ∑ a ∈ C \ A, q * #{y ∈ B | G.Adj a y} :=
        sum_lt_sum_of_nonempty (card_pos.mp (by omega)) hcon
      rw [sum_const, smul_eq_mul, ← mul_sum] at h3
      have h4 := Nat.mul_le_mul_left q h2
      have h5 := Nat.mul_le_mul_right (Δ * #B) h1
      omega
    rw [mem_sdiff] at ha
    refine ⟨insert a A, insert_subset ha.1 hA, {y ∈ B | ¬ G.Adj a y}, (filter_subset _ _).trans hB', ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem ha.2, hcard]
    · intro x hx y hy
      rw [mem_filter] at hy
      rcases mem_insert.mp hx with rfl | hx
      · exact hy.2
      · exact hno x hx y hy.1
    · have h2 := card_filter_add_card_filter_not (s := B) (fun y => G.Adj a y)
      have h3 : #B * (q - Δ) ≤ #{y ∈ B | ¬ G.Adj a y} * q := by
        rw [Nat.mul_sub, ← h2, add_mul]
        have : (#{y ∈ B | G.Adj a y} + #{y ∈ B | ¬ G.Adj a y}) * Δ = Δ * #B := by rw [h2, mul_comm]
        rw [this]
        have : #{y ∈ B | G.Adj a y} * q = q * #{y ∈ B | G.Adj a y} := mul_comm _ _
        omega
      calc #B0 * (q - Δ) ^ (t + 1) = (#B0 * (q - Δ) ^ t) * (q - Δ) := by ring
        _ ≤ (#B * q ^ t) * (q - Δ) := Nat.mul_le_mul_right _ hsize
        _ = (#B * (q - Δ)) * q ^ t := by ring
        _ ≤ (#{y ∈ B | ¬ G.Adj a y} * q) * q ^ t := Nat.mul_le_mul_right _ h3
        _ = _ := by ring

open Classical in
/-- Few things have many neighbours. -/
lemma few_high (G : SimpleGraph (Fin n)) (Δ q : ℕ) (h : 2 * G.edgeSet.ncard ≤ Δ * q) :
    #{y | Δ < #{x | G.Adj x y}} ≤ q := by
  have h1 : ∑ y, #{x | G.Adj x y} = 2 * G.edgeSet.ncard := by
    have h2 := G.sum_degrees_eq_twice_card_edges
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h2
    rw [← h2]
    refine sum_congr rfl fun y _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext x; simp [G.adj_comm]
  have h2 : #{y | Δ < #{x | G.Adj x y}} * (Δ + 1) ≤ ∑ y, #{x | G.Adj x y} := by
    calc #{y | Δ < #{x | G.Adj x y}} * (Δ + 1) = ∑ y with Δ < #{x | G.Adj x y}, (Δ + 1) := by simp
      _ ≤ ∑ y with Δ < #{x | G.Adj x y}, #{x | G.Adj x y} := sum_le_sum fun y hy => (mem_filter.mp hy).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  by_contra hcon
  have h3 : (q + 1) * (Δ + 1) ≤ #{y | Δ < #{x | G.Adj x y}} * (Δ + 1) := Nat.mul_le_mul_right _ (by omega)
  have h4 : (q + 1) * (Δ + 1) = Δ * q + q + Δ + 1 := by ring
  omega

open Classical in
lemma exists_blocks (G : SimpleGraph (Fin n)) (Δ q s : ℕ) (hq : 0 < q) (hs : s ≤ q)
    (he : 2 * G.edgeSet.ncard ≤ Δ * q) (hΔ : s * q ^ s ≤ q * (q - Δ) ^ s) (k : ℕ) (hk : 2 * s * k + 3 * q ≤ n + 2 * s) :
    ∃ (b : Fin n → ℕ) (sd : Fin n → Bool), Blocks G b sd k ∧ (∀ x, b x ≤ k) ∧
      (∀ i < k, #{x | b x = i ∧ sd x = false} = s) ∧ ∀ i < k, #{x | b x = i ∧ sd x = true} = s := by
  induction k with
  | zero => exact ⟨fun _ => 0, fun _ => false, ⟨by simp⟩, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨b, sd, hB, hbk, h0, h1⟩ := ih (by rw [mul_add] at hk; omega)
    set C : Finset (Fin n) := {x | b x = k} with hC
    have hCcard : 3 * q ≤ #C := by
      have e1 : #({x | b x = k} : Finset (Fin n)) + #({x | ¬ b x = k} : Finset (Fin n)) = n := by
        rw [card_filter_add_card_filter_not]; simp
      have e2 : ({x | ¬ b x = k} : Finset (Fin n)) ⊆ (range k).biUnion fun i =>
          (({x | b x = i ∧ sd x = false} : Finset (Fin n)) ∪ ({x | b x = i ∧ sd x = true} : Finset (Fin n))) := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        have := hbk x
        simp only [mem_biUnion, mem_range, mem_union, mem_filter, mem_univ, true_and]
        refine ⟨b x, by omega, ?_⟩
        rcases sd x <;> simp
      have e3 : #({x | ¬ b x = k} : Finset (Fin n)) ≤ k * (s + s) := by
        refine (card_le_card e2).trans (card_biUnion_le.trans ?_)
        calc _ ≤ ∑ _i ∈ range k, (s + s) := by
              refine sum_le_sum fun i hi => (card_union_le _ _).trans ?_
              rw [h0 i (mem_range.mp hi), h1 i (mem_range.mp hi)]
          _ = k * (s + s) := by simp
      have e4 : 2 * s * (k + 1) = k * (s + s) + 2 * s := by ring
      rw [hC]; omega
    -- the second side is taken from things with few neighbours
    have hlow : q ≤ #{y ∈ C | #{x | G.Adj x y} ≤ Δ} := by
      have e1 := card_filter_add_card_filter_not (s := C) (fun y => #{x | G.Adj x y} ≤ Δ)
      have e2 : #{y ∈ C | ¬ #{x | G.Adj x y} ≤ Δ} ≤ q := by
        refine (card_le_card fun y hy => ?_).trans (few_high G Δ q he)
        simp only [mem_filter, not_le, mem_univ, true_and] at hy ⊢; exact hy.2
      omega
    obtain ⟨B0, hB0, hB0c⟩ := exists_subset_card_eq hlow
    obtain ⟨A, hA, B1, hB1, hAc, hno, hsize⟩ := pick G (C \ B0) B0 Δ q s hq
      (fun y hy => (mem_filter.mp (hB0 hy)).2) (by have := le_card_sdiff B0 C; omega) s le_rfl
    have hB1c : s ≤ #B1 := by
      rw [hB0c] at hsize
      exact Nat.le_of_mul_le_mul_right (hΔ.trans hsize) (by positivity)
    obtain ⟨B, hBB, hBc⟩ := exists_subset_card_eq hB1c
    have hAC : ∀ x ∈ A, b x = k := fun x hx => by
      have := (mem_sdiff.mp (hA hx)).1; simpa [hC] using this
    have hBC : ∀ x ∈ B, b x = k := fun x hx => by
      have := (mem_filter.mp (hB0 (hB1 (hBB hx)))).1; simpa [hC] using this
    have hdis : ∀ x ∈ A, x ∉ B := fun x hx h => (mem_sdiff.mp (hA hx)).2 (hB1 (hBB h))
    set b' : Fin n → ℕ := fun x => if b x = k ∧ x ∉ A ∧ x ∉ B then k + 1 else b x with hb'
    set sd' : Fin n → Bool := fun x => if x ∈ B then true else if x ∈ A then false else sd x with hsd'
    have old : ∀ x, b x < k → b' x = b x ∧ sd' x = sd x := by
      intro x hx
      have a1 : x ∉ A := fun h => by have := hAC x h; omega
      have a2 : x ∉ B := fun h => by have := hBC x h; omega
      simp only [hb', hsd', a1, a2, ite_false]
      exact ⟨by rw [ite_eq_right (by omega)], trivial⟩
    have blt : ∀ x i, i < k → (b' x = i ↔ b x = i) := by
      intro x i hi
      simp only [hb']
      split_ifs with h
      · omega
      · rfl
    have bk : ∀ x, b' x = k ↔ x ∈ A ∨ x ∈ B := by
      intro x
      simp only [hb']
      split_ifs with h
      · constructor
        · intro h'; omega
        · rintro (h' | h')
          · exact absurd h' h.2.1
          · exact absurd h' h.2.2
      · constructor
        · intro h'; by_contra hc; push Not at hc; exact h ⟨h', hc⟩
        · rintro (h' | h')
          · exact hAC x h'
          · exact hBC x h'
    refine ⟨b', sd', ⟨?_⟩, ?_, ?_, ?_⟩
    · intro x y hxy hx hsx hsy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | hx
      · have ex := (blt x _ hx).mp rfl
        have ey := (blt y _ hx).mp hxy.symm
        have ox := old x (ex ▸ hx)
        have oy := old y (ey ▸ hx)
        exact hB.noedge x y (ex.trans ey.symm) (ex ▸ hx) (ox.2 ▸ hsx) (oy.2 ▸ hsy)
      · have a1 := (bk x).mp hx
        have a2 := (bk y).mp (hxy ▸ hx)
        have a3 : x ∈ A := by
          rcases a1 with h | h
          · exact h
          · simp [hsd', h] at hsx
        have a4 : y ∈ B := by
          rcases a2 with h | h
          · simp [hsd', h, hdis y h] at hsy
          · exact h
        exact hno x a3 y (hBB a4)
    · intro x
      simp only [hb']
      split_ifs with h
      · exact le_rfl
      · exact (hbk x).trans (Nat.le_succ _)
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [← h0 i hi]
        congr 1; ext x
        simp only [mem_filter, mem_univ, true_and, blt x i hi]
        refine and_congr_right fun hx => ?_
        rw [(old x (hx ▸ hi)).2]
      · rw [← hAc]
        congr 1; ext x
        simp only [mem_filter, mem_univ, true_and, bk]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact h
          · simp [hsd', h] at h'
        · intro h; exact ⟨Or.inl h, by simp [hsd', h, hdis x h]⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [← h1 i hi]
        congr 1; ext x
        simp only [mem_filter, mem_univ, true_and, blt x i hi]
        refine and_congr_right fun hx => ?_
        rw [(old x (hx ▸ hi)).2]
      · rw [← hBc]
        congr 1; ext x
        simp only [mem_filter, mem_univ, true_and, bk]
        constructor
        · rintro ⟨h | h, h'⟩
          · simp [hsd', h, hdis x h] at h'
          · exact h
        · intro h; exact ⟨Or.inr h, by simp [hsd', h]⟩

/-- The lower bound with all numbers left free. -/
theorem lower_comb {G : SimpleGraph (Fin n)} {H : Equiv.Perm (Fin n) → SimpleGraph (Fin n)}
    (h1 : ∀ σ τ, SameAnswers G σ τ → H σ = H τ)
    (h2 : ∀ σ τ, SameAnswers G σ τ → SameAnswers (H σ) σ τ → σ = τ)
    (Δ q s k : ℕ) (hq : 0 < q) (hs : s ≤ q) (he : 2 * G.edgeSet.ncard ≤ Δ * q)
    (hΔ : s * q ^ s ≤ q * (q - Δ) ^ s) (hk : 2 * s * k + 3 * q ≤ n + 2 * s) :
    ∃ σ, k * s ^ 2 ≤ (H σ).edgeSet.ncard := by
  classical
  obtain ⟨b, sd, hB, -, c0, c1⟩ := exists_blocks G Δ q s hq hs he hΔ k hk
  obtain ⟨σ, hσ⟩ := must_ask h1 h2 hB
  refine ⟨σ, ?_⟩
  set P : Finset (Σ _ : ℕ, Fin n × Fin n) := (range k).sigma fun i =>
    ({x | b x = i ∧ sd x = false} : Finset (Fin n)) ×ˢ ({x | b x = i ∧ sd x = true} : Finset (Fin n)) with hP
  have hPc : #P = k * s ^ 2 := by
    rw [hP, card_sigma]
    calc _ = ∑ _i ∈ range k, s ^ 2 := by
          refine sum_congr rfl fun i hi => ?_
          rw [card_product, c0 i (mem_range.mp hi), c1 i (mem_range.mp hi), sq]
      _ = _ := by simp
  rw [← hPc, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun p => s(p.2.1, p.2.2)) ?_ ?_ (Set.toFinite _)
  · rintro ⟨i, x, y⟩ h
    simp only [hP, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_product, mem_filter, mem_univ, true_and] at h
    simp only [SimpleGraph.mem_edgeSet]
    exact hσ x y (h.2.1.1.trans h.2.2.1.symm) (h.2.1.1 ▸ h.1) h.2.1.2 h.2.2.2
  · rintro ⟨i, x, y⟩ h ⟨i', x', y'⟩ h' e
    simp only [hP, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_product, mem_filter, mem_univ, true_and] at h h'
    simp only [Sym2.eq_iff] at e
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : i = i' := h.2.1.1.symm.trans h'.2.1.1
      subst this; rfl
    · have := h.2.1.2.symm.trans h'.2.2.2
      exact absurd this (by simp)

end TwoRound
