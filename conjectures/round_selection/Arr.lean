import conjectures.round_selection.Step

/-!
The adversary for the middle place. It knows a family of orders: `b` cuts the things into blocks; all blocks but the block `m`
are single things; the block `m` is `A ∪ B`; the order goes up along `lv` inside `B` and along `R` inside `A`.
-/

namespace Rounds

open Finset

variable {n : ℕ}

/-- The orders that are still possible. -/
structure Fam (b : Fin n → ℕ) (B : Finset (Fin n)) (lv : Fin n → ℕ) (R : Fin n → Fin n → Prop)
    (σ : Equiv.Perm (Fin n)) : Prop where
  blk : ∀ x y, b x < b y → σ x < σ y
  lev : ∀ x ∈ B, ∀ y ∈ B, lv x < lv y → σ x < σ y
  rel : ∀ x y, R x y → σ x < σ y

/-- An order from a key. -/
lemma order_of_key (b v : Fin n → ℕ) : ∃ σ : Equiv.Perm (Fin n), ∀ x y, b x < b y ∨ b x = b y ∧ v x < v y → σ x < σ y := by
  obtain ⟨σ, h⟩ := perm_of_key (n := n) (f := fun x => toLex (b x, toLex (v x, x))) (by
    intro x y h
    have := congrArg ofLex h
    simp only [ofLex_toLex, Prod.mk.injEq] at this
    have h2 := congrArg ofLex this.2
    simp only [ofLex_toLex, Prod.mk.injEq] at h2
    exact h2.2)
  refine ⟨σ, fun x y hxy => ?_⟩
  rw [h, Prod.Lex.toLex_lt_toLex]
  rcases hxy with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, Prod.Lex.toLex_lt_toLex.mpr (Or.inl h')⟩

/-- A lower part of a given size. -/
lemma cut (σ : Equiv.Perm (Fin n)) (F : Finset (Fin n)) (c : ℕ) (hc : c ≤ #F) : ∃ θ : ℕ, #{x ∈ F | (σ x : ℕ) < θ} = c := by
  have key : ∀ N : ℕ, ∀ c ≤ #{x ∈ F | (σ x : ℕ) < N}, ∃ θ : ℕ, #{x ∈ F | (σ x : ℕ) < θ} = c := by
    intro N
    induction N with
    | zero => intro c hc; exact ⟨0, by simp at hc ⊢; exact hc.symm⟩
    | succ N ih =>
      intro c hc
      by_cases h : c ≤ #{x ∈ F | (σ x : ℕ) < N}
      · exact ih c h
      · refine ⟨N + 1, ?_⟩
        have h1 : #{x ∈ F | (σ x : ℕ) = N} ≤ 1 := by
          rw [card_le_one]
          intro x hx y hy
          rw [mem_filter] at hx hy
          exact σ.injective (Fin.ext (hx.2.trans hy.2.symm))
        have h2 : #{x ∈ F | (σ x : ℕ) < N + 1} ≤ #{x ∈ F | (σ x : ℕ) < N} + #{x ∈ F | (σ x : ℕ) = N} := by
          refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
          rw [mem_filter] at hx
          rw [mem_union, mem_filter, mem_filter]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hx.2 with h | h
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨hx.1, h⟩
        omega
  refine key n c ?_
  rwa [filter_true_of_mem fun x _ => (σ x).isLt]

set_option maxHeartbeats 2000000 in
open Classical in
/-- Put a part `X` of `A` and a part `Y` of one level of `B` together in one block, with `c` things before it;
all other things become blocks of their own. -/
theorem arrange {b : Fin n → ℕ} {A B : Finset (Fin n)} {lv : Fin n → ℕ} {R : Fin n → Fin n → Prop} {m l g c : ℕ}
    {σ : Equiv.Perm (Fin n)} (hσ : Fam b B lv R σ) (hmid : ∀ x, b x = m ↔ x ∈ A ∨ x ∈ B) (hdis : Disjoint A B)
    (htr : ∀ x y z, R x y → R y z → R x z) (hRA : ∀ x y, R x y → x ∈ A ∧ y ∈ A)
    {X Y : Finset (Fin n)} (hX : X ⊆ A) (hY : ∀ y ∈ Y, y ∈ B ∧ lv y = l) (hfree : ∀ x ∈ X, ∀ y ∈ X, ¬ R x y)
    (hfew : ∀ x ∈ X, #{y ∈ A | R x y ∨ R y x} ≤ g)
    (hc1 : #{x | b x < m} + #{x ∈ B | lv x < l} + #X * g ≤ c)
    (hc2 : c + #X * g + #X ≤ #{x | b x < m} + #{x ∈ B | lv x < l} + #A) :
    ∃ b' : Fin n → ℕ, (∀ x, b' x = n ↔ x ∈ X ∨ x ∈ Y) ∧ (∀ x y, b' x = b' y → x = y ∨ b' x = n) ∧
      (∀ x y, b x < b y → b' x < b' y) ∧ (∀ x ∈ B, ∀ y ∈ B, lv x < lv y → b' x < b' y) ∧
      (∀ x y, R x y → b' x < b' y) ∧ #{x | b' x < n} = c := by
  have hAB : ∀ x ∈ A, x ∉ B := fun x hx h => disjoint_left.mp hdis hx h
  have hirr : ∀ x, ¬ R x x := fun x h => lt_irrefl _ (hσ.rel x x h)
  -- things known to be before or after a thing of `X`
  set Lo : Finset (Fin n) := {x ∈ A | ∃ z ∈ X, R x z} with hLo
  set Hi : Finset (Fin n) := {x ∈ A | ∃ z ∈ X, R z x} with hHi
  have hcount : #(Lo ∪ Hi) ≤ #X * g := by
    calc _ ≤ #(X.biUnion fun x => {y ∈ A | R x y ∨ R y x}) := by
          refine card_le_card fun x hx => ?_
          simp only [hLo, hHi, mem_union, mem_filter] at hx
          rw [mem_biUnion]
          rcases hx with ⟨h, z, hz, h'⟩ | ⟨h, z, hz, h'⟩
          · exact ⟨z, hz, mem_filter.mpr ⟨h, Or.inr h'⟩⟩
          · exact ⟨z, hz, mem_filter.mpr ⟨h, Or.inl h'⟩⟩
      _ ≤ ∑ x ∈ X, #{y ∈ A | R x y ∨ R y x} := card_biUnion_le
      _ ≤ ∑ _x ∈ X, g := sum_le_sum hfew
      _ = _ := by simp
  have hLX : ∀ x ∈ Lo, x ∉ X := fun x hx h => by
    obtain ⟨_, z, hz, h'⟩ := mem_filter.mp hx; exact hfree x h z hz h'
  have hHX : ∀ x ∈ Hi, x ∉ X := fun x hx h => by
    obtain ⟨_, z, hz, h'⟩ := mem_filter.mp hx; exact hfree z hz x h h'
  have hLH : ∀ x ∈ Lo, x ∉ Hi := fun x hx h => by
    obtain ⟨_, z, hz, h1⟩ := mem_filter.mp hx
    obtain ⟨_, w, hw, h2⟩ := mem_filter.mp h
    exact hfree w hw z hz (htr _ _ _ h2 h1)
  set F := A \ (X ∪ (Lo ∪ Hi)) with hF
  have hFc : #A ≤ #F + (#X + #(Lo ∪ Hi)) := by
    have := le_card_sdiff (X ∪ (Lo ∪ Hi)) A
    have := card_union_le X (Lo ∪ Hi)
    rw [← hF] at *
    omega
  have hLoc : #Lo ≤ #(Lo ∪ Hi) := card_le_card subset_union_left
  obtain ⟨θ, hθ⟩ := cut σ F (c - (#{x | b x < m} + #{x ∈ B | lv x < l} + #Lo)) (by omega)
  -- the things that go before the new block
  set P : Fin n → Prop := fun x => b x < m ∨ (x ∈ B ∧ lv x < l) ∨ x ∈ Lo ∨ (x ∈ F ∧ (σ x : ℕ) < θ) with hP
  have hPU : ∀ x, P x → ¬ (x ∈ X ∨ x ∈ Y) := by
    intro x hx hU
    have hm : b x = m := (hmid x).mpr (hU.imp (fun h => hX h) fun h => (hY x h).1)
    rcases hx with h | ⟨h, h'⟩ | h | ⟨h, _⟩
    · omega
    · rcases hU with hU | hU
      · exact hAB x (hX hU) h
      · have := (hY x hU).2; omega
    · rcases hU with hU | hU
      · exact hLX x h hU
      · exact hAB x (mem_filter.mp h).1 (hY x hU).1
    · rw [hF, mem_sdiff, mem_union, not_or] at h
      rcases hU with hU | hU
      · exact h.2.1 hU
      · exact hAB x h.1 (hY x hU).1
  set b' : Fin n → ℕ := fun x => if P x then (σ x : ℕ) else if x ∈ X ∨ x ∈ Y then n else n + 1 + σ x with hb'
  -- going up means going up
  have hup : ∀ x y, σ x < σ y → (P y → P x) → (x ∈ X ∨ x ∈ Y → ¬ (y ∈ X ∨ y ∈ Y)) →
      (y ∈ X ∨ y ∈ Y → P x) → b' x < b' y := by
    intro x y hxy h1 h2 h3
    have := Fin.lt_def.mp hxy
    have a1 := (σ x).isLt
    simp only [hb']
    by_cases hy : P y
    · rw [ite_eq_left hy, ite_eq_left (h1 hy)]; exact this
    · rw [ite_eq_right hy]
      by_cases hx : P x
      · rw [ite_eq_left hx]; split_ifs <;> omega
      · rw [ite_eq_right hx]
        have hyU : ¬ (y ∈ X ∨ y ∈ Y) := fun h => hx (h3 h)
        rw [ite_eq_right hyU]; split_ifs <;> omega
  refine ⟨b', fun x => ?_, fun x y h => ?_, fun x y h => ?_, fun x hx y hy h => ?_, fun x y h => ?_, ?_⟩
  · have a1 := (σ x).isLt
    simp only [hb']
    by_cases h : P x
    · rw [ite_eq_left h]; exact iff_of_false (by omega) (hPU x h)
    · rw [ite_eq_right h]; split_ifs with h'
      · simp [h']
      · exact iff_of_false (by omega) h'
  · have a1 := (σ x).isLt
    have a2 := (σ y).isLt
    simp only [hb'] at h ⊢
    by_cases hU : ¬ P x ∧ (x ∈ X ∨ x ∈ Y)
    · right; rw [ite_eq_right hU.1, ite_eq_left hU.2]
    · left
      refine σ.injective (Fin.ext ?_)
      split_ifs at h <;> first | omega | (exfalso; tauto)
  · -- old blocks
    refine hup x y (hσ.blk x y h) (fun hy => ?_) (fun hx hy => ?_) fun hy => ?_
    · left
      rcases hy with h' | ⟨h', _⟩ | h' | ⟨h', _⟩
      · omega
      · rw [← (hmid y).mpr (Or.inr h')]; exact h
      · rw [← (hmid y).mpr (Or.inl (mem_filter.mp h').1)]; exact h
      · rw [← (hmid y).mpr (Or.inl (mem_sdiff.mp h').1)]; exact h
    · have e1 := (hmid x).mpr (hx.imp (fun h => hX h) fun h => (hY x h).1)
      have e2 := (hmid y).mpr (hy.imp (fun h => hX h) fun h => (hY y h).1)
      omega
    · left; rw [← (hmid y).mpr (hy.imp (fun h => hX h) fun h => (hY y h).1)]; exact h
  · -- levels
    have em := (hmid y).mpr (Or.inr hy)
    refine hup x y (hσ.lev x hx y hy h) (fun hy' => ?_) (fun hx' hy' => ?_) fun hy' => ?_
    · rcases hy' with h' | ⟨_, h'⟩ | h' | ⟨h', _⟩
      · omega
      · exact Or.inr (Or.inl ⟨hx, by omega⟩)
      · exact absurd hy (hAB y (mem_filter.mp h').1)
      · exact absurd hy (hAB y (mem_sdiff.mp h').1)
    · rcases hx' with h1 | h1
      · exact hAB x (hX h1) hx
      · rcases hy' with h2 | h2
        · exact hAB y (hX h2) hy
        · have := (hY x h1).2; have := (hY y h2).2; omega
    · rcases hy' with h2 | h2
      · exact absurd hy (hAB y (hX h2))
      · have := (hY y h2).2; exact Or.inr (Or.inl ⟨hx, by omega⟩)
  · -- the relation inside `A`
    obtain ⟨hxA, hyA⟩ := hRA x y h
    have em := (hmid y).mpr (Or.inl hyA)
    refine hup x y (hσ.rel x y h) (fun hy' => ?_) (fun hx' hy' => ?_) fun hy' => ?_
    · rcases hy' with h' | ⟨h', _⟩ | h' | ⟨h', hθ'⟩
      · omega
      · exact absurd h' (hAB y hyA)
      · obtain ⟨_, z, hz, h2⟩ := mem_filter.mp h'
        exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hxA, z, hz, htr _ _ _ h h2⟩)))
      · have h3 := h'
        rw [hF, mem_sdiff, mem_union, mem_union, not_or, not_or] at h3
        by_cases hxL : x ∈ Lo
        · exact Or.inr (Or.inr (Or.inl hxL))
        · refine Or.inr (Or.inr (Or.inr ⟨?_, (Fin.lt_def.mp (hσ.rel x y h)).trans hθ'⟩))
          rw [hF, mem_sdiff, mem_union, mem_union, not_or, not_or]
          refine ⟨hxA, fun hx => h3.2.2.2 (mem_filter.mpr ⟨hyA, x, hx, h⟩), hxL, fun hx => ?_⟩
          obtain ⟨_, z, hz, h2⟩ := mem_filter.mp hx
          exact h3.2.2.2 (mem_filter.mpr ⟨hyA, z, hz, htr _ _ _ h2 h⟩)
    · rcases hx' with h1 | h1
      · rcases hy' with h2 | h2
        · exact hfree x h1 y h2 h
        · exact hAB y hyA (hY y h2).1
      · exact hAB x hxA (hY x h1).1
    · rcases hy' with h2 | h2
      · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hxA, y, h2, h⟩)))
      · exact absurd (hY y h2).1 (hAB y hyA)
  · -- the count
    have e1 : univ.filter (fun x => b' x < n) =
        (univ.filter (fun x => b x < m) ∪ B.filter fun x => lv x < l) ∪ (Lo ∪ F.filter fun x => (σ x : ℕ) < θ) := by
      ext x
      have a1 := (σ x).isLt
      simp only [mem_filter, mem_univ, true_and, mem_union]
      have : b' x < n ↔ P x := by
        simp only [hb']
        by_cases h : P x
        · rw [ite_eq_left h]; exact iff_of_true a1 h
        · rw [ite_eq_right h]; refine iff_of_false ?_ h; split_ifs <;> omega
      rw [this]; simp only [hP]; tauto
    rw [e1, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, hθ]
    · omega
    · rw [disjoint_left]; intro x h1 h2
      rw [mem_filter, hF, mem_sdiff, mem_union, mem_union] at h2; exact h2.1.2 (Or.inr (Or.inl h1))
    · rw [disjoint_left]; intro x h1 h2
      rw [mem_filter] at h1 h2
      have := (hmid x).mpr (Or.inr h2.1); omega
    · rw [disjoint_left]; intro x h1 h2
      have hxA : x ∈ A := by
        rcases mem_union.mp h2 with h | h
        · exact (mem_filter.mp h).1
        · exact (mem_sdiff.mp (mem_filter.mp h).1).1
      rcases mem_union.mp h1 with h | h
      · have := (hmid x).mpr (Or.inl hxA); have := (mem_filter.mp h).2; omega
      · exact hAB x hxA (mem_filter.mp h).1

end Rounds
