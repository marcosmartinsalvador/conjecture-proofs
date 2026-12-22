import conjectures.stanley_lmn_scd.Statement

/-!
Small facts that would fail if a definition in `Statement.lean` were wrong: `L(2,2)` has the right
elements and ranks; a chain of a decomposition steps along covers; there are exactly as many chains
as elements in the middle rank; and `L(1,n)` is one chain.
-/

namespace StanleyLmn

open Finset

/-- `L(2,2)` has `6` elements, with `1, 1, 2, 1, 1` of them in the ranks `0, ..., 4`. -/
theorem small_box : Fintype.card (L 2 2) = 6 ∧
    ∀ r : Fin 5, #{y : L 2 2 | rank y = r} = ![1, 1, 2, 1, 1] r := by
  decide

theorem rank_lt {m n : ℕ} {y z : L m n} (h : y < z) : rank y < rank z := by
  have h1 : y.1 ≤ z.1 := h.le
  obtain ⟨a, ha⟩ : ∃ a, y.1 a < z.1 a := by
    by_contra hc
    push Not at hc
    exact h.ne (Subtype.ext (le_antisymm h1 hc))
  exact sum_lt_sum (fun b _ => h1 b) ⟨a, mem_univ _, ha⟩

/-- Two elements of a chain with consecutive ranks are a covering pair: the chains are saturated. -/
theorem chain_covers {m n : ℕ} {D : Finset (Finset (L m n))} (h : IsSymmetricChainDecomposition m n D)
    {C : Finset (L m n)} (hC : C ∈ D) {y z : L m n} (hy : y ∈ C) (hz : z ∈ C)
    (hr : rank z = rank y + 1) : y ⋖ z := by
  have hne : y ≠ z := by rintro rfl; omega
  have hle : y ≤ z := by
    rcases (h.2 C hC).1 (mem_coe.2 hy) (mem_coe.2 hz) hne with h1 | h1
    · exact h1
    · have := rank_lt (lt_of_le_of_ne h1 hne.symm); omega
  refine ⟨lt_of_le_of_ne hle hne, fun w h1 h2 => ?_⟩
  have := rank_lt h1
  have := rank_lt h2
  omega

/-- A symmetric chain decomposition has as many chains as there are elements of the middle rank. -/
theorem card_chains {m n : ℕ} {D : Finset (Finset (L m n))} (h : IsSymmetricChainDecomposition m n D) :
    #D = #{y : L m n | rank y = m * n / 2} := by
  symm
  choose f hf hf' using h.1
  refine card_bij (fun y _ => f y) (fun y _ => (hf y).1) ?_ ?_
  · intro y hy z hz hyz
    have h1 : rank y = m * n / 2 := (mem_filter.1 hy).2
    have h2 : rank z = m * n / 2 := (mem_filter.1 hz).2
    by_contra hne
    have h3 : z ∈ f y := by rw [show f y = f z from hyz]; exact (hf z).2
    rcases (h.2 _ (hf y).1).1 (mem_coe.2 (hf y).2) (mem_coe.2 h3) hne with h4 | h4
    · have := rank_lt (lt_of_le_of_ne h4 hne); omega
    · have := rank_lt (lt_of_le_of_ne h4 (Ne.symm hne)); omega
  · intro C hC
    obtain ⟨-, r, h1, h2⟩ := h.2 C hC
    have h3 : m * n / 2 ∈ C.image rank := by rw [h2, mem_Icc]; omega
    obtain ⟨y, hy, h4⟩ := mem_image.1 h3
    exact ⟨y, mem_filter.2 ⟨mem_univ _, h4⟩, (hf' y C ⟨hC, hy⟩).symm⟩

/-- `L(1,n)` is a single chain. -/
theorem one_row (n : ℕ) : IsSymmetricChainDecomposition 1 n {univ} := by
  refine ⟨fun y => ⟨univ, by simp, fun C hC => mem_singleton.1 hC.1⟩, fun C hC => ?_⟩
  rw [mem_singleton.1 hC]
  refine ⟨fun y _ z _ _ => ?_, 0, by omega, ?_⟩
  · rcases le_total (y.1 0) (z.1 0) with h | h
    · exact Or.inl fun a => by rw [Subsingleton.elim a 0]; exact h
    · exact Or.inr fun a => by rw [Subsingleton.elim a 0]; exact h
  · ext r
    simp only [mem_image, mem_univ, true_and, mem_Icc, rank, univ_unique, sum_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      have := (y.1 default).isLt
      omega
    · intro hr
      exact ⟨⟨fun _ => ⟨r, by omega⟩, fun _ _ _ => le_rfl⟩, rfl⟩

end StanleyLmn
