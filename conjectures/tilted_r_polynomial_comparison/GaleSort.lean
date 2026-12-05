import conjectures.tilted_r_polynomial_comparison.Statement

/-!
# The shifted Gale order: sorted form and counting form

GGG `def:shifted-gale-order` (Def. 3.7 of PROOF.md) defines `A ≤_r B` by sorting both sets
for `≤_r` and comparing entrywise; that is `galeLe` of `Statement.lean`. PROOF.md §0 uses the
equivalent form by initial segments of `≤_r`: `#(A ∩ I) ≥ #(B ∩ I)` for every initial
segment `I`. This file proves the equivalence (for sets of the same size). The initial
segments of `≤_r` are the sets `{x | keyR r x < c}`.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- `keyR r x < n`. -/
theorem keyR_lt (r x : Fin n) : keyR r x < n := by
  unfold keyR
  exact Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)

/-- Explicit form of `keyR` without `%`. -/
theorem keyR_eq (r x : Fin n) :
    keyR r x = if r.val ≤ x.val then x.val - r.val else x.val + n - r.val := by
  unfold keyR
  have hx := x.isLt
  have hr := r.isLt
  split_ifs with h
  · rw [show x.val + n - r.val = (x.val - r.val) + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

/-- `keyR r` is injective: `≤_r` is a total order on `Fin n`. -/
theorem keyR_injective (r : Fin n) : Function.Injective (keyR r) := by
  intro x y hxy
  rw [keyR_eq, keyR_eq] at hxy
  have hx := x.isLt
  have hy := y.isLt
  apply Fin.ext
  split_ifs at hxy <;> omega

/-- `r` is the least element of `≤_r`. -/
theorem keyR_self (r : Fin n) : keyR r r = 0 := by
  rw [keyR_eq]
  simp

/-- The list form of the counting criterion: for two strictly increasing lists of the same
length, entrywise `≤` is equivalent to the counting inequalities. -/
theorem forall₂_le_iff_count_aux :
    ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁.length = l₂.length →
      (List.Forall₂ (· ≤ ·) l₁ l₂ ↔
        ∀ c : ℕ, (l₂.filter fun x => x < c).length ≤ (l₁.filter fun x => x < c).length)
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l₁, b :: l₂, h₁, h₂, hl => by
    rw [List.pairwise_cons] at h₁ h₂
    have hl' : l₁.length = l₂.length := by simpa using hl
    have ih := forall₂_le_iff_count_aux l₁ l₂ h₁.2 h₂.2 hl'
    have z₂ : ∀ c, c ≤ b → (l₂.filter fun x => x < c).length = 0 := by
      intro c hc
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx
      have := h₂.1 x hx
      simp only [decide_eq_true_eq]
      omega
    rw [List.forall₂_cons, ih]
    constructor
    · rintro ⟨hab, hc⟩ c
      by_cases hbc : b < c
      · have hac : a < c := lt_of_le_of_lt hab hbc
        simp only [List.filter_cons, hbc, hac, decide_true, ite_true, List.length_cons]
        exact Nat.succ_le_succ (hc c)
      · have hbc' : c ≤ b := Nat.le_of_not_lt hbc
        simp only [List.filter_cons, hbc, decide_false]
        simp only [Bool.false_eq_true, ite_false]
        rw [z₂ c hbc']
        exact Nat.zero_le _
    · intro hc
      have hab : a ≤ b := by
        by_contra hab
        have hb1 := hc (b + 1)
        have hba : ¬ a < b + 1 := by omega
        have hfil : (l₁.filter fun x => x < b + 1).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx
          have := h₁.1 x hx
          simp only [decide_eq_true_eq]
          omega
        simp only [List.filter_cons, hba, decide_false, Bool.false_eq_true, ite_false,
          show b < b + 1 from Nat.lt_succ_self b, decide_true, ite_true, List.length_cons,
          hfil] at hb1
        omega
      refine ⟨hab, fun c => ?_⟩
      by_cases hbc : b < c
      · have hac : a < c := lt_of_le_of_lt hab hbc
        have := hc c
        simp only [List.filter_cons, hbc, hac, decide_true, ite_true, List.length_cons] at this
        omega
      · rw [z₂ c (Nat.le_of_not_lt hbc)]
        exact Nat.zero_le _

/-- `rKeys r A` is strictly increasing. -/
theorem rKeys_pairwise (r : Fin n) (A : Finset (Fin n)) : (rKeys r A).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- `rKeys r A` has no duplicates. -/
theorem rKeys_nodup (r : Fin n) (A : Finset (Fin n)) : (rKeys r A).Nodup :=
  List.nodup_range.filter _

/-- The entries of `rKeys r A` below `c` are the keys of the elements of `A` below `c`. -/
theorem rKeys_filter_length (r : Fin n) (A : Finset (Fin n)) (c : ℕ) :
    ((rKeys r A).filter fun x => x < c).length = (A.filter fun x => keyR r x < c).card := by
  rw [← List.toFinset_card_of_nodup ((rKeys_nodup r A).filter _),
    ← Finset.card_image_of_injective _ (keyR_injective r)]
  congr 1
  ext y
  simp only [List.mem_toFinset, List.mem_filter, rKeys, List.mem_range, decide_eq_true_eq,
    Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, x, hx, rfl⟩, hc⟩
    exact ⟨x, ⟨hx, hc⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
    exact ⟨⟨keyR_lt r x, x, hx, rfl⟩, hc⟩

/-- `rKeys r A` has length `|A|`. -/
theorem rKeys_length (r : Fin n) (A : Finset (Fin n)) : (rKeys r A).length = A.card := by
  have h1 := rKeys_filter_length r A n
  have h2 : ((rKeys r A).filter fun x => x < n) = rKeys r A := by
    rw [List.filter_eq_self]
    intro x hx
    simp only [rKeys, List.mem_filter, List.mem_range] at hx
    simpa using hx.1
  have h3 : (A.filter fun x => keyR r x < n) = A := by
    rw [Finset.filter_eq_self]
    intro x _
    exact keyR_lt r x
  rw [h2, h3] at h1
  exact h1

/-- The sorted form of the shifted Gale order is the counting form (for `|A| = |B|`).

Proof sketch: `rKeys r A` is the strictly increasing list of the keys of `A`, of length
`|A|`. Write `a_i`, `b_i` for the `i`-th entries. If `a_i ≤ b_i` for all `i`, then the
`m = #{i | b_i < c}` first entries of `B` are `< c`, hence so are `a_0, …, a_{m-1}`, so
`#{i | a_i < c} ≥ m`. Conversely, with `c = b_i + 1`: `#{j | a_j ≤ b_i} ≥ #{j | b_j ≤ b_i} = i + 1`,
so `a_i ≤ b_i` since the `a_j` increase. Useful Mathlib facts: `List.forall₂_iff_get`,
`List.Sorted`/`List.Pairwise` of a `filter` of `List.range`, `List.length_filter`. -/
theorem galeLe_iff_count {r : Fin n} {A B : Finset (Fin n)} (hAB : A.card = B.card) :
    galeLe r A B ↔ ∀ c : ℕ,
      (B.filter fun x => keyR r x < c).card ≤ (A.filter fun x => keyR r x < c).card := by
  unfold galeLe
  rw [forall₂_le_iff_count_aux _ _ (rKeys_pairwise r A) (rKeys_pairwise r B)
    (by rw [rKeys_length, rKeys_length, hAB])]
  simp only [rKeys_filter_length]

end TiltedCore
