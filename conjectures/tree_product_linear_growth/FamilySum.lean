import Mathlib
import conjectures.tree_product_linear_growth.Family

/-!
`PROOF.md` (G2): the atoms inside a window of the base path have total length at most 3 times
the length of the window.
-/

namespace TPLG

/-! ### Auxiliary facts on sums over finite sets of naturals -/

lemma fs_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

lemma fs_sum_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (fs_sum_union_le _ _ f).trans (Nat.add_le_add_left ih _)

/-! ### Step 1: the number of atoms of a cluster -/

lemma offs_card_le (M e : ℕ) : ∀ (j o : ℕ), (offs M e j o).card ≤ 2 ^ j
  | 0, o => by simp [offs]
  | j + 1, o => by
    rw [offs]
    have h1 := offs_card_le M e j o
    have h2 := offs_card_le M e j (o + clusterLen M e j + 2 ^ j * e)
    have h3 := Finset.card_union_le (offs M e j o)
      (offs M e j (o + clusterLen M e j + 2 ^ j * e))
    rw [pow_succ]
    omega

/-! ### Step 2: total length of the atoms of an atom -/

lemma two_rho (M : ℕ) (hM : 1 ≤ M) : 3 * 2 ^ M + 4 = 2 * rho M := by
  unfold rho
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  simp [pow_succ]
  ring

lemma S_succ_rho (M γ : ℕ) : S M (γ + 1) = rho M * S M γ := by
  unfold S
  rw [E_succ]
  ring

lemma sum_atomsAt_le (M : ℕ) (hM : 1 ≤ M) :
    ∀ (γ o : ℕ), ∑ A ∈ atomsAt M γ o, A.2 ≤ 3 * S M γ
  | 0, o => by
    simp only [atomsAt, Finset.sum_singleton]
    omega
  | γ + 1, o => by
    rw [atomsAt, Finset.insert_eq]
    refine (fs_sum_union_le _ _ _).trans ?_
    rw [Finset.sum_singleton]
    have hsub : ∑ A ∈ (offs M (E M γ) M (o + S M γ)).biUnion (atomsAt M γ), A.2
        ≤ 2 ^ M * (3 * S M γ) := by
      refine (fs_sum_biUnion_le _ _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (3 * S M γ)
        (fun o' _ => sum_atomsAt_le M hM γ o')).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (offs_card_le _ _ _ _)
    have h2 := two_rho M hM
    have h3 := S_succ_rho M γ
    have h4 : 2 ^ M * (3 * S M γ) + 4 * S M γ = 2 * S M (γ + 1) := by
      rw [h3, show 2 * (rho M * S M γ) = (2 * rho M) * S M γ by ring, ← h2]; ring
    simp only
    omega

/-! ### Step 3: a cluster inside a window -/

/-- Length of `[u, w] ∩ [a, b]`. -/
def len (u w a b : ℕ) : ℕ := min w b - max u a

lemma len_split (u w a b c d : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    len u w a b + len u w c d ≤ len u w a d := by
  unfold len
  omega

lemma len_mono (u w a b c d : ℕ) (hca : c ≤ a) (hbd : b ≤ d) :
    len u w a b ≤ len u w c d := by
  unfold len
  omega

lemma clusterLen_ge (M e : ℕ) : ∀ j, M * e ≤ clusterLen M e j
  | 0 => le_rfl
  | j + 1 => by
    have := clusterLen_ge M e j
    simp only [clusterLen]
    omega

lemma sum_len_offs (M e u w : ℕ) : ∀ (j o : ℕ),
    ∑ o' ∈ offs M e j o, len u w o' (o' + M * e) ≤ len u w o (o + clusterLen M e j)
  | 0, o => by simp [offs, clusterLen]
  | j + 1, o => by
    rw [offs]
    refine (fs_sum_union_le _ _ _).trans ?_
    have h1 := sum_len_offs M e u w j o
    have h2 := sum_len_offs M e u w j (o + clusterLen M e j + 2 ^ j * e)
    have h3 := len_split u w o (o + clusterLen M e j) (o + clusterLen M e j + 2 ^ j * e)
      (o + clusterLen M e j + 2 ^ j * e + clusterLen M e j) (by omega) (by omega) (by omega)
    have h4 : o + clusterLen M e j + 2 ^ j * e + clusterLen M e j
        = o + clusterLen M e (j + 1) := by
      simp only [clusterLen]; ring
    rw [← h4]
    omega

/-! ### Step 4: the atoms inside a window -/

lemma sum_filter_le (M : ℕ) (hM : 1 ≤ M) (u w : ℕ) :
    ∀ (γ o : ℕ), ∑ A ∈ (atomsAt M γ o).filter (fun A => u ≤ A.1 ∧ A.1 + A.2 ≤ w), A.2
      ≤ 3 * len u w o (o + S M γ)
  | 0, o => by
    rw [atomsAt, Finset.filter_singleton]
    split_ifs with h
    · simp only [Finset.sum_singleton]
      unfold len
      omega
    · simp
  | γ + 1, o => by
    by_cases htop : u ≤ o ∧ o + S M (γ + 1) ≤ w
    · refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
      refine (sum_atomsAt_le M hM (γ + 1) o).trans ?_
      have : len u w o (o + S M (γ + 1)) = S M (γ + 1) := by
        unfold len; omega
      rw [this]
    · rw [atomsAt, Finset.filter_insert]
      split_ifs with h
      · exact absurd h htop
      rw [Finset.filter_biUnion]
      refine (fs_sum_biUnion_le _ _ _).trans ?_
      refine (Finset.sum_le_sum (fun o' _ => sum_filter_le M hM u w γ o')).trans ?_
      rw [← Finset.mul_sum]
      refine Nat.mul_le_mul_left 3 ?_
      have h1 := sum_len_offs M (E M γ) u w M (o + S M γ)
      have h2 := S_succ M γ hM
      have h3 := len_mono u w (o + S M γ) (o + S M γ + clusterLen M (E M γ) M) o
        (o + S M (γ + 1)) (by omega) (by omega)
      have h5 : S M γ = M * E M γ := rfl
      calc ∑ o' ∈ offs M (E M γ) M (o + S M γ), len u w o' (o' + S M γ)
          = ∑ o' ∈ offs M (E M γ) M (o + S M γ), len u w o' (o' + M * E M γ) := by
            rw [h5]
        _ ≤ _ := h1.trans h3

theorem sum_len_window (M : ℕ) (hM : 1 ≤ M) (γ o u w : ℕ) (huw : u ≤ w) :
    ∑ A ∈ (atomsAt M γ o).filter (fun A => u ≤ A.1 ∧ A.1 + A.2 ≤ w), A.2 ≤ 3 * (w - u) := by
  refine (sum_filter_le M hM u w γ o).trans ?_
  unfold len
  omega

end TPLG
