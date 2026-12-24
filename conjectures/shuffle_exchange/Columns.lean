import conjectures.shuffle_exchange.Statement
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
From a routing to its columns: if `d` stages (shuffle, then switches) realise `P`, there is a sequence of `n + d` letters for
every word `x`, starting with `x` and ending with `P x`, such that any `n` consecutive letters determine the word.
-/

open scoped Pointwise

namespace ShuffleExchange

lemma shuffle_apply (k n : ℕ) (x : Word k n) (i : Fin n) : shuffle k n x i = x (finRotate n i) := rfl

/-- "Switches, then shuffle" and "shuffle, then switches" are the same question. -/
lemma stages_univ (k n d : ℕ) (h : stages k n d = Set.univ) :
    (exchange k n * {shuffle k n}) ^ d = Set.univ := by
  have key := mul_pow_mul ({shuffle k n} : Set (Equiv.Perm (Word k n))) (exchange k n) d
  rw [show ({shuffle k n} * exchange k n) ^ d = Set.univ from h] at key
  ext P
  simp only [Set.mem_univ, iff_true]
  have : shuffle k n * P ∈ (Set.univ : Set (Equiv.Perm (Word k n))) * {shuffle k n} :=
    ⟨shuffle k n * P * (shuffle k n)⁻¹, Set.mem_univ _, shuffle k n, rfl, by simp⟩
  rw [key] at this
  obtain ⟨s, hs, Q, hQ, e⟩ := this
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have : Q = P := mul_left_cancel e
  rwa [← this]

theorem columns (k m : ℕ) (d : ℕ) : ∀ P ∈ (exchange k (m + 1) * {shuffle k (m + 1)}) ^ d,
    ∃ c : ℕ → Word k (m + 1) → Fin k, (∀ x (i : Fin (m + 1)), c i x = x i) ∧
      (∀ x (i : Fin (m + 1)), c (d + i) x = P x i) ∧
      ∀ t ≤ d, Function.Bijective (fun x (i : Fin (m + 1)) => c (t + i) x) := by
  induction d with
  | zero =>
    intro P hP
    rw [pow_zero, Set.mem_one] at hP
    subst hP
    refine ⟨fun j x => if h : j < m + 1 then x ⟨j, h⟩ else x 0, ?_, ?_, ?_⟩
    · intro x i; simp
    · intro x i; simp
    · intro t ht
      obtain rfl : t = 0 := by omega
      convert Function.bijective_id using 1
      funext x i
      simp
  | succ d ih =>
    intro P hP
    rw [pow_succ'] at hP
    obtain ⟨q, ⟨g, hg, s, hs, rfl⟩, P', hP', rfl⟩ := hP
    rw [Set.mem_singleton_iff] at hs
    subst hs
    obtain ⟨c, c1, c2, c3⟩ := ih P' hP'
    set P := g * shuffle k (m + 1) * P' with hPdef
    have hend : ∀ x (i : Fin (m + 1)),
        (if d + 1 + (i : ℕ) < d + (m + 1) then c (d + 1 + i) x else P x (Fin.last m)) = P x i := by
      intro x i
      by_cases hi : (i : ℕ) < m
      · rw [ite_eq_left (by omega)]
        have h1 : P x i = shuffle k (m + 1) (P' x) i := hg _ i (by omega)
        rw [h1, shuffle_apply, show finRotate (m + 1) i = ⟨i + 1, by omega⟩ from finRotate_of_lt hi, ← c2]
        exact congrArg (fun j => c j x) (show d + 1 + (i : ℕ) = d + (i + 1) by omega)
      · rw [ite_eq_right (by omega)]
        exact congrArg _ (Fin.ext (show m = (i : ℕ) by omega))
    refine ⟨fun j x => if j < d + (m + 1) then c j x else P x (Fin.last m), ?_, ?_, ?_⟩
    · intro x i
      simp only
      rw [ite_eq_left (by omega), c1]
    · exact hend
    · intro t ht
      rcases Nat.lt_or_ge d t with h | h
      · obtain rfl : t = d + 1 := by omega
        convert P.bijective using 1
        funext x i
        exact hend x i
      · convert c3 t h using 1
        funext x i
        simp only
        rw [ite_eq_left (by omega)]

end ShuffleExchange
