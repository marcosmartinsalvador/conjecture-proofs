import conjectures.heffter_arrays.Statement
import conjectures.heffter_arrays.Cases
import conjectures.heffter_arrays.Stack
import conjectures.heffter_arrays.Bridge

/-!
# Theorem 1 of `PROOF.md`

`m = 5` (width three) uses the height-five construction. Every other odd `m ≥ 7` is
`7 + 4p` or `9 + 4p`: `c` blocks of height seven or nine and `p c` blocks of height four are
built on the labels `1, …, m k c`, and `p` short blocks are stacked under each tall one.
-/

namespace Heffter

theorem exists_of_pieces (k h p c : ℕ)
    (hP : Pieces k h c (p * c) (iv 1 ((h + 4 * p) * k * c))) :
    ∃ A : Fin c → Fin (h + 4 * p) → Fin k → ℤ, IsIHS (h + 4 * p) k c A := by
  obtain ⟨Bs, hlen, hB, hlab⟩ := stackBlocks k h p c _ hP
  exact bridge (h + 4 * p) k c Bs hlen hB hlab

theorem odd_cases (m : ℕ) (hodd : Odd m) (hm : 7 ≤ m) :
    ∃ p, m = 7 + 4 * p ∨ m = 9 + 4 * p := by
  obtain ⟨t, rfl⟩ := hodd
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · exact ⟨s - 2, Or.inr (by omega)⟩
  · exact ⟨s - 1, Or.inl (by omega)⟩

end Heffter

open Heffter in
theorem result : Claim := by
  intro m k c hc hodd hadm hcase
  rcases hcase with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · by_cases h5 : m = 5
    · subst h5
      exact exists_of_pieces 3 5 0 c (by simpa using pieces_3_5 c hc hadm)
    · have hm7 : 7 ≤ m := by
        obtain ⟨t, rfl⟩ := hodd
        omega
      obtain ⟨p, rfl | rfl⟩ := odd_cases m hodd hm7
      · exact exists_of_pieces 3 7 p c (pieces_3_7 p c hc hadm)
      · exact exists_of_pieces 3 9 p c (pieces_3_9 p c hc hadm)
  · obtain ⟨p, rfl | rfl⟩ := odd_cases m hodd hm
    · exact exists_of_pieces 5 7 p c (pieces_5_7 p c hc hadm)
    · exact exists_of_pieces 5 9 p c (pieces_5_9 p c hc hadm)
