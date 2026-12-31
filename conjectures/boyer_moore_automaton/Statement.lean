import Mathlib

/-!
# The Boyer-Moore automaton of Knuth, Morris and Pratt (1977)

A pattern `p` of length `m` lies over a window of `m` letters of the text. The search remembers which
letters of the window it knows; what it knows agrees with the pattern. So a state is a set `K` of
places of the window. It always reads the rightmost place `i` that it does not know.

* If the letter there is `p i`, the place `i` becomes known.
* If it is another letter, or if now the whole pattern is matched, the pattern moves to the right by
  the least `s ≥ 1` that does not contradict the known letters, the one just read included.

The states are the sets that can arise in this way from `∅`, for some text. The source, p. 346: "The
number of states is always less than `2 ^ m` [...] and it does not seem obvious that this maximum
number of states is exponential in `m`."
-/

namespace BoyerMoore

variable {α : Type} {m : ℕ}

/-- After a move by `s` the pattern `p` agrees with the letters `w` known at the places `K`. -/
def Fits (p w : Fin m → α) (K : Set (Fin m)) (s : ℕ) : Prop :=
  ∀ i ∈ K, ∀ j : Fin m, (j : ℕ) + s = i → p j = w i

/-- What was known at `K` is known at `moved K s` after a move by `s`. -/
def moved (K : Set (Fin m)) (s : ℕ) : Set (Fin m) := {j | ∃ i ∈ K, (j : ℕ) + s = i}

/-- One step of the search with pattern `p`: read one letter at the rightmost unknown place `i`. -/
inductive Step (p : Fin m → α) : Set (Fin m) → Set (Fin m) → Prop
  /-- The letter is `p i` and something is still unknown. -/
  | hit (K : Set (Fin m)) (i : Fin m) : IsGreatest Kᶜ i → insert i K ≠ Set.univ →
      Step p K (insert i K)
  /-- The letter `x` is not `p i`, or the whole pattern is matched: the pattern moves. -/
  | move (K : Set (Fin m)) (i : Fin m) (x : α) (s : ℕ) : IsGreatest Kᶜ i →
      (x = p i → insert i K = Set.univ) →
      IsLeast {s | 1 ≤ s ∧ Fits p (Function.update p i x) (insert i K) s} s →
      Step p K (moved (insert i K) s)

/-- The states of the automaton: everything that can be reached from "nothing is known". -/
def States (p : Fin m → α) : Set (Set (Fin m)) := {K | Relation.ReflTransGen (Step p) ∅ K}

end BoyerMoore

open BoyerMoore in
/-- **The largest number of states is exponential in `m`**, already for two letters: for some `c > 1`
and every large `m`, some pattern of length `m` has at least `c ^ m` states. (No pattern has more
than `2 ^ m`.) -/
def Claim : Prop :=
  (∃ c : ℝ, 1 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ p : Fin m → Bool, c ^ m ≤ (States p).ncard) ∧
    ∀ (α : Type) (m : ℕ) (p : Fin m → α), (States p).ncard ≤ 2 ^ m
