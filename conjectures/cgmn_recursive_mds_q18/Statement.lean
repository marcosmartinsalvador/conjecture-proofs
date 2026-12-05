import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation

/-!
# The case q = 18 of the Couselo–González–Markov–Nechaev conjecture

**Conjecture (Couselo–González–Markov–Nechaev, 1998)**, in the wording of
V. M. Klimov, arXiv:2604.01105v2 (= Diskretnaya Matematika 38(3) (2026) 54–68):

> For every q ∉ {2, 6} there exists a full recursive [4, 2, 3]_q-code.

Definitions (Klimov, following Couselo, González, Markov, Nechaev, "Recursive MDS-codes and
recursive differentiable quasigroups", Discrete Math. Appl. 8(3) (1998) 217–245):

* A code K ⊆ Ωⁿ over an alphabet Ω of size q is *full k-recursive* if there is a map
  f : Ω^k → Ω such that K is the set of all words (u₁, …, uₙ) with u₁, …, u_k arbitrary
  and u_l = f(u_{l−k}, …, u_{l−1}) for l > k.
* An [n, k, d]_q code has length n, q^k words and minimum Hamming distance d.

So a full recursive [4, 2, 3]_q code is the set of the q² words
`(a, b, f a b, f b (f a b))`, for a law f : Ω × Ω → Ω, with minimum distance 3.
By CGMN 1998, Theorem 4, this happens exactly when (Ω, f) is a *recursively
differentiable quasigroup*: f is a quasigroup operation (a Latin square) and so is its
recursive derivative a ∗₁ b = b ∗ (a ∗ b).

`Claim` below is the case q = 18, Ω = `Fin 18`. It states both forms for the same f:
f is a quasigroup operation, its recursive derivative is a quasigroup operation, and
the full 2-recursive code of length 4 with law f has minimum distance at least 3
(distance exactly 3 then follows from the Singleton bound; it is not part of `Claim`).
The other values of q are settled in the literature and are not formalised here.
-/

/-- `f` is a quasigroup operation on `Fin q` (its table is a Latin square): every row
`b ↦ f a b` and every column `a ↦ f a b` is a bijection of `Fin q`. -/
def IsLatin {q : ℕ} (f : Fin q → Fin q → Fin q) : Prop :=
  (∀ a, Function.Bijective (fun b => f a b)) ∧ (∀ b, Function.Bijective (fun a => f a b))

/-- The recursive derivative of `f`: `a ∗₁ b = b ∗ (a ∗ b)`. -/
def recDeriv {q : ℕ} (f : Fin q → Fin q → Fin q) : Fin q → Fin q → Fin q :=
  fun a b => f b (f a b)

/-- The word of the full 2-recursive code of length 4 with law `f` that starts with `a, b`:
`(u₁, u₂, u₃, u₄) = (a, b, f a b, f b (f a b))`, i.e. `u_l = f u_{l-2} u_{l-1}` for `l = 3, 4`.
Coordinates are numbered `0, 1, 2, 3`. -/
def codeWord {q : ℕ} (f : Fin q → Fin q → Fin q) (a b : Fin q) : Fin 4 → Fin q :=
  ![a, b, f a b, f b (f a b)]

/-- Hamming distance of two words of length 4: the number of coordinates where they differ. -/
def hamming {q : ℕ} (u v : Fin 4 → Fin q) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => u i ≠ v i)).card

/-- **Claim.** There is a recursively differentiable quasigroup of order 18, and the
full 2-recursive code of length 4 over `Fin 18` with its law is a [4, 2, 3]_18 code:
any two words given by different starting pairs `(a, b) ≠ (a', b')` differ in at least
3 of the 4 coordinates (so the code has exactly 18² words and minimum distance ≥ 3). -/
def Claim : Prop :=
  ∃ f : Fin 18 → Fin 18 → Fin 18,
    IsLatin f ∧
    IsLatin (recDeriv f) ∧
    ∀ a b a' b' : Fin 18, (a, b) ≠ (a', b') →
      3 ≤ hamming (codeWord f a b) (codeWord f a' b')
