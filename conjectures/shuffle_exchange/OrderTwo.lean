import conjectures.shuffle_exchange.Statement
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
The order that cannot be routed, on words `e` of length `k + 5`. With `p, q, r` the last three letters of `e` and
`(β, γ) = (q, p)` if `r = 0`, `(p, q)` if `r = 1`, the word goes to `β r γ …` if `β = 1` and to `β γ r …` if `β = 0`,
followed by the first `k + 2` letters of `e`. Then the words `0…0001` and `0…0011` exchange their images.
-/

namespace ShuffleExchange

variable {k : ℕ}

def lp (e : Word 2 (k + 5)) : Fin 2 := e ⟨k + 2, by omega⟩
def lq (e : Word 2 (k + 5)) : Fin 2 := e ⟨k + 3, by omega⟩
def lr (e : Word 2 (k + 5)) : Fin 2 := e ⟨k + 4, by omega⟩
def be (e : Word 2 (k + 5)) : Fin 2 := if lr e = 0 then lq e else lp e
def ga (e : Word 2 (k + 5)) : Fin 2 := if lr e = 0 then lp e else lq e

def pre (e : Word 2 (k + 5)) : Word 2 (k + 5) := fun i =>
  if h : 3 ≤ i.val then e ⟨i.val - 3, by omega⟩
  else if i.val = 0 then be e
  else if i.val = 1 then (if be e = 1 then lr e else ga e)
  else (if be e = 1 then ga e else lr e)

lemma pre_0 (e : Word 2 (k + 5)) : pre e ⟨0, by omega⟩ = be e := by simp [pre]
lemma pre_1 (e : Word 2 (k + 5)) : pre e ⟨1, by omega⟩ = if be e = 1 then lr e else ga e := by simp [pre]
lemma pre_2 (e : Word 2 (k + 5)) : pre e ⟨2, by omega⟩ = if be e = 1 then ga e else lr e := by simp [pre]

lemma pre_injective : Function.Injective (pre (k := k)) := by
  intro e e' h
  have h0 : be e = be e' := by rw [← pre_0, ← pre_0, h]
  have h1 : (if be e = 1 then lr e else ga e) = if be e' = 1 then lr e' else ga e' := by
    rw [← pre_1, ← pre_1, h]
  have h2 : (if be e = 1 then ga e else lr e) = if be e' = 1 then ga e' else lr e' := by
    rw [← pre_2, ← pre_2, h]
  have key : ∀ p q r p' q' r' : Fin 2,
      (if r = 0 then q else p) = (if r' = 0 then q' else p') →
      (if (if r = 0 then q else p) = 1 then r else if r = 0 then p else q) =
        (if (if r' = 0 then q' else p') = 1 then r' else if r' = 0 then p' else q') →
      (if (if r = 0 then q else p) = 1 then (if r = 0 then p else q) else r) =
        (if (if r' = 0 then q' else p') = 1 then (if r' = 0 then p' else q') else r') →
      p = p' ∧ q = q' ∧ r = r' := by decide
  obtain ⟨hp, hq, hr⟩ := key _ _ _ _ _ _ h0 h1 h2
  funext i
  rcases Nat.lt_or_ge i.val (k + 2) with hi | hi
  · have := congrFun h ⟨i.val + 3, by omega⟩
    simpa [pre] using this
  · obtain ⟨i, hi'⟩ := i
    simp only at hi
    obtain rfl | rfl | rfl : i = k + 2 ∨ i = k + 3 ∨ i = k + 4 := by omega
    exacts [hp, hq, hr]

/-- The word `0…0001` (input 1). -/
def wx (k : ℕ) : Word 2 (k + 5) := fun i => if i.val = k + 4 then 1 else 0
/-- The word `0…0011` (input 3). -/
def wy (k : ℕ) : Word 2 (k + 5) := fun i => if k + 3 ≤ i.val then 1 else 0

noncomputable def order (k : ℕ) : Equiv.Perm (Word 2 (k + 5)) :=
  (Equiv.swap (wx k) (wy k)).trans
    (Equiv.ofBijective pre (Finite.injective_iff_bijective.1 pre_injective))

lemma order_of_ne {e : Word 2 (k + 5)} (h1 : e ≠ wx k) (h2 : e ≠ wy k) : order k e = pre e := by
  simp [order, Equiv.swap_apply_of_ne_of_ne h1 h2]
lemma order_x : order k (wx k) = pre (wy k) := by simp [order]
lemma order_y : order k (wy k) = pre (wx k) := by simp [order]

@[simp] lemma lp_x : lp (wx k) = 0 := by simp [lp, wx]
@[simp] lemma lq_x : lq (wx k) = 0 := by simp [lq, wx]
@[simp] lemma lr_x : lr (wx k) = 1 := by simp [lr, wx]
@[simp] lemma lp_y : lp (wy k) = 0 := by simp [lp, wy]
@[simp] lemma lq_y : lq (wy k) = 1 := by simp [lq, wy]
@[simp] lemma lr_y : lr (wy k) = 1 := by simp [lr, wy]
@[simp] lemma be_x : be (wx k) = 0 := by simp [be]
@[simp] lemma be_y : be (wy k) = 0 := by simp [be]
@[simp] lemma ga_x : ga (wx k) = 0 := by simp [ga]
@[simp] lemma ga_y : ga (wy k) = 1 := by simp [ga]

end ShuffleExchange
