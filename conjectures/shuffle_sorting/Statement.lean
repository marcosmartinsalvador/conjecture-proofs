import Mathlib

/-!
# Sorting networks that use only the perfect shuffle

Knuth, *The Art of Computer Programming*, volume 3, exercise 5.3.4-47: how many steps does a sorting network on `2 ^ d`
registers need when every step is one perfect shuffle followed by boxes on the registers `2 i` and `2 i + 1`?
Batcher (1968): `O(d ^ 2)` steps are enough. Plaxton and Suel (1992): at least a constant times `d ^ 2 / log d` steps are needed.
The claim: the fewest steps are between two constants times `d ^ 2 / log d`.
-/

namespace ShuffleNet

/-- What a box can do with its two items: Knuth's `+`, `-`, `0`, `1`. -/
inductive Op
  | minmax
  | maxmin
  | keep
  | swap

/-- The two items that leave a box. -/
def Op.out {α : Type} [LinearOrder α] : Op → α × α → α × α
  | minmax, p => (min p.1 p.2, max p.1 p.2)
  | maxmin, p => (max p.1 p.2, min p.1 p.2)
  | keep, p => p
  | swap, p => (p.2, p.1)

/-- One step on the registers `0, …, 2 h - 1`. The perfect shuffle brings the items of the registers `i` and `h + i` to the
registers `2 i` and `2 i + 1`, and there the box `op i` acts on them. -/
def step {α : Type} [LinearOrder α] (h : ℕ) (op : ℕ → Op) (x : ℕ → α) : ℕ → α := fun r =>
  let p := (op (r / 2)).out (x (r / 2), x (h + r / 2))
  if r % 2 = 0 then p.1 else p.2

/-- A network is a list of steps; the boxes are fixed in advance. -/
def run {α : Type} [LinearOrder α] (h : ℕ) (net : List (ℕ → Op)) (x : ℕ → α) : ℕ → α :=
  net.foldl (fun y op => step h op y) x

/-- The network sorts every input on `2 ^ d` registers. -/
def Sorts (d : ℕ) (net : List (ℕ → Op)) : Prop :=
  ∀ (α : Type) [LinearOrder α] (x : ℕ → α), MonotoneOn (run (2 ^ d / 2) net x) (Set.Iio (2 ^ d))

end ShuffleNet

/-- The fewest perfect shuffle steps that sort `2 ^ d` items are of the order `d ^ 2 / log d`: one constant `C` serves every `d`,
so many steps are enough (new), and every sorting network has so many (Plaxton and Suel). -/
def Claim : Prop :=
  ∃ C : ℕ, ∀ d ≥ 2,
    (∃ net : List (ℕ → ShuffleNet.Op), ShuffleNet.Sorts d net ∧ net.length * Nat.log 2 d ≤ C * d ^ 2) ∧
      ∀ net : List (ℕ → ShuffleNet.Op), ShuffleNet.Sorts d net → d ^ 2 ≤ C * (net.length * Nat.log 2 d)
