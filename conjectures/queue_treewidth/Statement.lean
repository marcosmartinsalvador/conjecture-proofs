import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace QueueTreewidth

/-- Rooted bag tree. Nodes are numbered with parents before children.
The last condition says that each vertex has a highest occurrence
and occurs along every path from there to another occurrence. -/
def HasTreewidthAtMost {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (root : Fin m) (parent : Fin m → Fin m) (bag : Fin m → Finset V),
    parent root = root ∧ (∀ i, i ≠ root → parent i < i) ∧
    (∀ i, (bag i).card ≤ k + 1) ∧
    (∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) ∧
    ∀ v, ∃ top, v ∈ bag top ∧
      ∀ i, v ∈ bag i → i ≠ top → i ≠ root ∧ v ∈ bag (parent i)

def HasQueueLayout {V : Type} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∃ (pos : V → ℕ) (col : Sym2 V → ℕ), Function.Injective pos ∧
    (∀ e ∈ G.edgeSet, col e < q) ∧
    ∀ a b c d : V, G.Adj a b → G.Adj c d → col s(a,b) = col s(c,d) →
      ¬ (pos a < pos c ∧ pos c < pos d ∧ pos d < pos b)

/-- Written target. The theorem below covers three steps of the argument. -/
def GraphGoal : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    HasTreewidthAtMost G k ∧ ¬ HasQueueLayout G (k + k / 16)

open Finset

/-- Total size of groups smaller than t. -/
def tail (r : ℕ → ℕ) (m t : ℕ) : ℕ :=
  ∑ i ∈ range m, if r i < t then r i else 0

/-- Group sizes in increasing order. The last two conditions are (2)
and (4). The two counts may be replaced by any upper bounds that
fit the respective budgets. -/
structure Profile (r : ℕ → ℕ) (m n d R : ℕ) : Prop where
  many : 2 ≤ m
  large : 7 ≤ n
  pos : ∀ i < m, 1 ≤ r i
  ordered : ∀ i j, i ≤ j → j < m → r i ≤ r j
  bound : ∀ i < m, r i ≤ R
  total : ∑ i ∈ range m, r i = n
  deficit : m * R ≤ n + 2 * d
  refill : ∀ t, 1 ≤ t → t ≤ R → ∃ u v : ℕ, u * t ≤ d ∧ v * t ≤ d + tail r m t ∧
    n ≤ 3 * t + R * (1 + 2 * u + 2 * v)

/-- Strictly increasing positions on the indicated initial segment. -/
def Increasing (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j, i < j → j < n → f i < f j

/-- Edges between the layers written with their Y end first. A reversed
matching across two separated layers is a rainbow in either layer order. -/
def Reversed (E : ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∃ x y : ℕ → ℕ, Increasing x n ∧
    (∀ i j, i < j → j < n → y j < y i) ∧ ∀ i < n, E (x i) (y i)

/-- The return step (3). Layer Y has r old positions and (r+1)t new
positions. Layer B has a central group of t, with r reserves on each
side. E is the edge relation between the two layers. -/
def ReturnBound : Prop :=
  ∀ (E : ℕ → ℕ → Prop) (r t : ℕ) (old fresh b : ℕ → ℕ),
    0 < t → Increasing old r → Increasing fresh ((r+1)*t) → Increasing b (2*r+t) →
    (∀ i < r, ∀ j < (r+1)*t, old i ≠ fresh j) →
    (∀ i < r, ∀ j < 2*r+t, (j < r ∨ r+t ≤ j) → E (old i) (b j)) →
    (∀ i < (r+1)*t, ∀ j < t, E (fresh i) (b (r+j))) →
    Reversed E (r+t)

/-- There are i strictly nested edges strictly enclosing the span [a,b]. -/
def Above (E : ℕ → ℕ → Prop) (a b : ℕ) : ℕ → Prop
  | 0 => True
  | i+1 => ∃ c d, E c d ∧ c < a ∧ b < d ∧ Above E c d i

/-- At least one of the two ways of dropping an extreme raises the score. -/
def SpanBound : Prop :=
  ∀ (E : ℕ → ℕ → Prop) (q : ℕ),
    (∀ a b i, E a b → Above E a b i → i ≤ q) →
    ∃ score : ℕ → ℕ → ℕ, (∀ a b, E a b → score a b ≤ 2*q+1) ∧
      ∀ a b x y, E a b → a < x → x < b → a < y → y < b → E x b → E a y →
        score a b < score x b ∨ score a b < score a y

end QueueTreewidth

/-- The span lemma, equation (3) and Section 6 of PROOF.md, with d = q - k and n = k + 1. -/
def Claim : Prop := QueueTreewidth.SpanBound ∧ QueueTreewidth.ReturnBound ∧
  ∀ (r : ℕ → ℕ) (m n d R : ℕ), QueueTreewidth.Profile r m n d R → n ≤ 16 * d
