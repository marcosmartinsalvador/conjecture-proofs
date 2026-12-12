import Mathlib.Data.Finset.Card

/-!
Two-page drawings of layers of a complete bipartite graph. Each layer
may use its own vertex order. Positions are pairs of natural numbers in
lexicographic order. Every edge joins a row to a column. Each page must
have no pair of edges with alternating endpoints.
-/
namespace BT

abbrev Pos := ℕ × ℕ

def Before (p q : Pos) := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

def Between (p q r : Pos) :=
  (Before p r ∧ Before r q) ∨ (Before q r ∧ Before r p)

/-- The row endpoints are p,r and the column endpoints q,s.
A shared endpoint is allowed. -/
def Noncross (p q r s : Pos) :=
  p = r ∨ q = s ∨ (Between p q r ↔ Between p q s)

structure Drawing where
  row : ℕ → Pos
  col : ℕ → ℕ
  edge : ℕ → ℕ → Bool → Prop

def Drawing.Valid (D : Drawing) (m n : ℕ) :=
  (∀ x < m, 0 < (D.row x).2) ∧
  (∀ x < m, ∀ z < m, D.row x = D.row z → x = z) ∧
  (∀ y < n, ∀ w < n, D.col y = D.col w → y = w) ∧
  ∀ x < m, ∀ y < n, ∀ z < m, ∀ w < n, ∀ p : Bool,
    D.edge x y p → D.edge z w p →
    Noncross (D.row x) (D.col y,0) (D.row z) (D.col w,0)

/-- Each edge is sent to one layer and one of its two pages. -/
def Partition (m n k : ℕ) :=
  ∃ (L : ℕ → Drawing) (assign : Fin m → Fin n → Fin k × Bool),
    (∀ i < k, (L i).Valid m n) ∧
    ∀ x y, (L (assign x y).1.val).edge x.val y.val (assign x y).2

end BT

/-- Two-page upper bound for complete bipartite graphs. Order the two sides by size.
The product inequality is equivalent to k being at least the ceiling. -/
def LayoutClaim : Prop :=
  ∀ m n k : ℕ, 0 < m → m ≤ n → 3 ≤ m+n →
    m*n ≤ k*(2*(m+n-2)) → BT.Partition m n k
