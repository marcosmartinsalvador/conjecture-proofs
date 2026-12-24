import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Book embeddings of complete bipartite graphs

**Source.** F. Bernhart and P. C. Kainen, *The book thickness of a graph*, J. Combin. Theory
Ser. B 27 (1979), 320-331, asked for the page number of `K_{n,n}`. D. J. Muder, M. L. Weaver and
D. B. West (1988) proved an upper bound of about `3n/4`, and H. Enomoto, T. Nakamigawa and K. Ota,
*On the pagenumber of complete bipartite graphs*, J. Combin. Theory Ser. B 71 (1997), 111-120,
proved `⌊2n/3⌋ + 1`. It is at least `n/2`: in any order of the `2n` vertices, the first `n` hold at
least `n/2` of one side and the last `n` as many of the other, and this gives `n/2` edges any two
of which cross.

**What is stated here** is a better upper bound for large `n`: about `(2 - √2) n = 0.5857... n`.
-/

namespace CompleteBipartitePages

/-- A book embedding of a simple graph `G` with `k` pages: the vertices are placed on a line by an
injective map `pos`, every edge gets one of `k` pages, and no two edges on the same page cross.
Two edges `ab` and `cd` cross when their ends alternate: `a < c < b < d` on the line. -/
def HasBookEmbedding {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (pos : V → ℕ) (page : Sym2 V → ℕ), Function.Injective pos ∧
    (∀ e ∈ G.edgeSet, page e < k) ∧
    ∀ a b c d : V, G.Adj a b → G.Adj c d → page s(a, b) = page s(c, d) →
      ¬ (pos a < pos c ∧ pos c < pos b ∧ pos b < pos d)

end CompleteBipartitePages

/-- For every `ε > 0` and every large `n`, the complete bipartite graph `K_{n,n}` has a book
embedding with at most `(2 - √2 + ε) n` pages. -/
def Claim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ k : ℕ, (k : ℝ) ≤ (2 - √2 + ε) * n ∧
    CompleteBipartitePages.HasBookEmbedding (completeBipartiteGraph (Fin n) (Fin n)) k
