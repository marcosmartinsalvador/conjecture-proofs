import Mathlib

/-!
# The Tree Product Conjecture for linear growth is false

Source: R. Campbell, M. Distel, J. P. Gollin, D. J. Harvey, K. Hendrey, R. Hickingbotham,
B. Mohar, D. R. Wood, "Graphs of linear growth have bounded treewidth", arXiv:2210.13720v1,
Conjecture 14:

> There exist functions `g : ℝ → ℕ` and `h : ℝ → ℝ` such that for any `c ≥ 1`, every graph `G`
> with growth `f_G(r) ≤ c r` is isomorphic to a subgraph of `T ⊠ K_{g(c)}` for some tree `T`
> with growth `f_T(r) ≤ h(c) r`.

The growth `f_G(r)` is the supremum of `|V(H)|` over the subgraphs `H` of `G` of radius at
most `r`, for integers `r ≥ 1` (the source takes the positive integers for its set of natural
numbers). A subgraph of radius at most `r` lies in a ball of radius `r`, and a ball is such a
subgraph, so `f_G(r)` is the largest number of vertices of a ball of radius `r`. That is the
form used here.

This file states the conjecture for finite graphs (`Conjecture14`) and the result (`Claim`):
for every `g` and `h` there is a finite connected graph with `f_G(r) ≤ 45 r` that is not
isomorphic to a subgraph of `T ⊠ K_g` for any tree `T` with `f_T(r) ≤ h r`; hence the
conjecture is false.
-/

/-- The ball of radius `r` around `v`: the vertices joined to `v` by a walk of length at most
`r`. -/
def closedBall {V : Type} (G : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {u | ∃ p : G.Walk v u, p.length ≤ r}

/-- `f_G(r) ≤ c * r` for every integer `r ≥ 1`: every ball of radius `r ≥ 1` is finite and has
at most `c * r` vertices. -/
def GrowthAtMost {V : Type} (G : SimpleGraph V) (c : ℝ) : Prop :=
  ∀ (v : V) (r : ℕ), 1 ≤ r →
    (closedBall G v r).Finite ∧ ((closedBall G v r).ncard : ℝ) ≤ c * r

/-- The strong product `G ⊠ H`: distinct pairs are adjacent when each coordinate is equal or
adjacent. -/
def strongProduct {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) :
    SimpleGraph (α × β) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.imp Eq.symm (fun a => a.symm),
    h.2.2.imp Eq.symm (fun a => a.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `G` is isomorphic to a subgraph of `H`: there is an injective map of the vertices that
sends edges to edges. -/
def IsoToSubgraph {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : V → W, Function.Injective f ∧ ∀ u v, G.Adj u v → H.Adj (f u) (f v)

/-- `G` is isomorphic to a subgraph of `T ⊠ K_g` for some tree `T` with growth
`f_T(r) ≤ h * r`. Here `K_g` is the complete graph on `Fin g`. -/
def HasTreeProduct {V : Type} (G : SimpleGraph V) (g : ℕ) (h : ℝ) : Prop :=
  ∃ (W : Type) (T : SimpleGraph W), T.IsTree ∧ GrowthAtMost T h ∧
    IsoToSubgraph G (strongProduct T (⊤ : SimpleGraph (Fin g)))

/-- Conjecture 14 of arXiv:2210.13720, for finite graphs. -/
def Conjecture14 : Prop :=
  ∃ (g : ℝ → ℕ) (h : ℝ → ℝ), ∀ c : ℝ, 1 ≤ c →
    ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      GrowthAtMost G c → HasTreeProduct G (g c) (h c)

/-- The result. First part: for every natural number `g` and real number `h` there is a
finite connected graph `G` with `f_G(r) ≤ 45 r` for all `r ≥ 1` that is not isomorphic to a
subgraph of `T ⊠ K_g` for any tree `T` with `f_T(r) ≤ h r`. Second part: Conjecture 14 is
false (it follows from the first part with `c = 45`). -/
def Claim : Prop :=
  (∀ (g : ℕ) (h : ℝ), ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.Connected ∧ GrowthAtMost G 45 ∧ ¬ HasTreeProduct G g h) ∧
    ¬ Conjecture14
