import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-- `L` is a winning line of tic-tac-toe on the board with `d` dimensions and side `n`. The line is
traced by a point `f t`, for `t = 0, ..., n - 1`. Each coordinate of `f t` is constant, or equal to `t`
(running up), or equal to `n - 1 - t` (running down), and at least one coordinate runs. -/
def IsWinningLine {n d : ℕ} (L : Finset (Fin d → Fin n)) : Prop :=
  ∃ f : Fin n → Fin d → Fin n,
    (∀ i, (∃ c, ∀ t, f t i = c) ∨ (∀ t, f t i = t) ∨ (∀ t, f t i = Fin.rev t)) ∧
    (∃ i, (∀ t, f t i = t) ∨ (∀ t, f t i = Fin.rev t)) ∧
    L = Finset.univ.image f

open Classical in
/-- The winning lines of the board with `d` dimensions and side `n`. -/
noncomputable def winningLines (n d : ℕ) : Finset (Finset (Fin d → Fin n)) :=
  Finset.univ.filter IsWinningLine

/-- A draw by pairing: every winning line gets two of its own cells, and different lines get
different cells. The second player draws by answering a move in one cell of a pair with the other. -/
def PairingDraw (n d : ℕ) : Prop :=
  ∃ pair : Finset (Fin d → Fin n) → Finset (Fin d → Fin n),
    (∀ L ∈ winningLines n d, pair L ⊆ L ∧ (pair L).card = 2) ∧
    (winningLines n d : Set (Finset (Fin d → Fin n))).PairwiseDisjoint pair

/-- **The Hales–Jewett conjecture on tic-tac-toe, in its strong form.** There is a draw by pairing
on the board with `d` dimensions and side `n` exactly when it has at least twice as many cells
as winning lines. -/
def Claim : Prop :=
  ∀ n d : ℕ, PairingDraw n d ↔ 2 * (winningLines n d).card ≤ n ^ d
