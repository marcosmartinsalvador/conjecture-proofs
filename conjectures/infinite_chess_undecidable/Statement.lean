import Mathlib

/-!
# Chess on an endless board

The board is `ℤ × ℤ`, with finitely many pieces of the usual kinds. Pawns move one square forward
(White's up, Black's down) and capture diagonally; an endless board has no first and no last row, so
there is no double step, no promotion and no castling. White is to move. `WhiteWins b` says that White
can force checkmate from `b`, whatever Black does and however long it takes; a game that never ends is
not a win.

The claim: no algorithm decides, for every such position, whether White can force mate.
-/

namespace InfiniteChess

abbrev Square := ℤ × ℤ

inductive Kind
  | king | queen | rook | bishop | knight | pawn
  deriving DecidableEq

/-- The kinds of pieces, numbered from 0 to 5, so that positions can be given to an algorithm. -/
def kindEquiv : Kind ≃ Fin 6 where
  toFun | .king => 0 | .queen => 1 | .rook => 2 | .bishop => 3 | .knight => 4 | .pawn => 5
  invFun | 0 => .king | 1 => .queen | 2 => .rook | 3 => .bishop | 4 => .knight | 5 => .pawn
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Primcodable Kind := Primcodable.ofEquiv (Fin 6) kindEquiv

/-- A piece is its colour (`true` is White) and its kind. -/
abbrev Piece := Bool × Kind

abbrev Board := Square → Option Piece

/-- The board described by a finite list of pieces with their squares. -/
def ofList (l : List (Square × Piece)) : Board := fun s => l.lookup s

/-- A queen, rook or bishop on `s` reaches `t` in direction `d`: every square in between is empty. -/
def Slides (b : Board) (s d t : Square) : Prop :=
  ∃ n : ℕ, 0 < n ∧ t = s + n • d ∧ ∀ m : ℕ, 0 < m → m < n → b (s + m • d) = none

def straight : Finset Square := {(1, 0), (-1, 0), (0, 1), (0, -1)}
def diagonal : Finset Square := {(1, 1), (1, -1), (-1, 1), (-1, -1)}
def jumps : Finset Square := {(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)}

/-- White's pawns move up, Black's down. -/
def forward (c : Bool) : ℤ := if c then 1 else -1

/-- The piece `p`, standing on `s`, attacks the square `t`. -/
def Attacks (b : Board) (s t : Square) : Piece → Prop
  | (_, .king) => t - s ∈ straight ∪ diagonal
  | (_, .queen) => ∃ d ∈ straight ∪ diagonal, Slides b s d t
  | (_, .rook) => ∃ d ∈ straight, Slides b s d t
  | (_, .bishop) => ∃ d ∈ diagonal, Slides b s d t
  | (_, .knight) => t - s ∈ jumps
  | (c, .pawn) => t - s = (1, forward c) ∨ t - s = (-1, forward c)

/-- The king of colour `c` is attacked. -/
def InCheck (b : Board) (c : Bool) : Prop :=
  ∃ k s p, b k = some (c, .king) ∧ b s = some (!c, p) ∧ Attacks b s k (!c, p)

/-- The board after the piece on `s` has moved to `t`. -/
def move (b : Board) (s t : Square) : Board :=
  Function.update (Function.update b s none) t (b s)

/-- Colour `c` may move the piece on `s` to `t`. -/
def Legal (b : Board) (c : Bool) (s t : Square) : Prop :=
  ∃ k, b s = some (c, k) ∧ (∀ k', b t ≠ some (c, k')) ∧
    (if k = .pawn then
      (Attacks b s t (c, k) ∧ b t ≠ none) ∨ (t = s + (0, forward c) ∧ b t = none)
    else Attacks b s t (c, k)) ∧
    ¬ InCheck (move b s t) c

/-- White, to move, can force checkmate: White has a move after which Black is either in check or
able to move (so never stalemated), and White wins after every legal answer. If there is no legal
answer, it is checkmate. -/
inductive WhiteWins : Board → Prop
  | intro (b : Board) (s t : Square) (legal : Legal b true s t)
      (noStalemate : InCheck (move b s t) false ∨ ∃ u v, Legal (move b s t) false u v)
      (all : ∀ u v, Legal (move b s t) false u v → WhiteWins (move (move b s t) u v)) :
      WhiteWins b

/-- A proper position with White to move: different squares, one king each, Black not in check. -/
def Valid (l : List (Square × Piece)) : Prop :=
  (l.map Prod.fst).Nodup ∧ (∀ c, (l.filter fun x => x.2 = (c, .king)).length = 1) ∧
    ¬ InCheck (ofList l) false

end InfiniteChess

open InfiniteChess in
/-- No algorithm decides whether White can force mate from a given finite position. -/
def Claim : Prop :=
  ¬ ∃ f : List (Square × Piece) → Bool, Computable f ∧
    ∀ l, Valid l → (f l = true ↔ WhiteWins (ofList l))
