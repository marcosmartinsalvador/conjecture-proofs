import Mathlib

/-!
# The finite step: a checker for the certificate, and its soundness

World states are masks `S < 2^20`; bit `j` stands for class `j`, in this order:
`s₀..s₃` (0–3, v–Vᵢ), `c₀..c₃` (4–7, inside Vᵢ), `t₀..t₃` (8–11, R–Vᵢ),
`b₀₁ b₀₂ b₀₃ b₁₂ b₁₃ b₂₃` (12–17, Vᵢ–Vⱼ), `u` (18, v–R), `w` (19, inside R).

`Hyps F` collects what the world proves about `F S = h(G_S)`; `Finite.no_function` says that no `F`
satisfies them all. The proof runs a checker on a certificate (`CertData.lean`) in the kernel.
-/

namespace Evasive.Fin20

/-- The 24 permutations of the four groups, as lists `[g 0, g 1, g 2, g 3]`. -/
def syms : List (List ℕ) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
   [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
   [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
   [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]

/-- Index of the block between groups `i < j`. -/
def bIdx (i j : ℕ) : ℕ :=
  let a := min i j
  let b := max i j
  12 + (if a = 0 then b - 1 else if a = 1 then b + 1 else 5)

/-- The two groups of block `k` (`k < 6`). -/
def bEnds (k : ℕ) : ℕ × ℕ :=
  if k = 0 then (0, 1) else if k = 1 then (0, 2) else if k = 2 then (0, 3)
  else if k = 3 then (1, 2) else if k = 4 then (1, 3) else (2, 3)

/-- The class that class `j` goes to when the groups are permuted by `g`. -/
def classImg (g : List ℕ) (j : ℕ) : ℕ :=
  if j < 4 then g.getD j 0
  else if j < 8 then 4 + g.getD (j - 4) 0
  else if j < 12 then 8 + g.getD (j - 8) 0
  else if j < 18 then bIdx (g.getD (bEnds (j - 12)).1 0) (g.getD (bEnds (j - 12)).2 0)
  else j

/-- Permute a world state. -/
def act (g : List ℕ) (S : ℕ) : ℕ :=
  (List.range 20).foldl (fun T j => if S.testBit j then T ||| (1 <<< classImg g j) else T) 0

/-- Bit test. -/
abbrev has (S j : ℕ) : Bool := S.testBit j

/-- A world graph has a vertex joined to all others (enough: the classes of the star of one
vertex are all present). -/
def dom (S : ℕ) : Bool :=
  (has S 0 && has S 1 && has S 2 && has S 3 && has S 18) ||
  (has S 8 && has S 9 && has S 10 && has S 11 && has S 18 && has S 19) ||
  (has S 0 && has S 4 && has S 8 && has S 12 && has S 13 && has S 14) ||
  (has S 1 && has S 5 && has S 9 && has S 12 && has S 15 && has S 16) ||
  (has S 2 && has S 6 && has S 10 && has S 13 && has S 15 && has S 17) ||
  (has S 3 && has S 7 && has S 11 && has S 14 && has S 16 && has S 17)

/-- A world graph has an isolated vertex. -/
def iso (S : ℕ) : Bool :=
  (!has S 0 && !has S 1 && !has S 2 && !has S 3 && !has S 18) ||
  (!has S 8 && !has S 9 && !has S 10 && !has S 11 && !has S 18 && !has S 19) ||
  (!has S 0 && !has S 4 && !has S 8 && !has S 12 && !has S 13 && !has S 14) ||
  (!has S 1 && !has S 5 && !has S 9 && !has S 12 && !has S 15 && !has S 16) ||
  (!has S 2 && !has S 6 && !has S 10 && !has S 13 && !has S 15 && !has S 17) ||
  (!has S 3 && !has S 7 && !has S 11 && !has S 14 && !has S 16 && !has S 17)

/-- The round-up tables of the four relabellings: entry `j` is the set of classes that a pair of
class `j` can be sent to. -/
def relTab : List (List ℕ) :=
  [[8, 2, 4, 262145, 128, 32, 64, 524560, 16384, 4096, 8192, 272, 65536, 131072, 18432, 32768,
    4608, 9216, 1, 16],
   [32768, 8192, 132096, 68, 32, 16, 526464, 68, 65536, 16384, 2176, 131080, 4096, 66048, 32770,
    16640, 8193, 394248, 131072, 128],
   [8192, 4353, 4112, 16384, 64, 786978, 4112, 128, 32768, 546, 4128, 65536, 33796, 40960, 131072,
    4899, 67592, 81920, 4096, 32],
   [65536, 4096, 32768, 546, 128, 16, 64, 786978, 65536, 4096, 32768, 546, 16384, 131072, 67592,
    8192, 4353, 33796, 32, 32]]

/-- Round up a world state by relabelling `m`. -/
def rel (m S : ℕ) : ℕ :=
  (List.range 20).foldl (fun T j => if S.testBit j then T ||| ((relTab.getD m []).getD j 0) else T) 0

/-- The orbit of class `j` under the class permutation of `g` (orders are at most 4). -/
def orbit (g : List ℕ) (j : ℕ) : ℕ :=
  let j1 := classImg g j
  let j2 := classImg g j1
  let j3 := classImg g j2
  (1 <<< j) ||| (1 <<< j1) ||| (1 <<< j2) ||| (1 <<< j3)

/-- The orbits of `g` on the classes in `D`, one mask each. -/
def orbits (g : List ℕ) (D : ℕ) : List ℕ :=
  ((List.range 20).foldl (fun (acc : ℕ × List ℕ) j =>
    if D.testBit j && !acc.1.testBit j then
      (acc.1 ||| orbit g j, acc.2 ++ [orbit g j]) else acc) (0, [])).2

/-- All unions of a list of orbits, with sign `(-1)^(number of orbits)`. -/
def unions : List ℕ → List (ℤ × ℕ)
  | [] => [(1, 0)]
  | o :: os => (unions os) ++ (unions os).map (fun p => (-p.1, p.2 ||| o))

/-- The terms of the test for the interval `[A, B]` and the group permutation `g`. -/
def testTerms (A B : ℕ) (g : List ℕ) : List (ℤ × ℕ) :=
  (unions (orbits g (B ^^^ A))).map (fun p => (p.1, A ||| p.2))

/-- Twice the free weight: a block counts 2, an inside 1. -/
def weight2 (D : ℕ) : ℕ :=
  (List.range 20).foldl (fun w j => if D.testBit j then w + (if j < 12 then 1 else 2) else w) 0

/-- A test that the world provides: `A ⊆ B < 2^20`, the free classes are insides and blocks, their
weight is at least 6, and `g` fixes `A` and `B`. -/
def validTest (A B : ℕ) (g : List ℕ) : Bool :=
  decide (B < 2 ^ 20) && (A &&& B == A) &&
  ((B ^^^ A) &&& 0xC0F0F == 0) &&
  decide (12 ≤ weight2 (B ^^^ A)) && (act g A == A) && (act g B == B)

/-- Checks on the list of orbits of `g` on the classes of `D`: no repeats, each is the orbit of a
class of `D` and lies in `D`, and the orbit of every class of `D` is in the list. -/
def orbitsOK (g : List ℕ) (D : ℕ) : Bool :=
  decide (orbits g D).Nodup &&
  (orbits g D).all (fun M => (M &&& D == M) &&
    (List.range 20).any (fun j => D.testBit j && M == orbit g j)) &&
  (List.range 20).all (fun j => !D.testBit j || (orbits g D).contains (orbit g j))

/-- What the world provides about `F S = h(G_S)`. -/
structure Hyps (F : ℕ → Bool) : Prop where
  sym : ∀ g ∈ syms, ∀ S, S < 2 ^ 20 → F (act g S) = F S
  mono : ∀ S T, T < 2 ^ 20 → S &&& T = S → F S = true → F T = true
  rel : ∀ m, m < 4 → ∀ S, S < 2 ^ 20 → F S = true → F (rel m S) = true
  dom : ∀ S, S < 2 ^ 20 → dom S = true → F S = true
  iso : ∀ S, S < 2 ^ 20 → iso S = true → F S = false
  test : ∀ A B, ∀ g ∈ syms, validTest A B g = true → orbitsOK g (B ^^^ A) = true →
    F A = false → F B = true →
    ((testTerms A B g).map (fun p => if F p.2 then (0 : ℤ) else p.1)).sum = 0

end Evasive.Fin20
