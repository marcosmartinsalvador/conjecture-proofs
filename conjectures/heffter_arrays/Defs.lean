import Mathlib

/-!
# Integer Heffter array sets: definitions for the Lean proof

Everything here is a definition (no theorem). A *block* is a rectangle of integers given as
a list of rows. The finite certificates of `bases.json` and `patterns.json` are tables of
signed, 1-based indices; `fill` turns such a table and a list of labels into a block.
The label lists are unions of intervals whose left ends depend linearly on up to four
parameters (`Seg`, `specList`), so a table is a valid block for every value of the
parameters as soon as it is one at five base points (`Cert`, proved sound in `Sound.lean`).
-/

namespace Heffter

/-- A block: a list of rows of integers. -/
abbrev Block := List (List ℤ)

/-- Sum of column `j` of a block. -/
def colSum (B : Block) (j : ℕ) : ℤ := (B.map fun r => r.getD j 0).sum

/-- `B` has `m` rows of length `k`, and every row and every column sums to zero. -/
def IsBlock (m k : ℕ) (B : Block) : Prop :=
  B.length = m ∧ (∀ r ∈ B, r.length = k ∧ r.sum = 0) ∧ ∀ j < k, colSum B j = 0

instance (m k : ℕ) (B : Block) : Decidable (IsBlock m k B) :=
  inferInstanceAs (Decidable
    (B.length = m ∧ (∀ r ∈ B, r.length = k ∧ r.sum = 0) ∧ ∀ j < k, colSum B j = 0))

/-- The labels (absolute values) of one block, with multiplicity. -/
def labelsOf (B : Block) : Multiset ℕ := ↑(B.flatten.map Int.natAbs)

/-- The labels of a list of blocks, with multiplicity. -/
def labels (Bs : List Block) : Multiset ℕ := (Bs.map labelsOf).sum

/-- The interval `a, a+1, …, a+n-1` as a multiset. -/
def iv (a n : ℕ) : Multiset ℕ := ↑(List.range' a n)

/-- An interval of `n` consecutive labels whose left end is
`c + ax * x + ay * y + av * v + az * z` for parameters `x y v z`. -/
structure Seg where
  c : ℕ
  ax : ℕ
  ay : ℕ
  av : ℕ
  az : ℕ
  n : ℕ

/-- The left end of a segment at given parameters. -/
def Seg.start (s : Seg) (x y v z : ℕ) : ℕ := s.c + s.ax * x + s.ay * y + s.av * v + s.az * z

/-- The labels of a list of segments, in order, as a list. -/
def specList (spec : List Seg) (x y v z : ℕ) : List ℕ :=
  spec.flatMap fun s => List.range' (s.start x y v z) s.n

/-- The labels of a list of segments as a multiset. -/
def specM (spec : List Seg) (x y v z : ℕ) : Multiset ℕ :=
  (spec.map fun s => iv (s.start x y v z) s.n).sum

/-- The total number of labels of a list of segments. -/
def specLen (spec : List Seg) : ℕ := (spec.map Seg.n).sum

/-- The entry for the signed 1-based index `i`: the label number `|i|`, with the sign of `i`. -/
def ent (L : List ℕ) (i : ℤ) : ℤ := i.sign * (L.getD (i.natAbs - 1) 0 : ℤ)

/-- Fill a table of signed 1-based indices with the labels `L`. -/
def fill (t : Block) (L : List ℕ) : Block := t.map fun r => r.map (ent L)

/-- The five base points of the parameter space. -/
def basePts : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]

/-- A finite certificate: the tables `tts` (height `h`) and `fts` (height four), of width `k`,
use each index `1, …, specLen spec` once in absolute value, and at each of the five base
points of the parameters they fill to blocks with zero row and column sums. -/
def Cert (k h : ℕ) (tts fts : List Block) (spec : List Seg) : Prop :=
  ((tts ++ fts).flatMap fun t => t.flatten.map Int.natAbs).Perm (List.range' 1 (specLen spec)) ∧
  ∀ pt ∈ basePts,
    (∀ t ∈ tts, IsBlock h k (fill t (specList spec pt.1 pt.2.1 pt.2.2.1 pt.2.2.2))) ∧
    (∀ t ∈ fts, IsBlock 4 k (fill t (specList spec pt.1 pt.2.1 pt.2.2.1 pt.2.2.2)))

instance (k h : ℕ) (tts fts : List Block) (spec : List Seg) : Decidable (Cert k h tts fts spec) :=
  inferInstanceAs (Decidable
    (((tts ++ fts).flatMap fun t => t.flatten.map Int.natAbs).Perm
        (List.range' 1 (specLen spec)) ∧
      ∀ pt ∈ basePts,
        (∀ t ∈ tts, IsBlock h k (fill t (specList spec pt.1 pt.2.1 pt.2.2.1 pt.2.2.2))) ∧
        (∀ t ∈ fts, IsBlock 4 k (fill t (specList spec pt.1 pt.2.1 pt.2.2.1 pt.2.2.2)))))

/-- `nt` blocks of height `h` and `nf` blocks of height four, all of width `k` with zero row
and column sums, whose labels are exactly the multiset `M`. -/
def Pieces (k h nt nf : ℕ) (M : Multiset ℕ) : Prop :=
  ∃ talls fours : List Block, talls.length = nt ∧ fours.length = nf ∧
    (∀ B ∈ talls, IsBlock h k B) ∧ (∀ B ∈ fours, IsBlock 4 k B) ∧
    labels talls + labels fours = M

/-- The six intervals of labels used by `s` steps of a line (five when `k = 3`):
`x … x+2s-1`, `y+1 … y+s`, `x+y+s … x+y+2s-1`, `v+1 … v+s`, `x+v+s+1 … x+v+2s`,
and for `k = 5` also `z … z+4s-1`. -/
def regionSpec (k s : ℕ) : List Seg :=
  [⟨0, 1, 0, 0, 0, 2 * s⟩, ⟨1, 0, 1, 0, 0, s⟩, ⟨s, 1, 1, 0, 0, s⟩, ⟨1, 0, 0, 1, 0, s⟩,
    ⟨s + 1, 1, 0, 1, 0, s⟩] ++ (if k = 5 then [⟨0, 0, 0, 0, 1, 4 * s⟩] else [])

/-- The labels of `s` steps of a line, as a multiset. -/
def RegionM (k s x y v z : ℕ) : Multiset ℕ := specM (regionSpec k s) x y v z

/-- The five intervals of labels used by `s` steps of a line in the height-five case. -/
def region5Spec (s : ℕ) : List Seg :=
  [⟨1, 1, 0, 0, 0, 2 * s⟩, ⟨1, 0, 1, 0, 0, s⟩, ⟨s, 1, 1, 0, 0, s⟩, ⟨1, 0, 0, 1, 0, s⟩,
    ⟨s + 3, 1, 0, 1, 0, s⟩]

/-- The labels of `s` steps of a line in the height-five case, as a multiset. -/
def Region5M (s x y v : ℕ) : Multiset ℕ := specM (region5Spec s) x y v 0

/-- Segments of a base: class `j` (counted from 0) holds `g_j` labels starting at
`g_0 + … + g_{j-1} + 1 + j * T`, where `T` is the first parameter. -/
def baseSpecAux : ℕ → ℕ → List ℕ → List Seg
  | _, _, [] => []
  | j, G, a :: rest => ⟨G + 1, j, 0, 0, 0, a⟩ :: baseSpecAux (j + 1) (G + a) rest

/-- The segments of the base with gap counts `g`. -/
def baseSpec (g : List ℕ) : List Seg := baseSpecAux 0 0 g

/-- The labels of the base with gap counts `g` at the value `T`, as a multiset. -/
def BaseM (g : List ℕ) (T : ℕ) : Multiset ℕ := specM (baseSpec g) T 0 0 0

end Heffter
