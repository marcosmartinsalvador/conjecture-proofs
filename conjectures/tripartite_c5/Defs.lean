import conjectures.tripartite_c5.Statement

/-!
Shared definitions for the Lean proof of the Mahmoodian–Mirzakhani conjecture.
Each part of the graph is cut into four groups, twelve groups in all. A table is a list of
5-cycles on the groups with multiplicities.
-/

namespace TripartiteC5

/-- The twelve groups: 0-3 lie in part A, 4-7 in part B, 8-11 in part C. -/
abbrev Grp : Type := Fin 12

/-- The part of a group. -/
def gpart (g : Grp) : Fin 3 := ⟨g.val / 4, by omega⟩

/-- The position (0-3) of a group inside its part. -/
def gidx (g : Grp) : Fin 4 := ⟨g.val % 4, by omega⟩

/-- A cyclic sequence of five groups. -/
abbrev Word : Type := Fin 5 → Grp

/-- `w` is a 5-cycle on the groups (five distinct groups, consecutive ones in different parts)
that turns between the two colour classes of `σ g` at every group `g` it passes. -/
def Valid (σ : Grp → Grp → Bool) (w : Word) : Prop :=
  Function.Injective w ∧ (∀ i, gpart (w i) ≠ gpart (w (i + 1))) ∧
    ∀ i, σ (w i) (w (i - 1)) ≠ σ (w i) (w (i + 1))

/-- How many of the five sides of `w` join the groups `g` and `h`. -/
def cnt (w : Word) (g h : Grp) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 =>
    (w i = g ∧ w (i + 1) = h) ∨ (w i = h ∧ w (i + 1) = g)).card

/-- A table: group cycles with multiplicities. -/
abbrev Table : Type := List (Word × ℕ)

/-- How many sides of the table, with multiplicity, join the groups `g` and `h`. -/
def count (L : Table) (g h : Grp) : ℕ := (L.map fun x => x.2 * cnt x.1 g h).sum

/-- Multiply all multiplicities by `m`. -/
def scale (m : ℕ) (L : Table) : Table := L.map fun x => (x.1, m * x.2)

/-- The correction vector of a part whose size is `4a + e`: the four groups have
`a + hv e i` vertices. -/
def hv (e : ℤ) (i : Fin 4) : ℤ :=
  if e = -1 then (if i.val = 0 then -1 else 0)
  else if e = 1 then (if i.val = 0 then 1 else 0)
  else if e = 2 then (if i.val ≤ 1 then 1 else 0)
  else 0

/-- The part different from `I` and `J` (when these differ). -/
def third (I J : Fin 3) : Fin 3 := ⟨(6 - I.val - J.val) % 3, by omega⟩

/-- Sixteen times the entry of the edge vector `D_lam(d, q)` of PROOF.md, section 4, at the
pair of groups `g`, `h` (in different parts). -/
def num (e : Fin 3 → ℤ) (lam : ℤ) (d q : Fin 3 → ℤ) (g h : Grp) : ℤ :=
  16 * (d (gpart g) * hv (e (gpart h)) (gidx h) + d (gpart h) * hv (e (gpart g)) (gidx g)
        + lam * hv (e (gpart g)) (gidx g) * hv (e (gpart h)) (gidx h))
    + (q 0 + q 1 + q 2 + 2 * q (third (gpart g) (gpart h)))
    - (4 * d (gpart g) * e (gpart h) + 4 * d (gpart h) * e (gpart g)
        + lam * e (gpart g) * e (gpart h))

/-- The table `L` consists of valid cycles for `σ` and has edge vector `D_lam(d, q)`. -/
def TableFact (σ : Grp → Grp → Bool) (e : Fin 3 → ℤ) (L : Table) (lam : ℤ)
    (d q : Fin 3 → ℤ) : Prop :=
  (∀ x ∈ L, Valid σ x.1) ∧
    ∀ g h, gpart g ≠ gpart h → 16 * (count L g h : ℤ) = num e lam d q g h

/-! ### Sizes -/

/-- `n = 4 * aN n + eZ n` with `eZ n ∈ {-1, 0, 1, 2}`. -/
def aN (n : ℕ) : ℕ := (n + 1) / 4

def eZ (n : ℕ) : ℤ := (((n + 1) % 4 : ℕ) : ℤ) - 1

/-- The residue pattern of a triple. -/
def eT (r s t : ℕ) : Fin 3 → ℤ := ![eZ r, eZ s, eZ t]

/-- The number of vertices in group `g` when the parts have `r`, `s`, `t` vertices. -/
def wtZ (r s t : ℕ) (g : Grp) : ℤ :=
  ((aN (![r, s, t] (gpart g)) : ℕ) : ℤ) + hv (eZ (![r, s, t] (gpart g))) (gidx g)

def wtN (r s t : ℕ) (g : Grp) : ℕ := (wtZ r s t g).toNat

/-! ### The residue tables `R_{ijk}` (PROOF.md, section 5) -/

def d0 (i j k : ℕ) : Fin 3 → ℤ := ![(i : ℤ), (i : ℤ) + j, (i : ℤ) + j + k]

def rPr (e : Fin 3 → ℤ) (i : ℕ) : ℤ := 4 * (i : ℤ) + e 0
def sPr (e : Fin 3 → ℤ) (i j : ℕ) : ℤ := 4 * ((i : ℤ) + j) + e 1
def tPr (e : Fin 3 → ℤ) (i j k : ℕ) : ℤ := 4 * ((i : ℤ) + j + k) + e 2

def wR (e : Fin 3 → ℤ) (i j k : ℕ) : ℤ :=
  (5 * ((4 * rPr e i * sPr e i j - tPr e i j k * (rPr e i + sPr e i j)) / 2)) % 8

def vR (e : Fin 3 → ℤ) (i j k : ℕ) : ℤ :=
  24 + (wR e i j k + rPr e i * (tPr e i j k - sPr e i j) / 2) % 8

def uR (e : Fin 3 → ℤ) (i j k : ℕ) : ℤ :=
  96 + (rPr e i * sPr e i j - vR e i j k - 3 * wR e i j k) % 16

def qR (e : Fin 3 → ℤ) (i j k : ℕ) : Fin 3 → ℤ := ![uR e i j k, vR e i j k, wR e i j k]

/-! ### The parameters of a triple (PROOF.md, section 6) -/

def mN (r : ℕ) : ℕ := aN r / 4
def iN (r : ℕ) : ℕ := aN r % 4
def nN (r s : ℕ) : ℕ := (aN s - aN r) / 4
def jN (r s : ℕ) : ℕ := (aN s - aN r) % 4
def lN (s t : ℕ) : ℕ := (aN t - aN s) / 4
def kN (s t : ℕ) : ℕ := (aN t - aN s) % 4

/-- The numbers of cycles with their single vertex in C, B, A (forced by counting edges). -/
def zZ (r s t : ℕ) : ℤ := (4 * (r : ℤ) * s - (t : ℤ) * ((r : ℤ) + s)) / 10
def yZ (r s t : ℕ) : ℤ := zZ r s t + (r : ℤ) * ((t : ℤ) - s) / 2
def xZ (r s t : ℕ) : ℤ := zZ r s t + (s : ℤ) * ((t : ℤ) - r) / 2

def XZ (r s t : ℕ) : ℤ :=
  (xZ r s t - uR (eT r s t) (iN r) (jN r s) (kN s t) - 96 * (mN r : ℤ) - 64 * (nN r s : ℤ)
    - 32 * (lN s t : ℤ)) / 8

def YZ (r s t : ℕ) : ℤ :=
  (yZ r s t - vR (eT r s t) (iN r) (jN r s) (kN s t) - 32 * (lN s t : ℤ)) / 8

def ZZ (r s t : ℕ) : ℤ := (zZ r s t - wR (eT r s t) (iN r) (jN r s) (kN s t)) / 8

/-- Test (5) of PROOF.md. -/
def Cond5 (r s t : ℕ) : Prop :=
  0 ≤ YZ r s t ∧ 0 ≤ ZZ r s t ∧ ZZ r s t ≤ YZ r s t + 3 ∧ YZ r s t + 18 ≤ 2 * XZ r s t

instance (r s t : ℕ) : Decidable (Cond5 r s t) := by unfold Cond5; infer_instance

end TripartiteC5
