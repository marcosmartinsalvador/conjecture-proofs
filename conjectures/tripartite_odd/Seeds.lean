import conjectures.tripartite_odd.SeedData
import conjectures.tripartite_odd.Ext
import conjectures.tripartite_odd.Packet

/-!
# The tables of section 2 and their lengthened versions (definitions only)

Base length `2 k₀ + 1` with `k₀ = 4` or `5`; for `k = k₀ + 2 h` every walk gets `h` laps of a
square after its position 1 (PROOF.md, section 3). `tabAr0` is the pure A table with every
walk reversed, so that the same rule gives the paper's "last C" insertion.
-/

namespace TripartiteOdd

/-- The sign array of section 2. -/
def sig1 : Ty → Ty → Bool := sgOf sgn1L

/-- The lap inserted at type `b` when the walk comes from `prev` (singleton part `i`). -/
def lapAt (i : Fin 3) (b prev : Ty) : ℕ → Ty :=
  seqOf (((lapL.getD i.val []).getD b.val []).getD prev.val [])

def k0of (k : ℕ) : ℕ := if k % 2 = 0 then 4 else 5

def hof (k : ℕ) : ℕ := (k - k0of k) / 2

def tabA0 (k0 : ℕ) (i : Fin 64) : ℕ → Ty :=
  seqOf ((if k0 = 4 then tabAL4 else tabAL5).getD i.val [])

def tabAr0 (k0 : ℕ) (i : Fin 64) : ℕ → Ty :=
  seqOf ((if k0 = 4 then tabArL4 else tabArL5).getD i.val [])

def tabB0 (k0 : ℕ) (i : Fin 64) : ℕ → Ty :=
  seqOf ((if k0 = 4 then tabBL4 else tabBL5).getD i.val [])

def tabC0 (k0 : ℕ) (i : Fin 64) : ℕ → Ty :=
  seqOf ((if k0 = 4 then tabCL4 else tabCL5).getD i.val [])

/-- The Y walks, reversed: part sequence `A (C B)^(k₀-2) C A C B`, the second `A` (at
position `2 k₀ - 2`) of type `a`. -/
def mixY0 (k0 : ℕ) (a : Fin 4) : ℕ → Ty :=
  seqOf ((if k0 = 4 then mixYL4 else mixYL5).getD a.val [])

/-- The Z walks, reversed: part sequence `A (B C)^(k₀-2) B A B C`. -/
def mixZ0 (k0 : ℕ) (a : Fin 4) : ℕ → Ty :=
  seqOf ((if k0 = 4 then mixZL4 else mixZL5).getD a.val [])

/-- The 31 basis walks, as indices into the pure A table. -/
def bas0 (k0 : ℕ) (i : Fin 31) : Fin 64 :=
  ⟨((if k0 = 4 then basL4 else basL5).getD i.val 0) % 64, Nat.mod_lt _ (by norm_num)⟩

/-- The 31 rows (pairs of types) of the unit minor. -/
def rows0 (k0 : ℕ) (r : Fin 31) : Ty × Ty :=
  (if k0 = 4 then rowsL4 else rowsL5).getD r.val (0, 0)

/-- The inverse of the minor: `binv0 k0 i r` multiplies the entry at row `r` in the
coefficient of walk `i`. -/
def binv0 (k0 : ℕ) (i r : Fin 31) : ℤ :=
  ((if k0 = 4 then binvL4 else binvL5).getD i.val []).getD r.val 0

/-- The forest in the link at type `u`: the parent of the neighbouring type `y` (a root is
its own parent). Every tree has depth at most two. -/
def par0 (k0 : ℕ) (u y : Ty) : Ty :=
  ((if k0 = 4 then parL4 else parL5).getD u.val []).getD y.val 0

/-- A child of the root `y` in the link at `u`. -/
def kid0 (k0 : ℕ) (u y : Ty) : Ty :=
  ((if k0 = 4 then kidL4 else kidL5).getD u.val []).getD y.val 0

/-- The witness for the tree edge from `y` to its parent in the link at `u`:
`(version, walk, start, orientation)`. Version 0 is `tabA0`, version 1 is `tabAr0`; the walk
`β` has `(β start, β (start+1), β (start+2)) = (y, u, parent)` for orientation 0 and
`(parent, u, y)` for orientation 1; `start ≥ 1`. -/
def wit0 (k0 : ℕ) (u y : Ty) : ℕ × ℕ × ℕ × ℕ :=
  ((if k0 = 4 then witL4 else witL5).getD u.val []).getD y.val (0, 0, 0, 0)

/-- A walk of the base length, lengthened for `k` (singleton part `i`). -/
def extW (i : Fin 3) (k : ℕ) (β : ℕ → Ty) : ℕ → Ty :=
  ext (2 * k0of k + 1) (hof k) β (lapAt i (β 1) (β 0))

def extA (k : ℕ) (j : Fin 64) : ℕ → Ty := extW 0 k (tabA0 (k0of k) j)

def extAr (k : ℕ) (j : Fin 64) : ℕ → Ty := extW 0 k (tabAr0 (k0of k) j)

def extB (k : ℕ) (j : Fin 64) : ℕ → Ty := extW 1 k (tabB0 (k0of k) j)

def extC (k : ℕ) (j : Fin 64) : ℕ → Ty := extW 2 k (tabC0 (k0of k) j)

def yW (k : ℕ) (a : Fin 4) : ℕ → Ty := extW 0 k (mixY0 (k0of k) a)

def zW (k : ℕ) (a : Fin 4) : ℕ → Ty := extW 0 k (mixZ0 (k0of k) a)

/-- The lifts of the two lengthened pure A tables. -/
def WA (k : ℕ) (w : ℕ → Lab (k + 1)) : Prop :=
  (∃ i, IsLift (k + 1) (2 * k + 1) (extA k i) w) ∨
    ∃ i, IsLift (k + 1) (2 * k + 1) (extAr k i) w

/-- Legal vectors on the labels, for the sign array of section 2. -/
abbrev Legal (k : ℕ) (E : Lab (k + 1) → Lab (k + 1) → ℤ) : Prop :=
  GLegal lp (sgnZ (lsig sig1)) k E

/-- The three packet vectors. -/
def cA (k : ℕ) : Fin 3 → ℕ := ![4 * (2 * k - 1), 4, 4]

def cB (k : ℕ) : Fin 3 → ℕ := ![4, 4 * (2 * k - 1), 4]

def cC (k : ℕ) : Fin 3 → ℕ := ![4, 4, 4 * (2 * k - 1)]

theorem len_eq (k : ℕ) (hk : 4 ≤ k) : 2 * k0of k + 1 + 4 * hof k = 2 * k + 1 := by
  unfold hof k0of
  split_ifs <;> omega

end TripartiteOdd
