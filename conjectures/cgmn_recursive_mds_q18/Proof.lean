import conjectures.cgmn_recursive_mds_q18.Statement
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Proof of `Claim`: an explicit recursively differentiable quasigroup of order 18

Part 1 is general: if `f` and its recursive derivative are both Latin, any two words of the
full 2-recursive code of length 4 agree in at most one coordinate, so they are at distance
at least 3. Part 2 checks, by kernel `decide` on the explicit table, that the table below and
its recursive derivative are Latin.

The table was found by an Opus 5.5 scout of this project (4 Dec 2026) with a SAT solver, in
the family of quasigroups on Z₁₇ ∪ {∞} with the automorphism x ↦ x + 1 (∞ = 17 fixed):
for a, b ∈ Z₁₇, `a ∗ b = F((b − a) mod 17) + a` with
F = [0, 2, 15, 7, 16, 14, 9, 12, 1, 3, 8, 13, ∞, 10, 5, 4, 6] (and ∞ + a = ∞),
`a ∗ ∞ = 11 + a`, `∞ ∗ b = 16 + b`, `∞ ∗ ∞ = ∞`.
-/

/-! ## Part 1: Latin law and Latin derivative give distance at least 3 -/

section General

variable {q : ℕ} {f : Fin q → Fin q → Fin q}

theorem IsLatin.row_inj (hf : IsLatin f) {a b b' : Fin q} (h : f a b = f a b') : b = b' :=
  (hf.1 a).1 h

theorem IsLatin.col_inj (hf : IsLatin f) {a a' b : Fin q} (h : f a b = f a' b) : a = a' :=
  (hf.2 b).1 h

/-- If `f` and its recursive derivative are Latin, two code words that agree in two
distinct coordinates come from the same starting pair. -/
theorem eq_of_two_agree (hf : IsLatin f) (hg : IsLatin (recDeriv f)) {a b a' b' : Fin q}
    {i j : Fin 4} (hij : i ≠ j) (hi : codeWord f a b i = codeWord f a' b' i)
    (hj : codeWord f a b j = codeWord f a' b' j) : a = a' ∧ b = b' := by
  have g_eq : ∀ x y, recDeriv f x y = f y (f x y) := fun _ _ => rfl
  -- the six pairs of coordinates
  have p01 : a = a' → b = b' → a = a' ∧ b = b' := fun h1 h2 => ⟨h1, h2⟩
  have p02 : a = a' → f a b = f a' b' → a = a' ∧ b = b' := by
    rintro rfl h; exact ⟨rfl, hf.row_inj h⟩
  have p03 : a = a' → f b (f a b) = f b' (f a' b') → a = a' ∧ b = b' := by
    rintro rfl h; rw [← g_eq, ← g_eq] at h; exact ⟨rfl, hg.row_inj h⟩
  have p12 : b = b' → f a b = f a' b' → a = a' ∧ b = b' := by
    rintro rfl h; exact ⟨hf.col_inj h, rfl⟩
  have p13 : b = b' → f b (f a b) = f b' (f a' b') → a = a' ∧ b = b' := by
    rintro rfl h; rw [← g_eq, ← g_eq] at h; exact ⟨hg.col_inj h, rfl⟩
  have p23 : f a b = f a' b' → f b (f a b) = f b' (f a' b') → a = a' ∧ b = b' := by
    intro h1 h2
    rw [h1] at h2
    have hb : b = b' := hf.col_inj h2
    subst hb
    exact ⟨hf.col_inj h1, rfl⟩
  fin_cases i <;> fin_cases j <;> simp [codeWord] at hi hj hij ⊢ <;>
    first
    | exact p01 hi hj | exact p01 hj hi | exact p02 hi hj | exact p02 hj hi
    | exact p03 hi hj | exact p03 hj hi | exact p12 hi hj | exact p12 hj hi
    | exact p13 hi hj | exact p13 hj hi | exact p23 hi hj | exact p23 hj hi

theorem three_le_hamming (hf : IsLatin f) (hg : IsLatin (recDeriv f)) {a b a' b' : Fin q}
    (hne : (a, b) ≠ (a', b')) : 3 ≤ hamming (codeWord f a b) (codeWord f a' b') := by
  set u := codeWord f a b
  set v := codeWord f a' b'
  have hagree : (Finset.univ.filter (fun i : Fin 4 => ¬ (u i ≠ v i))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hj
    by_contra hij
    obtain ⟨h1, h2⟩ := eq_of_two_agree hf hg hij hi hj
    exact hne (by rw [h1, h2])
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 4))) (fun i : Fin 4 => u i ≠ v i)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  unfold hamming
  omega

end General

/-! ## Part 2: the explicit table, checked by kernel `decide` -/

/-- The Cayley table: row `a`, column `b`, entry `a ∗ b`. -/
def rows : List (List ℕ) := [
  [0, 2, 15, 7, 16, 14, 9, 12, 1, 3, 8, 13, 17, 10, 5, 4, 6, 11],
  [7, 1, 3, 16, 8, 0, 15, 10, 13, 2, 4, 9, 14, 17, 11, 6, 5, 12],
  [6, 8, 2, 4, 0, 9, 1, 16, 11, 14, 3, 5, 10, 15, 17, 12, 7, 13],
  [8, 7, 9, 3, 5, 1, 10, 2, 0, 12, 15, 4, 6, 11, 16, 17, 13, 14],
  [14, 9, 8, 10, 4, 6, 2, 11, 3, 1, 13, 16, 5, 7, 12, 0, 17, 15],
  [17, 15, 10, 9, 11, 5, 7, 3, 12, 4, 2, 14, 0, 6, 8, 13, 1, 16],
  [2, 17, 16, 11, 10, 12, 6, 8, 4, 13, 5, 3, 15, 1, 7, 9, 14, 0],
  [15, 3, 17, 0, 12, 11, 13, 7, 9, 5, 14, 6, 4, 16, 2, 8, 10, 1],
  [11, 16, 4, 17, 1, 13, 12, 14, 8, 10, 6, 15, 7, 5, 0, 3, 9, 2],
  [10, 12, 0, 5, 17, 2, 14, 13, 15, 9, 11, 7, 16, 8, 6, 1, 4, 3],
  [5, 11, 13, 1, 6, 17, 3, 15, 14, 16, 10, 12, 8, 0, 9, 7, 2, 4],
  [3, 6, 12, 14, 2, 7, 17, 4, 16, 15, 0, 11, 13, 9, 1, 10, 8, 5],
  [9, 4, 7, 13, 15, 3, 8, 17, 5, 0, 16, 1, 12, 14, 10, 2, 11, 6],
  [12, 10, 5, 8, 14, 16, 4, 9, 17, 6, 1, 0, 2, 13, 15, 11, 3, 7],
  [4, 13, 11, 6, 9, 15, 0, 5, 10, 17, 7, 2, 1, 3, 14, 16, 12, 8],
  [13, 5, 14, 12, 7, 10, 16, 1, 6, 11, 17, 8, 3, 2, 4, 15, 0, 9],
  [1, 14, 6, 15, 13, 8, 11, 0, 2, 7, 12, 17, 9, 4, 3, 5, 16, 10],
  [16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17]
]

/-- The operation read off the table. (The `% 18` only makes the type right; every entry
is already below 18, see `rows_entries_lt`.) -/
def op (a b : Fin 18) : Fin 18 :=
  ⟨((rows.getD a.val []).getD b.val 0) % 18, Nat.mod_lt _ (by decide)⟩

theorem rows_entries_lt : ∀ a b : Fin 18, (rows.getD a.val []).getD b.val 0 < 18 := by
  decide

theorem op_row_inj : ∀ a b c : Fin 18, op a b = op a c → b = c := by decide
theorem op_col_inj : ∀ a b c : Fin 18, op b a = op c a → b = c := by decide
theorem deriv_row_inj : ∀ a b c : Fin 18, recDeriv op a b = recDeriv op a c → b = c := by
  decide
theorem deriv_col_inj : ∀ a b c : Fin 18, recDeriv op b a = recDeriv op c a → b = c := by
  decide

/-- An operation on `Fin q` whose rows and columns are injective is Latin. -/
theorem isLatin_of_inj {q : ℕ} (g : Fin q → Fin q → Fin q)
    (hr : ∀ a b c, g a b = g a c → b = c) (hc : ∀ a b c, g b a = g c a → b = c) :
    IsLatin g :=
  ⟨fun a => Finite.injective_iff_bijective.mp fun _ _ h => hr a _ _ h,
   fun b => Finite.injective_iff_bijective.mp fun _ _ h => hc b _ _ h⟩

theorem result : Claim := by
  have hf : IsLatin op := isLatin_of_inj op op_row_inj op_col_inj
  have hg : IsLatin (recDeriv op) := isLatin_of_inj _ deriv_row_inj deriv_col_inj
  exact ⟨op, hf, hg, fun a b a' b' hne => three_le_hamming hf hg hne⟩
