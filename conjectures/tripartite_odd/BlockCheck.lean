import conjectures.tripartite_odd.Lap

/-!
# A checker for one table of sixteen walks (the second finite lemma, PROOF.md section 8)

A table is stored as a `BlockRec`: the profile `p q u`, the sign array (twelve numbers; bit
`b` of number `a` is the sign of `b` at `a`), the twelve squares and the sixteen walks as
lists of types, and for each walk the three squares given to it. `blockOK` tests everything
that `SqOK` and `Fam` ask for; `blockOK_sound` says the test is right.
-/

namespace TripartiteOdd

/-- The periodic sequence that repeats a list. -/
def seqOf (l : List Ty) (i : ℕ) : Ty := l.getD (i % l.length) 0

/-- The sign array read from twelve numbers. -/
def sgOf (rows : List ℕ) (a b : Ty) : Bool := (rows.getD a.val 0).testBit b.val

/-- One table of sixteen walks, as data. -/
structure BlockRec where
  p : ℕ
  q : ℕ
  u : ℕ
  sgn : List ℕ
  sq : List (List (List Ty))
  walks : List (List Ty)
  marks : List (List (Fin 4))

/-- The square number `c` of the pair `e`. -/
def sqOf (sq : List (List (List Ty))) (e : Fin 3) (c : Fin 4) : ℕ → Ty :=
  seqOf ((sq.getD e.val []).getD c.val [])

/-- Walk number `j` of a table. -/
def wOf (B : BlockRec) (j : Fin 16) : ℕ → Ty := seqOf (B.walks.getD j.val [])

/-- The square of the pair `e` given to walk `j`. -/
def mkOf (B : BlockRec) (j : Fin 16) (e : Fin 3) : Fin 4 := (B.marks.getD j.val []).getD e.val 0

/-- The turning test on the first `ℓ` positions. -/
def turnB (σ : Ty → Ty → Bool) (w : ℕ → Ty) (ℓ : ℕ) : Bool :=
  (List.range ℓ).all fun i =>
    decide (tp (w i) ≠ tp (w (i + 1))) && (σ (w (i + 1)) (w i) != σ (w (i + 1)) (w (i + 2)))

/-- `ecnt`, computed on a list. -/
def ecntL (w : ℕ → Ty) (ℓ : ℕ) (a b : Ty) : ℕ :=
  ((List.range ℓ).map fun i => edge (w i) (w (i + 1)) a b).sum

/-- `vis`, computed on a list. -/
def visL (w : ℕ → Ty) (ℓ : ℕ) (x : Ty) : ℕ :=
  ((List.range ℓ).map fun i => if w i = x then 1 else 0).sum

/-- The test of one table. -/
def blockOK (B : BlockRec) : Bool :=
  let σ := sgOf B.sgn
  let ℓ := B.p + B.q + B.u
  let V := if ℓ = 9 then 1 else 2
  let ty := List.finRange 12
  ((List.finRange 3).all fun e =>
    ((List.finRange 4).all fun c =>
      ((B.sq.getD e.val []).getD c.val []).length == 4 &&
      turnB σ (sqOf B.sq e c) 4 &&
      (ty.all fun x => decide (visL (sqOf B.sq e c) 4 x ≤ 1)) &&
      ((List.finRange 16).filter fun j => mkOf B j e == c).length == 4) &&
    (ty.all fun a => ty.all fun b =>
      tp a == tp b ||
      ((List.finRange 4).map fun c => ecntL (sqOf B.sq e c) 4 a b).sum ==
        (if pairIdx a b = e then 1 else 0))) &&
  ((List.finRange 16).all fun j =>
    (B.walks.getD j.val []).length == ℓ &&
    turnB σ (wOf B j) ℓ &&
    (ty.all fun x => decide (visL (wOf B j) ℓ x ≤ V)) &&
    ((List.finRange 3).all fun e =>
      (List.range ℓ).any fun i => (List.range 4).any fun h =>
        wOf B j i == sqOf B.sq e (mkOf B j e) h)) &&
  (ty.all fun a => ty.all fun b =>
    tp a == tp b ||
    ((List.finRange 16).map fun j => ecntL (wOf B j) ℓ a b).sum == ![B.p, B.q, B.u] (pairIdx a b))

theorem bc_seqOf_per (l : List Ty) : Per l.length (seqOf l) := by
  intro i; simp [seqOf, Nat.add_mod_right]

theorem bc_turn {σ : Ty → Ty → Bool} {w : ℕ → Ty} {ℓ : ℕ} (h : turnB σ w ℓ = true)
    (hp : Per ℓ w) (hℓ : 0 < ℓ) : Turning tp σ w := by
  intro i
  have hi := (List.all_eq_true.1 h) (i % ℓ) (List.mem_range.2 (Nat.mod_lt _ hℓ))
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hi
  have hk : ∀ k, w (i % ℓ + k) = w (i + k) := by
    intro k
    have := hp.add_mul (i % ℓ + k) (i / ℓ)
    rw [← this]; congr 1
    have := Nat.mod_add_div' i ℓ; omega
  have h0 := hk 0
  simp only [Nat.add_zero] at h0
  rw [h0, hk 1, hk 2] at hi
  exact hi

theorem bc_listsum (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem bc_ecntL (w : ℕ → Ty) (ℓ : ℕ) (a b : Ty) : ecntL w ℓ a b = ecnt ℓ w a b := by
  unfold ecntL ecnt; exact bc_listsum _ _

theorem bc_visL (w : ℕ → Ty) (ℓ : ℕ) (x : Ty) : visL w ℓ x = vis ℓ w x := by
  unfold visL vis; exact bc_listsum _ _

theorem bc_finsum {n : ℕ} (f : Fin n → ℕ) : ((List.finRange n).map f).sum = ∑ j, f j := by
  rw [Fin.sum_univ_def]

theorem bc_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).filter fun j => decide (p j)).length = (Finset.univ.filter p).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext j; simp

theorem bc_filter_beq {n : ℕ} (f : Fin n → Fin 4) (c : Fin 4) :
    ((List.finRange n).filter fun j => f j == c).length = (Finset.univ.filter fun j => f j = c).card := by
  rw [← bc_filter]
  congr 2

/-- The test is sound. -/
theorem blockOK_sound (B : BlockRec) (h : blockOK B = true) :
    SqOK (sgOf B.sgn) (sqOf B.sq) ∧
    Fam (sgOf B.sgn) (sqOf B.sq) (B.p + B.q + B.u) (if B.p + B.q + B.u = 9 then 1 else 2)
      ![B.p, B.q, B.u] (wOf B) (mkOf B) := by
  simp only [blockOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    List.mem_range, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, forall_const] at h
  obtain ⟨⟨hA, hB⟩, hC⟩ := h
  have hsper : ∀ e c, Per 4 (sqOf B.sq e c) := by
    intro e c
    have hl := ((hA e).1 c).1.1.1
    have := bc_seqOf_per ((B.sq.getD e.val []).getD c.val [])
    rw [hl] at this
    exact this
  have hwper : ∀ j, Per (B.p + B.q + B.u) (wOf B j) := by
    intro j
    have hl := (hB j).1.1.1
    have := bc_seqOf_per (B.walks.getD j.val [])
    rw [hl] at this
    exact this
  have hpos : 0 < B.p + B.q + B.u := by
    obtain ⟨i, hi, -⟩ := (hB 0).2 0
    omega
  refine ⟨⟨hsper, ?_, ?_, ?_⟩, ⟨hwper, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro e c
    exact bc_turn ((hA e).1 c).1.1.2 (hsper e c) (by norm_num)
  · intro e c x
    rw [← bc_visL]; exact ((hA e).1 c).1.2 x
  · intro e a b hab
    have := (hA e).2 a b
    rcases this with h1 | h1
    · exact absurd h1 hab
    · rw [← bc_finsum]; simpa only [bc_ecntL] using h1
  · intro j
    exact bc_turn (hB j).1.1.2 (hwper j) hpos
  · intro j x
    rw [← bc_visL]; exact (hB j).1.2 x
  · intro j e
    obtain ⟨i, -, h', -, hh⟩ := (hB j).2 e
    exact ⟨i, h', hh⟩
  · intro e c
    rw [← bc_filter_beq]; exact ((hA e).1 c).2
  · intro a b hab
    rcases hC a b with h1 | h1
    · exact absurd h1 hab
    · rw [← bc_finsum]; simpa only [bc_ecntL] using h1

end TripartiteOdd
