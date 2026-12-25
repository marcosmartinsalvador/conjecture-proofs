import conjectures.infinite_chess_undecidable.Whole

/-!
# Tools for the tables of the floors

The trees of tables, and a fast check of the pictures.
-/

namespace InfiniteChess

namespace Tr
variable {α : Type}

/-- All elements have the property. -/
def All (P : α → Prop) : Tr α → Prop
  | lf => True
  | nd a l r => P a ∧ l.All P ∧ r.All P

theorem All.get {P : α → Prop} {t : Tr α} (h : t.All P) : ∀ {n : ℕ} {a : α}, t.get n = some a → P a := by
  induction t with
  | lf => intro n a h1; simp [Tr.get] at h1
  | nd b l r hl hr =>
    obtain ⟨h1, h2, h3⟩ := h
    intro n a h4
    unfold Tr.get at h4
    split_ifs at h4 with h5 h6
    · obtain rfl := Option.some.inj h4; exact h1
    · exact hl h2 h4
    · exact hr h3 h4

theorem All.mono {P Q : α → Prop} (h : ∀ a, P a → Q a) {t : Tr α} (ht : t.All P) : t.All Q := by
  induction t with
  | lf => trivial
  | nd b l r hl hr => exact ⟨h _ ht.1, hl ht.2.1, hr ht.2.2⟩

end Tr

/-- The plan is right. -/
def Plan.Ok (P : Plan) : Prop := ∃ c, check P.1 P.2.2 c (moves P.1 P.2.1) = true

/-! ### The checks on a picture, whole rows at once -/

/-- `n` digits `1` to the base 16. -/
def ones : ℕ → ℕ
  | 0 => 0
  | n + 1 => 16 * ones n + 1

theorem testBit_ones : ∀ (n x : ℕ), x < n → (ones n).testBit (4 * x) = true := by
  intro n
  induction n with
  | zero => intro x h; omega
  | succ n ih =>
    intro x h
    unfold ones
    rw [show 16 * ones n + 1 = 2 ^ 4 * ones n + 1 by norm_num,
      Nat.testBit_two_pow_mul_add _ (by norm_num : 1 < 2 ^ 4)]
    rcases x with _ | x
    · simp
    · rw [ite_eq_right (by omega), show 4 * (x + 1) - 4 = 4 * x by omega]
      exact ih x (by omega)

/-- The squares with a code that is not allowed. -/
def badC (M r : ℕ) : ℕ :=
  ((r >>> 2) &&& ((r >>> 1) ||| (r >>> 3)) ||| ((r >>> 3) &&& ((r >>> 1) ^^^ (r ^^^ M)))) &&& M

/-- The squares with a black knight, bishop, rook or queen. -/
def offC (M r : ℕ) : ℕ := ((r >>> 2) ||| ((r >>> 1) &&& ((r >>> 3) ^^^ M))) &&& M

theorem bit_cell {r x j : ℕ} (hj : j < 4) : r.testBit (j + 4 * x) = (cell r x).testBit j := by
  rw [testBit_cell]; simp [hj, Nat.add_comm]

theorem badC_spec {n r x : ℕ} (hx : x < n) (h : badC (ones n) r = 0) :
    cell r x ∈ [0, 1, 2, 3, 4, 5, 9, 10] := by
  have h1 : (badC (ones n) r).testBit (4 * x) = false := by rw [h]; simp
  unfold badC at h1
  have h0 := bit_cell (r := r) (x := x) (j := 0) (by omega)
  rw [Nat.zero_add] at h0
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, testBit_ones n x hx,
    bit_cell (r := r) (x := x) (j := 1) (by omega), bit_cell (r := r) (x := x) (j := 2) (by omega),
    bit_cell (r := r) (x := x) (j := 3) (by omega), h0] at h1
  revert h1
  have key : ∀ c < 16, ((c.testBit 2 && (c.testBit 1 || c.testBit 3) ||
      c.testBit 3 && (c.testBit 1 ^^ (c.testBit 0 ^^ true))) && true) = false →
      c ∈ [0, 1, 2, 3, 4, 5, 9, 10] := by decide
  exact key _ (cell_lt r x)

theorem offC_spec {n r x : ℕ} (hx : x < n) (h : (offC (ones n) r).testBit (4 * x) = false)
    (h' : cell r x ∈ [0, 1, 2, 3, 4, 5, 9, 10]) : cell r x ∉ [2, 3, 4, 5] := by
  unfold offC at h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, testBit_ones n x hx,
    bit_cell (r := r) (x := x) (j := 1) (by omega), bit_cell (r := r) (x := x) (j := 2) (by omega),
    bit_cell (r := r) (x := x) (j := 3) (by omega)] at h
  have key : ∀ c < 16, ((c.testBit 2 || c.testBit 1 && (c.testBit 3 ^^ true)) && true) = false ∧
      c ∈ [0, 1, 2, 3, 4, 5, 9, 10] → ¬ c ∈ [2, 3, 4, 5] := by decide
  exact key _ (cell_lt r x) ⟨h, h'⟩

/-- The squares of the list, one bit each. -/
def bitsOf : List ℕ → ℕ
  | [] => 0
  | a :: l => 1 <<< (4 * a) ||| bitsOf l

theorem mem_bitsOf {x : ℕ} : ∀ {l : List ℕ}, (bitsOf l).testBit (4 * x) = true → x ∈ l := by
  intro l
  induction l with
  | nil => intro h; simp [bitsOf] at h
  | cons a l ih =>
    intro h
    unfold bitsOf at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
      have : a = x := by simpa using h
      exact this ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- `enc` for rows given by a function. -/
def encF (g : Geo) (f : ℕ → ℕ) (h : ℕ) (rows : List (Bool × ℕ × ℕ)) (d : Square) : ℕ → Square → Bool
  | 0, _ => false
  | n + 1, q => (0 ≤ (q + d).1 ∧ (q + d).1 < g.m ∧ 0 ≤ (q + d).2 ∧ (q + d).2 < h : Bool) &&
      ((cell (f (q + d).2.toNat) (q + d).1.toNat ≠ 0 ∧ cell (f (q + d).2.toNat) (q + d).1.toNat ≠ 10 : Bool) ||
        (!opn g rows (q + d) && encF g f h rows d n (q + d)))

theorem encF_eq {g : Geo} {E : Pic} {f : ℕ → ℕ} (hf : ∀ y < E.length, f y = E.getD y 0) {h : ℕ} (hh : h = E.length)
    {rows : List (Bool × ℕ × ℕ)} {d : Square} : ∀ (n : ℕ) (q : Square),
    encF g f h rows d n q = true → enc g E rows d n q = true := by
  subst hh
  intro n
  induction n with
  | zero => intro q h; simp [encF] at h
  | succ n ih =>
    intro q h
    unfold encF at h
    unfold enc
    rw [Bool.and_eq_true] at h ⊢
    have h1 := of_decide_eq_true h.1
    have h2 : (q + d).2.toNat < E.length := by omega
    refine ⟨h.1, ?_⟩
    rw [Bool.or_eq_true, hf _ h2] at h
    rw [Bool.or_eq_true]
    rcases h.2 with h3 | h3
    · exact Or.inl h3
    · rw [Bool.and_eq_true] at h3 ⊢
      exact Or.inr ⟨h3.1, ih _ h3.2⟩

def tameF (g : Geo) (f : ℕ → ℕ) (h : ℕ) (rows : List (Bool × ℕ × ℕ)) (c : ℕ) (q : Square) : Bool :=
  if c = 2 then jumpsL.all fun d => !opn g rows (q + d)
  else if c = 3 then diagonalL.all fun d => encF g f h rows d 32 q
  else if c = 4 then straightL.all fun d => encF g f h rows d 32 q
  else if c = 5 then (straightL ++ diagonalL).all fun d => encF g f h rows d 32 q
  else true

theorem tameF_eq {g : Geo} {E : Pic} {f : ℕ → ℕ} (hf : ∀ y < E.length, f y = E.getD y 0) {h : ℕ} (hh : h = E.length)
    {rows : List (Bool × ℕ × ℕ)} {c : ℕ} {q : Square} (h1 : tameF g f h rows c q = true) :
    tame g E rows c q = true := by
  unfold tameF at h1
  unfold tame
  split_ifs at h1 ⊢ with h2 h3 h4 h5
  · exact h1
  all_goals first
    | exact List.all_eq_true.mpr fun d hd => encF_eq hf hh _ _ (List.all_eq_true.mp h1 d hd)
    | rfl

/-- The rows from number `y` on; `H` names the squares with a black knight, bishop, rook or queen. -/
def tameR (g : Geo) (f : ℕ → ℕ) (h M : ℕ) (rows : List (Bool × ℕ × ℕ)) : ℕ → List ℕ → List (List ℕ) → Bool
  | y, r :: R, a :: H => offC M r == bitsOf a && ((a.all fun x => tameF g f h rows (cell r x) ((x : ℤ), (y : ℤ))) &&
      tameR g f h M rows (y + 1) R H)
  | _, _, [] => true
  | _, [], _ => true

theorem tameR_eq {g : Geo} {E : Pic} {f : ℕ → ℕ} (hf : ∀ y < E.length, f y = E.getD y 0) {h : ℕ} (hh : h = E.length)
    {rows : List (Bool × ℕ × ℕ)} (hE : ∀ r ∈ E, badC (ones g.m) r = 0) : ∀ (H : List (List ℕ)) (y : ℕ),
    tameR g f h (ones g.m) rows y (E.drop y) H = true → ∀ b, y ≤ b → b < y + H.length → b < E.length →
    ∀ a < g.m, tame g E rows (E.sq a b) ((a : ℤ), (b : ℤ)) = true := by
  intro H
  induction H with
  | nil => intro y _ b h1 h2; simp at h2; omega
  | cons l H ih =>
    intro y h1 b h2 h3 h4 a ha
    have h5 : E.drop y = E[y]'(by omega) :: E.drop (y + 1) := List.drop_eq_getElem_cons (by omega)
    rw [h5] at h1
    unfold tameR at h1
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    obtain ⟨h6, h7, h8⟩ := h1
    rcases Nat.lt_or_ge y b with h9 | h9
    · exact ih (y + 1) h8 b h9 (by simp at h3; omega) h4 a ha
    · obtain rfl : y = b := by omega
      have h10 : E.sq a y = cell (E[y]'h4) a := by unfold Pic.sq; rw [List.getD_eq_getElem _ _ h4]
      rw [h10]
      have h11 := badC_spec ha (hE _ (List.getElem_mem h4))
      by_cases h12 : (offC (ones g.m) (E[y]'h4)).testBit (4 * a) = true
      · rw [beq_iff_eq.mp h6] at h12
        exact tameF_eq hf hh (List.all_eq_true.mp h7 a (mem_bitsOf h12))
      · have h13 := offC_spec ha (by simpa using h12) h11
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h13
        unfold tame
        rw [ite_eq_right h13.1, ite_eq_right h13.2.1, ite_eq_right h13.2.2.1, ite_eq_right h13.2.2.2]

/-- The numbers of a tree in the order of their places, compared with a list from place `n` on. -/
def Tr.same (T : Tr ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, r :: R => T.get n == some r && T.same (n + 1) R

theorem Tr.same_spec {T : Tr ℕ} : ∀ (R : List ℕ) (n : ℕ), T.same n R = true → ∀ y < R.length,
    (T.get (n + y)).getD 0 = R.getD y 0 := by
  intro R
  induction R with
  | nil => intro n _ y h; simp at h
  | cons r R ih =>
    intro n h y hy
    unfold Tr.same at h
    rw [Bool.and_eq_true] at h
    rcases y with _ | y
    · rw [Nat.add_zero, beq_iff_eq.mp h.1]; rfl
    · rw [show n + (y + 1) = n + 1 + y by omega, ih (n + 1) h.2 y (by simpa using hy)]; rfl

/-- All checks on the picture of a unit; `T` holds the rows as a tree. -/
def picOk (g : Geo) (E : Pic) (T : Tr ℕ) (len : ℕ) (rows : List (Bool × ℕ × ℕ)) (zr : List (Bool × ℕ))
    (H : List (List ℕ)) : Bool :=
  (E.all fun r => r < 16 ^ g.m && (badC (ones g.m) r == 0 && (cell r g.s == 0 && cell r g.t == 0))) &&
  (T.same 0 E && ((len ≤ H.length ∧ len + 32 ≤ E.length : Bool) &&
  (tameR g (fun y => (T.get y).getD 0) E.length (ones g.m) rows 32 (E.drop 32) H &&
  ((rows.all fun r => (64 ≤ r.2.1 ∧ r.2.1 < len : Bool) && (List.range g.m).all fun a =>
    !(if r.1 then a ≤ r.2.2 else r.2.2 ≤ a : Bool) || (E.sq a r.2.1 == 0 && E.sq a (r.2.1 + 1) != 1)) &&
  zr.all fun z => (64 ≤ z.2 ∧ z.2 < len : Bool)))))

theorem picOk_spec {g : Geo} {E : Pic} {T : Tr ℕ} {len : ℕ} {rows : List (Bool × ℕ × ℕ)} {zr : List (Bool × ℕ)}
    {H : List (List ℕ)} (h : picOk g E T len rows zr H = true) : UOk g E len rows zr := by
  unfold picOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h1' : ∀ r ∈ E, r < 16 ^ g.m ∧ badC (ones g.m) r = 0 ∧ cell r g.s = 0 ∧ cell r g.t = 0 := fun r hr => by
    have := List.all_eq_true.mp h1 r hr
    simpa using this
  have h3 := of_decide_eq_true h3
  have hf : ∀ y < E.length, (T.get y).getD 0 = E.getD y 0 := fun y hy => by
    simpa using Tr.same_spec E 0 h2 y hy
  refine ⟨fun r hr => (h1' r hr).1, fun r hr x hx => badC_spec hx (h1' r hr).2.1, fun r hr => (h1' r hr).2.2, ?_, ?_, ?_⟩
  · intro b hb a ha
    have := tameR_eq hf rfl (fun r hr => (h1' r hr).2.1) H 32 h4 (b + 32) (by omega) (by omega) (by omega) a ha
    rw [Nat.cast_add] at this
    exact this
  · intro r hr
    have h7 := List.all_eq_true.mp h5 r hr
    rw [Bool.and_eq_true] at h7
    have h8 := of_decide_eq_true h7.1
    refine ⟨h8.1, h8.2, fun a ha h9 => ?_⟩
    have h10 := List.all_eq_true.mp h7.2 a (List.mem_range.mpr ha)
    rw [Bool.or_eq_true] at h10
    rcases h10 with h10 | h10
    · exfalso
      rcases hs : r.1 with _ | _ <;> simp [hs] at h9 h10 <;> omega
    · simpa using h10
  · intro z hz
    exact of_decide_eq_true (List.all_eq_true.mp h6 z hz)

end InfiniteChess
