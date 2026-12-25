import conjectures.infinite_chess_undecidable.Game

/-!
# A window of 32 x 32 squares as one number

Four bits a square. Codes: 0 empty, 1 to 6 Black's pawn, knight, bishop, rook, queen, king, 9 White's
pawn, 10 White's knight, 13 White's queen, 8 the first square of an open line that leaves the window.
-/

namespace InfiniteChess

/-- A direction on the numbers of the squares: what to add, what to subtract. -/
abbrev Dir := ℕ × ℕ

def orth : List Dir := [(1, 0), (0, 1), (32, 0), (0, 32)]
def diag : List Dir := [(33, 0), (0, 33), (31, 0), (0, 31)]
def dirs : List Dir := [(1, 0), (0, 1), (32, 0), (0, 32), (33, 0), (0, 33), (31, 0), (0, 31)]
def hops : List Dir := [(65, 0), (0, 65), (63, 0), (0, 63), (34, 0), (0, 34), (30, 0), (0, 30)]

def stp (D : Dir) (i : ℕ) : ℕ := i + D.1 - D.2

/-- The step on the board that belongs to a direction. -/
def vec (D : Dir) : Square :=
  match D with
  | (1, 0) => (1, 0) | (0, 1) => (-1, 0) | (32, 0) => (0, 1) | (0, 32) => (0, -1)
  | (33, 0) => (1, 1) | (0, 33) => (-1, -1) | (31, 0) => (-1, 1) | (0, 31) => (1, -1)
  | (65, 0) => (1, 2) | (0, 65) => (-1, -2) | (63, 0) => (-1, 2) | (0, 63) => (1, -2)
  | (34, 0) => (2, 1) | (0, 34) => (-2, -1) | (30, 0) => (-2, 1) | (0, 30) => (2, -1)
  | _ => (0, 0)

/-- The square of the board with number `i`, when the window has its lower left corner at `o`. -/
def pos (o : Square) (i : ℕ) : Square := (o.1 + (i % 32 : ℕ), o.2 + (i / 32 : ℕ))

def cell (w i : ℕ) : ℕ := (w >>> (4 * i)) % 16

def put (w i c : ℕ) : ℕ := w ^^^ ((cell w i ^^^ c) <<< (4 * i))

/-- The first square that is not empty, from `i` on in direction `D`. -/
def walk (w : ℕ) (D : Dir) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, i => if cell w (stp D i) = 0 then walk w D n (stp D i) else stp D i

/-- `m` squares away from the border of the window. -/
def Inner (m i : ℕ) : Prop := m ≤ i % 32 ∧ i % 32 + m ≤ 31 ∧ m ≤ i / 32 ∧ i / 32 + m ≤ 31

instance (m i : ℕ) : Decidable (Inner m i) := by unfold Inner; infer_instance

def dec : ℕ → Option Piece
  | 0 => none | 8 => none
  | 1 => some (false, .pawn) | 2 => some (false, .knight) | 3 => some (false, .bishop)
  | 4 => some (false, .rook) | 5 => some (false, .queen) | 6 => some (false, .king)
  | 7 => some (false, .pawn) | 9 => some (true, .pawn) | 10 => some (true, .knight) | 13 => some (true, .queen)
  | _ => some (true, .rook)

/-! ### Reading and writing -/

theorem cell_lt (w i : ℕ) : cell w i < 16 := Nat.mod_lt _ (by norm_num)

theorem testBit_cell (w i j : ℕ) : (cell w i).testBit j = (decide (j < 4) && w.testBit (4 * i + j)) := by
  unfold cell
  rw [show 16 = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem cell_put_self {w i c : ℕ} (hc : c < 16) : cell (put w i c) i = c := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_cell]
  unfold put
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor, testBit_cell]
  by_cases hj : j < 4
  · simp [hj]
  · have : c.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hj, this]

theorem cell_put_ne {w i j c : ℕ} (hc : c < 16) (h : j ≠ i) : cell (put w i c) j = cell w j := by
  apply Nat.eq_of_testBit_eq
  intro l
  rw [testBit_cell, testBit_cell]
  unfold put
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor]
  by_cases hl : l < 4
  · by_cases h2 : 4 * i ≤ 4 * j + l
    · have h3 : 4 ≤ 4 * j + l - 4 * i := by omega
      have h4 : ∀ x < 16, x.testBit (4 * j + l - 4 * i) = false := fun x hx =>
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h3))
      simp [hl, h4 _ hc, h4 _ (cell_lt w i)]
    · simp [hl, h2]
  · simp [hl]

theorem cell_put {w i c : ℕ} (hc : c < 16) (j : ℕ) :
    cell (put w i c) j = if j = i then c else cell w j := by
  split_ifs with h
  · subst h; exact cell_put_self hc
  · exact cell_put_ne hc h

/-! ### Squares and their numbers -/

theorem pos_inj {o : Square} {i j : ℕ} (h : pos o i = pos o j) : i = j := by
  unfold pos at h
  rw [Prod.mk.injEq] at h
  omega

theorem pos_ne {o : Square} {i j : ℕ} (h : i ≠ j) : pos o i ≠ pos o j := fun e => h (pos_inj e)

theorem pos_stp {o : Square} {D : Dir} (hD : D ∈ dirs) {i : ℕ} (hi : Inner 1 i) :
    pos o (stp D i) = pos o i + vec D := by
  unfold Inner at hi
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pos, stp, vec, Prod.mk_add_mk, Prod.mk.injEq] <;> omega

theorem pos_hop {o : Square} {D : Dir} (hD : D ∈ hops) {i : ℕ} (hi : Inner 2 i) :
    pos o (stp D i) = pos o i + vec D := by
  unfold Inner at hi
  simp only [hops, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pos, stp, vec, Prod.mk_add_mk, Prod.mk.injEq] <;> omega

theorem stp_inner {D : Dir} (hD : D ∈ dirs) {m i : ℕ} (hi : Inner (m + 1) i) : Inner m (stp D i) := by
  unfold Inner at *
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [stp] <;> omega

theorem hop_inner {D : Dir} (hD : D ∈ hops) {m i : ℕ} (hi : Inner (m + 2) i) : Inner m (stp D i) := by
  unfold Inner at *
  simp only [hops, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [stp] <;> omega

theorem Inner.mono {m n i : ℕ} (h : Inner n i) (hm : m ≤ n) : Inner m i := by
  unfold Inner at *; omega

theorem Inner.lt {m i : ℕ} (h : Inner m i) : i < 1024 := by unfold Inner at h; omega

theorem mem_dirs_of_vec {d : Square} (hd : d ∈ straight ∪ diagonal) : ∃ D ∈ dirs, vec D = d := by
  revert hd; revert d; decide

theorem mem_hops_of_vec {d : Square} (hd : d ∈ jumps) : ∃ D ∈ hops, vec D = d := by
  revert hd; revert d; decide

theorem vec_mem {D : Dir} (hD : D ∈ dirs) : vec D ∈ straight ∪ diagonal := by
  revert hD; revert D; decide

theorem vec_mem_orth {D : Dir} (hD : D ∈ orth) : vec D ∈ straight := by
  revert hD; revert D; decide

theorem vec_mem_diag {D : Dir} (hD : D ∈ diag) : vec D ∈ diagonal := by
  revert hD; revert D; decide

theorem vec_mem_hops {D : Dir} (hD : D ∈ hops) : vec D ∈ jumps := by
  revert hD; revert D; decide

theorem orth_sub {D : Dir} (hD : D ∈ orth) : D ∈ dirs := by revert hD; revert D; decide
theorem diag_sub {D : Dir} (hD : D ∈ diag) : D ∈ dirs := by revert hD; revert D; decide

theorem neg_vec {d : Square} (hd : d ∈ straight ∪ diagonal) : -d ∈ straight ∪ diagonal := by
  revert hd; revert d; decide

theorem neg_jump {d : Square} (hd : d ∈ jumps) : -d ∈ jumps := by
  revert hd; revert d; decide


/-! ### Walking along a ray -/

/-- `m` steps in direction `D`. -/
def itr (D : Dir) : ℕ → ℕ → ℕ
  | 0, i => i
  | m + 1, i => itr D m (stp D i)

/-- How many steps are left before the border. -/
def left (D : Dir) (i : ℕ) : ℕ :=
  match D with
  | (1, 0) => 31 - i % 32 | (0, 1) => i % 32 | (32, 0) => 31 - i / 32 | (0, 32) => i / 32
  | (33, 0) => 31 - i % 32 | (0, 33) => i % 32 | (31, 0) => i % 32 | (0, 31) => 31 - i % 32
  | _ => 0

theorem left_step {D : Dir} (hD : D ∈ dirs) {i : ℕ} (hi : Inner 1 i) :
    left D (stp D i) + 1 = left D i ∧ left D i ≤ 31 := by
  unfold Inner at hi
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [left, stp] <;> omega

/-- Beyond the border there is no window. -/
theorem beyond {o : Square} {D : Dir} (hD : D ∈ dirs) {i r i' : ℕ} (hi : Inner 1 i)
    (hj : ¬ Inner 1 (stp D i)) (hr : 0 < r) (hi' : i' < 1024) :
    pos o (stp D i) + r • vec D ≠ pos o i' := by
  unfold Inner at hi hj
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pos, stp, vec, Prod.smul_mk, Prod.mk_add_mk, ne_eq, Prod.mk.injEq, nsmul_eq_mul] at hj ⊢ <;>
    omega

/-- What `walk` finds. -/
structure Walk (o : Square) (w : ℕ) (D : Dir) (i n j : ℕ) : Prop where
  pos : 0 < n
  lt : j < 1024
  sq : InfiniteChess.pos o j = InfiniteChess.pos o i + n • vec D
  ne : cell w j ≠ 0
  free : ∀ m, 0 < m → m < n → ∃ l, l < 1024 ∧ Inner 1 l ∧ cell w l = 0 ∧
    InfiniteChess.pos o l = InfiniteChess.pos o i + m • vec D
  out : ¬ Inner 1 j → ∀ r i', 0 < r → i' < 1024 → InfiniteChess.pos o j + r • vec D ≠ InfiniteChess.pos o i'

theorem walk_spec (o : Square) {w : ℕ} (hw : ∀ i < 1024, ¬ Inner 1 i → cell w i ≠ 0) {D : Dir}
    (hD : D ∈ dirs) : ∀ n i, Inner 1 i → left D i ≤ n → ∃ m, Walk o w D i m (walk w D n i) := by
  intro n
  induction n with
  | zero =>
    intro i hi h
    have := left_step hD hi
    omega
  | succ n ih =>
    intro i hi h
    have h0 : Inner 0 (stp D i) := stp_inner hD hi
    have hp := pos_stp (o := o) hD hi
    by_cases hc : cell w (stp D i) = 0
    · have h1 : Inner 1 (stp D i) := by
        by_contra h1
        exact hw _ h0.lt h1 hc
      obtain ⟨m, hm⟩ := ih _ h1 (by have := left_step hD hi; omega)
      refine ⟨m + 1, ?_⟩
      have e : walk w D (n + 1) i = walk w D n (stp D i) := by simp only [walk, hc, ↓reduceIte]
      rw [e]
      refine ⟨by omega, hm.lt, ?_, hm.ne, ?_, hm.out⟩
      · rw [hm.sq, hp, add_smul, one_smul]; abel
      · intro m' h2 h3
        rcases Nat.lt_or_ge 1 m' with h4 | h4
        · obtain ⟨l, h5, h6, h7, h8⟩ := hm.free (m' - 1) (by omega) (by omega)
          refine ⟨l, h5, h6, h7, ?_⟩
          rw [h8, hp]
          obtain ⟨m'', rfl⟩ : ∃ m'', m' = m'' + 1 := ⟨m' - 1, by omega⟩
          rw [Nat.add_sub_cancel, add_smul, one_smul]; abel
        · obtain rfl : m' = 1 := by omega
          exact ⟨_, h0.lt, h1, hc, by rw [hp, one_smul]⟩
    · refine ⟨1, ?_⟩
      have e : walk w D (n + 1) i = stp D i := by simp only [walk, hc, ↓reduceIte]
      rw [e]
      exact ⟨by omega, h0.lt, by rw [hp, one_smul], hc, fun m h1 h2 => by omega,
        fun h r i' => beyond hD hi h⟩

theorem walk32 (o : Square) {w : ℕ} (hw : ∀ i < 1024, ¬ Inner 1 i → cell w i ≠ 0) {D : Dir}
    (hD : D ∈ dirs) {i : ℕ} (hi : Inner 1 i) : ∃ m, Walk o w D i m (walk w D 32 i) :=
  walk_spec o hw hD 32 i hi (by have := left_step hD hi; omega)

theorem slides_symm {b : Board} {s d t : Square} (h : Slides b s d t) : Slides b t (-d) s := by
  obtain ⟨n, hn, rfl, h⟩ := h
  refine ⟨n, hn, by simp, fun m h1 h2 => ?_⟩
  have := h (n - m) (by omega) (by omega)
  rw [← this]
  congr 1
  obtain ⟨l, rfl⟩ : ∃ l, n = l + m := ⟨n - m, by omega⟩
  rw [Nat.add_sub_cancel, add_smul, smul_neg]; abel


/-! ### The local game

A state: the window `w`, Black's king on `k`, and the places `a`, `b` of White's two queens: 0 taken,
1 far away, `l + 2` on the open line number `l` outside the window, `100 + i` on the square `i`.
`u` remembers which queen has moved: 0 none, 1 the first, once, 2 the second, once, 3 something else. -/

structure St where
  (w k a b u : ℕ)

/-- A state from which every answer fails. -/
def bad : St := ⟨0, 0, 0, 0, 0⟩

/-- The open lines: first square (on the border of the window) and direction. -/
abbrev Lines := List (ℕ × Dir)

def lineAux : Lines → ℕ → Dir → ℕ → ℕ
  | [], _, _, _ => 0
  | l :: r, j, D, n => if l.1 = j ∧ l.2 = D then n else lineAux r j D (n + 1)

/-- The number of the line that leaves at `j` in direction `D`, plus 2; or 0. -/
def lineOf (L : Lines) (j : ℕ) (D : Dir) : ℕ := lineAux L j D 2

def mvAt (st : St) (s t c : ℕ) : St := ⟨put (put st.w s 0) t c, st.k, st.a, st.b, st.u⟩

def knightM (st : St) : List St :=
  hops.flatMap fun D => if cell st.w (stp D st.k) < 8 then
    hops.flatMap fun E => if cell st.w (stp E (stp D st.k)) = 10 then
      [mvAt st (stp E (stp D st.k)) (stp D st.k) 10] else [] else []

/-- Squares from which a black pawn takes, seen from the other end: `(0, 33)`, `(0, 31)`. -/
def low : List Dir := [(0, 33), (0, 31)]
def high : List Dir := [(33, 0), (31, 0)]

def pawnM (st : St) : List St :=
  low.flatMap fun D => if cell st.w (stp D st.k) = 0 then
      if cell st.w (stp (0, 32) (stp D st.k)) = 9 then
        [mvAt st (stp (0, 32) (stp D st.k)) (stp D st.k) 9] else []
    else if cell st.w (stp D st.k) < 8 then
      low.flatMap fun E => if cell st.w (stp E (stp D st.k)) = 9 then
        [mvAt st (stp E (stp D st.k)) (stp D st.k) 9] else []
    else []

/-- The window after the queen from place `a` has left. -/
def lift (w a : ℕ) : ℕ := if 100 ≤ a then put w (a - 100) 0 else w

/-- The queen at place `a` can come to the square `t`. -/
def comes (L : Lines) (w t a : ℕ) : Bool :=
  if 100 ≤ a then dirs.any fun E => walk w E 32 t = a - 100
  else dirs.any fun E => cell w (walk w E 32 t) = 8 ∧
    (lineOf L (walk w E 32 t) E = 0 ∨ lineOf L (walk w E 32 t) E = a)

def land (L : Lines) (st : St) (t : ℕ) : List St :=
  (if st.a ≠ 0 ∧ comes L st.w t st.a = true then
    [⟨put (lift st.w st.a) t 13, st.k, 100 + t, st.b, if st.u = 0 then 1 else 3⟩] else []) ++
  (if st.b ≠ 0 ∧ comes L st.w t st.b = true then
    [⟨put (lift st.w st.b) t 13, st.k, st.a, 100 + t, if st.u = 0 then 2 else 3⟩] else [])

def exitQ (st : St) (l : ℕ) : List St :=
  if l = 0 then [bad] else
  (if st.a ≠ 0 ∧ st.a ≠ l then
    [⟨lift st.w st.a, st.k, l, st.b, if st.u = 0 then 1 else 3⟩] else []) ++
  (if st.b ≠ 0 ∧ st.b ≠ l then
    [⟨lift st.w st.b, st.k, st.a, l, if st.u = 0 then 2 else 3⟩] else [])

/-- A white queen looks along `D`, seen from `i` against her direction. `z`: the answer when the line is unknown. -/
def seen (L : Lines) (st : St) (z : Bool) (D : Dir) (i : ℕ) : Bool :=
  cell st.w (walk st.w D 32 i) = 13 ∨ (cell st.w (walk st.w D 32 i) = 8 ∧
    ((z = true ∧ lineOf L (walk st.w D 32 i) D = 0) ∨ (lineOf L (walk st.w D 32 i) D ≠ 0 ∧
      (lineOf L (walk st.w D 32 i) D = st.a ∨ lineOf L (walk st.w D 32 i) D = st.b))))

/-- The piece on `j` uncovers a check. -/
def disc (L : Lines) (st : St) (j : ℕ) (D : Dir) : List St :=
  if ¬ Inner 3 j then [bad] else
  if seen L st true D j = true then
    if cell st.w j = 10 then
      hops.flatMap fun E => if cell st.w (stp E j) < 8 then [mvAt st j (stp E j) 10] else []
    else (if cell st.w (stp (32, 0) j) = 0 then [mvAt st j (stp (32, 0) j) 9] else []) ++
      high.flatMap fun E => if cell st.w (stp E j) ≠ 0 ∧ cell st.w (stp E j) < 8 then
        [mvAt st j (stp E j) 9] else []
  else []

/-- All checks along the ray from `i` in direction `D`. -/
def look (L : Lines) (st : St) (D : Dir) : ℕ → ℕ → List St
  | 0, _ => [bad]
  | n + 1, i =>
    if cell st.w (stp D i) = 0 then land L st (stp D i) ++ look L st D n (stp D i)
    else if cell st.w (stp D i) < 8 then if Inner 1 (stp D i) then land L st (stp D i) else [bad]
    else if cell st.w (stp D i) = 8 then exitQ st (lineOf L (stp D i) D)
    else if cell st.w (stp D i) = 13 then []
    else disc L st (stp D i) D

/-- The states after all checks that White can give. -/
def moves (L : Lines) (st : St) : List St :=
  if Inner 5 st.k then knightM st ++ (pawnM st ++ dirs.flatMap fun D => look L st D 32 st.k) else [bad]

/-- Black's king is attacked. -/
def att (L : Lines) (st : St) (z : Bool) : Bool :=
  (dirs.any fun D => seen L st z D st.k) || ((hops.any fun D => cell st.w (stp D st.k) = 10) ||
    low.any fun D => cell st.w (stp D st.k) = 9)

/-- A sliding piece reaches `t`. -/
def reach (w : ℕ) (D : Dir) (t : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, i => stp D i = t ∨ (cell w (stp D i) = 0 ∧ Inner 1 (stp D i) ∧ reach w D t n (stp D i) = true)

/-- Black's piece `c` goes from `s` to `t`. -/
def shape (w c s t : ℕ) : Bool :=
  if c = 1 then (t = stp (0, 32) s ∧ cell w t = 0) ∨ (cell w t ≠ 0 ∧ (t = stp (0, 33) s ∨ t = stp (0, 31) s))
  else if c = 2 then hops.any fun D => stp D s = t
  else if c = 3 then diag.any fun D => reach w D t 32 s
  else if c = 4 then orth.any fun D => reach w D t 32 s
  else if c = 5 then dirs.any fun D => reach w D t 32 s
  else c = 6 ∧ (dirs.any fun D => stp D s = t) = true

/-- The state after Black's answer. -/
def rep (st : St) (s t : ℕ) : St :=
  ⟨put (put st.w s 0) t (cell st.w s), if cell st.w s = 6 then t else st.k,
    if st.a = 100 + t then 0 else st.a, if st.b = 100 + t then 0 else st.b, st.u⟩

def ans (L : Lines) (st : St) (s t : ℕ) : Bool :=
  Inner 2 s ∧ Inner 3 (rep st s t).k ∧ (cell st.w t = 0 ∨ 9 ≤ cell st.w t) ∧ shape st.w (cell st.w s) s t = true ∧
    att L (rep st s t) true = false

/-- Black's plan: an answer to each check, followed by a plan or by a known position. -/
inductive Cert
  | nil
  | stop (s t i : ℕ) (r : Cert)
  | go (s t : ℕ) (c r : Cert)

def same (x y : St) : Bool := x.w = y.w ∧ x.k = y.k ∧ x.a = y.a ∧ x.b = y.b ∧ x.u = y.u

def check (L : Lines) (T : List St) : Cert → List St → Bool
  | .nil, [] => true
  | .stop s t i r, m :: ms => ans L m s t && ((T.zipIdx.any fun x => x.2 = i ∧ same (rep m s t) x.1 = true) &&
      check L T r ms)
  | .go s t c r, m :: ms => ans L m s t && (check L T c (moves L (rep m s t)) && check L T r ms)
  | _, _ => false


/-! ### The window and the board -/

/-- What does not change outside the window: the pieces `β`, without White's queens; `Z` holds the empty
squares on which far queens may stand. -/
structure World where
  β : Board
  Z : Square → Prop
  empty : ∀ q, Z q → β q = none

/-- The part of the line `l` from its first square on, as far as the squares belong to `Z`. -/
def onLine (W : World) (o : Square) (l : ℕ × Dir) (q : Square) : Prop :=
  ∃ n : ℕ, q = pos o l.1 + n • vec l.2 ∧ ∀ m ≤ n, W.Z (pos o l.1 + m • vec l.2)

/-- The line runs for ever, or the first square of it outside `Z` holds a white piece, and what lies in `Z`
farther on is shut off by one more piece. -/
def Ends (W : World) (o : Square) (l : ℕ × Dir) : Prop :=
  (∀ m : ℕ, W.Z (pos o l.1 + m • vec l.2)) ∨ ∃ n : ℕ, (∀ m < n, W.Z (pos o l.1 + m • vec l.2)) ∧
    (∀ m, n ≤ m → W.Z (pos o l.1 + m • vec l.2) → ∃ m', n < m' ∧ m' < m ∧ W.β (pos o l.1 + m' • vec l.2) ≠ none) ∧
    ∃ k, W.β (pos o l.1 + n • vec l.2) = some (true, k)

/-- The line leaves the window at a border square that is not a corner. -/
def Leaves (l : ℕ × Dir) : Prop :=
  l.1 < 1024 ∧ l.2 ∈ orth ∧ ¬ Inner 1 l.1 ∧ Inner 1 (stp (l.2.2, l.2.1) l.1)

structure Good (L : Lines) : Prop where
  leaves : ∀ l ∈ L, Leaves l
  nodup : L.Nodup
  short : L.length < 98

/-- The place `a` of a queen on the square `p`. -/
structure Slot (W : World) (L : Lines) (o : Square) (w : ℕ) (b : Board) (a : ℕ) (p : Square) : Prop where
  queen : b p = some (true, .queen)
  far : a < 100 → ∀ i < 1024, cell w i ≠ 8 → pos o i ≠ p
  away : a = 1 → ∀ l ∈ L, ¬ onLine W o l p
  on : 2 ≤ a → a < 100 → ∃ l, L[a - 2]? = some l ∧ onLine W o l p
  at_ : 100 ≤ a → Inner 1 (a - 100) ∧ p = pos o (a - 100) ∧ cell w (a - 100) = 13

/-- A queen's way from `p` to `q`; outside the window nothing stands in between. -/
def QM (W : World) (o p q : Square) : Prop := ∃ d ∈ straight ∪ diagonal, ∃ n : ℕ, 0 < n ∧ q = p + n • d ∧
  ∀ m : ℕ, 0 < m → m < n → (∀ i < 1024, pos o i ≠ p + m • d) → W.β (p + m • d) = none

/-- The window `w` shows the board `b`, and Black's king stands on `k`. -/
structure Base (W : World) (L : Lines) (o : Square) (w k : ℕ) (b : Board) : Prop where
  win : ∀ i < 1024, cell w i ≠ 8 → b (pos o i) = dec (cell w i)
  border : ∀ i < 1024, ¬ Inner 1 i → cell w i ≠ 0
  inner : ∀ i < 1024, Inner 1 i → cell w i ≠ 8
  start : ∀ l ∈ L, cell w l.1 = 8
  ext : ∀ l ∈ L, ∀ q, onLine W o l q → b q = none ∨ b q = some (true, .queen)
  king : ∀ q, b q = some (false, .king) ↔ q = pos o k
  kinds : ∀ q k, b q = some (true, k) → k = .king ∨ k = .queen ∨ k = .knight ∨ k = .pawn

/-- The state `st` describes the board `b`; the queens stand on `pa`, `pb` and came from `qa`, `qb`. -/
structure Rel (W : World) (L : Lines) (o qa qb : Square) (st : St) (b : Board) (pa pb : Square) : Prop
    extends Base W L o st.w st.k b where
  queens : ∀ q, b q = some (true, .queen) → (st.a ≠ 0 ∧ q = pa) ∨ (st.b ≠ 0 ∧ q = pb)
  sa : st.a ≠ 0 → Slot W L o st.w b st.a pa
  sb : st.b ≠ 0 → Slot W L o st.w b st.b pb
  ne : st.a ≠ 0 → st.b ≠ 0 → pa ≠ pb
  out : ∀ q, (∀ i < 1024, cell st.w i ≠ 8 → pos o i ≠ q) → ¬ (st.a ≠ 0 ∧ q = pa) → ¬ (st.b ≠ 0 ∧ q = pb) →
    b q = W.β q
  ends : ∀ l ∈ L, Ends W o l
  za : st.a ≠ 0 → st.a < 100 → W.Z pa
  zb : st.b ≠ 0 → st.b < 100 → W.Z pb
  t0 : st.u = 0 → pa = qa ∧ pb = qb
  t1 : st.u = 1 → QM W o qa pa ∧ pb = qb
  t2 : st.u = 2 → pa = qa ∧ QM W o qb pb

theorem onLine.z {W : World} {o : Square} {l : ℕ × Dir} {q : Square} (h : onLine W o l q) : W.Z q := by
  obtain ⟨n, rfl, h⟩ := h; exact h n le_rfl

theorem dec_none {c : ℕ} (h : dec c = none) : c = 0 ∨ c = 8 := by
  unfold dec at h; split at h <;> simp_all

theorem dec_queen {c : ℕ} (h : dec c = some (true, .queen)) : c = 13 := by
  unfold dec at h; split at h <;> simp_all

theorem dec_knight {c : ℕ} (h : dec c = some (true, .knight)) : c = 10 := by
  unfold dec at h; split at h <;> simp_all

theorem dec_pawn {c : ℕ} (h : dec c = some (true, .pawn)) : c = 9 := by
  unfold dec at h; split at h <;> simp_all

theorem dec_king (c : ℕ) : dec c ≠ some (true, .king) := by
  unfold dec; split <;> simp

theorem dec_white {c : ℕ} {k : Kind} (h : dec c = some (true, k)) : 9 ≤ c := by
  by_contra hc
  interval_cases c <;> simp [dec] at h

theorem dec_black {c : ℕ} {k : Kind} (h : dec c = some (false, k)) : 0 < c ∧ c < 8 := by
  unfold dec at h; split at h <;> simp_all

theorem dec_of_lt {c : ℕ} (h : c < 8) (h0 : c ≠ 0) : ∃ k, dec c = some (false, k) := by
  interval_cases c <;> simp [dec] at *

theorem dec_of_ge {c : ℕ} (h : 9 ≤ c) : ∃ k, dec c = some (true, k) := by
  unfold dec; split <;> simp_all

theorem lineAux_spec {L : Lines} {j : ℕ} {D : Dir} : ∀ {n : ℕ}, 0 < n →
    lineAux L j D n ≠ 0 → ∃ m, lineAux L j D n = n + m ∧ L[m]? = some (j, D) := by
  induction L with
  | nil => intro n _ h; simp [lineAux] at h
  | cons l r ih =>
    intro n hn h
    unfold lineAux at h ⊢
    split_ifs at h ⊢ with h1
    · exact ⟨0, rfl, by simp [← h1.1, ← h1.2]⟩
    · obtain ⟨m, h2, h3⟩ := ih (Nat.succ_pos n) h
      exact ⟨m + 1, by rw [h2]; omega, by simpa using h3⟩

theorem lineOf_spec {L : Lines} {j : ℕ} {D : Dir} (h : lineOf L j D ≠ 0) :
    2 ≤ lineOf L j D ∧ L[lineOf L j D - 2]? = some (j, D) := by
  obtain ⟨m, h1, h2⟩ := lineAux_spec (n := 2) (by norm_num) h
  unfold lineOf
  rw [h1]
  exact ⟨by omega, by rw [show 2 + m - 2 = m by omega]; exact h2⟩

variable {W : World} {L : Lines} {o qa qb : Square} {st : St} {b : Board} {pa pb : Square}

/-- Two different lines have no square in common outside. -/
theorem ext_unique (hL : Good L) {l l' : ℕ × Dir} (hl : l ∈ L) (hl' : l' ∈ L) {q : Square}
    (h : onLine W o l q) (h' : onLine W o l' q) : l = l' := by
  obtain ⟨n, h, -⟩ := h
  obtain ⟨n', h', -⟩ := h'
  obtain ⟨h1, h2, h3, h4⟩ := hL.leaves l hl
  obtain ⟨h1', h2', h3', h4'⟩ := hL.leaves l' hl'
  obtain ⟨e, D⟩ := l
  obtain ⟨e', D'⟩ := l'
  rw [h] at h'
  simp only [orth, List.mem_cons, List.not_mem_nil, or_false] at h2 h2'
  unfold Inner at *
  rcases h2 with rfl | rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl | rfl <;>
    simp only [pos, stp, vec, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, nsmul_eq_mul] at h' h3 h4 h3' h4' ⊢ <;>
    first | omega | exact ⟨by omega, trivial⟩

theorem Rel.klt (h : Rel W L o qa qb st b pa pb) (hk : Inner 5 st.k) : cell st.w st.k = 6 := by
  have h1 := h.win _ hk.lt (h.inner _ hk.lt (hk.mono (by norm_num)))
  rw [(h.king _).2 rfl] at h1
  unfold dec at h1; split at h1 <;> simp_all

/-- What stands at the end of a walk. -/
theorem Base.at_end {w k : ℕ} (h : Base W L o w k b) {D : Dir} {i n j : ℕ} (hw : Walk o w D i n j)
    (h8 : cell w j ≠ 8) : ∃ p, b (pos o j) = some p ∧ dec (cell w j) = some p := by
  rcases e : dec (cell w j) with _ | p
  · rcases dec_none e with h1 | h1
    · exact absurd h1 hw.ne
    · exact absurd h1 h8
  · exact ⟨p, by rw [h.win _ hw.lt h8, e], rfl⟩

theorem Base.free {w k : ℕ} (h : Base W L o w k b) {D : Dir} {i n j : ℕ} (hw : Walk o w D i n j)
    {m : ℕ} (h0 : 0 < m) (hm : m < n) : b (pos o i + m • vec D) = none := by
  obtain ⟨l, h1, h2, h3, h4⟩ := hw.free m h0 hm
  rw [← h4, h.win l h1 (by omega), h3]; rfl

/-- A piece that sees the square `i` along `D` stands where the walk ends, or behind an open end. -/
theorem Base.source {w k : ℕ} (h : Base W L o w k b) {D : Dir} {i n j : ℕ} (hw : Walk o w D i n j)
    {q : Square} (hs : Slides b (pos o i) (vec D) q) (hq : b q ≠ none) :
    (cell w j ≠ 8 ∧ q = pos o j) ∨ (cell w j = 8 ∧ ∃ r : ℕ, q = pos o j + r • vec D) := by
  obtain ⟨m, hm, rfl, hf⟩ := hs
  rcases lt_trichotomy m n with h1 | rfl | h1
  · exact absurd (h.free hw hm h1) hq
  · by_cases h8 : cell w j = 8
    · exact Or.inr ⟨h8, 0, by rw [hw.sq]; simp⟩
    · exact Or.inl ⟨h8, hw.sq.symm⟩
  · by_cases h8 : cell w j = 8
    · refine Or.inr ⟨h8, m - n, ?_⟩
      obtain ⟨r, rfl⟩ : ∃ r, m = n + r := ⟨m - n, by omega⟩
      rw [Nat.add_sub_cancel_left, hw.sq, add_smul]; abel
    · obtain ⟨p, h2, _⟩ := h.at_end hw h8
      have := hf n hw.pos h1
      rw [← hw.sq, h2] at this
      simp at this

end InfiniteChess
