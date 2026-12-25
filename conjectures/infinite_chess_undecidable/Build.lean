import conjectures.infinite_chess_undecidable.Road

/-!
# The board of the whole tower

`Blue` is the plan of the building: for each kind of unit its rows, and for each type of line the 32 rows below and
above it, which are the same everywhere. The rows of all units on top of each other are the picture `T` of the tower,
and each unit sees a part of it that does not depend on its neighbours (`Blue.slice`).
-/

namespace InfiniteChess
open Relation

/-- The plan. `core u` are the rows of the unit `u` that are its own; `be a`, `ab a` are the 32 rows below and above a line
of type `a` (`none`: the ends of the tower). `rows u` are the open parts of rows. -/
structure Blue where
  C : Ctx
  P : Path
  kit : UK → Kit
  core : UK → List ℕ
  be : Option Bool → List ℕ
  ab : Option Bool → List ℕ
  rows : UK → List (Bool × ℕ × ℕ)

namespace Blue

/-- All rows between the two lines of a unit. -/
def body (B : Blue) (u : UK) : List ℕ :=
  (if u.lo = none then [] else B.ab u.lo) ++ (B.core u ++ (if u.hi = none then [] else B.be u.hi))

/-- The rows of the tower. -/
def rowsOf (B : Blue) (L : List UK) : List ℕ := B.be none ++ (L.flatMap B.body ++ B.ab none)

/-- The first row that the unit number `n` sees. -/
def ht (B : Blue) (L : List UK) (n : ℕ) : ℕ := ((L.take n).flatMap B.body).length

/-- The units fit on top of each other. -/
structure Chain (L : List UK) : Prop where
  first : ∀ u, L[0]? = some u → u.lo = none
  next : ∀ n u v, L[n]? = some u → L[n + 1]? = some v → u.hi = v.lo ∧ u.hi ≠ none
  last : ∀ n u, L[n]? = some u → L[n + 1]? = none → u.hi = none

/-- The rows are what the kits say. -/
structure Fit (B : Blue) (L : List UK) : Prop where
  be : ∀ a, (B.be a).length = 32
  ab : ∀ a, (B.ab a).length = 32
  E : ∀ u ∈ L, (B.kit u).E = B.be u.lo ++ (B.body u ++ B.ab u.hi)
  len : ∀ u ∈ L, (B.kit u).len = (B.body u).length

variable {B : Blue} {L : List UK}

theorem ht_succ {n : ℕ} {u : UK} (hn : L[n]? = some u) : B.ht L (n + 1) = B.ht L n + (B.body u).length := by
  unfold ht
  rw [List.take_add_one, hn, List.flatMap_append, List.length_append]
  simp

theorem slice (hB : B.Fit L) (hL : Chain L) {n : ℕ} {u : UK} (hn : L[n]? = some u) :
    ∃ X Y, B.rowsOf L = X ++ ((B.kit u).E ++ Y) ∧ X.length = B.ht L n := by
  have hu : u ∈ L := List.mem_of_getElem? hn
  have low : ∃ X, B.be none ++ (L.take n).flatMap B.body = X ++ B.be u.lo ∧ X.length = B.ht L n := by
    cases n with
    | zero => exact ⟨[], by simp [hL.first u hn], by simp [ht]⟩
    | succ n =>
      obtain ⟨v, hv⟩ : ∃ v, L[n]? = some v := by
        have := (List.getElem?_eq_some_iff.1 hn).1
        exact ⟨L[n], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨h1, h2⟩ := hL.next n v u hv hn
      refine ⟨B.be none ++ ((L.take n).flatMap B.body ++ ((if v.lo = none then [] else B.ab v.lo) ++ B.core v)), ?_, ?_⟩
      · rw [List.take_add_one, hv, List.flatMap_append]
        simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, body, ← h1, h2, ↓reduceIte, List.append_assoc]
      · rw [ht_succ hv]
        have h3 := hB.be none
        have h4 := hB.be v.hi
        simp only [List.length_append, body, h2, ↓reduceIte, h3, h4, ht]
        omega
  have high : ∃ Y, (L.drop (n + 1)).flatMap B.body ++ B.ab none = B.ab u.hi ++ Y := by
    cases hv : L[n + 1]? with
    | none =>
      rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hv)]
      exact ⟨[], by simp [hL.last n u hn hv]⟩
    | some v =>
      obtain ⟨h1, h2⟩ := hL.next n u v hn hv
      obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hv
      rw [List.drop_eq_getElem_cons h3, h4]
      refine ⟨B.core v ++ ((if v.hi = none then [] else B.be v.hi) ++ ((L.drop (n + 1 + 1)).flatMap B.body ++ B.ab none)), ?_⟩
      simp only [List.flatMap_cons, body, ← h1, h2, ↓reduceIte, List.append_assoc]
  obtain ⟨X, h1, h2⟩ := low
  obtain ⟨Y, h3⟩ := high
  refine ⟨X, Y, ?_, h2⟩
  have h4 : L = L.take n ++ (u :: L.drop (n + 1)) := by
    obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 hn
    rw [← h6, List.getElem_cons_drop, List.take_append_drop]
  unfold rowsOf
  conv_lhs => rw [h4]
  rw [List.flatMap_append, List.flatMap_cons, hB.E u hu]
  calc _ = (B.be none ++ (L.take n).flatMap B.body) ++ (B.body u ++ ((L.drop (n + 1)).flatMap B.body ++ B.ab none)) := by
        simp only [List.append_assoc]
    _ = _ := by rw [h1, h3]; simp only [List.append_assoc]

theorem E_len (hB : B.Fit L) {n : ℕ} {u : UK} (hn : L[n]? = some u) : (B.kit u).E.length = (B.body u).length + 64 := by
  rw [hB.E u (List.mem_of_getElem? hn), List.length_append, List.length_append, hB.be, hB.ab]; omega

/-- The rows that the unit sees. -/
theorem seen_row (hB : B.Fit L) (hL : Chain L) {n : ℕ} {u : UK} (hn : L[n]? = some u) {x y : ℕ}
    (hy : y < (B.kit u).E.length) : Pic.sq (B.rowsOf L) x (B.ht L n + y) = (B.kit u).E.sq x y := by
  obtain ⟨X, Y, h1, h2⟩ := slice hB hL hn
  unfold Pic.sq
  rw [h1, ← h2, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_append _ _ _ _ hy]

theorem ht_le (hB : B.Fit L) (hL : Chain L) {n : ℕ} {u : UK} (hn : L[n]? = some u) :
    B.ht L n + (B.kit u).E.length ≤ (B.rowsOf L).length := by
  obtain ⟨X, Y, h1, h2⟩ := slice hB hL hn
  rw [h1, ← h2]; simp only [List.length_append]; omega

theorem ht_mono {n n' : ℕ} (h : n ≤ n') : B.ht L n ≤ B.ht L n' := by
  unfold ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.flatMap_append, List.length_append]; omega

/-- A row that only one unit sees. -/
theorem own_row {n n' : ℕ} {u u' : UK} (hn : L[n]? = some u) (hn' : L[n']? = some u') {c c' : ℕ}
    (h1 : 64 ≤ c) (h2 : c < (B.body u).length) (h3 : c' < (B.body u').length + 64)
    (e : B.ht L n + c = B.ht L n' + c') : n = n' := by
  rcases lt_trichotomy n n' with h | h | h
  · exfalso
    have := ht_mono (B := B) (L := L) (show n + 1 ≤ n' from h)
    rw [ht_succ hn] at this; omega
  · exact h
  · exfalso
    have := ht_mono (B := B) (L := L) (show n' + 1 ≤ n from h)
    rw [ht_succ hn'] at this; omega

/-- Every row of the tower, but for the 32 rows at each end, lies between the lines of a unit. -/
theorem locate (hB : B.Fit L) {y : ℕ} (h1 : 32 ≤ y) (h2 : y + 32 < (B.rowsOf L).length) :
    ∃ n u b, L[n]? = some u ∧ y = B.ht L n + b ∧ 32 ≤ b ∧ b < 32 + (B.body u).length := by
  have h3 : y - 32 < B.ht L L.length := by
    unfold rowsOf at h2
    simp only [List.length_append, hB.be, hB.ab] at h2
    unfold ht; rw [List.take_length]; omega
  have key : ∀ N ≤ L.length, y - 32 < B.ht L N → ∃ n u b, L[n]? = some u ∧ y = B.ht L n + b ∧ 32 ≤ b ∧ b < 32 + (B.body u).length := by
    intro N
    induction N with
    | zero => intro _ h; simp [ht] at h
    | succ N ih =>
      intro hN h
      by_cases h4 : y - 32 < B.ht L N
      · exact ih (by omega) h4
      · have h5 : L[N]? = some L[N] := List.getElem?_eq_getElem (by omega)
        rw [ht_succ h5] at h
        have a1 : y = B.ht L N + (y - B.ht L N) := by omega
        have a2 : 32 ≤ y - B.ht L N := by omega
        have a3 : y - B.ht L N < 32 + (B.body L[N]).length := by omega
        exact ⟨N, L[N], y - B.ht L N, h5, a1, a2, a3⟩
  exact key _ le_rfl h3

end Blue

/-! ### What the pictures must satisfy -/

/-- The square `q` of the picture belongs to an open column or to an open part of a row. -/
def opn (g : Geo) (rows : List (Bool × ℕ × ℕ)) (q : Square) : Bool :=
  (q.1 = g.s ∨ q.1 = g.t : Bool) || rows.any fun r => q.2 = r.2.1 ∧ if r.1 then q.1 ≤ r.2.2 else (r.2.2 : ℤ) ≤ q.1

/-- From `q` in direction `d` something stands in the way, and no open square comes before it. -/
def enc (g : Geo) (E : Pic) (rows : List (Bool × ℕ × ℕ)) (d : Square) : ℕ → Square → Bool
  | 0, _ => false
  | n + 1, q => (0 ≤ (q + d).1 ∧ (q + d).1 < g.m ∧ 0 ≤ (q + d).2 ∧ (q + d).2 < E.length : Bool) &&
      ((E.sq (q + d).1.toNat (q + d).2.toNat ≠ 0 ∧ E.sq (q + d).1.toNat (q + d).2.toNat ≠ 10 : Bool) ||
        (!opn g rows (q + d) && enc g E rows d n (q + d)))

def straightL : List Square := [(1, 0), (-1, 0), (0, 1), (0, -1)]
def diagonalL : List Square := [(1, 1), (1, -1), (-1, 1), (-1, -1)]
def jumpsL : List Square := [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]

/-- The black piece of kind `c` on `q` does not reach an open square. -/
def tame (g : Geo) (E : Pic) (rows : List (Bool × ℕ × ℕ)) (c : ℕ) (q : Square) : Bool :=
  if c = 2 then jumpsL.all fun d => !opn g rows (q + d)
  else if c = 3 then diagonalL.all fun d => enc g E rows d 32 q
  else if c = 4 then straightL.all fun d => enc g E rows d 32 q
  else if c = 5 then (straightL ++ diagonalL).all fun d => enc g E rows d 32 q
  else true

/-- The checks on one unit. -/
structure UOk (g : Geo) (E : Pic) (len : ℕ) (rows : List (Bool × ℕ × ℕ)) (zr : List (Bool × ℕ)) : Prop where
  size : ∀ r ∈ E, r < 16 ^ g.m
  cell : ∀ r ∈ E, ∀ x < g.m, cell r x ∈ [0, 1, 2, 3, 4, 5, 9, 10]
  cols : ∀ r ∈ E, InfiniteChess.cell r g.s = 0 ∧ InfiniteChess.cell r g.t = 0
  tame : ∀ b < len, ∀ a < g.m, InfiniteChess.tame g E rows (E.sq a (b + 32)) ((a : ℤ), (b : ℤ) + 32) = true
  rows : ∀ r ∈ rows, 64 ≤ r.2.1 ∧ r.2.1 < len ∧ ∀ a < g.m, (if r.1 then a ≤ r.2.2 else r.2.2 ≤ a) →
    E.sq a r.2.1 = 0 ∧ E.sq a (r.2.1 + 1) ≠ 1
  zr : ∀ z ∈ zr, 64 ≤ z.2 ∧ z.2 < len

/-! ### The board -/

/-- The pieces of the picture `T`. -/
def wall (T : Pic) (m : ℕ) : Board := fun q =>
  if 0 ≤ q.1 ∧ q.1 < m ∧ 0 ≤ q.2 ∧ q.2 < T.length then dec (T.sq q.1.toNat q.2.toNat) else none

/-- White king's corner on `c`, single white pawns far out, and the tower. -/
def full (T : Pic) (m : ℕ) (c : Square) (far : List Square) : Board := fun q =>
  if q - c ∈ boxSq then boxVal (q - c) else if q ∈ far then some (true, .pawn) else wall T m q

namespace Blue

/-- The rows with a pawn at the end. -/
def zs (B : Blue) (L : List UK) : List (Bool × ℤ) :=
  (List.range L.length).flatMap fun n => match L[n]? with
    | none => []
    | some u => (B.kit u).zr.map fun z => (z.1, (z.2 : ℤ) + B.ht L n)

def T (B : Blue) (L : List UK) : Pic := B.rowsOf L

def w (B : Blue) (L : List UK) : ℕ := (B.T L).length + B.C.g.m + B.C.D + 64

/-- The distances of the queens from the row 0 when the counters are 0. -/
def r0 (B : Blue) (L : List UK) (z : Bool) : ℤ := 100 * B.w L + if z then ((B.C.g.s + B.C.g.t + 1) % 2 : ℕ) else 0

def low (B : Blue) (L : List UK) (z : Bool) : Square := ((B.C.g.col z : ℤ) - sg z, sg z * (B.r0 L z - 2 * B.C.D - 1))

def pawns (B : Blue) (L : List UK) : List Square :=
  B.low L true :: B.low L false :: (B.zs L).map fun z => (zcol B.C.g (B.r0 L) z, z.2)

def H (B : Blue) (L : List UK) : Board := full (B.T L) B.C.g.m B.C.g.c (B.pawns L)

/-- All checks on the pictures. -/
structure Pics (B : Blue) (L : List UK) : Prop where
  fit : B.Fit L
  chain : Chain L
  ne : L ≠ []
  st : B.C.g.s + 1 < B.C.g.t
  tm : B.C.g.t < B.C.g.m
  c : B.C.g.c = (-20, -20)
  unit : ∀ u ∈ L, UOk B.C.g (B.kit u).E (B.body u).length (B.rows u) (B.kit u).zr
  /-- at the two ends of the tower there are only pawns -/
  ends : ∀ a : Bool, ∀ r ∈ (if a then B.be none else B.ab none), ∀ x < B.C.g.m, cell r x ∈ [0, 1]

variable {B : Blue} {L : List UK}

theorem mem_zs {z : Bool × ℤ} : z ∈ B.zs L ↔ ∃ n u c, L[n]? = some u ∧ (z.1, c) ∈ (B.kit u).zr ∧ z.2 = (c : ℤ) + B.ht L n := by
  unfold zs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨n, -, h⟩
    split at h
    · simp at h
    rename_i u hu
    obtain ⟨⟨z1, c⟩, h1, rfl⟩ := List.mem_map.1 h
    exact ⟨n, u, c, hu, h1, rfl⟩
  · rintro ⟨n, u, c, h1, h2, h3⟩
    refine ⟨n, List.mem_range.2 (List.getElem?_eq_some_iff.1 h1).1, ?_⟩
    rw [h1]
    exact List.mem_map.2 ⟨_, h2, Prod.ext rfl h3.symm⟩

theorem T_len (h : B.Pics L) : (B.T L).length = B.ht L L.length + 64 := by
  unfold T rowsOf ht
  rw [List.take_length, List.length_append, List.length_append, h.fit.be, h.fit.ab]; omega

/-- Every row is seen by a unit. -/
theorem seen_any (h : B.Pics L) {y : ℕ} (hy : y < (B.T L).length) :
    ∃ n u b, L[n]? = some u ∧ y = B.ht L n + b ∧ b < (B.kit u).E.length := by
  have hpos : 0 < L.length := List.length_pos_iff.2 h.ne
  by_cases h1 : y < 32
  · have h0 : L[0]? = some L[0] := List.getElem?_eq_getElem hpos
    refine ⟨0, _, y, h0, by simp [ht], ?_⟩
    rw [E_len h.fit h0]; omega
  · by_cases h2 : y + 32 < (B.rowsOf L).length
    · obtain ⟨n, u, b, h3, h4, h5, h6⟩ := locate h.fit (by omega) h2
      exact ⟨n, u, b, h3, h4, by rw [E_len h.fit h3]; omega⟩
    · obtain ⟨N, hN⟩ : ∃ N, L.length = N + 1 := ⟨L.length - 1, by omega⟩
      have h0 : L[N]? = some L[N] := List.getElem?_eq_getElem (by omega)
      have h3 := T_len h
      have h4 : (B.T L).length = (B.rowsOf L).length := rfl
      rw [hN, ht_succ h0] at h3
      refine ⟨N, _, y - B.ht L N, h0, by omega, ?_⟩
      rw [E_len h.fit h0]; omega

theorem getD_mem {E : Pic} {b : ℕ} (hb : b < E.length) : E.getD b 0 ∈ E := by
  rw [List.getD_eq_getElem _ _ hb]; exact List.getElem_mem hb

theorem T_cell (h : B.Pics L) {a y : ℕ} (ha : a < B.C.g.m) (hy : y < (B.T L).length) :
    Pic.sq (B.T L) a y ∈ [0, 1, 2, 3, 4, 5, 9, 10] := by
  obtain ⟨n, u, b, h1, rfl, h3⟩ := seen_any h hy
  change Pic.sq (B.rowsOf L) _ _ ∈ _
  rw [seen_row h.fit h.chain h1 h3]
  exact (h.unit u (List.mem_of_getElem? h1)).cell _ (getD_mem h3) _ ha

theorem T_col (h : B.Pics L) (z : Bool) {y : ℕ} (hy : y < (B.T L).length) : Pic.sq (B.T L) (B.C.g.col z) y = 0 := by
  obtain ⟨n, u, b, h1, rfl, h3⟩ := seen_any h hy
  change Pic.sq (B.rowsOf L) _ _ = _
  rw [seen_row h.fit h.chain h1 h3]
  have h4 := (h.unit u (List.mem_of_getElem? h1)).cols _ (getD_mem h3)
  cases z
  · exact h4.1
  · exact h4.2

theorem wall_some {T : Pic} {m : ℕ} {q : Square} {p : Piece} (h : wall T m q = some p) :
    ∃ a b : ℕ, q = ((a : ℤ), (b : ℤ)) ∧ a < m ∧ b < T.length ∧ dec (T.sq a b) = some p := by
  unfold wall at h
  split_ifs at h with h1
  exact ⟨q.1.toNat, q.2.toNat, by ext <;> simp only <;> omega, by omega, by omega, h⟩

theorem w_eq (B : Blue) (L : List UK) : B.w L = (B.T L).length + B.C.g.m + B.C.D + 64 := rfl

theorem col_lt (h : B.Pics L) (z : Bool) : B.C.g.col z < B.C.g.m := by
  have := h.st; have := h.tm
  cases z <;> simp only [Geo.col, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem r0_ge (B : Blue) (L : List UK) (z : Bool) : 100 * (B.w L : ℤ) ≤ B.r0 L z ∧ B.r0 L z ≤ 100 * (B.w L : ℤ) + 1 := by
  unfold r0; split_ifs <;> omega

theorem zs_le (h : B.Pics L) {z : Bool × ℤ} (hz : z ∈ B.zs L) : 0 ≤ z.2 ∧ z.2 < (B.T L).length := by
  obtain ⟨n, u, c, h1, h2, h3⟩ := mem_zs.1 hz
  have h4 := (h.unit u (List.mem_of_getElem? h1)).zr _ h2
  have h5 := ht_le h.fit h.chain h1
  rw [E_len h.fit h1] at h5
  have h6 : (B.T L).length = (B.rowsOf L).length := rfl
  simp only at h4
  omega

/-- Where the single pawns are: far to the side in a row of the tower, or far above or below it. -/
theorem pawns_at (h : B.Pics L) {q : Square} (hq : q ∈ B.pawns L) : (∃ z ∈ B.zs L, q = (zcol B.C.g (B.r0 L) z, z.2) ∧
    if z.1 then q.1 < -50 * B.w L else 50 * B.w L < q.1) ∨ ∃ z, q = B.low L z ∧ if z then 50 * B.w L < q.2 else q.2 < -50 * B.w L := by
  have hw := w_eq B L
  unfold pawns at hq
  simp only [List.mem_cons, List.mem_map] at hq
  rcases hq with rfl | rfl | ⟨z, hz, rfl⟩
  · right
    have := r0_ge B L true
    refine ⟨true, rfl, ?_⟩
    simp only [low, sg, ↓reduceIte]; omega
  · right
    have := r0_ge B L false
    refine ⟨false, rfl, ?_⟩
    simp only [low, sg, Bool.false_eq_true, ↓reduceIte]; omega
  · left
    refine ⟨z, hz, rfl, ?_⟩
    have h1 := r0_ge B L z.1
    have h2 := zs_le h hz
    have h3 := col_lt h z.1
    obtain ⟨z1, y⟩ := z
    cases z1 <;> simp only [zcol, sg, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem in_box (h : B.Pics L) {q : Square} (hq : q - B.C.g.c ∈ boxSq) : q.1 < -10 ∧ -30 < q.1 ∧ q.2 < -10 ∧ -30 < q.2 := by
  rw [h.c] at hq
  simp only [boxSq, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub] at hq
  omega

/-- What the board shows outside of the corner and away from the single pawns. -/
theorem H_wall (h : B.Pics L) {q : Square} (h1 : 0 ≤ q.1 ∨ 0 ≤ q.2) (h2 : q ∉ B.pawns L) :
    B.H L q = wall (B.T L) B.C.g.m q := by
  unfold H full
  rw [ite_eq_right, ite_eq_right h2]
  intro h3
  have := in_box h h3; omega

theorem not_pawn (h : B.Pics L) {q : Square} (h1 : -(B.w L : ℤ) ≤ q.1) (h2 : q.1 ≤ B.w L) (h3 : -(B.w L : ℤ) ≤ q.2)
    (h4 : q.2 ≤ B.w L) : q ∉ B.pawns L := by
  have hw := w_eq B L
  intro hq
  rcases pawns_at h hq with ⟨z, -, -, h5⟩ | ⟨z, -, h5⟩ <;> split_ifs at h5 <;> omega

theorem H_fits (h : B.Pics L) {n : ℕ} {u : UK} (hn : L[n]? = some u) : Fits (B.H L) (B.kit u).E B.C.g.m (B.ht L n) := by
  intro a b ha hb
  have h1 := ht_le h.fit h.chain hn
  have h2 : (B.T L).length = (B.rowsOf L).length := rfl
  have hw := w_eq B L
  rw [H_wall h (Or.inl (by simp only; omega)) (not_pawn h (by simp only; omega) (by simp only; omega) (by simp only; omega)
    (by simp only; omega))]
  unfold wall
  rw [ite_eq_left (by simp only; omega)]
  congr 1
  rw [← seen_row h.fit h.chain hn hb]
  change Pic.sq (B.rowsOf L) _ _ = _
  congr 1
  simp only; omega

theorem H_col (h : B.Pics L) (z : Bool) (y : ℤ) : B.H L ((B.C.g.col z : ℤ), y) = none := by
  have h0 := col_lt h z
  have hw := w_eq B L
  rw [H_wall h (Or.inl (by simp only; omega))]
  · unfold wall
    split_ifs with h1
    · simp only [Int.toNat_natCast] at h1 ⊢
      rw [T_col h z (by omega)]; rfl
    · rfl
  · intro hq
    rcases pawns_at h hq with ⟨z, -, -, h5⟩ | ⟨z', h4, -⟩
    · simp only at h5; split_ifs at h5 <;> omega
    · have h5 := congrArg Prod.fst h4
      have := h.st
      unfold low at h5
      cases z <;> cases z' <;> simp only [Geo.col, sg, Bool.false_eq_true, ↓reduceIte] at h5 <;> omega

theorem wide (h : B.Pics L) {n : ℕ} {u : UK} (hn : L[n]? = some u) (z : Bool) :
    Wide B.C.g (B.ht L n) (B.w L) (B.r0 L z) where
  st := by have := h.st; omega
  tm := h.tm
  mw := by have := w_eq B L; omega
  h0 := by omega
  hw := by
    have := w_eq B L; have h1 := ht_le h.fit h.chain hn
    have h2 : (B.T L).length = (B.rowsOf L).length := rfl
    omega
  far := (r0_ge B L z).1

theorem H_box (h : B.Pics L) {q : Square} (hq : q ∈ boxSq) : B.H L (B.C.g.c + q) = boxVal q := by
  have _ := h
  unfold H full
  rw [ite_eq_left (by rwa [add_sub_cancel_left]), add_sub_cancel_left]

/-- The three kinds of squares. -/
theorem H_cases (h : B.Pics L) {q : Square} {p : Piece} (hq : B.H L q = some p) :
    (q - B.C.g.c ∈ boxSq ∧ boxVal (q - B.C.g.c) = some p) ∨ (q ∈ B.pawns L ∧ p = (true, .pawn)) ∨
      ∃ a b : ℕ, q = ((a : ℤ), (b : ℤ)) ∧ a < B.C.g.m ∧ b < (B.T L).length ∧ dec ((B.T L).sq a b) = some p := by
  have _ := h
  unfold H full at hq
  split_ifs at hq with h1 h2
  · exact Or.inl ⟨h1, hq⟩
  · exact Or.inr (Or.inl ⟨h2, (Option.some.inj hq).symm⟩)
  · exact Or.inr (Or.inr (wall_some hq))

theorem box_kinds {q : Square} {p : Piece} (h : boxVal q = some p) :
    p = (true, .king) ∧ q = (0, 0) ∨ p = (false, .knight) ∨ p = (true, .pawn) ∨ p = (false, .pawn) := by
  unfold boxVal at h
  split_ifs at h with h1 <;> have h2 := (Option.some.inj h).symm
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr h2))

theorem cell_kinds {c : ℕ} {p : Piece} (hc : c ∈ [0, 1, 2, 3, 4, 5, 9, 10]) (h : dec c = some p) :
    (c = 1 ∧ p = (false, .pawn)) ∨ (c = 2 ∧ p = (false, .knight)) ∨ (c = 3 ∧ p = (false, .bishop)) ∨ (c = 4 ∧ p = (false, .rook)) ∨
      (c = 5 ∧ p = (false, .queen)) ∨ (c = 9 ∧ p = (true, .pawn)) ∨ (c = 10 ∧ p = (true, .knight)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dec] at h <;> simp [← h]

theorem H_plain (h : B.Pics L) : Plain (B.H L) := by
  have key : ∀ q p, B.H L q = some p → p ≠ (false, .king) ∧ p ≠ (true, .queen) ∧
      (p.1 = true → p.2 = .king ∨ p.2 = .queen ∨ p.2 = .knight ∨ p.2 = .pawn) := by
    intro q p hq
    rcases H_cases h hq with ⟨-, h1⟩ | ⟨-, rfl⟩ | ⟨a, b, -, h1, h2, h3⟩
    · rcases box_kinds h1 with ⟨rfl, -⟩ | rfl | rfl | rfl <;> simp
    · simp
    · rcases cell_kinds (T_cell h h1 h2) h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  exact ⟨fun q hq => (key q _ hq).1 rfl, fun q hq => (key q _ hq).2.1 rfl, fun q k hq => (key q _ hq).2.2 rfl⟩

theorem site (h : B.Pics L) {n : ℕ} {u : UK} (hn : L[n]? = some u) :
    Site (B.H L) B.C.g (B.r0 L) (B.zs L) (B.kit u).E (B.ht L n) (B.w L) where
  fits := H_fits h hn
  clean := by
    intro a b
    have hu := h.unit u (List.mem_of_getElem? hn)
    by_cases hb : b < (B.kit u).E.length
    · by_cases ha : a < B.C.g.m
      · have := hu.cell _ (getD_mem hb) a ha
        exact (by decide : ∀ c ∈ [0, 1, 2, 3, 4, 5, 9, 10], c ∈ codes) _ this
      · have h1 := hu.size _ (getD_mem hb)
        have : (B.kit u).E.sq a b = 0 := by
          unfold Pic.sq cell
          rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
          refine h1.trans_le ?_
          rw [show 16 = 2 ^ 4 by norm_num, ← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [this]; decide
    · have : (B.kit u).E.sq a b = 0 := by
        unfold Pic.sq cell
        rw [List.getD_eq_default _ _ (by omega)]; simp
      rw [this]; decide
  plain := H_plain h
  wide := wide h hn
  len := by
    have := w_eq B L; have h1 := ht_le h.fit h.chain hn
    have h2 : (B.T L).length = (B.rowsOf L).length := rfl
    omega
  cols := H_col h
  side := by
    intro q h1 h2 h3
    by_cases hq : q ∈ B.pawns L
    · right
      rcases pawns_at h hq with ⟨z, hz, h4, -⟩ | ⟨z, -, h5⟩
      · exact ⟨z, hz, h4⟩
      · exfalso; have := w_eq B L; split_ifs at h5 <;> omega
    · left
      rw [H_wall h (Or.inr h2) hq]
      unfold wall
      rw [ite_eq_right (by omega)]
  pawn := by
    intro z hz
    have hw := w_eq B L
    have hq : (zcol B.C.g (B.r0 L) z, z.2) ∈ B.pawns L := by
      unfold pawns
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨z, hz, rfl⟩))
    unfold H full
    rw [ite_eq_right, ite_eq_left hq]
    intro h3
    have h4 := in_box h h3
    have := zs_le h hz
    simp only at h4; omega
  zs_le := by
    intro z hz
    have hw := w_eq B L
    have := zs_le h hz; omega
  box := fun q hq => H_box h hq
  king := by
    intro q hq
    rcases H_cases h hq with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨a, b, -, h1, h2, h3⟩
    · rcases box_kinds h1 with ⟨-, h2⟩ | h2 | h2 | h2
      · exact sub_eq_zero.1 h2
      all_goals simp at h2
    · simp at h1
    · rcases cell_kinds (T_cell h h1 h2) h3 with ⟨-, h4⟩ | ⟨-, h4⟩ | ⟨-, h4⟩ | ⟨-, h4⟩ | ⟨-, h4⟩ | ⟨-, h4⟩ | ⟨-, h4⟩ <;> simp at h4
  low := by rw [h.c]; norm_num
  hole := by intro z; rw [h.c]; have := B.C.g.col_nonneg z; simp only; omega

theorem wild (h : B.Pics L) : Wild (B.H L) B.C.g (B.r0 L) B.C.D (B.zs L) (B.w L) where
  rest := by
    intro q hq
    have hw := w_eq B L
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hq
    rcases H_cases h hp with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨a, b, rfl, h1, h2, -⟩
    · have := in_box h h1; left; omega
    · rcases pawns_at h h1 with ⟨z, hz, h2, -⟩ | ⟨z, h2, -⟩
      · exact Or.inr (Or.inl ⟨z, hz, h2⟩)
      · exact Or.inr (Or.inr ⟨z, h2⟩)
    · left; simp only; omega
  par := by
    unfold r0
    simp only [Bool.false_eq_true, ↓reduceIte]
    push_cast; omega

/-! ### Where Black cannot step in -/

theorem mem_straightL {d : Square} (h : d ∈ straight) : d ∈ straightL := by
  revert h; revert d; decide
theorem mem_diagonalL {d : Square} (h : d ∈ diagonal) : d ∈ diagonalL := by
  revert h; revert d; decide
theorem mem_jumpsL {d : Square} (h : d ∈ jumps) : d ∈ jumpsL := by
  revert h; revert d; decide

/-- A sliding piece that `enc` has looked at does not reach an open square. -/
theorem enc_sound {F : Board} {g : Geo} {E : Pic} {rows : List (Bool × ℕ × ℕ)} {h : ℤ}
    (hF : ∀ a b : ℕ, a < g.m → b < E.length → E.sq a b ≠ 0 → E.sq a b ≠ 10 → F ((a : ℤ), (b : ℤ) + h) ≠ none)
    (hE : ∀ a b : ℕ, a < g.m → b < E.length → opn g rows ((a : ℤ), (b : ℤ)) = true → E.sq a b = 0) {d : Square} :
    ∀ (N : ℕ) (q : Square), enc g E rows d N q = true → ∀ n : ℕ, 0 < n →
      (∀ m : ℕ, 0 < m → m < n → F (q + (0, h) + m • d) = none) →
      0 ≤ (q + n • d).1 ∧ (q + n • d).1 < g.m ∧ 0 ≤ (q + n • d).2 ∧ (q + n • d).2 < E.length ∧ opn g rows (q + n • d) = false := by
  intro N
  induction N with
  | zero => intro q h1; simp [enc] at h1
  | succ N ih =>
    intro q h1 n hn hfree
    simp only [enc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    obtain ⟨⟨a1, a2, a3, a4⟩, h2⟩ := h1
    have e1 : q + d = (((q + d).1.toNat : ℤ), ((q + d).2.toNat : ℤ)) := by ext <;> simp only <;> omega
    have hopn : opn g rows (q + d) = false := by
      rcases h2 with ⟨h2, h3⟩ | ⟨h2, -⟩
      · by_contra h4
        rw [Bool.not_eq_false, e1] at h4
        exact h2 (hE _ _ (by omega) (by omega) h4)
      · exact h2
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [zero_add, one_smul]; exact ⟨a1, a2, a3, a4, hopn⟩
    · have h5 := hfree 1 one_pos (by omega)
      rcases h2 with ⟨h2, h3⟩ | ⟨-, h2⟩
      · exfalso
        refine hF _ _ (by omega) (by omega) h2 h3 ?_
        rw [← h5]
        congr 1
        rw [one_smul]
        ext
        · simp only [Prod.fst_add] at *; omega
        · simp only [Prod.snd_add] at *; omega
      · have h6 := ih (q + d) h2 n hn0 (fun m h7 h8 => by
          have := hfree (m + 1) (by omega) (by omega)
          rw [← this]; congr 1; rw [add_smul, one_smul]; abel)
        rw [add_assoc, ← succ_nsmul'] at h6
        exact h6

/-- A square of the board is open: on a column, or on an open part of a row of a unit. -/
def IsOpen (B : Blue) (L : List UK) (q : Square) : Prop :=
  (∃ z, q.1 = B.C.g.col z) ∨ ∃ n u, L[n]? = some u ∧ ∃ r ∈ B.rows u, q.2 = (r.2.1 : ℤ) + B.ht L n ∧
    if r.1 then q.1 ≤ r.2.2 else (r.2.2 : ℤ) ≤ q.1

theorem opn_of (h : B.Pics L) {n : ℕ} {u : UK} (hn : L[n]? = some u) {q : Square} (hq : IsOpen B L (q + (0, (B.ht L n : ℤ))))
    (h0 : 0 ≤ q.2) (h1 : q.2 < (B.kit u).E.length) : opn B.C.g (B.rows u) q = true := by
  unfold opn
  rw [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  rcases hq with ⟨z, h2⟩ | ⟨n', u', hn', r, hr, h2, h3⟩
  · left
    simp only [Prod.fst_add, add_zero] at h2
    cases z
    · left; exact h2
    · right; exact h2
  · right
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at h2 h3
    have h4 := (h.unit u' (List.mem_of_getElem? hn')).rows r hr
    rw [E_len h.fit hn] at h1
    obtain rfl := own_row (B := B) hn' hn h4.1 h4.2.1 (c' := q.2.toNat) (by omega) (by omega)
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    refine ⟨r, hr, ?_⟩
    rw [decide_eq_true_eq]
    exact ⟨by omega, h3⟩

theorem opn_zero (h : B.Pics L) {u : UK} (hu : u ∈ L) (a b : ℕ) (ha : a < B.C.g.m) (hb : b < (B.kit u).E.length)
    (ho : opn B.C.g (B.rows u) ((a : ℤ), (b : ℤ)) = true) : (B.kit u).E.sq a b = 0 := by
  have hU := h.unit u hu
  unfold opn at ho
  rw [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at ho
  have h1 := hU.cols _ (getD_mem hb)
  rcases ho with (h2 | h2) | ⟨r, hr, h2⟩
  · obtain rfl : a = B.C.g.s := by simp only at h2; exact_mod_cast h2
    exact h1.1
  · obtain rfl : a = B.C.g.t := by simp only at h2; exact_mod_cast h2
    exact h1.2
  · rw [decide_eq_true_eq] at h2
    obtain ⟨h2, h3⟩ := h2
    obtain rfl : b = r.2.1 := by simp only at h2; exact_mod_cast h2
    refine (((hU.rows r hr).2.2 a ha) ?_).1
    split_ifs at h3 ⊢ <;> simp only at h3 <;> omega

/-- **No black piece can come to an open square.** -/
theorem open_shut (h : B.Pics L) {q : Square} (hq : IsOpen B L q) : Shut (fr (B.H L)) q := by
  have hopos : 0 ≤ q.1 ∨ 0 ≤ q.2 := by
    rcases hq with ⟨z, h1⟩ | ⟨n, u, -, r, -, h1, -⟩
    · left; rw [h1]; positivity
    · right; rw [h1]; positivity
  intro v kd hv
  obtain ⟨hv, -⟩ := fr_some.1 hv
  rcases H_cases h hv with ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨a, b, rfl, ha, hb, h3⟩
  · -- the corner of White's king
    have h3 := in_box h h1
    have hk : kd = .knight ∨ kd = .pawn := by
      rcases box_kinds h2 with ⟨h4, -⟩ | h4 | h4 | h4 <;> simp at h4 <;> simp [h4]
    rcases hk with rfl | rfl
    · rw [ite_eq_right (by simp)]
      intro h4
      have h4 : q - v ∈ jumps := h4
      have h5 : -2 ≤ (q - v).1 ∧ (q - v).1 ≤ 2 ∧ -2 ≤ (q - v).2 ∧ (q - v).2 ≤ 2 :=
        (by decide : ∀ d ∈ jumps, -2 ≤ d.1 ∧ d.1 ≤ 2 ∧ -2 ≤ d.2 ∧ d.2 ≤ 2) _ h4
      simp only [Prod.fst_sub, Prod.snd_sub] at h5
      omega
    · rw [ite_eq_left rfl]
      rintro rfl
      simp only [Prod.fst_add, Prod.snd_add] at hopos; omega
  · simp at h2
  · -- a piece of the tower
    have hT : (B.T L).length = (B.rowsOf L).length := rfl
    by_cases hkp : kd = .pawn
    · subst hkp
      rw [ite_eq_left rfl]
      rintro rfl
      have hc1 : (B.T L).sq a b = 1 := by
        rcases cell_kinds (T_cell h ha hb) h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
          simp at h5 <;> exact h4
      rcases hq with ⟨z, h1⟩ | ⟨n, u, hn, r, hr, h1, h2⟩
      · simp only [Prod.fst_add, add_zero] at h1
        obtain rfl : a = B.C.g.col z := by exact_mod_cast h1
        rw [T_col h z hb] at hc1; omega
      · simp only [Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
        have h4 := (h.unit u (List.mem_of_getElem? hn)).rows r hr
        obtain rfl : b = B.ht L n + (r.2.1 + 1) := by omega
        have h5 := (h4.2.2 a ha (by split_ifs at h2 ⊢ <;> omega)).2
        rw [← seen_row h.fit h.chain hn (by rw [E_len h.fit hn]; omega)] at h5
        exact h5 hc1
    · rw [ite_eq_right hkp]
      -- the row is between the lines of a unit
      have hc : (B.T L).sq a b ∈ [2, 3, 4, 5] ∧ ((B.T L).sq a b = 2 → kd = .knight) ∧ ((B.T L).sq a b = 3 → kd = .bishop) ∧
          ((B.T L).sq a b = 4 → kd = .rook) ∧ ((B.T L).sq a b = 5 → kd = .queen) := by
        rcases cell_kinds (T_cell h ha hb) h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
          simp only [Prod.mk.injEq, true_and, Bool.false_eq_true, false_and] at h5 <;> first | exact absurd h5 hkp | simp [h4, h5]
      have hin : 32 ≤ b ∧ b + 32 < (B.rowsOf L).length := by
        by_contra h4
        have h5 : (B.T L).sq a b ∈ [0, 1] := by
          have h6 : B.T L = B.be none ++ (L.flatMap B.body ++ B.ab none) := rfl
          have h7 := h.fit.be none
          have h8 := h.fit.ab none
          have h9 : (B.rowsOf L).length = 32 + ((L.flatMap B.body).length + 32) := by
            unfold rowsOf; rw [List.length_append, List.length_append, h7, h8]
          unfold Pic.sq
          rw [h6]
          by_cases h10 : b < 32
          · rw [List.getD_append _ _ _ _ (by omega)]
            exact h.ends true _ (getD_mem (by rw [ite_eq_left rfl]; omega)) a ha
          · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
            exact h.ends false _ (getD_mem (by rw [ite_eq_right (by simp)]; omega)) a ha
        have h6 := hc.1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h5 h6
        omega
      obtain ⟨n, u, b', hn, rfl, h5, h6⟩ := locate h.fit hin.1 hin.2
      have hu := List.mem_of_getElem? hn
      have hlen := E_len h.fit hn
      have h7 : (B.T L).sq a (B.ht L n + b') = (B.kit u).E.sq a b' := seen_row h.fit h.chain hn (by omega)
      rw [h7] at hc
      have h8 := (h.unit u hu).tame (b' - 32) (by omega) a ha
      rw [show b' - 32 + 32 = b' by omega, show ((b' - 32 : ℕ) : ℤ) + 32 = b' by omega] at h8
      have hF : ∀ a b : ℕ, a < B.C.g.m → b < (B.kit u).E.length → (B.kit u).E.sq a b ≠ 0 → (B.kit u).E.sq a b ≠ 10 →
          fr (B.H L) ((a : ℤ), (b : ℤ) + B.ht L n) ≠ none := by
        intro a b ha hb h9 h10
        have h11 := (h.unit u hu).cell _ (getD_mem hb) a ha
        unfold fr
        rw [H_fits h hn a b ha hb]
        change (B.kit u).E.sq a b ∈ _ at h11
        generalize (B.kit u).E.sq a b = c at *
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h11
        rcases h11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dec] at h9 h10 ⊢
      have slide : ∀ S : Finset Square, ∀ S' : List Square, (∀ d ∈ S, d ∈ S') → (S'.all fun d =>
          enc B.C.g (B.kit u).E (B.rows u) d 32 ((a : ℤ), (b' : ℤ))) = true →
          ¬ ∃ d ∈ S, Slides (fr (B.H L)) ((a : ℤ), ((B.ht L n + b' : ℕ) : ℤ)) d q := by
        rintro S S' hS h9 ⟨d, hd, m, hm, rfl, hfree⟩
        rw [List.all_eq_true] at h9
        have e : (((a : ℤ), ((B.ht L n + b' : ℕ) : ℤ)) : Square) = ((a : ℤ), (b' : ℤ)) + (0, (B.ht L n : ℤ)) := by
          ext <;> simp [add_comm]
        rw [e] at hfree hq
        obtain ⟨-, -, h10, h11, h12⟩ := enc_sound hF (opn_zero h hu) 32 _ (h9 d (hS d hd)) m hm hfree
        have h13 := opn_of h hn (q := ((a : ℤ), (b' : ℤ)) + m • d) (by convert hq using 1; abel) h10 h11
        rw [h12] at h13; simp at h13
      unfold InfiniteChess.tame at h8
      have h9 := hc.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h9
      rcases h9 with h9 | h9 | h9 | h9
      · rw [hc.2.1 h9]
        rw [h9, ite_eq_left rfl, List.all_eq_true] at h8
        intro h10
        have h10 : q - ((a : ℤ), ((B.ht L n + b' : ℕ) : ℤ)) ∈ jumps := h10
        have h11 := h8 _ (mem_jumpsL h10)
        have h12 : -2 ≤ (q - ((a : ℤ), ((B.ht L n + b' : ℕ) : ℤ))).2 ∧ (q - ((a : ℤ), ((B.ht L n + b' : ℕ) : ℤ))).2 ≤ 2 :=
          (by decide : ∀ d ∈ jumps, -2 ≤ d.2 ∧ d.2 ≤ 2) _ h10
        rw [opn_of h hn ?_ ?_ ?_] at h11
        · simp at h11
        · convert hq using 1
          ext <;> simp; ring
        · simp only [Prod.snd_add, Prod.snd_sub] at h12 ⊢; omega
        · simp only [Prod.snd_add, Prod.snd_sub] at h12 ⊢; omega
      · rw [hc.2.2.1 h9]
        rw [h9, ite_eq_right (by norm_num), ite_eq_left rfl] at h8
        exact slide diagonal _ (fun d hd => mem_diagonalL hd) h8
      · rw [hc.2.2.2.1 h9]
        rw [h9, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl] at h8
        exact slide straight _ (fun d hd => mem_straightL hd) h8
      · rw [hc.2.2.2.2 h9]
        rw [h9, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl] at h8
        refine slide (straight ∪ diagonal) _ (fun d hd => ?_) h8
        rcases Finset.mem_union.1 hd with hd | hd
        · exact List.mem_append_left _ (mem_straightL hd)
        · exact List.mem_append_right _ (mem_diagonalL hd)

theorem field (h : B.Pics L) (hD : 0 < B.C.D) {n : ℕ} {u : UK} (hn : L[n]? = some u) :
    Field (B.H L) B.C.g (B.r0 L) B.C.D (B.zs L) (B.kit u).E (B.ht L n) (B.w L) (B.kit u).zr (B.rows u) where
  site := site h hn
  wild := wild h
  pos := hD
  Dw := by have := w_eq B L; omega
  low := by
    intro z
    have hw := w_eq B L
    have hq : B.low L z ∈ B.pawns L := by unfold pawns; cases z <;> simp
    change B.H L (B.low L z) = _
    unfold H full
    rw [ite_eq_right, ite_eq_left hq]
    intro h3
    have h4 := in_box h h3
    have h5 := r0_ge B L z
    have h6 := col_lt h z
    cases z <;> simp only [low, sg, Bool.false_eq_true, ↓reduceIte] at h4 h5 <;> omega
  cols := fun z y => open_shut h (Or.inl ⟨z, rfl⟩)
  rows := fun e he x hx => open_shut h (Or.inr ⟨n, u, hn, e, he, rfl, hx⟩)
  zr := by
    intro z c hc hz
    obtain ⟨n', u', c', hn', h1, h2⟩ := mem_zs.1 hz
    have h3 := (h.unit u' (List.mem_of_getElem? hn')).zr _ h1
    rw [E_len h.fit hn] at hc
    simp only at h2 h3 h1
    obtain rfl := own_row (B := B) hn' hn h3.1 h3.2 (c' := c) (by omega) (by omega)
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    obtain rfl : c = c' := by omega
    exact h1

end Blue

end InfiniteChess
