import conjectures.infinite_chess_undecidable.Kinds
import conjectures.infinite_chess_undecidable.Box

/-!
# The surroundings of one piece of the tower

`Site` says how the picture `E` of a piece stands on the whole board `H`: the two columns are empty from below to
above, beside the picture there is nothing but a few single white pawns, each at the end of a row. The typed lines of
a window (`ls`) can then be checked on the picture alone.
-/

namespace InfiniteChess

/-! ### Rows of the picture -/

/-- The `n` squares of the row `c` from column `a` on are empty. -/
def Pic.free (E : Pic) (c a n : ℕ) : Bool := (E.getD c 0 >>> (4 * a)) % 2 ^ (4 * n) = 0

theorem Pic.free_sq {E : Pic} {c a n : ℕ} (h : E.free c a n = true) {x : ℕ} (h1 : a ≤ x) (h2 : x < a + n) :
    E.sq x c = 0 := by
  unfold Pic.free at h
  rw [decide_eq_true_eq] at h
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Pic.sq, testBit_cell, Nat.zero_testBit]
  generalize E.getD c 0 = w at *
  by_cases hj : j < 4
  · have h3 := congrArg (fun z : ℕ => z.testBit (4 * (x - a) + j)) h
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit] at h3
    rw [decide_eq_true (by omega : 4 * (x - a) + j < 4 * n), Bool.true_and,
      show 4 * a + (4 * (x - a) + j) = 4 * x + j by omega] at h3
    simp [h3]
  · simp [hj]

/-! ### The board around the picture -/

/-- The column of the pawn at the end of the row `z.2`, for the queen `z.1`: she can stop in front of it only if she
starts from the distance `r0`. -/
def zcol (g : Geo) (r0 : Bool → ℤ) (z : Bool × ℤ) : ℤ := g.col z.1 - sg z.1 * (r0 z.1 - sg z.1 * z.2) - sg z.1

/-- Everything from such a pawn on, away from the tower; and the open square in the corner of White's king. -/
def Gap (g : Geo) (r0 : Bool → ℤ) (zs : List (Bool × ℤ)) (q : Square) : Prop :=
  q = g.c + (1, -2) ∨ ∃ z ∈ zs, q.2 = z.2 ∧ if z.1 then q.1 ≤ zcol g r0 z else zcol g r0 z ≤ q.1

structure Site (H : Board) (g : Geo) (r0 : Bool → ℤ) (zs : List (Bool × ℤ)) (E : Pic) (h w : ℤ) : Prop where
  fits : Fits H E g.m h
  clean : Clean E
  plain : Plain H
  wide : ∀ x, Wide g h w (r0 x)
  len : (E.length : ℤ) + h ≤ w
  cols : ∀ x y, H ((g.col x : ℤ), y) = none
  side : ∀ q : Square, (q.1 < 0 ∨ g.m ≤ q.1) → 0 ≤ q.2 → q.2 ≤ w → H q = none ∨ ∃ z ∈ zs, q = (zcol g r0 z, z.2)
  pawn : ∀ z ∈ zs, H (zcol g r0 z, z.2) = some (true, .pawn)
  zs_le : ∀ z ∈ zs, 0 ≤ z.2 ∧ z.2 ≤ w
  box : ∀ q ∈ boxSq, H (g.c + q) = boxVal q
  king : ∀ q, H q = some (true, .king) → q = g.c
  low : g.c.2 + 4 < 0
  hole : ∀ x, g.c.1 + 1 ≠ g.col x

variable {H : Board} {g : Geo} {r0 : Bool → ℤ} {zs : List (Bool × ℤ)} {E : Pic} {h w : ℤ}

/-- The world of this board. -/
abbrev Wd (H : Board) (g : Geo) (r0 : Bool → ℤ) (zs : List (Bool × ℤ)) : World := wld H (Gap g r0 zs)

theorem Site.zcol_far (S : Site H g r0 zs E h w) {z : Bool × ℤ} (hz : z ∈ zs) :
    if z.1 then zcol g r0 z < - 50 * w else 50 * w < zcol g r0 z := by
  have h1 := S.zs_le z hz
  have h2 := (S.wide z.1).col_lt z.1
  have h3 := g.col_nonneg z.1
  have h4 := (S.wide z.1).far
  obtain ⟨x, c⟩ := z
  cases x <;> simp only [zcol, sg, Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem Site.w_pos (S : Site H g r0 zs E h w) : 0 < w := by
  have := (S.wide true).mw; have := (S.wide true).tm; omega

theorem Site.gap_far (S : Site H g r0 zs E h w) {q : Square} (h1 : -50 * w ≤ q.1) (h2 : q.1 ≤ 50 * w)
    (h0 : 0 ≤ q.2 ∨ ∃ x, q.1 = g.col x) : ¬ Gap g r0 zs q := by
  rintro (rfl | ⟨z, hz, -, h3⟩)
  · rcases h0 with h0 | ⟨x, h0⟩
    · have := S.low; simp only [Prod.snd_add] at h0; omega
    · exact S.hole x h0
  have h4 := S.zcol_far hz
  split_ifs at h3 h4 <;> omega

theorem Site.sq (S : Site H g r0 zs E h w) {a b : ℕ} (ha : a < g.m) (hb : b < E.length) :
    H ((a : ℤ), (b : ℤ) + h) = none ↔ E.sq a b = 0 := by
  rw [S.fits a b ha hb]
  constructor
  · intro h1
    rcases dec_none h1 with h2 | h2
    · exact h2
    · have := S.clean a b
      rw [h2] at this; exact absurd this (by decide)
  · intro h1; rw [h1]; rfl

theorem Site.z_sq (S : Site H g r0 zs E h w) {a b : ℕ} (ha : a < g.m) (hb : b < E.length) :
    (Wd H g r0 zs).Z ((a : ℤ), (b : ℤ) + h) ↔ E.sq a b = 0 := by
  rw [← S.sq ha hb]
  have h1 := S.w_pos
  have h2 := (S.wide true).mw
  exact ⟨fun h => h.1, fun h => ⟨h, S.gap_far (by simp only; omega) (by simp only; omega) (Or.inl (by have := (S.wide true).h0; simp only; omega))⟩⟩

theorem Site.z_col (S : Site H g r0 zs E h w) (x : Bool) (y : ℤ) : (Wd H g r0 zs).Z ((g.col x : ℤ), y) := by
  have h1 := S.w_pos
  have h2 := (S.wide true).col_lt x
  have h3 := g.col_nonneg x
  exact ⟨S.cols x y, S.gap_far (by simp only; omega) (by simp only; omega) (Or.inr ⟨x, rfl⟩)⟩

/-! ### Lines of a window -/

abbrev TLines := List (ℕ × LT)

def TLines.raw (ls : TLines) : Lines := ls.map fun e => (e.1, e.2.dir)

/-- The line `e` of the window `(x, y)` is what its type says. -/
def lineOk (g : Geo) (E : Pic) (x y : ℕ) (e : ℕ × LT) : Prop :=
  e.1 < 1024 ∧ ¬ Inner 1 e.1 ∧ Inner 1 (stp (e.2.dir.2, e.2.dir.1) e.1) ∧ match e.2 with
    | .col z _ => x + e.1 % 32 = g.col z
    | .row left c => y + e.1 / 32 = c ∧
        (if left then E.free c 0 (x + e.1 % 32 + 1) else E.free c (x + e.1 % 32) (g.m - (x + e.1 % 32))) = true
    | .blk left c p => y + e.1 / 32 = c ∧ E.sq p c = 9 ∧ if left then
          0 < p ∧ p < x + e.1 % 32 ∧ E.sq (p - 1) c ≠ 0 ∧ E.free c (p + 1) (x + e.1 % 32 - p) = true
        else p + 1 < g.m ∧ x + e.1 % 32 < p ∧ E.sq (p + 1) c ≠ 0 ∧ E.free c (x + e.1 % 32) (p - (x + e.1 % 32)) = true

instance (g : Geo) (E : Pic) (x y : ℕ) (e : ℕ × LT) : Decidable (lineOk g E x y e) := by
  unfold lineOk
  have : Decidable (match e.2 with
    | .col z _ => x + e.1 % 32 = g.col z
    | .row left c => y + e.1 / 32 = c ∧
        (if left then E.free c 0 (x + e.1 % 32 + 1) else E.free c (x + e.1 % 32) (g.m - (x + e.1 % 32))) = true
    | .blk left c p => y + e.1 / 32 = c ∧ E.sq p c = 9 ∧ if left then
          0 < p ∧ p < x + e.1 % 32 ∧ E.sq (p - 1) c ≠ 0 ∧ E.free c (p + 1) (x + e.1 % 32 - p) = true
        else p + 1 < g.m ∧ x + e.1 % 32 < p ∧ E.sq (p + 1) c ≠ 0 ∧ E.free c (x + e.1 % 32) (p - (x + e.1 % 32)) = true) := by
    split <;> infer_instance
  infer_instance

/-- The window lies on the picture. -/
def Lies (g : Geo) (E : Pic) (x y : ℕ) : Prop := x + 32 ≤ g.m ∧ y + 32 ≤ E.length

instance (g : Geo) (E : Pic) (x y : ℕ) : Decidable (Lies g E x y) := by unfold Lies; infer_instance

variable {x y : ℕ} {e : ℕ × LT}

/-- The square where the line leaves the window. -/
def start (h : ℤ) (x y : ℕ) (e : ℕ × LT) : Square := (((x + e.1 % 32 : ℕ) : ℤ), ((y + e.1 / 32 : ℕ) : ℤ) + h)

/-- All squares of a typed line, as a set. -/
def LT.Holds (W : World) (g : Geo) (h : ℤ) (l : LT) (e q : Square) : Prop :=
  l.Beyond g h e q ∧ match l with
    | .col _ _ => True
    | .row _ _ => W.Z q
    | .blk left _ p => if left then (p : ℤ) < q.1 else q.1 < p

/-- The square number `n` of the line. -/
theorem line_sq (h : ℤ) (x y : ℕ) (e : ℕ × LT) (n : ℕ) : pos (corner h x y) e.1 + n • vec e.2.dir =
    match e.2 with
    | .col _ up => ((start h x y e).1, (start h x y e).2 + if up then (n : ℤ) else -n)
    | .row left _ | .blk left _ _ => ((start h x y e).1 + if left then -(n : ℤ) else n, (start h x y e).2) := by
  rw [pos_corner]
  obtain ⟨i, l⟩ := e
  cases l with
  | col z up => cases up <;> simp [LT.dir, vec, start]
  | row left c => cases left <;> simp [LT.dir, vec, start]
  | blk left c p => cases left <;> simp [LT.dir, vec, start]

theorem Site.not_hole (S : Site H g r0 zs E h w) {q : Square} (h0 : 0 ≤ q.2) : q ≠ g.c + (1, -2) := by
  rintro rfl
  have := S.low; simp only [Prod.snd_add] at h0; omega

/-- On a row beside the picture: if one square is free to stand on, then so are those nearer to the tower. -/
theorem Site.row_mono (S : Site H g r0 zs E h w) {left : Bool} {c a a' : ℤ} (h0 : 0 ≤ c) (hc : c ≤ w)
    (h1 : if left then a < 0 ∧ a' ≤ a else g.m ≤ a ∧ a ≤ a') (hz : (Wd H g r0 zs).Z (a', c)) :
    (Wd H g r0 zs).Z (a, c) := by
  have hwp := S.w_pos
  have hmw := (S.wide true).mw
  have key : ∀ z ∈ zs, z.2 = c → (if z.1 then a ≤ zcol g r0 z else zcol g r0 z ≤ a) → False := by
    intro z hz' e h2
    refine hz.2 (Or.inr ⟨z, hz', e.symm, ?_⟩)
    have h3 := S.zcol_far hz'
    cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;> split_ifs at h2 h3 ⊢ <;> simp only <;> omega
  refine ⟨?_, ?_⟩
  · rcases S.side (a, c) (by cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;> simp only <;> omega) h0 hc
      with h2 | ⟨z, hz', h2⟩
    · exact h2
    · simp only [Prod.mk.injEq] at h2
      exact (key z hz' h2.2.symm (by split_ifs <;> omega)).elim
  · rintro (h2 | ⟨z, hz', h2, h3⟩)
    · exact S.not_hole (q := (a, c)) h0 h2
    · exact key z hz' h2.symm h3

theorem Site.row_free (S : Site H g r0 zs E h w) {left : Bool} {c a : ℤ} (h0 : 0 ≤ c) (hc : c ≤ w)
    (h1 : if left then a < 0 else g.m ≤ a)
    (hz : ∀ z ∈ zs, z.2 = c → z.1 = left → if left then zcol g r0 z < a else a < zcol g r0 z) :
    (Wd H g r0 zs).Z (a, c) := by
  have hwp := S.w_pos
  have hmw := (S.wide true).mw
  have key : ∀ z ∈ zs, z.2 = c → (if z.1 then a ≤ zcol g r0 z else zcol g r0 z ≤ a) → False := by
    intro z hz' e h2
    have h3 := S.zcol_far hz'
    have h4 := hz z hz' e
    obtain ⟨z1, z2⟩ := z
    cases left <;> cases z1 <;> simp only [Bool.false_eq_true, ↓reduceIte, forall_const, reduceCtorEq,
      IsEmpty.forall_iff] at * <;> omega
  refine ⟨?_, ?_⟩
  · rcases S.side (a, c) (by cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;> simp only <;> omega) h0 hc
      with h2 | ⟨z, hz', h2⟩
    · exact h2
    · simp only [Prod.mk.injEq] at h2
      exact (key z hz' h2.2.symm (by split_ifs <;> omega)).elim
  · rintro (h2 | ⟨z, hz', h2, h3⟩)
    · exact S.not_hole (q := (a, c)) h0 h2
    · exact key z hz' h2.symm h3

/-- The squares of a typed line that belong to `Z`. -/
theorem holds_z (S : Site H g r0 zs E h w) (hw : Lies g E x y) (he : lineOk g E x y e) {q : Square}
    (hq : e.2.Holds (Wd H g r0 zs) g h (start h x y e) q) : (Wd H g r0 zs).Z q := by
  obtain ⟨i, l⟩ := e
  obtain ⟨a, b⟩ := q
  obtain ⟨h1, -, -, h4⟩ := he
  obtain ⟨h5, h6⟩ := hq
  cases l with
  | col z up => simp only [LT.Beyond] at h5; rw [h5.1]; exact S.z_col z b
  | row left c => exact h6
  | blk left c p =>
    unfold Lies at hw
    simp only [LT.Beyond, start] at h4 h5 h6
    obtain ⟨rfl, h5⟩ := h5
    obtain ⟨h7, h8, h9⟩ := h4
    obtain ⟨a, rfl⟩ : ∃ n : ℕ, a = n := ⟨a.toNat, by cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h5 h6 <;> omega⟩
    cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h5 h6 h9
    · exact (S.z_sq (by omega) (by omega)).2 (Pic.free_sq h9.2.2.2 (by omega) (by omega))
    · exact (S.z_sq (by omega) (by omega)).2 (Pic.free_sq h9.2.2.2 (by omega) (by omega))

theorem on_line_iff (S : Site H g r0 zs E h w) (hw : Lies g E x y) (he : lineOk g E x y e) {q : Square} :
    onLine (Wd H g r0 zs) (corner h x y) (e.1, e.2.dir) q ↔ e.2.Holds (Wd H g r0 zs) g h (start h x y e) q := by
  have hh := (S.wide true).h0
  have hl := S.len
  constructor
  · rintro ⟨n, h1, h2⟩
    have h3 := h2 n le_rfl
    rw [← h1] at h3
    have h2 : ∀ m ≤ n, (Wd H g r0 zs).Z (pos (corner h x y) e.1 + m • vec e.2.dir) := h2
    simp only [line_sq] at h2
    rw [line_sq] at h1
    obtain ⟨i, l⟩ := e
    obtain ⟨h5, -, -, h4⟩ := he
    unfold Lies at hw
    cases l with
    | col z up =>
      subst h1
      simp only [LT.Holds, LT.Beyond, start] at h4 ⊢
      cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> refine ⟨⟨?_, ?_⟩, trivial⟩ <;> omega
    | row left c =>
      subst h1
      refine ⟨?_, h3⟩
      simp only [LT.Beyond, start] at h4 ⊢
      cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> refine ⟨?_, ?_⟩ <;> omega
    | blk left c p =>
      have h6 : ∀ m ≤ n, ((start h x y (i, LT.blk left c p)).1 + if left then -(m : ℤ) else m) ≠ p := by
        intro m hm h7
        have h8 := h2 m hm
        simp only at h8
        rw [h7] at h8
        simp only [start] at h8 h4
        have h9 := (S.z_sq (a := p) (b := y + i / 32) (by cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h4 <;> omega)
          (by omega)).1 h8
        rw [h4.1, h4.2.1] at h9
        omega
      subst h1
      simp only [LT.Holds, LT.Beyond, start] at h4 h6 ⊢
      cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h4 h6 ⊢
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        by_contra h7
        exact h6 (p - (x + i % 32)) (by omega) (by omega)
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        by_contra h7
        exact h6 (x + i % 32 - p) (by omega) (by omega)
  · intro hq
    have hz := holds_z S hw he hq
    obtain ⟨i, l⟩ := e
    obtain ⟨a, b⟩ := q
    have he' := he
    obtain ⟨h5, -, -, h4⟩ := he
    unfold Lies at hw
    cases l with
    | col z up =>
      obtain ⟨⟨h6, h7⟩, -⟩ := hq
      simp only [start] at h4 h6 h7
      refine ⟨(if up then b - ((y + i / 32 : ℕ) + h) else (y + i / 32 : ℕ) + h - b).toNat, ?_, fun m _ => ?_⟩
      · change _ = pos (corner h x y) (i, LT.col z up).1 + _ • vec (i, LT.col z up).2.dir
        rw [line_sq]
        simp only [start, Prod.mk.injEq]
        cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at h7 ⊢ <;> refine ⟨?_, ?_⟩ <;> omega
      · change (Wd H g r0 zs).Z (pos (corner h x y) (i, LT.col z up).1 + _ • vec (i, LT.col z up).2.dir)
        rw [line_sq]
        simp only [start, h4]
        exact S.z_col z _
    | row left c =>
      obtain ⟨⟨h6, h7⟩, -⟩ := hq
      simp only [start] at h4 h6 h7
      refine ⟨(if left then (x + i % 32 : ℕ) - a else a - (x + i % 32 : ℕ)).toNat, ?_, fun m hm => ?_⟩
      · change _ = pos (corner h x y) (i, LT.row left c).1 + _ • vec (i, LT.row left c).2.dir
        rw [line_sq]
        simp only [start, Prod.mk.injEq]
        cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h7 ⊢ <;> refine ⟨?_, ?_⟩ <;> omega
      · change (Wd H g r0 zs).Z (pos (corner h x y) (i, LT.row left c).1 + _ • vec (i, LT.row left c).2.dir)
        rw [line_sq]
        simp only [start]
        rw [h6] at hz
        obtain ⟨h8, h9⟩ := h4
        cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h7 h9 hm ⊢
        · by_cases h10 : x + i % 32 + m < g.m
          · have := (S.z_sq (a := x + i % 32 + m) (b := y + i / 32) h10 (by omega)).2
              (by rw [h8]; exact Pic.free_sq h9 (by omega) (by omega))
            convert this using 2; push_cast; ring
          · rw [h8]
            exact S.row_mono (left := false) (by omega) (by omega) (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) hz
        · by_cases h10 : m ≤ x + i % 32
          · have := (S.z_sq (a := x + i % 32 - m) (b := y + i / 32) (by omega) (by omega)).2
              (by rw [h8]; exact Pic.free_sq h9 (by omega) (by omega))
            convert this using 2; omega
          · rw [h8]
            exact S.row_mono (left := true) (by omega) (by omega) (by simp only [↓reduceIte]; omega) hz
    | blk left c p =>
      obtain ⟨⟨h6, h7⟩, h8⟩ := hq
      simp only [start] at h4 h6 h7 h8
      refine ⟨(if left then (x + i % 32 : ℕ) - a else a - (x + i % 32 : ℕ)).toNat, ?_, fun m hm => ?_⟩
      · change _ = pos (corner h x y) (i, LT.blk left c p).1 + _ • vec (i, LT.blk left c p).2.dir
        rw [line_sq]
        simp only [start, Prod.mk.injEq]
        cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h7 ⊢ <;> refine ⟨?_, ?_⟩ <;> omega
      · change (Wd H g r0 zs).Z (pos (corner h x y) (i, LT.blk left c p).1 + _ • vec (i, LT.blk left c p).2.dir)
        refine holds_z S hw he' ?_
        rw [line_sq]
        simp only [LT.Holds, LT.Beyond, start]
        cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h7 h8 hm ⊢ <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

/-- How a typed line ends. -/
theorem line_ends (S : Site H g r0 zs E h w) (hw : Lies g E x y) (he : lineOk g E x y e) :
    Ends (Wd H g r0 zs) (corner h x y) (e.1, e.2.dir) := by
  have hh := (S.wide true).h0
  have hl := S.len
  unfold Ends
  simp only [line_sq]
  obtain ⟨i, l⟩ := e
  obtain ⟨h5, -, -, h4⟩ := he
  unfold Lies at hw
  cases l with
  | col z up =>
    left; intro m
    simp only [start] at h4 ⊢
    rw [h4]; exact S.z_col z _
  | row left c =>
    simp only [start] at h4 ⊢
    obtain ⟨h8, h9⟩ := h4
    have near : ∀ m : ℕ, (if left then m ≤ x + i % 32 else x + i % 32 + m < g.m) → (Wd H g r0 zs).Z
        (((x + i % 32 : ℕ) : ℤ) + if left then -(m : ℤ) else m, ((y + i / 32 : ℕ) : ℤ) + h) := by
      intro m hm
      cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h9 hm ⊢
      · have := (S.z_sq (a := x + i % 32 + m) (b := y + i / 32) hm (by omega)).2
          (by rw [h8]; exact Pic.free_sq h9 (by omega) (by omega))
        convert this using 2; push_cast; ring
      · have := (S.z_sq (a := x + i % 32 - m) (b := y + i / 32) (by omega) (by omega)).2
          (by rw [h8]; exact Pic.free_sq h9 (by omega) (by omega))
        convert this using 2; omega
    by_cases hz : ∃ z ∈ zs, z.2 = ((y + i / 32 : ℕ) : ℤ) + h ∧ z.1 = left
    · obtain ⟨z, hz, h1, h2⟩ := hz
      right
      have h3 := S.zcol_far hz
      have hwp := S.w_pos
      have hmw := (S.wide true).mw
      have hp := S.pawn z hz
      rw [h2] at h3
      have e1 : ((x + i % 32 : ℕ) : ℤ) + (if left then
          -(((if left then ((x + i % 32 : ℕ) : ℤ) - zcol g r0 z else zcol g r0 z - (x + i % 32 : ℕ)).toNat : ℕ) : ℤ)
          else ((if left then ((x + i % 32 : ℕ) : ℤ) - zcol g r0 z else zcol g r0 z - (x + i % 32 : ℕ)).toNat : ℕ)) =
          zcol g r0 z := by
        cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> omega
      refine ⟨(if left then ((x + i % 32 : ℕ) : ℤ) - zcol g r0 z else zcol g r0 z - (x + i % 32 : ℕ)).toNat,
        fun m hm => ?_, fun m hm h6 => ?_, .pawn, ?_⟩
      · by_cases h10 : if left then m ≤ x + i % 32 else x + i % 32 + m < g.m
        · exact near m h10
        · refine S.row_free (left := left) (by omega) (by omega) ?_ ?_
          · cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h10 ⊢ <;> omega
          · intro z' _ h11 h12
            have : z' = z := Prod.ext (h12.trans h2.symm) (h11.trans h1.symm)
            subst this
            cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm h3 ⊢ <;> omega
      · exfalso
        refine h6.2 (Or.inr ⟨z, hz, h1.symm, ?_⟩)
        rw [h2]
        cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm h3 ⊢ <;> omega
      · rw [e1, ← h1]; exact hp
    · left
      intro m
      by_cases h10 : if left then m ≤ x + i % 32 else x + i % 32 + m < g.m
      · exact near m h10
      · refine S.row_free (left := left) (by omega) (by omega) ?_ ?_
        · cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h10 ⊢ <;> omega
        · intro z' h13 h11 h12
          exact absurd ⟨z', h13, h11, h12⟩ hz
  | blk left c p =>
    right
    simp only [start] at h4 ⊢
    obtain ⟨h8, h9, h10⟩ := h4
    have h11 : p < g.m := by cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h10 <;> omega
    refine ⟨if left then x + i % 32 - p else p - (x + i % 32), fun m hm => ?_, fun m hm h6 => ?_, .pawn, ?_⟩
    · cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h10 hm ⊢
      · have := (S.z_sq (a := x + i % 32 + m) (b := y + i / 32) (by omega) (by omega)).2
          (by rw [h8]; exact Pic.free_sq h10.2.2.2 (by omega) (by omega))
        convert this using 2; push_cast; ring
      · have := (S.z_sq (a := x + i % 32 - m) (b := y + i / 32) (by omega) (by omega)).2
          (by rw [h8]; exact Pic.free_sq h10.2.2.2 (by omega) (by omega))
        convert this using 2; omega
    · have e1 : ∀ m : ℕ, (Wd H g r0 zs).β = H := fun _ => rfl
      cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h10 hm h6 ⊢
      · have h12 : m ≠ p - (x + i % 32) := by
          rintro rfl
          have := (S.z_sq (a := p) (b := y + i / 32) (by omega) (by omega)).1 (by convert h6 using 2; omega)
          rw [h8, h9] at this; omega
        have h13 : m ≠ p - (x + i % 32) + 1 := by
          rintro rfl
          have := (S.z_sq (a := p + 1) (b := y + i / 32) (by omega) (by omega)).1 (by convert h6 using 2; push_cast; omega)
          rw [h8] at this; exact h10.2.2.1 this
        refine ⟨p - (x + i % 32) + 1, by omega, by omega, fun h14 => ?_⟩
        have := (S.sq (a := p + 1) (b := y + i / 32) (by omega) (by omega)).1 (by rw [← h14]; congr 2; omega)
        rw [h8] at this; exact h10.2.2.1 this
      · have h12 : m ≠ x + i % 32 - p := by
          rintro rfl
          have := (S.z_sq (a := p) (b := y + i / 32) (by omega) (by omega)).1 (by convert h6 using 2; omega)
          rw [h8, h9] at this; omega
        have h13 : m ≠ x + i % 32 - p + 1 := by
          rintro rfl
          have := (S.z_sq (a := p - 1) (b := y + i / 32) (by omega) (by omega)).1 (by convert h6 using 2; push_cast; omega)
          rw [h8] at this; exact h10.2.2.1 this
        refine ⟨x + i % 32 - p + 1, by omega, by omega, fun h14 => ?_⟩
        have := (S.sq (a := p - 1) (b := y + i / 32) (by omega) (by omega)).1 (by rw [← h14]; congr 2; omega)
        rw [h8] at this; exact h10.2.2.1 this
    · have h13 := S.fits p (y + i / 32) h11 (by omega)
      rw [h8, h9] at h13
      rw [show some (true, Kind.pawn) = dec 9 from rfl, ← h13]
      change H _ = _
      rw [← h8]
      congr 2
      cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h10 ⊢ <;> omega

end InfiniteChess
