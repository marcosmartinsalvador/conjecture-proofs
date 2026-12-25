import conjectures.infinite_chess_undecidable.Place

/-!
# Where a queen can be, and where she can go

`true` is the first queen: she rests far up on the column `t` and works on rows that go to the left.
`false` is the second: she rests far down on the column `s` and works on rows that go to the right.
A place is named without its numbers (`QK`), and `poss` lists the names of all places she can reach on a given line.
-/

namespace InfiniteChess

/-- The two columns, the width of the picture, the square of White's king. -/
structure Geo where
  s : ℕ
  t : ℕ
  m : ℕ
  c : Square

def Geo.col (g : Geo) (x : Bool) : ℕ := if x then g.t else g.s

def sg (x : Bool) : ℤ := if x then 1 else -1

/-- Types of open lines: up or down on a column, to the left or right on a row; `blk`: a row that ends inside the picture, at a pawn in column `p`. -/
inductive LT
  | col (x up : Bool)
  | row (left : Bool) (c : ℕ)
  | blk (left : Bool) (c p : ℕ)
  deriving DecidableEq

/-- Names of places. `l1 c`: from home on the row `c`; `dn c`: then across her column; `l2 c c'`: then on the row `c'`;
`sh c c'`: then home, but moved. `ap l n`: somewhere far out on `l`. -/
inductive QK
  | dead
  | loc (x y : ℕ)
  | home
  | l1 (c : ℕ)
  | dn (c : ℕ)
  | l2 (c c' : ℕ)
  | sh (c c' : ℕ)
  | ap (l : LT) (n : ℕ)
  deriving DecidableEq

/-- The square of the line at distance `d`. -/
def LT.pt (g : Geo) (h : ℤ) : LT → ℤ → Square
  | .col x up, d => ((g.col x : ℤ), if up then d else -d)
  | .row left c, d => (if left then -d else d, c + h)
  | .blk _ _ _, _ => (0, 0)

/-- The line of a place far away. -/
def QK.line (x : Bool) : QK → Option LT
  | .dead => none
  | .loc _ _ => none
  | .home => some (.col x x)
  | .l1 c => some (.row x c)
  | .dn _ => some (.col x !x)
  | .l2 _ c' => some (.row x c')
  | .sh _ _ => some (.col x x)
  | .ap l _ => some l

/-- How far the distance may be from the distance at home, in units of `w`. -/
def QK.lvl : QK → ℕ
  | .ap _ n => n
  | _ => 6

/-- The distance on the line, if the queen's distance at home is `r`. -/
def QK.dist (g : Geo) (h : ℤ) (x : Bool) (r : ℤ) : QK → ℤ
  | .l1 c => r - sg x * (c + h) - sg x * g.col x
  | .dn c => r - 2 * sg x * (c + h)
  | .l2 c c' => r + sg x * (c' - 2 * c - h) - sg x * g.col x
  | .sh c c' => r + 2 * sg x * (c' - c)
  | _ => r

/-- The square `p` belongs to the name, for the queen `x` with distance `r` at home. -/
def QK.At (g : Geo) (h w : ℤ) (x : Bool) (r : ℤ) (k : QK) (p : Option Square) : Prop :=
  match k with
  | .dead => p = none
  | .loc a b => p = some ((a : ℤ), (b : ℤ) + h)
  | .ap l n => ∃ d, |d - r| ≤ n * w ∧ (∀ b c p, l ≠ .blk b c p) ∧ p = some (l.pt g h d)
  | k => ∃ l, k.line x = some l ∧ p = some (l.pt g h (k.dist g h x r))

/-- The numbers are in order: `w` is large, and the queens are much farther away. -/
structure Wide (g : Geo) (h w r : ℤ) : Prop where
  st : g.s < g.t
  tm : g.t < g.m
  mw : (g.m : ℤ) ≤ w
  h0 : 0 ≤ h
  hw : h ≤ w
  far : 100 * w ≤ r

/-- The rows named in `k` are rows near the tower. -/
def QK.Near (h w : ℤ) : QK → Prop
  | .l1 c | .dn c => (c : ℤ) + h ≤ w
  | .l2 c c' | .sh c c' => (c : ℤ) + h ≤ w ∧ (c' : ℤ) + h ≤ w
  | .ap (.row _ c) n => (c : ℤ) + h ≤ w ∧ n ≤ 40
  | .ap _ n => n ≤ 40
  | _ => True

variable {g : Geo} {h w r : ℤ} {x : Bool}

theorem Geo.col_nonneg (g : Geo) (x : Bool) : 0 ≤ (g.col x : ℤ) := by positivity

theorem Wide.col_lt (H : Wide g h w r) (x : Bool) : (g.col x : ℤ) < w := by
  have := H.st; have := H.tm; have := H.mw
  cases x <;> simp only [Geo.col, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Every place far away is a square of its line at a large distance. -/
theorem QK.At.far (H : Wide g h w r) {k : QK} (hn : k.Near h w) {p : Square} (hp : k.At g h w x r (some p)) {l : LT}
    (hl : k.line x = some l) : ∃ d, |d - r| ≤ k.lvl * w ∧ p = l.pt g h d ∧ (∀ b c p, l ≠ .blk b c p) ∧
      ((∀ l n, k ≠ .ap l n) → d = k.dist g h x r) := by
  have h1 := H.col_lt x
  have h2 := g.col_nonneg x
  have h3 := H.h0
  have h4 := H.hw
  cases k with
  | dead => simp [QK.line] at hl
  | loc => simp [QK.line] at hl
  | ap l' n =>
    obtain ⟨d, e1, e2, e3⟩ := hp
    simp only [QK.line, Option.some.injEq] at hl
    subst hl
    exact ⟨d, e1, Option.some.inj e3, e2, fun h => absurd rfl (h _ _)⟩
  | _ =>
    obtain ⟨l', e1, e2⟩ := hp
    rw [hl] at e1
    obtain rfl := Option.some.inj e1
    refine ⟨_, ?_, Option.some.inj e2, ?_, fun _ => rfl⟩
    · simp only [QK.Near] at hn
      unfold QK.dist QK.lvl
      cases x <;> dsimp only [sg] <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> rw [abs_le] <;> push_cast <;> constructor <;> omega
    · simp only [QK.line, Option.some.injEq] at hl
      subst hl; simp

/-! ### One move of a queen between far places -/

/-- The direction in which the line leaves the window. -/
def LT.dir : LT → Dir
  | .col _ up => if up then (32, 0) else (0, 32)
  | .row left _ | .blk left _ _ => if left then (0, 1) else (1, 0)

/-- The square `q` lies on the line of type `l`, from the square `e` on. -/
def LT.Beyond (g : Geo) (h : ℤ) (l : LT) (e q : Square) : Prop :=
  match l with
  | .col x up => q.1 = g.col x ∧ if up then e.2 ≤ q.2 else q.2 ≤ e.2
  | .row left c | .blk left c _ => q.2 = c + h ∧ if left then q.1 ≤ e.1 else e.1 ≤ q.1

/-- What is always true of a queen's way. -/
def Aims (p q : Square) : Prop :=
  q.1 = p.1 ∨ q.2 = p.2 ∨ q.1 - p.1 = q.2 - p.2 ∨ q.1 - p.1 = -(q.2 - p.2)

theorem QM.aims {W : World} {o p q : Square} (hq : QM W o p q) : Aims p q := by
  obtain ⟨d, hd, n, hn, rfl, -⟩ := hq
  simp only [straight, diagonal, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd
  unfold Aims
  rcases hd with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;> simp

/-- Lines for which the names are worked out. -/
def LT.Fine : LT → LT → Prop
  | .col y _, .col y' _ => y ≠ y'
  | .row _ c, .row _ c' | .row _ c, .blk _ c' _ => c ≠ c'
  | .blk _ _ _, _ => False
  | _, _ => True

instance (l l' : LT) : Decidable (l.Fine l') := by
  cases l <;> cases l' <;> unfold LT.Fine <;> infer_instance

/-- The far places on the line `l'` that can be reached from the place `k`. -/
def possF (x : Bool) (k : QK) : LT → List QK
  | .blk _ _ _ => []
  | .row left c => match k with
    | .home => if left = x then [.l1 c] else [.ap (.row left c) 8]
    | .dn c0 => if left = x then [.l2 c0 c] else [.ap (.row left c) 8]
    | _ => match k.line x with
      | some (.row left' _) => if left = left' then [.ap (.row left c) (k.lvl + 2)] else []
      | _ => [.ap (.row left c) (k.lvl + 2)]
  | .col y u => match k with
    | .l1 c0 => if y = x then (if u = x then [.home] else [.dn c0]) else [.ap (.col y u) 8]
    | .l2 c0 c1 => if y = x then (if u = x then [.sh c0 c1] else [.dn c0]) else [.ap (.col y u) 8]
    | _ => match k.line x with
      | some (.col _ u') => if u = u' then [.ap (.col y u) (k.lvl + 2)] else []
      | _ => [.ap (.col y u) (k.lvl + 2)]

/-- The only square near the tower that a queen from the line `l` can reach on the line `l'`. -/
def LT.cross : LT → LT → Option (Bool × ℕ)
  | .col y _, .row _ c | .col y _, .blk _ c _ => some (y, c)
  | .row _ c, .col y _ => some (y, c)
  | _, _ => none

theorem far_col_col (H : Wide g h w r) {d : ℤ} (hd : 50 * w ≤ d) {y y' u u' : Bool} {q e : Square}
    (hy : y ≠ y') (h0 : 0 ≤ e.2) (he : e.2 ≤ w) (hq : (LT.col y' u').Beyond g h e q)
    (ha : Aims ((LT.col y u).pt g h d) q) : u' = u ∧ ∃ d', |d' - d| ≤ w ∧ q = (LT.col y' u).pt g h d' := by
  have h1 := H.col_lt y; have h2 := g.col_nonneg y; have h3 := H.col_lt y'; have h4 := g.col_nonneg y'
  have h5 : (g.col y : ℤ) ≠ g.col y' := by
    have := H.st
    cases y <;> cases y' <;> simp only [Geo.col, Bool.false_eq_true, ↓reduceIte] <;> first | omega | simp at hy
  obtain ⟨q1, q2⟩ := q
  obtain ⟨e1, e2⟩ := e
  simp only [LT.Beyond, LT.pt, Aims] at *
  obtain ⟨rfl, hq⟩ := hq
  cases u <;> cases u' <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and, Bool.true_eq_false,
    false_and] at *
  · exact ⟨-q2, by rw [abs_le]; constructor <;> omega, by omega⟩
  · omega
  · omega
  · exact ⟨q2, by rw [abs_le]; constructor <;> omega, rfl⟩

theorem far_col_row (H : Wide g h w r) {d : ℤ} (hd : 50 * w ≤ d) {y u left : Bool} {c : ℕ} (hc : (c : ℤ) + h ≤ w)
    {q e : Square} (h0 : 0 ≤ e.1) (he : e.1 ≤ w) (hq : (LT.row left c).Beyond g h e q)
    (ha : Aims ((LT.col y u).pt g h d) q) : q = ((g.col y : ℤ), c + h) ∨
      q = (LT.row left c).pt g h (d - sg u * (c + h) - sg left * g.col y) := by
  have h1 := H.col_lt y; have h2 := g.col_nonneg y; have h3 := H.h0
  obtain ⟨q1, q2⟩ := q
  obtain ⟨e1, e2⟩ := e
  simp only [LT.Beyond, LT.pt, Aims] at *
  obtain ⟨rfl, hq⟩ := hq
  cases u <;> cases left <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, sg] at * <;> omega

theorem far_row_col (H : Wide g h w r) {d : ℤ} (hd : 50 * w ≤ d) {y u left : Bool} {c : ℕ} (hc : (c : ℤ) + h ≤ w)
    {q e : Square} (h0 : 0 ≤ e.2) (he : e.2 ≤ w) (hq : (LT.col y u).Beyond g h e q)
    (ha : Aims ((LT.row left c).pt g h d) q) : q = ((g.col y : ℤ), c + h) ∨
      q = (LT.col y u).pt g h (d + sg u * (c + h) + sg left * g.col y) := by
  have h1 := H.col_lt y; have h2 := g.col_nonneg y; have h3 := H.h0
  obtain ⟨q1, q2⟩ := q
  obtain ⟨e1, e2⟩ := e
  simp only [LT.Beyond, LT.pt, Aims] at *
  obtain ⟨rfl, hq⟩ := hq
  cases u <;> cases left <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and, sg] at * <;> omega

theorem far_row_row (H : Wide g h w r) {d : ℤ} (hd : 50 * w ≤ d) {left left' : Bool} {c c' : ℕ} (hc : (c : ℤ) + h ≤ w)
    (hc' : (c' : ℤ) + h ≤ w) (hcc : c ≠ c') {q e : Square} (h0 : 0 ≤ e.1) (he : e.1 ≤ w)
    (hq : (LT.row left' c').Beyond g h e q)
    (ha : Aims ((LT.row left c).pt g h d) q) : left' = left ∧ ∃ d', |d' - d| ≤ w ∧ q = (LT.row left c').pt g h d' := by
  have h3 := H.h0
  obtain ⟨q1, q2⟩ := q
  obtain ⟨e1, e2⟩ := e
  simp only [LT.Beyond, LT.pt, Aims] at *
  obtain ⟨rfl, hq⟩ := hq
  cases left <;> cases left' <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true, Bool.true_eq_false,
    false_and, true_and] at *
  · exact ⟨q1, by rw [abs_le]; constructor <;> omega, by omega⟩
  · omega
  · omega
  · exact ⟨-q1, by rw [abs_le]; constructor <;> omega, by omega⟩

/-- A place far away, given by its distance. -/
theorem QK.At.of_dist {l : LT} {n : ℕ} {d : ℤ} (h1 : |d - r| ≤ n * w) (h2 : ∀ b c p, l ≠ .blk b c p) :
    (QK.ap l n).At g h w x r (some (l.pt g h d)) := ⟨d, h1, h2, rfl⟩

/-- **Where the queen can go.** From the far place `k` to the line `l'`: one of the places in the list, or the one
square where the two lines cross. -/
theorem possF_sound (H : Wide g h w r) {k : QK} (hn : k.Near h w) {p q e : Square} (hp : k.At g h w x r (some p))
    {l l' : LT} (hl : k.line x = some l) (hf : l.Fine l') (hc : ∀ b c p, l' = .row b c ∨ l' = .blk b c p → (c : ℤ) + h ≤ w)
    (h0 : 0 ≤ e.1 ∧ 0 ≤ e.2) (he : e.1 ≤ w ∧ e.2 ≤ w) (hb : l'.Beyond g h e q)
    (hin : ∀ b c p, l' = .blk b c p → 0 ≤ q.1 ∧ q.1 ≤ w) (ha : Aims p q) :
    (∃ k' ∈ possF x k l', k'.At g h w x r (some q)) ∨ ∃ y c, l.cross l' = some (y, c) ∧ q = ((g.col y : ℤ), c + h) := by
  obtain ⟨d, h1, rfl, h2, h2'⟩ := hp.far H hn hl
  have hlv : k.lvl ≤ 40 := by
    cases k <;> simp only [QK.lvl] <;> try omega
    rename_i l0 n
    cases l0 <;> simp only [QK.Near] at hn <;> omega
  have hw : 0 < w := by have := H.mw; have := H.tm; omega
  have hlw : (k.lvl : ℤ) * w ≤ 40 * w := by nlinarith
  have hd : 50 * w ≤ d := by have := H.far; rw [abs_le] at h1; omega
  have hadd : ((k.lvl + 2 : ℕ) : ℤ) * w = k.lvl * w + 2 * w := by push_cast; ring
  have ap : ∀ {l0 : LT} {d' : ℤ}, (∀ b c p, l0 ≠ .blk b c p) → |d' - d| ≤ 2 * w →
      (QK.ap l0 (k.lvl + 2)).At g h w x r (some (l0.pt g h d')) := by
    intro l0 d' h3 h4
    refine .of_dist ?_ h3
    rw [hadd, abs_le] at *
    omega
  have hcol := fun y => H.col_lt y
  have hcol' := fun y => g.col_nonneg y
  have hh := H.h0
  cases l with
  | blk b c p => exact absurd rfl (h2 b c p)
  | col y u =>
    cases l' with
    | col y' u' =>
      obtain ⟨rfl, d', h3, rfl⟩ := far_col_col H hd hf h0.2 he.2 hb ha
      left
      refine ⟨_, ?_, ap (by simp) (h3.trans (by omega))⟩
      cases k <;> simp only [QK.line, Option.some.injEq, reduceCtorEq, LT.col.injEq] at hl <;>
        first
        | (obtain ⟨rfl, rfl⟩ := hl; simp [possF, QK.line]; done)
        | (subst hl; simp [possF, QK.line])
    | row left c =>
      have hcw := hc left c 0 (Or.inl rfl)
      rcases far_col_row H hd hcw h0.1 he.1 hb ha with h3 | h3
      · exact Or.inr ⟨y, c, rfl, h3⟩
      left
      have h4 : |d - sg u * (c + h) - sg left * g.col y - d| ≤ 2 * w := by
        have := hcol y; have := hcol' y
        rw [abs_le]
        cases u <;> cases left <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> omega
      have h5 := ap (l0 := .row left c) (by simp) h4
      rw [← h3] at h5
      cases k <;> simp only [QK.line, Option.some.injEq, reduceCtorEq, LT.col.injEq] at hl
      · -- home
        obtain ⟨rfl, rfl⟩ := hl
        by_cases hx : left = x
        · subst hx
          refine ⟨.l1 c, by simp [possF], _, rfl, ?_⟩
          rw [h3, h2' (by simp)]
          simp only [QK.dist]
        · exact ⟨_, by simp [possF, hx, QK.lvl], h5⟩
      · rename_i c0
        obtain ⟨rfl, rfl⟩ := hl
        by_cases hx : left = x
        · subst hx
          refine ⟨.l2 c0 c, by simp [possF], _, rfl, ?_⟩
          rw [h3, h2' (by simp)]
          simp only [QK.dist]
          congr 2
          cases left <;> simp only [sg, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;> ring
        · exact ⟨_, by simp [possF, hx, QK.lvl], h5⟩
      · exact ⟨_, by simp [possF, QK.line], h5⟩
      · exact ⟨_, by simp [possF, QK.line, hl], h5⟩
    | blk left c p0 =>
      have hcw := hc left c p0 (Or.inr rfl)
      have hb' : (LT.row left c).Beyond g h e q := hb
      rcases far_col_row H hd hcw h0.1 he.1 hb' ha with h3 | h3
      · exact Or.inr ⟨y, c, rfl, h3⟩
      exfalso
      have := hcol y; have := hcol' y
      have h4 := hin left c p0 rfl
      rw [h3] at h4
      simp only [LT.pt] at h4
      cases u <;> cases left <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] at h4 <;> omega
  | row left c =>
    have hcw : (c : ℤ) + h ≤ w := by
      cases k <;> simp only [QK.line, Option.some.injEq, reduceCtorEq, LT.row.injEq] at hl <;>
        simp only [QK.Near] at hn
      · omega
      · omega
      · subst hl; simp only at hn; omega
    cases l' with
    | col y u =>
      rcases far_row_col H hd hcw h0.2 he.2 hb ha with h3 | h3
      · exact Or.inr ⟨y, c, rfl, h3⟩
      left
      have h4 : |d + sg u * (c + h) + sg left * g.col y - d| ≤ 2 * w := by
        have := hcol y; have := hcol' y
        rw [abs_le]
        cases u <;> cases left <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> omega
      have h5 := ap (l0 := .col y u) (by simp) h4
      rw [← h3] at h5
      cases k <;> simp only [QK.line, Option.some.injEq, reduceCtorEq, LT.row.injEq] at hl
      · -- l1
        rename_i c0
        obtain ⟨rfl, rfl⟩ := hl
        by_cases hx : y = x
        · subst hx
          by_cases hu : u = y
          · subst hu
            refine ⟨.home, by simp [possF], _, rfl, ?_⟩
            rw [h3, h2' (by simp)]
            simp only [QK.dist]
            congr 2; ring
          · obtain rfl : u = !y := by cases u <;> cases y <;> simp_all
            refine ⟨.dn c0, by simp [possF], _, rfl, ?_⟩
            rw [h3, h2' (by simp)]
            simp only [QK.dist]
            congr 2
            cases y <;> simp only [sg, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;> ring
        · exact ⟨_, by simp [possF, hx, QK.lvl], h5⟩
      · -- l2
        rename_i c0 c1
        obtain ⟨rfl, rfl⟩ := hl
        by_cases hx : y = x
        · subst hx
          by_cases hu : u = y
          · subst hu
            refine ⟨.sh c0 c1, by simp [possF], _, rfl, ?_⟩
            rw [h3, h2' (by simp)]
            simp only [QK.dist]
            congr 2; ring
          · obtain rfl : u = !y := by cases u <;> cases y <;> simp_all
            refine ⟨.dn c0, by simp [possF], _, rfl, ?_⟩
            rw [h3, h2' (by simp)]
            simp only [QK.dist]
            congr 2
            cases y <;> simp only [sg, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] <;> ring
        · exact ⟨_, by simp [possF, hx, QK.lvl], h5⟩
      · exact ⟨_, by simp [possF, QK.line, hl], h5⟩
    | row left' c' =>
      obtain ⟨rfl, d', h3, rfl⟩ := far_row_row H hd hcw (hc _ _ 0 (Or.inl rfl)) hf h0.1 he.1 hb ha
      left
      refine ⟨_, ?_, ap (by simp) (h3.trans (by omega))⟩
      cases k <;> simp only [QK.line, Option.some.injEq, reduceCtorEq, LT.row.injEq] at hl <;>
        first
        | (obtain ⟨rfl, rfl⟩ := hl; simp [possF, QK.line]; done)
        | (subst hl; simp [possF, QK.line])
    | blk left' c' p0 =>
      exfalso
      have hb' : (LT.row left' c').Beyond g h e q := hb
      obtain ⟨rfl, d', h3, rfl⟩ := far_row_row H hd hcw (hc _ _ _ (Or.inr rfl)) hf h0.1 he.1 hb' ha
      have h4 := hin left' c' p0 rfl
      simp only [LT.pt] at h4
      rw [abs_le] at h3
      cases left' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h4 <;> omega

end InfiniteChess
