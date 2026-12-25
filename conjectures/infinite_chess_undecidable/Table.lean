import conjectures.infinite_chess_undecidable.Goal
import conjectures.infinite_chess_undecidable.TowerGame

/-!
# Tables of positions

The tower is cut into units (one slab each, and the place where the two towers meet). For each kind of unit there is
a table of positions, each with a label that says where the king is in the abstract game, or `broken` when White has
gone wrong and is about to be caught. `fit` checks one step from a position to the next one.
-/

namespace InfiniteChess
open Relation

/-! ### Lists with quick access -/

inductive Tr (α : Type)
  | lf
  | nd (a : α) (l r : Tr α)

namespace Tr
variable {α : Type}

def get : Tr α → ℕ → Option α
  | lf, _ => none
  | nd a l r, n => if n = 0 then some a else if n % 2 = 1 then l.get (n / 2) else r.get (n / 2 - 1)

def depth : Tr α → ℕ
  | lf => 0
  | nd _ l r => max l.depth r.depth + 1

theorem get_lt {t : Tr α} : ∀ {n : ℕ} {a : α}, t.get n = some a → n + 1 < 2 ^ t.depth := by
  induction t with
  | lf => intro n a h; simp [get] at h
  | nd b l r hl hr =>
    intro n a h
    have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have h3 : 1 ≤ 2 ^ max l.depth r.depth := Nat.one_le_two_pow
    unfold get at h
    simp only [depth, pow_succ]
    split_ifs at h with h4 h5
    · omega
    · have := hl h; omega
    · have := hr h; omega

end Tr

/-! ### Labels -/

/-- Where the king is, seen from a unit of the tower: `at up d p` is the port `p` before (`d = 0`) or after the slab. -/
inductive Lab
  | broken
  | meet
  | at (up : Bool) (d : ℕ) (p : Port)
  deriving DecidableEq

/-- The unit: the meeting place, or a slab of one of the two towers. -/
inductive UK
  | mid
  | slab (up : Bool) (k : Slab)
  deriving DecidableEq

def Lab.big (i : ℕ) (v : Cnt) : Lab → Option Big
  | .broken => none
  | .meet => some (.meet v)
  | .at up d p => some (.tow up ⟨i + d, p, v⟩)

def Eff : Option Slab → Cnt → Cnt → Prop
  | none, v, v' => v' = v
  | some k, v, v' => eff k v v'

/-- The steps of the abstract game that belong to a unit. -/
def UK.edges : UK → List (Lab × Option Slab × Lab)
  | .mid => [(.meet, none, .at true 0 .s), (.meet, none, .at false 0 .s), (.at true 0 .r, none, .meet),
      (.at false 0 .r, none, .meet)]
  | .slab up k =>
    (if k ∈ [Slab.xm, .yp, .xz, .xp, .ym, .yz] then [(.at up 0 .s, some k, .at up 1 .s)] else []) ++
    ((if k ∈ [Slab.loopS, .loopE, .blockS, .blockE] then [(.at up 0 .s, none, .at up 1 .s)] else []) ++
    ((if k = .loopS then [(.at up 1 .a, none, .at up 1 .s)] else if k = .loopE then [(.at up 0 .s, none, .at up 0 .a)]
      else [(.at up 1 .a, none, .at up 0 .a)]) ++
    ((if k = .blockS then [(.at up 0 .s, none, .at up 1 .b)] else if k = .blockE then [(.at up 0 .b, none, .at up 1 .s)]
      else [(.at up 0 .b, none, .at up 1 .b)]) ++
    (if k = .last then [(.at up 0 .s, none, .at up 0 .r)] else [(.at up 1 .r, none, .at up 0 .r)]))))

/-- The unit `u` is number `i` in the tower. -/
def UK.In (tw : Bool → List Slab) (i : ℕ) : UK → Prop
  | .mid => i = 0
  | .slab up k => (tw up)[i]? = some k

theorem edges_sound {tw : Bool → List Slab} {i : ℕ} {u : UK} (hu : u.In tw i) {a b : Lab} {ef : Option Slab}
    (h : (a, ef, b) ∈ u.edges) {v v' : Cnt} (hv : Eff ef v v') :
    ∃ x y, a.big i v = some x ∧ b.big i v' = some y ∧ BigStep tw x y := by
  cases u with
  | mid =>
    obtain rfl : i = 0 := hu
    simp only [UK.edges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases hv <;>
      refine ⟨_, _, rfl, rfl, ?_⟩
    · exact .enter true _
    · exact .enter false _
    · exact .leave true _
    · exact .leave false _
  | slab up k =>
    have hu : (tw up)[i]? = some k := hu
    simp only [UK.edges, List.mem_append] at h
    rcases h with h | h | h | h | h
    · split_ifs at h with h1
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, .go up _ _ (.strip i k v v' hu hv)⟩
      · simp at h
    · split_ifs at h with h1
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨_, _, rfl, rfl, .go up _ _ (.strip i k v v' hu ?_)⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl <;> exact hv
      · simp at h
    · split_ifs at h with h1 h2 <;> simp only [List.mem_singleton, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
        cases hv <;> refine ⟨_, _, rfl, rfl, .go up _ _ ?_⟩
      · subst h1; exact .again i _ hu
      · subst h2; exact .back i _ hu
      · exact .up i k _ hu h1 h2
    · split_ifs at h with h1 h2 <;> simp only [List.mem_singleton, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
        cases hv <;> refine ⟨_, _, rfl, rfl, .go up _ _ ?_⟩
      · subst h1; exact .skip i _ hu
      · subst h2; exact .join i _ hu
      · exact .past i k _ hu h1 h2
    · split_ifs at h with h1 <;> simp only [List.mem_singleton, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
        cases hv <;> refine ⟨_, _, rfl, rfl, .go up _ _ ?_⟩
      · subst h1; exact .turn i _ hu
      · exact .home i k _ hu h1

/-- Every step of the abstract game belongs to a unit. -/
theorem edges_complete {tw : Bool → List Slab} {x y : Big} (h : BigStep tw x y) :
    ∃ u i a b ef v v', UK.In tw i u ∧ (a, ef, b) ∈ u.edges ∧ Eff ef v v' ∧ a.big i v = some x ∧ b.big i v' = some y := by
  cases h with
  | enter up v => exact ⟨.mid, 0, .meet, .at up 0 .s, none, v, v, rfl, by cases up <;> simp [UK.edges], rfl, rfl, rfl⟩
  | leave up v => exact ⟨.mid, 0, .at up 0 .r, .meet, none, v, v, rfl, by cases up <;> simp [UK.edges], rfl, rfl, rfl⟩
  | go up m m' h =>
    cases h with
    | strip i k v v' h1 h2 =>
      by_cases h3 : k ∈ [Slab.xm, .yp, .xz, .xp, .ym, .yz]
      · exact ⟨.slab up k, i, .at up 0 .s, .at up 1 .s, some k, v, v', h1, by simp only [UK.edges]; rw [ite_eq_left h3]; simp,
          h2, rfl, rfl⟩
      · by_cases h4 : k ∈ [Slab.loopS, .loopE, .blockS, .blockE]
        · refine ⟨.slab up k, i, .at up 0 .s, .at up 1 .s, none, v, v', h1, by simp only [UK.edges]; rw [ite_eq_left h4]; simp,
            ?_, rfl, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
          rcases h4 with rfl | rfl | rfl | rfl <;> exact h2
        · exfalso
          cases k <;> simp [eff] at h2 h3 h4
    | up i k v h1 h2 h3 =>
      exact ⟨.slab up k, i, .at up 1 .a, .at up 0 .a, none, v, v, h1, by simp [UK.edges, h2, h3], rfl, rfl, rfl⟩
    | again i v h1 => exact ⟨.slab up .loopS, i, .at up 1 .a, .at up 1 .s, none, v, v, h1, by simp [UK.edges], rfl, rfl, rfl⟩
    | back i v h1 => exact ⟨.slab up .loopE, i, .at up 0 .s, .at up 0 .a, none, v, v, h1, by simp [UK.edges], rfl, rfl, rfl⟩
    | past i k v h1 h2 h3 =>
      exact ⟨.slab up k, i, .at up 0 .b, .at up 1 .b, none, v, v, h1, by simp [UK.edges, h2, h3], rfl, rfl, rfl⟩
    | skip i v h1 => exact ⟨.slab up .blockS, i, .at up 0 .s, .at up 1 .b, none, v, v, h1, by simp [UK.edges], rfl, rfl, rfl⟩
    | join i v h1 => exact ⟨.slab up .blockE, i, .at up 0 .b, .at up 1 .s, none, v, v, h1, by simp [UK.edges], rfl, rfl, rfl⟩
    | home i k v h1 h2 =>
      exact ⟨.slab up k, i, .at up 1 .r, .at up 0 .r, none, v, v, h1, by simp [UK.edges, h2], rfl, rfl, rfl⟩
    | turn i v h1 => exact ⟨.slab up .last, i, .at up 0 .s, .at up 0 .r, none, v, v, h1, by simp [UK.edges], rfl, rfl, rfl⟩

/-- From a position with this label White cannot bring the king to the last slab. -/
def Lost (tw : Bool → List Slab) (x : Option Big) : Prop :=
  ∀ y, x = some y → ¬ ∃ z, Mate tw z ∧ ReflTransGen (BigStep tw) y z

/-- One step between two positions is right for the labels, if it changes the counters by `ef`. -/
def Lab.go (u : UK) (ef : Option Slab) (a b : Lab) : Bool :=
  b = .broken ∨ (ef = none ∧ a = b) ∨ (a, ef, b) ∈ u.edges

theorem Lab.go_sound {tw : Bool → List Slab} {i : ℕ} {u : UK} (hu : u.In tw i) {a b : Lab} {ef : Option Slab}
    (h : Lab.go u ef a b = true) {v v' : Cnt} (hv : Eff ef v v') (ha : Lost tw (a.big i v)) : Lost tw (b.big i v') := by
  unfold Lab.go at h
  rw [decide_eq_true_eq] at h
  rcases h with rfl | ⟨rfl, rfl⟩ | h
  · intro y hy; simp [Lab.big] at hy
  · cases hv; exact ha
  · obtain ⟨x, y, h1, h2, h3⟩ := edges_sound hu h hv
    rw [h2]
    rintro y' hy
    obtain rfl := Option.some.inj hy
    rintro ⟨z, h4, h5⟩
    exact ha x h1 ⟨z, h4, .head h3 h5⟩

/-! ### Positions and steps between them -/

/-- A position of a unit: king, changes, places of the queens, label. -/
structure Pos where
  k : ℕ × ℕ
  l : Dif
  X : QK
  Y : QK
  lab : Lab
  deriving DecidableEq

/-- The distances of the queens at home, for the counters `v`. -/
def dist (r0 : Bool → ℤ) (D : ℕ) (v : Cnt) (z : Bool) : ℤ := r0 z + 2 * D * (if z then v.1 else v.2 : ℕ)

/-- The place `q` may be named `q'`. -/
def QK.wk (g : Geo) (E : Pic) (z : Bool) (q q' : QK) : Bool :=
  decide (q = q') || match q' with
    | .ap (.col a up) n => decide (placeOk g E 0 0 (0, 0) q ∧ q.line z = some (.col a up) ∧ q.lvl ≤ n)
    | .ap (.row left c) n => decide (placeOk g E 0 0 (0, 0) q ∧ q.line z = some (.row left c) ∧ q.lvl ≤ n)
    | _ => false

variable {H : Board} {g : Geo} {r0 : Bool → ℤ} {zs : List (Bool × ℤ)} {E : Pic} {h w : ℤ}

theorem QK.wk_sound (S : Site H g r0 zs E h w) {z : Bool} {r : ℤ} (hr : r0 z ≤ r) {q q' : QK} {p : Option Square}
    (hw : QK.wk g E z q q' = true) (hp : Placed H g r0 zs h w z r q p) : Placed H g r0 zs h w z r q' p := by
  unfold QK.wk at hw
  rw [Bool.or_eq_true, decide_eq_true_eq] at hw
  rcases hw with rfl | hw
  · exact hp
  have key : ∀ l0 n, (∀ b c p, l0 ≠ .blk b c p) → placeOk g E 0 0 (0, 0) q → q.line z = some l0 → q.lvl ≤ n →
      Placed H g r0 zs h w z r (.ap l0 n) p := by
    intro l0 n h0 h1 h2 h3
    obtain ⟨s, rfl⟩ := hp.at_.some_of (by rintro rfl; simp [QK.line] at h2)
    obtain ⟨d, h4, h5, h6, -⟩ := hp.at_.far ((S.wide z).mono hr) (h1.near S.len) h2
    refine ⟨⟨d, h4.trans ?_, h6, by rw [h5]⟩, fun s' hs _ => hp.z s' hs ?_⟩
    · have := S.w_pos
      have h7 : (q.lvl : ℤ) ≤ n := by exact_mod_cast h3
      nlinarith
    · rintro a b rfl; simp [QK.line] at h2
  cases q' with
  | ap l0 n =>
    cases l0 with
    | col a up => obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hw; exact key _ n (by simp) h1 h2 h3
    | row left c => obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hw; exact key _ n (by simp) h1 h2 h3
    | blk _ _ _ => simp at hw
  | _ => simp at hw

/-- Home again, but at another distance. -/
theorem Placed.home_of_sh {z : Bool} {r r' : ℤ} {c c' : ℕ} {p : Option Square}
    (hp : Placed H g r0 zs h w z r (.sh c c') p) (hr : r' = r + 2 * sg z * ((c' : ℤ) - c)) :
    Placed H g r0 zs h w z r' .home p := by
  obtain ⟨⟨l, h1, h2⟩, h3⟩ := hp
  refine ⟨⟨l, h1, ?_⟩, fun s hs _ => h3 s hs (by simp)⟩
  rw [h2, hr]; rfl

/-- She stands on a row that is closed for all counters but zero. -/
def zeroRow (zr : List (Bool × ℕ)) (z : Bool) : QK → Bool
  | .l1 c => (z, c) ∈ zr
  | _ => false

/-- From a position with the label `lab` and the queens on `X`, `Y` a plan has come to `t`, with the queens on `X'`, `Y'`;
this is the position `p`. -/
def fit (g : Geo) (E : Pic) (D : ℕ) (zr : List (Bool × ℕ)) (u : UK) (lab : Lab) (X Y : QK) (t : Tgt) (X' Y' : QK) (p : Pos) :
    Bool :=
  (p.k = t.k ∧ p.l = t.l : Bool) &&
  (((QK.wk g E true X' p.X && QK.wk g E false Y' p.Y) &&
      (lab.go u none p.lab || ((zeroRow zr true X' && lab.go u (some .xz) p.lab) ||
        (zeroRow zr false Y' && lab.go u (some .yz) p.lab)))) ||
    (((p.X = .home : Bool) && (QK.wk g E false Y' p.Y && match X' with
        | .sh c c' => (X = .l2 c c' : Bool) &&
            (((c' = c + D : Bool) && lab.go u (some .xp) p.lab) || ((c = c' + D : Bool) && lab.go u (some .xm) p.lab))
        | _ => false)) ||
      ((p.Y = .home : Bool) && (QK.wk g E true X' p.X && match Y' with
        | .sh c c' => (Y = .l2 c c' : Bool) &&
            (((c = c' + D : Bool) && lab.go u (some .yp) p.lab) || ((c' = c + D : Bool) && lab.go u (some .ym) p.lab))
        | _ => false))))

/-- The board is a position `p` of the unit number `i`, and White cannot win from it. -/
def Pos.At (tw : Bool → List Slab) (H : Board) (g : Geo) (r0 : Bool → ℤ) (D : ℕ) (zs : List (Bool × ℤ)) (h w : ℤ) (i : ℕ)
    (p : Pos) (b : Board) : Prop :=
  ∃ v, Lost tw (p.lab.big i v) ∧ Real H g r0 zs h w (dist r0 D v) p.k p.l p.X p.Y b

theorem dist_le (D : ℕ) (v : Cnt) (z : Bool) : r0 z ≤ dist r0 D v z := by
  unfold dist
  have : (0 : ℤ) ≤ 2 * D * ((if z then v.1 else v.2 : ℕ) : ℤ) := by positivity
  omega

/-- **One step is right.** -/
theorem fit_sound (S : Site H g r0 zs E h w) {tw : Bool → List Slab} {i D : ℕ} (hD : 0 < D) {u : UK} (hu : u.In tw i)
    {zr : List (Bool × ℕ)} (hzr : ∀ z ∈ zr, z.2 < E.length ∧ (z.1, (z.2 : ℤ) + h) ∈ zs) {lab : Lab} {v : Cnt}
    (hl : Lost tw (lab.big i v)) {t : Tgt} {X X' Y Y' : QK} {b : Board}
    (hb : Real H g r0 zs h w (dist r0 D v) t.k t.l X' Y' b)
    (hX : Held r0 D (dist r0 D v) true X X') (hY : Held r0 D (dist r0 D v) false Y Y')
    {p : Pos} (hp : fit g E D zr u lab X Y t X' Y' p = true) : p.At tw H g r0 D zs h w i b := by
  have hr : ∀ v z, r0 z ≤ dist r0 D v z := fun v z => dist_le D v z
  unfold fit at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨h1, h2⟩, hp⟩ := hp
  obtain ⟨pa, pb, h3, h4, h5, h6⟩ := hb
  have fin : ∀ v', Lost tw (p.lab.big i v') → Placed H g r0 zs h w true (dist r0 D v' true) p.X pa →
      Placed H g r0 zs h w false (dist r0 D v' false) p.Y pb → p.At tw H g r0 D zs h w i b :=
    fun v' h7 h8 h9 => ⟨v', h7, pa, pb, h8, h9, h5, by rw [h1, h2]; exact h6⟩
  have zero : ∀ z q s, zeroRow zr z q = true → Placed H g r0 zs h w z (dist r0 D v z) q s → dist r0 D v z = r0 z := by
    intro z q s h7 h8
    cases q with
    | l1 c =>
      simp only [zeroRow, decide_eq_true_eq] at h7
      obtain ⟨s', rfl⟩ := h8.at_.some_of (by simp)
      exact zero_row S (hr v z) (hzr _ h7).1 (hzr _ h7).2 h8
    | _ => simp [zeroRow] at h7
  rcases hp with ⟨⟨h7, h8⟩, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩
  · have h10 := QK.wk_sound S (hr v _) h7 h3
    have h11 := QK.wk_sound S (hr v _) h8 h4
    refine fin v ?_ h10 h11
    rcases h9 with h9 | ⟨h9, h12⟩ | ⟨h9, h12⟩
    · exact Lab.go_sound hu h9 rfl hl
    · refine Lab.go_sound hu h12 ⟨?_, rfl⟩ hl
      have h13 := zero _ _ _ h9 h3
      unfold dist at h13
      simp only [↓reduceIte] at h13
      have h14 : (2 * D * v.1 : ℤ) = 0 := by linarith
      have h15 : 2 * D * v.1 = 0 := by exact_mod_cast h14
      simpa [hD.ne'] using h15
    · refine Lab.go_sound hu h12 ⟨?_, rfl⟩ hl
      have h13 := zero _ _ _ h9 h4
      unfold dist at h13
      simp only [Bool.false_eq_true, ↓reduceIte] at h13
      have h14 : (2 * D * v.2 : ℤ) = 0 := by linarith
      have h15 : 2 * D * v.2 = 0 := by exact_mod_cast h14
      simpa [hD.ne'] using h15
  · have h11 := QK.wk_sound S (hr v _) h8 h4
    cases X' with
    | sh c c' =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h9
      obtain ⟨h0, ⟨h9, h12⟩ | ⟨h9, h12⟩⟩ := h9
      · refine fin (v.1 + 1, v.2) (Lab.go_sound hu h12 ⟨rfl, rfl⟩ hl) ?_ h11
        rw [h7]
        refine h3.home_of_sh ?_
        simp only [dist, ↓reduceIte, sg, h9]; push_cast; ring
      · have h13 := hX c c' h0 rfl (by simp only [sg, ↓reduceIte]; omega)
        obtain ⟨n, hn⟩ : ∃ n, v.1 = n + 1 := by
          refine Nat.exists_eq_succ_of_ne_zero fun h14 => h13 ?_
          simp [dist, h14]
        refine fin (n, v.2) (Lab.go_sound hu h12 ⟨hn, rfl⟩ hl) ?_ h11
        rw [h7]
        refine h3.home_of_sh ?_
        simp only [dist, ↓reduceIte, sg, h9, hn]; push_cast; ring
    | _ => simp at h9
  · have h11 := QK.wk_sound S (hr v _) h8 h3
    cases Y' with
    | sh c c' =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h9
      obtain ⟨h0, ⟨h9, h12⟩ | ⟨h9, h12⟩⟩ := h9
      · refine fin (v.1, v.2 + 1) (Lab.go_sound hu h12 ⟨rfl, rfl⟩ hl) h11 ?_
        rw [h7]
        refine h4.home_of_sh ?_
        simp only [dist, Bool.false_eq_true, ↓reduceIte, sg, h9]; push_cast; ring
      · have h13 := hY c c' h0 rfl (by simp only [sg, Bool.false_eq_true, ↓reduceIte]; omega)
        obtain ⟨n, hn⟩ : ∃ n, v.2 = n + 1 := by
          refine Nat.exists_eq_succ_of_ne_zero fun h14 => h13 ?_
          simp [dist, h14]
        refine fin (v.1, n) (Lab.go_sound hu h12 ⟨hn, rfl⟩ hl) h11 ?_
        rw [h7]
        refine h4.home_of_sh ?_
        simp only [dist, Bool.false_eq_true, ↓reduceIte, sg, h9, hn]; push_cast; ring
    | _ => simp at h9

end InfiniteChess
