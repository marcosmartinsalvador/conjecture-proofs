import conjectures.infinite_chess_undecidable.Stage

/-!
# Positions with named places, seen in a window

`Real` says that a board is the position with Black's king on `k`, the changes `l` and the queens on the places
`X`, `Y`. In a window whose lines are typed such a board has a definite state (`Real.rel`).
-/

namespace InfiniteChess

/-- The number of the first line with a property, as the checker counts them; 1 if there is none. -/
def pick (ls : TLines) (p : ℕ × LT → Bool) : ℕ := if ls.findIdx p < ls.length then ls.findIdx p + 2 else 1

theorem pick_spec (ls : TLines) (p : ℕ × LT → Bool) :
    (pick ls p = 1 ∧ ∀ e ∈ ls, p e = false) ∨ (2 ≤ pick ls p ∧ pick ls p ≤ ls.length + 1 ∧
      ∃ e, ls[pick ls p - 2]? = some e ∧ e ∈ ls ∧ p e = true) := by
  unfold pick
  split_ifs with h
  · right
    refine ⟨by omega, by omega, ls[ls.findIdx p], ?_, List.getElem_mem h, List.findIdx_getElem⟩
    rw [Nat.add_sub_cancel, List.getElem?_eq_getElem h]
  · left
    refine ⟨rfl, fun e he => ?_⟩
    have h1 : ls.findIdx p = ls.length := le_antisymm List.findIdx_le_length (not_lt.1 h)
    rw [List.findIdx_eq_length] at h1
    simpa using h1 e he

/-- The square `(a, b)` of the picture lies on the line. -/
def onSeg (g : Geo) (x y : ℕ) (e : ℕ × LT) (a b : ℕ) : Bool :=
  match e.2 with
  | .col z up => a = g.col z ∧ if up then y + e.1 / 32 ≤ b else b ≤ y + e.1 / 32
  | .row left c => b = c ∧ if left then a ≤ x + e.1 % 32 else x + e.1 % 32 ≤ a
  | .blk left c p => b = c ∧ if left then a ≤ x + e.1 % 32 ∧ p < a else x + e.1 % 32 ≤ a ∧ a < p

/-- The square `(a, b)` lies inside the window. -/
def InWin (x y a b : ℕ) : Prop := x < a ∧ a < x + 31 ∧ y < b ∧ b < y + 31

instance (x y a b : ℕ) : Decidable (InWin x y a b) := by unfold InWin; infer_instance

/-- The checker's number for a place. -/
def num (g : Geo) (x y : ℕ) (ls : TLines) (z : Bool) : QK → ℕ
  | .dead => 0
  | .loc a b => if InWin x y a b then 100 + ((b - y) * 32 + (a - x)) else pick ls fun e => onSeg g x y e a b
  | k => pick ls fun e => k.line z = some e.2

/-- The place may be used in the window. -/
def placeOk (g : Geo) (E : Pic) (x y : ℕ) (k : ℕ × ℕ) : QK → Prop
  | .loc a b => a < g.m ∧ b < E.length ∧ (a, b) ≠ k ∧ (¬ InWin x y a b → E.sq a b = 0)
  | .l1 c | .dn c => c < E.length
  | .l2 c c' | .sh c c' => c < E.length ∧ c' < E.length
  | .ap (.row _ c) n => c < E.length ∧ n ≤ 40
  | .ap _ n => n ≤ 40
  | _ => True

instance (g : Geo) (E : Pic) (x y : ℕ) (k : ℕ × ℕ) (q : QK) : Decidable (placeOk g E x y k q) := by
  unfold placeOk; split <;> infer_instance

/-- A queen that stands in the window, as an entry of the list. -/
def qof (x y a : ℕ) : Dif := if 100 ≤ a then [(x + (a - 100) % 32, y + (a - 100) / 32, 13)] else []

variable {H : Board} {g : Geo} {r0 : Bool → ℤ} {zs : List (Bool × ℤ)} {E : Pic} {h w : ℤ} {x y : ℕ}
  {k : ℕ × ℕ} {l : Dif} {ls : TLines}

/-- A place far away or on a square of the picture; far away she stands on a square of `Z`. -/
structure Placed (H : Board) (g : Geo) (r0 : Bool → ℤ) (zs : List (Bool × ℤ)) (h w : ℤ) (z : Bool) (r : ℤ) (q : QK)
    (p : Option Square) : Prop where
  at_ : q.At g h w z r p
  z : ∀ s, p = some s → (∀ a b, q ≠ .loc a b) → (Wd H g r0 zs).Z s

theorem QK.At.some_of {z : Bool} {r : ℤ} {q : QK} {p : Option Square} (hp : q.At g h w z r p) (hq : q ≠ .dead) :
    ∃ s, p = some s := by
  cases q with
  | dead => exact absurd rfl hq
  | loc a b => exact ⟨_, hp⟩
  | ap l n => obtain ⟨d, -, -, h⟩ := hp; exact ⟨_, h⟩
  | _ => obtain ⟨d, -, h⟩ := hp; exact ⟨_, h⟩

theorem placeOk.near {q : QK} (hq : placeOk g E x y k q) (hl : (E.length : ℤ) + h ≤ w) : q.Near h w := by
  cases q with
  | ap l n => cases l <;> simp only [placeOk, QK.Near] at hq ⊢ <;> omega
  | _ => simp only [placeOk, QK.Near] at hq ⊢ <;> omega

/-- What the checker assumes about the window. -/
structure Win (g : Geo) (E : Pic) (x y : ℕ) (ls : TLines) : Prop where
  lies : Lies g E x y
  ok : ∀ e ∈ ls, lineOk g E x y e
  nodup : ls.raw.Nodup
  short : ls.length < 90

theorem LT.dir_orth (l : LT) : l.dir ∈ orth := by
  cases l with
  | col z up => cases up <;> simp [LT.dir, orth]
  | row left c => cases left <;> simp [LT.dir, orth]
  | blk left c p => cases left <;> simp [LT.dir, orth]

/-- The first square of a line is free. -/
theorem start_z (S : Site H g r0 zs E h w) (hw : Lies g E x y) {e : ℕ × LT} (he : lineOk g E x y e) :
    (Wd H g r0 zs).Z (start h x y e) := by
  obtain ⟨i, l⟩ := e
  obtain ⟨h1, -, -, h4⟩ := he
  unfold Lies at hw
  cases l with
  | col z up => simp only [start] at h4 ⊢; rw [h4]; exact S.z_col z _
  | row left c =>
    simp only at h4
    refine (S.z_sq (a := x + i % 32) (b := y + i / 32) (by omega) (by omega)).2 ?_
    rw [h4.1]
    cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h4 <;> exact Pic.free_sq h4.2 (by omega) (by omega)
  | blk left c p =>
    simp only at h4
    refine (S.z_sq (a := x + i % 32) (b := y + i / 32) (by omega) (by omega)).2 ?_
    rw [h4.1]
    cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h4 <;>
      exact Pic.free_sq h4.2.2.2.2.2 (by omega) (by omega)

theorem Win.good (hW : Win g E x y ls) : Good ls.raw where
  leaves := by
    intro l' hl'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨h1, h2, h3, -⟩ := hW.ok e he
    exact ⟨h1, e.2.dir_orth, h2, h3⟩
  nodup := hW.nodup
  short := by rw [TLines.raw, List.length_map]; have := hW.short; omega

theorem Win.lined (S : Site H g r0 zs E h w) (hW : Win g E x y ls) : Lined (Wd H g r0 zs) ls.raw (corner h x y) where
  good := hW.good
  start := by
    intro l' hl'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl'
    rw [pos_corner]
    exact start_z S hW.lies (hW.ok e he)
  ends := by
    intro l' hl'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl'
    exact line_ends S hW.lies (hW.ok e he)

theorem pt_far (S : Site H g r0 zs E h w) {l : LT} (hl : ∀ b c p, l ≠ .blk b c p) {d : ℤ} (hd : 50 * w ≤ d) {q : Square}
    (hq : q = l.pt g h d) : q.1 < 0 ∨ w < q.1 ∨ q.2 < 0 ∨ w < q.2 := by
  have h1 := S.w_pos
  subst hq
  cases l with
  | col z up => cases up <;> simp only [LT.pt, Bool.false_eq_true, ↓reduceIte] <;> omega
  | row left c => cases left <;> simp only [LT.pt, Bool.false_eq_true, ↓reduceIte] <;> omega
  | blk b c p => exact absurd rfl (hl b c p)

/-- A square far out lies on a line of the window exactly if the types agree. -/
theorem holds_far (S : Site H g r0 zs E h w) (hw : Lies g E x y) {e : ℕ × LT} (he : lineOk g E x y e)
    {l : LT} (hl : ∀ b c p, l ≠ .blk b c p) (hc : ∀ b c, l = .row b c → c < E.length) {d : ℤ} (hd : 50 * w ≤ d)
    (hz : (Wd H g r0 zs).Z (l.pt g h d)) :
    e.2.Holds (Wd H g r0 zs) g h (start h x y e) (l.pt g h d) ↔ l = e.2 := by
  have h1 := S.w_pos
  have h2 := (S.wide true).mw
  have h3 := (S.wide true).h0
  have h4 := S.len
  have hst := (S.wide true).st
  have hcol := fun z => (S.wide true).col_lt z
  have hcol' := fun z => g.col_nonneg z
  obtain ⟨i, l'⟩ := e
  obtain ⟨h5, -, -, h6⟩ := he
  unfold Lies at hw
  constructor
  · rintro ⟨h7, h8⟩
    cases l with
    | blk b c p => exact absurd rfl (hl b c p)
    | col z up =>
      have := hcol z; have := hcol' z
      cases l' with
      | col z' up' =>
        simp only [LT.Beyond, LT.pt, start] at h6 h7
        obtain ⟨h7, h9⟩ := h7
        have : z = z' := by
          by_contra h10
          cases z <;> cases z' <;> simp only [Geo.col, Bool.false_eq_true, ↓reduceIte] at h7 <;>
            first | omega | exact h10 rfl
        subst this
        cases up <;> cases up' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h9 <;> first | rfl | omega
      | row left c =>
        simp only [LT.Beyond, LT.pt, start] at h6 h7
        cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at h7 <;> omega
      | blk left c p =>
        simp only [LT.Beyond, LT.pt, start] at h6 h7
        cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] at h7 <;> omega
    | row left c =>
      have := hc left c rfl
      cases l' with
      | col z' up' =>
        have := hcol z'; have := hcol' z'
        simp only [LT.Beyond, LT.pt, start] at h6 h7
        cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h7 <;> omega
      | row left' c' =>
        simp only [LT.Beyond, LT.pt, start] at h6 h7
        obtain rfl : c = c' := by omega
        cases left <;> cases left' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h7 <;> first | rfl | omega
      | blk left' c' p =>
        simp only [LT.Beyond, LT.pt, start] at h6 h7 h8
        cases left <;> cases left' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h6 h7 h8 <;> omega
  · rintro rfl
    cases l with
    | blk b c p => exact absurd rfl (hl b c p)
    | col z up =>
      refine ⟨?_, trivial⟩
      simp only [LT.Beyond, LT.pt, start]
      cases up <;> simp only [Bool.false_eq_true, ↓reduceIte, true_and] <;> omega
    | row left c =>
      refine ⟨?_, hz⟩
      simp only [LT.Beyond, LT.pt, start]
      cases left <;> simp only [Bool.false_eq_true, ↓reduceIte, true_and] <;> omega

/-- A square of the picture on a line of the window. -/
theorem holds_seg (S : Site H g r0 zs E h w) {e : ℕ × LT} {a b : ℕ}
    (hz : (Wd H g r0 zs).Z ((a : ℤ), (b : ℤ) + h)) :
    e.2.Holds (Wd H g r0 zs) g h (start h x y e) ((a : ℤ), (b : ℤ) + h) ↔ onSeg g x y e a b = true := by
  have _ := S
  obtain ⟨i, l⟩ := e
  unfold onSeg LT.Holds
  cases l with
  | col z up =>
    simp only [LT.Beyond, start, and_true, decide_eq_true_eq]
    cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  | row left c =>
    simp only [LT.Beyond, start, hz, and_true, decide_eq_true_eq]
    cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  | blk left c p =>
    simp only [LT.Beyond, start, decide_eq_true_eq]
    cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The number of a place outside the window. -/
theorem stands_pick (S : Site H g r0 zs E h w) (hW : Win g E x y ls) {p : ℕ × LT → Bool} {q : Square} {l : Dif}
    (hz : (Wd H g r0 zs).Z q) (hout : ∀ i, Inner 1 i → pos (corner h x y) i ≠ q)
    (hp : ∀ e ∈ ls, p e = true ↔ e.2.Holds (Wd H g r0 zs) g h (start h x y e) q) :
    Stands (Wd H g r0 zs) ls.raw (corner h x y) h l (pick ls p) q := by
  have h9 := hW.short
  right; right
  rcases pick_spec ls p with ⟨h1, h2⟩ | ⟨h1, h2, e, h3, h4, h5⟩
  · rw [h1]
    refine ⟨by norm_num, by norm_num, hz, hout, fun _ l' hl' h6 => ?_, by norm_num⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl'
    rw [on_line_iff S hW.lies (hW.ok e he), ← hp e he, h2 e he] at h6
    simp at h6
  · refine ⟨by omega, by omega, hz, hout, fun h6 => by omega, fun _ => ⟨(e.1, e.2.dir), ?_, ?_⟩⟩
    · rw [TLines.raw, List.getElem?_map, h3]; rfl
    · rw [on_line_iff S hW.lies (hW.ok e h4), ← hp e h4]; exact h5

theorem Wide.mono {r r' : ℤ} (hw : Wide g h w r) (hr : r ≤ r') : Wide g h w r' :=
  ⟨hw.st, hw.tm, hw.mw, hw.h0, hw.hw, hw.far.trans hr⟩

/-- **The checker's number is right**, for every place. -/
theorem Placed.stands (S : Site H g r0 zs E h w) (hW : Win g E x y ls) {z : Bool} {r : ℤ} (hr : r0 z ≤ r) {q : QK}
    {p : Square} {l : Dif} (hp : Placed H g r0 zs h w z r q (some p)) (hq : placeOk g E x y k q)
    (hl : ∀ a b, q = .loc a b → InWin x y a b → l.look h p = some 13) :
    Stands (Wd H g r0 zs) ls.raw (corner h x y) h l (num g x y ls z q) p := by
  have h1 := S.w_pos
  have h2 := (S.wide true).mw
  have h3 := (S.wide true).h0
  have h4 := S.len
  have hL := hW.lies
  unfold Lies at hL
  -- far places
  have far : ∀ l0, q.line z = some l0 → num g x y ls z q = pick ls (fun e => q.line z = some e.2) →
      Stands (Wd H g r0 zs) ls.raw (corner h x y) h l (num g x y ls z q) p := by
    intro l0 e0 e1
    rw [e1]
    have hn := hq.near h4
    obtain ⟨d, h5, h6, h7, -⟩ := hp.at_.far ((S.wide z).mono hr) hn e0
    have hd : 50 * w ≤ d := by
      have := (S.wide z).far
      have hlv : q.lvl ≤ 40 := by
        cases q <;> simp only [QK.lvl] <;> try omega
        rename_i l1 n
        cases l1 <;> simp only [placeOk] at hq <;> omega
      have hlw : (q.lvl : ℤ) * w ≤ 40 * w := by nlinarith
      rw [abs_le] at h5; omega
    have hz : (Wd H g r0 zs).Z p := hp.z p rfl (by rintro a b rfl; simp [QK.line] at e0)
    refine stands_pick S hW hz ?_ ?_
    · intro i hi h8
      have h9 := pt_far S h7 hd h6
      rw [← h8, pos_corner] at h9
      unfold Inner at hi
      simp only at h9
      omega
    · intro e he
      rw [h6] at hz ⊢
      rw [holds_far S hW.lies (hW.ok e he) h7 ?_ hd hz, decide_eq_true_eq, e0, Option.some.injEq]
      rintro b c rfl
      cases q <;> simp only [QK.line, Option.some.injEq, reduceCtorEq, LT.row.injEq] at e0 <;> simp only [placeOk] at hq
      · omega
      · omega
      · subst e0; simp only at hq; omega
  cases q with
  | dead => exact Or.inl rfl
  | loc a b =>
    obtain ⟨ha, hb, hk, he⟩ := hq
    have hp1 : p = ((a : ℤ), (b : ℤ) + h) := Option.some.inj hp.at_
    subst hp1
    simp only [num]
    by_cases hin : InWin x y a b
    · rw [ite_eq_left hin]
      right; left
      unfold InWin at hin
      refine ⟨by omega, by rw [Nat.add_sub_cancel_left]; unfold Inner; omega, ?_, hl a b rfl hin⟩
      rw [pos_corner, Nat.add_sub_cancel_left, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · congr 1; omega
      · congr 2; omega
    · rw [ite_eq_right hin]
      have hz := (S.z_sq ha hb).2 (he hin)
      refine stands_pick S hW hz ?_ fun e _ => (holds_seg S hz).symm
      intro i hi h8
      rw [pos_corner, Prod.mk.injEq] at h8
      unfold Inner at hi
      unfold InWin at hin
      omega
  | _ => exact far _ rfl rfl

/-- The square of a queen that is still there. -/
def opt (a : ℕ) (p : Square) : Option Square := if a ≠ 0 then some p else none

theorem brd_qof {a b : ℕ} {pa pb : Square}
    (ha : 100 ≤ a → pa = (((x + (a - 100) % 32 : ℕ) : ℤ), ((y + (a - 100) / 32 : ℕ) : ℤ) + h) ∧
      pa ≠ ((k.1 : ℤ), (k.2 : ℤ) + h))
    (hb : 100 ≤ b → pb = (((x + (b - 100) % 32 : ℕ) : ℤ), ((y + (b - 100) / 32 : ℕ) : ℤ) + h) ∧
      pb ≠ ((k.1 : ℤ), (k.2 : ℤ) + h)) :
    brd H h ((k.1, k.2, 6) :: (qof x y a ++ (qof x y b ++ l))) (farOf a pa) (farOf b pb) =
      brd H h ((k.1, k.2, 6) :: l) (opt a pa) (opt b pb) := by
  have key : ∀ (a : ℕ) (pa : Square), (100 ≤ a → pa = (((x + (a - 100) % 32 : ℕ) : ℤ), ((y + (a - 100) / 32 : ℕ) : ℤ) + h) ∧
      pa ≠ ((k.1 : ℤ), (k.2 : ℤ) + h)) → (farOf a pa = opt a pa ∧ qof x y a = []) ∨
        (farOf a pa = none ∧ opt a pa = some pa ∧ pa ≠ ((k.1 : ℤ), (k.2 : ℤ) + h) ∧ ∃ c d : ℕ, qof x y a = [(c, d, 13)] ∧
          pa = ((c : ℤ), (d : ℤ) + h)) := by
    intro a pa ha
    unfold farOf opt qof
    rcases Nat.lt_or_ge a 100 with h1 | h1
    · left
      rw [ite_eq_right (by omega : ¬ 100 ≤ a)]
      refine ⟨?_, rfl⟩
      by_cases h2 : a = 0
      · simp [h2]
      · rw [ite_eq_left ⟨h2, h1⟩, ite_eq_left h2]
    · right
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1]
      exact ⟨rfl, rfl, (ha h1).2, _, _, rfl, (ha h1).1⟩
  funext q
  have h13 : dec 13 = some (true, Kind.queen) := rfl
  rcases key a pa ha with ⟨e1, e2⟩ | ⟨e1, e2, e3, c, d, e4, e5⟩ <;>
    rcases key b pb hb with ⟨f1, f2⟩ | ⟨f1, f2, f3, c', d', f4, f5⟩
  · rw [e1, e2, f1, f2]; rfl
  · rw [e1, e2, f1, f2, f4]
    unfold brd
    simp only [List.nil_append, List.cons_append, Dif.look, ← f5, reduceCtorEq, or_false, Option.some.injEq]
    by_cases h1 : q = pb
    · subst h1; simp [f3, h13]
    · simp [h1, Ne.symm h1]
  · rw [e1, e2, f1, f2, e4]
    unfold brd
    simp only [List.nil_append, List.cons_append, Dif.look, ← e5, reduceCtorEq, false_or, Option.some.injEq]
    by_cases h1 : q = pa
    · subst h1; simp [e3, h13]
    · simp [h1, Ne.symm h1]
  · rw [e1, e2, f1, f2, e4, f4]
    unfold brd
    simp only [List.nil_append, List.cons_append, Dif.look, ← e5, ← f5, reduceCtorEq, or_false, Option.some.injEq]
    by_cases h1 : q = pa
    · subst h1; simp [e3, h13]
    · by_cases h2 : q = pb
      · subst h2; simp [f3, h1, h13]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- What the window `(x, y)` shows, with the numbers `a`, `b` of the queens. -/
def vw (E : Pic) (x y : ℕ) (k : ℕ × ℕ) (l : Dif) (a b u : ℕ) : St :=
  view E x y (qof x y a ++ (qof x y b ++ l)) k a b u

/-- The board is the position with Black's king on `k`, the changes `l`, the queens on the places `X`, `Y`. -/
def Real (H : Board) (g : Geo) (r0 : Bool → ℤ) (zs : List (Bool × ℤ)) (h w : ℤ) (r : Bool → ℤ) (k : ℕ × ℕ) (l : Dif)
    (X Y : QK) (b : Board) : Prop :=
  ∃ pa pb, Placed H g r0 zs h w true (r true) X pa ∧ Placed H g r0 zs h w false (r false) Y pb ∧
    (∀ s, pa = some s → pb ≠ some s) ∧ b = brd H h ((k.1, k.2, 6) :: l) pa pb

theorem num_ne {z : Bool} {q : QK} (hq : q ≠ .dead) : num g x y ls z q ≠ 0 := by
  have h1 : ∀ p, pick ls p ≠ 0 := by
    intro p; rcases pick_spec ls p with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  cases q with
  | dead => exact absurd rfl hq
  | loc a b => simp only [num]; split_ifs; · omega
               · exact h1 _
  | _ => exact h1 _

/-- The number of a queen in the window tells her square. -/
theorem num_ge (hW : Win g E x y ls) {z : Bool} {q : QK} (hn : 100 ≤ num g x y ls z q) : ∃ a b, q = .loc a b ∧
    InWin x y a b ∧ x + (num g x y ls z q - 100) % 32 = a ∧ y + (num g x y ls z q - 100) / 32 = b := by
  have h1 : ∀ p, pick ls p < 100 := by
    intro p; have := hW.short; rcases pick_spec ls p with ⟨h1, -⟩ | ⟨h1, h2, -⟩ <;> omega
  cases q with
  | dead => simp [num] at hn
  | loc a b =>
    refine ⟨a, b, rfl, ?_⟩
    simp only [num] at hn ⊢
    split_ifs at hn ⊢ with h2
    · refine ⟨h2, ?_⟩
      unfold InWin at h2
      omega
    · have := h1 (fun e => onSeg g x y e a b); omega
  | _ => exact absurd (h1 _) (not_lt.2 hn)

theorem QK.At.opt_eq {z : Bool} {r : ℤ} {q : QK} {p : Option Square} (hp : q.At g h w z r p) :
    opt (num g x y ls z q) (p.getD 0) = p := by
  unfold opt
  by_cases hq : q = .dead
  · subst hq
    simp only [QK.At] at hp
    simp [num, hp]
  · obtain ⟨s, rfl⟩ := hp.some_of hq
    rw [ite_eq_left (num_ne hq)]; rfl

/-- All that the checker needs to know about the position `k`, `l`, `X`, `Y` in the window. -/
structure Seen (g : Geo) (E : Pic) (x y : ℕ) (ls : TLines) (k : ℕ × ℕ) (l : Dif) (X Y : QK) : Prop where
  win : Win g E x y ls
  list : Dif.Ok x y (qof x y (num g x y ls true X) ++ (qof x y (num g x y ls false Y) ++ l)) k
  none13 : ∀ d ∈ l, d.2.2 ≠ 13
  px : placeOk g E x y k X
  py : placeOk g E x y k Y

theorem look_append {l l' : Dif} {q : Square} : Dif.look h (l ++ l') q = (l.look h q).or (l'.look h q) := by
  induction l with
  | nil => simp [Dif.look]
  | cons d l ih => simp only [List.cons_append, Dif.look]; split_ifs <;> simp [ih]

/-- **The state of a position in a window.** -/
theorem Real.rel (S : Site H g r0 zs E h w) {X Y : QK} (hs : Seen g E x y ls k l X Y) {r : Bool → ℤ}
    (hr : ∀ z, r0 z ≤ r z) {b : Board} (hb : Real H g r0 zs h w r k l X Y b) :
    ∃ pa pb, Placed H g r0 zs h w true (r true) X pa ∧ Placed H g r0 zs h w false (r false) Y pb ∧
      b = brd H h ((k.1, k.2, 6) :: l) pa pb ∧
      Rel (Wd H g r0 zs) ls.raw (corner h x y) (pa.getD 0) (pb.getD 0)
        (vw E x y k l (num g x y ls true X) (num g x y ls false Y) 0) b (pa.getD 0) (pb.getD 0) := by
  obtain ⟨pa, pb, hX, hY, hne, rfl⟩ := hb
  refine ⟨pa, pb, hX, hY, rfl, ?_⟩
  -- squares of queens in the window
  have sq : ∀ z q p, Placed H g r0 zs h w z (r z) q p → placeOk g E x y k q → 100 ≤ num g x y ls z q →
      p.getD 0 = (((x + (num g x y ls z q - 100) % 32 : ℕ) : ℤ), ((y + (num g x y ls z q - 100) / 32 : ℕ) : ℤ) + h) ∧
        p.getD 0 ≠ ((k.1 : ℤ), (k.2 : ℤ) + h) ∧ p = some (p.getD 0) := by
    intro z q p hp hq hn
    obtain ⟨a, b, rfl, h1, h2, h3⟩ := num_ge hs.win hn
    have h4 : p = some ((a : ℤ), (b : ℤ) + h) := hp.at_
    subst h4
    refine ⟨by rw [h2, h3]; rfl, ?_, rfl⟩
    intro h5
    simp only [Option.getD_some, Prod.mk.injEq] at h5
    exact hq.2.2.1 (Prod.ext (by simp only; omega) (by simp only; omega))
  have e1 := brd_qof (H := H) (k := k) (l := l) (x := x) (y := y) (h := h)
    (a := num g x y ls true X) (b := num g x y ls false Y) (pa := pa.getD 0) (pb := pb.getD 0)
    (fun hn => ⟨(sq _ _ _ hX hs.px hn).1, (sq _ _ _ hX hs.px hn).2.1⟩)
    (fun hn => ⟨(sq _ _ _ hY hs.py hn).1, (sq _ _ _ hY hs.py hn).2.1⟩)
  rw [hX.at_.opt_eq, hY.at_.opt_eq] at e1
  rw [← e1]
  have hsome : ∀ z q p, Placed H g r0 zs h w z (r z) q p → num g x y ls z q ≠ 0 → p = some (p.getD 0) := by
    intro z q p hp hn
    obtain ⟨s, rfl⟩ := hp.at_.some_of (by rintro rfl; exact hn rfl)
    rfl
  have h13 : ∀ n q, (qof x y n).look h q = some 13 → 100 ≤ n ∧
      q = (((x + (n - 100) % 32 : ℕ) : ℤ), ((y + (n - 100) / 32 : ℕ) : ℤ) + h) := by
    intro n q
    unfold qof
    split_ifs with h1
    · simp only [Dif.look]
      split_ifs with h2
      · exact fun _ => ⟨h1, h2⟩
      · simp
    · simp [Dif.look]
  have h14 : ∀ n, 100 ≤ n → (qof x y n).look h (((x + (n - 100) % 32 : ℕ) : ℤ), ((y + (n - 100) / 32 : ℕ) : ℤ) + h) =
      some 13 := by
    intro n hn
    unfold qof
    rw [ite_eq_left hn]; simp [Dif.look]
  have h15 : ∀ n q c, (qof x y n).look h q = some c → c = 13 := by
    intro n q c hc
    obtain ⟨d, h1, -, h2⟩ := Dif.look_mem hc
    unfold qof at h1
    split_ifs at h1
    · simp only [List.mem_singleton] at h1; rw [h1] at h2; exact h2.symm
    · simp at h1
  have hl13 : ∀ q, l.look h q ≠ some 13 := by
    intro q hq
    obtain ⟨d, h1, -, h2⟩ := Dif.look_mem hq
    exact hs.none13 d h1 h2
  have stand : ∀ z q p, Placed H g r0 zs h w z (r z) q p → placeOk g E x y k q →
      (100 ≤ num g x y ls z q → Dif.look h ((k.1, k.2, 6) :: (qof x y (num g x y ls true X) ++
        (qof x y (num g x y ls false Y) ++ l))) (p.getD 0) = some 13) →
      Stands (Wd H g r0 zs) ls.raw (corner h x y) h ((k.1, k.2, 6) :: (qof x y (num g x y ls true X) ++
        (qof x y (num g x y ls false Y) ++ l))) (num g x y ls z q) (p.getD 0) := by
    intro z q p hp hq hlook
    by_cases h1 : q = .dead
    · subst h1; exact Or.inl rfl
    · obtain ⟨s, rfl⟩ := hp.at_.some_of h1
      refine hp.stands S hs.win (hr z) hq ?_
      rintro a b rfl hin
      refine hlook ?_
      simp only [num, ite_eq_left hin]; omega
  refine view_rel S.fits hs.win.lies.1 hs.win.lies.2 S.clean S.plain hs.list (hs.win.lined S)
    (stand _ _ _ hX hs.px fun hn => ?_) (stand _ _ _ hY hs.py fun hn => ?_) ?_ ?_
  · obtain ⟨h1, h2, h3⟩ := sq _ _ _ hX hs.px hn
    simp only [Dif.look]
    rw [ite_eq_right h2, look_append, h1, h14 _ hn]; rfl
  · obtain ⟨h1, h2, h3⟩ := sq _ _ _ hY hs.py hn
    simp only [Dif.look]
    rw [ite_eq_right h2, look_append, look_append, h1, h14 _ hn]
    cases e : (qof x y (num g x y ls true X)).look h _ with
    | none => rfl
    | some c => rw [h15 _ _ _ e]; rfl
  · intro q hq
    rw [look_append, look_append] at hq
    cases e : (qof x y (num g x y ls true X)).look h q with
    | some c =>
      obtain rfl := h15 _ _ _ e
      obtain ⟨h1, h2⟩ := h13 _ _ e
      exact Or.inl ⟨h1, h2.trans (sq _ _ _ hX hs.px h1).1.symm⟩
    | none =>
      rw [e, Option.none_or] at hq
      cases e' : (qof x y (num g x y ls false Y)).look h q with
      | some c =>
        obtain rfl := h15 _ _ _ e'
        obtain ⟨h1, h2⟩ := h13 _ _ e'
        exact Or.inr ⟨h1, h2.trans (sq _ _ _ hY hs.py h1).1.symm⟩
      | none => rw [e', Option.none_or] at hq; exact absurd hq (hl13 q)
  · intro h1 h2 h3
    exact hne _ (hsome _ _ _ hX h1) (by rw [h3]; exact hsome _ _ _ hY h2)

end InfiniteChess
