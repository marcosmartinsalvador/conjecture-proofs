import conjectures.infinite_chess_undecidable.Legs

/-!
# White's way through the whole tower

A way is a list of legs. For every step of the abstract game there is a way on the board, in the unit where the step
is made (`Road.white`).
-/

namespace InfiniteChess
open Relation

/-! ### Steps that are never needed -/

/-- Labels at which the king never stands: the lanes end at the last slab, the upper tower has no lane `b`, and there is
no lane `a` beside the two ends of a block. -/
def UK.dead : UK → Lab → Bool
  | .slab true _, .at _ _ .b => true
  | .slab _ .blockS, .at _ _ .a => true
  | .slab _ .blockE, .at _ _ .a => true
  | .slab _ .last, .at _ d .a => d = 1
  | .slab _ .last, .at _ d .b => d = 0
  | _, _ => false

theorem Pr.at_lt_b {p : Pr} : ∀ {E : Cnt → Prop} {j : ℕ} {v : Cnt}, p.At E j .b v → j < p.code.length := by
  induction p with
  | op k => rintro E j v ⟨rfl, h, -⟩; simp at h
  | seq p p' hp hq =>
    rintro E j v (h | ⟨j', rfl, h⟩)
    · have := hp h; rw [Pr.code, List.length_append]; omega
    · have := hq h; rw [Pr.code, List.length_append]; omega
  | loop p ih =>
    rw [Pr.code, List.length_cons, List.length_append, List.length_singleton]
    rintro E j v (⟨rfl, -, -⟩ | ⟨j', rfl, h⟩ | ⟨rfl, -, -⟩ | ⟨-, h, h', -⟩)
    · omega
    · have := ih h; omega
    · omega
    · simp at h'
  | opt p ih =>
    rw [Pr.code, List.length_cons, List.length_append, List.length_singleton]
    rintro E j v (⟨rfl, -, -⟩ | ⟨j', rfl, h⟩ | ⟨rfl, -, -⟩ | ⟨-, h, h', -⟩)
    · omega
    · have := ih h; omega
    · omega
    · omega

theorem Pr.at_in_a {p : Pr} : ∀ {E : Cnt → Prop} {j : ℕ} {v : Cnt}, p.At E j .a v → 0 < j ∧ j < p.code.length := by
  induction p with
  | op k => rintro E j v ⟨rfl, h, -⟩; simp at h
  | seq p p' hp hq =>
    rintro E j v (h | ⟨j', rfl, h⟩)
    · have := hp h; rw [Pr.code, List.length_append]; omega
    · have := hq h; rw [Pr.code, List.length_append]; omega
  | loop p ih =>
    rw [Pr.code, List.length_cons, List.length_append, List.length_singleton]
    rintro E j v (⟨-, h, -⟩ | ⟨j', rfl, h⟩ | ⟨-, h, -⟩ | ⟨h, h', -, -⟩)
    · simp at h
    · have := ih h; omega
    · simp at h
    · omega
  | opt p ih =>
    rw [Pr.code, List.length_cons, List.length_append, List.length_singleton]
    rintro E j v (⟨-, h, -⟩ | ⟨j', rfl, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩)
    · simp at h
    · have := ih h; omega
    · simp at h
    · simp at h

/-- No lane `a` beside the ends of a block. -/
theorem Pr.at_a_block {p : Pr} : ∀ {E : Cnt → Prop} {j : ℕ} {v : Cnt}, p.good → p.At E j .a v →
    ∀ (i : ℕ) (k : Slab), p.code[i]? = some k → (i = j ∨ i + 1 = j) → k ≠ .blockS ∧ k ≠ .blockE := by
  have key : ∀ {p : Pr}, p.ok → ∀ (i : ℕ) (k : Slab), p.code[i]? = some k → k ≠ .blockS ∧ k ≠ .blockE := by
    intro p hp i k h
    have := Pr.ok_code hp k (List.mem_of_getElem? h)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact ⟨this.1, this.2.1⟩
  induction p with
  | op k => rintro E j v - ⟨rfl, h, -⟩; simp at h
  | seq p p' hp hq =>
    rintro E j v hg (h | ⟨j', rfl, h⟩) i k hk hi
    · have := Pr.at_in_a h
      rw [Pr.code, List.getElem?_append_left (by omega)] at hk
      exact hp hg.1 h i k hk hi
    · have := Pr.at_in_a h
      rw [Pr.code, List.getElem?_append_right (by omega)] at hk
      exact hq hg.2 h _ k hk (by omega)
  | loop p ih =>
    intro E j v hg _ i k hk _
    exact key (p := .loop p) hg i k hk
  | opt p ih =>
    rintro E j v hg (⟨-, h, -⟩ | ⟨j', rfl, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩) i k hk hi
    · simp at h
    · have := Pr.at_in_a h
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [Pr.code, List.getElem?_cons_succ, List.getElem?_append_left (by omega)] at hk
      exact key hg i k hk
    · simp at h
    · simp at h

theorem fair_inv {h : ℕ} {R : List Rule} (hR : ∀ ρ ∈ R, 0 < ρ.b ∧ 0 < ρ.a) {n : ℕ} {y : Big}
    (hy : ReflTransGen (BigStep (towers h R)) (.meet (n, 0)) y) : match y with
      | .meet v => Fair R n v
      | .tow up m => InTower (prog h R up) (Fair R n) m := by
  induction hy with
  | refl => exact ⟨n, .refl, Or.inl rfl⟩
  | tail _ h1 ih =>
    cases h1 with
    | enter up v => exact Or.inl (Pr.at_start ih)
    | go up m m' hm => rw [towers_eq] at hm; exact InTower.step (good_prog h R up) ih hm
    | leave up v =>
      rcases ih with ih | ⟨-, ih, -⟩ | ⟨-, -, ih⟩
      · exact absurd rfl (Pr.at_le ih).2
      · simp at ih
      · exact Fair.post hR ih

theorem not_dead {h : ℕ} {R : List Rule} (hR : ∀ ρ ∈ R, 0 < ρ.b ∧ 0 < ρ.a) {n : ℕ} {y : Big}
    (hy : ReflTransGen (BigStep (towers h R)) (.meet (n, 0)) y) {u : UK} {i : ℕ} (hu : u.In (towers h R) i) {a b : Lab}
    {ef : Option Slab} (he : (a, ef, b) ∈ u.edges) {v : Cnt} (ha : a.big i v = some y) : u.dead a = false := by
  have h1 := fair_inv hR hy
  cases u with
  | mid => cases a <;> rfl
  | slab up k =>
    have hu : (towers h R up)[i]? = some k := hu
    cases a with
    | broken => cases up <;> cases k <;> rfl
    | meet => cases up <;> cases k <;> rfl
    | «at» up' d q =>
      simp only [Lab.big, Option.some.injEq] at ha
      subst ha
      obtain rfl : up' = up := by
        simp only [UK.edges, List.mem_append] at he
        rcases he with he | he | he | he | he <;> split_ifs at he <;>
          simp only [List.mem_singleton, Prod.mk.injEq, Lab.at.injEq, List.not_mem_nil] at he <;> exact he.1.1
      simp only at h1
      by_contra h2
      rw [Bool.not_eq_false] at h2
      have hlast : k = .last → i = (prog h R up').code.length := by
        rintro rfl
        rw [towers_eq] at hu
        exact last_only (good_prog h R up') hu
      cases q with
      | s => cases up' <;> cases k <;> simp [UK.dead] at h2
      | r => cases up' <;> cases k <;> simp [UK.dead] at h2
      | a =>
        have h3 : (k = .last ∧ d = 1) ∨ k = .blockS ∨ k = .blockE := by cases up' <;> cases k <;> simp [UK.dead] at h2 <;> simp [h2]
        rcases h1 with h1 | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
        · rcases h3 with h3 | h3
          · have h4 := (Pr.at_le h1).1; have := hlast h3.1; simp only at h4; omega
          · have h4 := Pr.at_in_a h1
            have h5 : (prog h R up').code[i]? = some k := by
              rw [towers_eq, List.getElem?_append] at hu
              split_ifs at hu with h6
              · exact hu
              · exfalso
                have h7 := List.mem_of_getElem? hu
                rw [List.mem_singleton] at h7
                subst h7; simp at h3
            have h6 := Pr.at_a_block (good_prog h R up') h1 i k h5 (by
              have : d = 0 ∨ d = 1 := by
                simp only [UK.edges, List.mem_append] at he
                rcases he with he | he | he | he | he <;> split_ifs at he <;>
                  simp only [List.mem_singleton, Prod.mk.injEq, Lab.at.injEq, List.not_mem_nil] at he <;> omega
              simp only; omega)
            rcases h3 with h3 | h3
            · exact h6.1 h3
            · exact h6.2 h3
        · simp at h1
        · simp at h1
      | b =>
        rcases h1 with h1 | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
        · cases up' with
          | true => simp [prog, progA, line, Pr.At] at h1
          | false =>
            have h3 : k = .last ∧ d = 0 := by cases k <;> simp [UK.dead] at h2; exact ⟨rfl, h2⟩
            have h4 := Pr.at_lt_b h1; have := hlast h3.1; simp only at h4; omega
        · simp at h1
        · simp at h1

/-! ### Ways -/

inductive Leg
  | kn (v : ℕ) (m : List (ℕ × ℕ × ℕ))
  | qu (v : ℕ) (z : Bool) (n k' : ℕ)

/-- Two positions in one window, and the window can be used by White. -/
def both (g : Geo) (E : Pic) (rows : List (Bool × ℕ × ℕ)) (V : View) (p q : WP) : Bool :=
  (p.Sh g E V.x V.y : Bool) && ((q.Sh g E V.x V.y : Bool) && V.ls.all fun e => shutLine rows V.x e)

def legOk (g : Geo) (E : Pic) (D : ℕ) (zr : List (Bool × ℕ)) (rows : List (Bool × ℕ × ℕ)) (views : Tr View) (p q : WP)
    (ef : Option Slab) : Leg → Bool
  | .kn v m => match views.get v with
    | none => false
    | some V => (q.X = p.X ∧ q.Y = p.Y ∧ ef = none : Bool) && ((both g E rows V p q &&
        (kwalk V.ls.raw (p.st g E V.x V.y V.ls) m = some (q.st g E V.x V.y V.ls) : Bool)) ||
        ((p.Sh g E V.x V.y : Bool) && ((q.Sh g E V.x V.y : Bool) &&
          (kwalkN V.ls.raw (p.st g E V.x V.y V.ls) m = some (q.st g E V.x V.y V.ls) : Bool))))
  | .qu v z n k' => match views.get v with
    | none => false
    | some V => queenOk g E D zr V.x V.y V.ls p q ef z n k' && both g E rows V p q

def wayOk (g : Geo) (E : Pic) (D : ℕ) (zr : List (Bool × ℕ)) (rows : List (Bool × ℕ × ℕ)) (views : Tr View) :
    WP → List (Leg × WP) → Option Slab → WP → Bool
  | p, [], ef, q => p = q ∧ ef = none
  | p, l :: rest, ef, q => (legOk g E D zr rows views p l.2 none l.1 && wayOk g E D zr rows views l.2 rest ef q) ||
      ((ef ≠ none : Bool) && (legOk g E D zr rows views p l.2 ef l.1 && wayOk g E D zr rows views l.2 rest none q))

variable {H : Board} {g : Geo} {r0 : Bool → ℤ} {zs : List (Bool × ℤ)} {E : Pic} {h w : ℤ} {D : ℕ}
  {zr : List (Bool × ℕ)} {rows : List (Bool × ℕ × ℕ)} {b : Board} {views : Tr View}

theorem both_sound {V : View} {p q : WP} (hb : both g E rows V p q = true) :
    p.Sh g E V.x V.y ∧ q.Sh g E V.x V.y ∧ ∀ e ∈ V.ls, shutLine rows V.x e = true := by
  unfold both at hb
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using hb

theorem leg_sound (S : Field H g r0 D zs E h w zr rows) (hV : ∀ i v, views.get i = some v → Win g E v.x v.y v.ls)
    {p q : WP} {ef : Option Slab} {l : Leg} (hl : legOk g E D zr rows views p q ef l = true) {v v' : Cnt}
    (hv : Eff ef v v') {pa pb : Square} (hb : Live H g r0 zs h w (dist r0 D v) p b pa pb) :
    ∃ b' pa' pb', Live H g r0 zs h w (dist r0 D v') q b' pa' pb' ∧ (WhiteWins b' → WhiteWins b) := by
  cases l with
  | kn i m =>
    simp only [legOk] at hl
    split at hl
    · simp at hl
    rename_i V e
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨h1, h2, rfl⟩, h3⟩ := hl
    obtain rfl : v' = v := hv
    rcases h3 with ⟨h3, h4⟩ | ⟨h5, h6, h4⟩
    · obtain ⟨h5, h6, h7⟩ := both_sound h3
      obtain ⟨b', h8, h9⟩ := knights S (dist_le D v') (hV _ _ e) h7 h5 h6 h1 h2 h4 hb
      exact ⟨b', pa, pb, h8, h9⟩
    · obtain ⟨b', h8, h9⟩ := knightsN S (dist_le D v') (hV _ _ e) h5 h6 h1 h2 h4 hb
      exact ⟨b', pa, pb, h8, h9⟩
  | qu i z n k' =>
    simp only [legOk] at hl
    split at hl
    · simp at hl
    rename_i V e
    rw [Bool.and_eq_true] at hl
    obtain ⟨h5, h6, h7⟩ := both_sound hl.2
    exact queens S (hV _ _ e) h7 h5 h6 hl.1 hv hb

theorem way_sound (S : Field H g r0 D zs E h w zr rows) (hV : ∀ i v, views.get i = some v → Win g E v.x v.y v.ls)
    {q : WP} : ∀ (l : List (Leg × WP)) {p : WP} {ef : Option Slab} {b : Board} {pa pb : Square} {v v' : Cnt},
      wayOk g E D zr rows views p l ef q = true → Eff ef v v' → Live H g r0 zs h w (dist r0 D v) p b pa pb →
      ∃ b' pa' pb', Live H g r0 zs h w (dist r0 D v') q b' pa' pb' ∧ (WhiteWins b' → WhiteWins b) := by
  intro l
  induction l with
  | nil =>
    intro p ef b pa pb v v' hl hv hb
    simp only [wayOk, decide_eq_true_eq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    obtain rfl : v' = v := hv
    exact ⟨b, pa, pb, hb, id⟩
  | cons x rest ih =>
    intro p ef b pa pb v v' hl hv hb
    simp only [wayOk, Bool.or_eq_true, Bool.and_eq_true] at hl
    rcases hl with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
    · obtain ⟨b1, a1, c1, h3, h4⟩ := leg_sound S hV h1 (v := v) (v' := v) rfl hb
      obtain ⟨b2, a2, c2, h5, h6⟩ := ih h2 hv h3
      exact ⟨b2, a2, c2, h5, fun hw => h4 (h6 hw)⟩
    · obtain ⟨b1, a1, c1, h3, h4⟩ := leg_sound S hV h1 hv hb
      obtain ⟨b2, a2, c2, h5, h6⟩ := ih h2 (v := v') (v' := v') rfl h3
      exact ⟨b2, a2, c2, h5, fun hw => h4 (h6 hw)⟩

/-! ### All units together -/

/-- Where the king crosses a line of the tower, for each lane, with the knights beside him: rows are counted from 32 rows
below the line. `mid`: the meeting place, seen from its unit. -/
structure Path where
  gt : Bool → Port → (ℕ × ℕ) × Dif
  mid : WP

/-- The row of the picture that belongs to row 0 of the line. -/
def UK.off (len : ℕ) : UK → Bool → ℕ → ℕ
  | .mid, up, _ => if up then len else 0
  | .slab true _, _, d => if d = 0 then 0 else len
  | .slab false _, _, d => if d = 0 then len else 0

def Path.pos (P : Path) (u : UK) (len : ℕ) : Lab → WP
  | .broken | .meet => P.mid
  | .at up d p => ⟨((P.gt up p).1.1, (P.gt up p).1.2 + u.off len up d), (P.gt up p).2.up (u.off len up d), .home, .home⟩

/-- The unit has all ways that White needs. -/
structure Kit.Way (C : Ctx) (P : Path) (K : Kit) (views : Tr View) (rows : List (Bool × ℕ × ℕ)) : Prop where
  win : ∀ i v, views.get i = some v → Win C.g K.E v.x v.y v.ls
  ways : ∀ e ∈ K.u.edges, K.u.dead e.1 = false →
    ∃ l, wayOk C.g K.E C.D K.zr rows views (P.pos K.u K.len e.1) l e.2.1 (P.pos K.u K.len e.2.2) = true
  mate : ∀ up, K.u = .slab up .mate → ∃ l p v V s t, wayOk C.g K.E C.D K.zr rows views (P.pos K.u K.len (.at up 0 .s)) l none p = true ∧
    views.get v = some V ∧ both C.g K.E rows V p p = true ∧ kmate V.ls.raw (p.st C.g K.E V.x V.y V.ls) s t = true

/-- The tower with White's ways. `ht up j` is the row of the board that belongs to row 0 of line `j`. -/
structure Road (C : Ctx) (P : Path) (tw : Bool → List Slab) (H : Board) (r0 : Bool → ℤ) (zs : List (Bool × ℤ)) (w : ℤ)
    (K : ℕ → Option Kit) (h : ℕ → ℤ) (i : ℕ → ℕ) (ht : Bool → ℕ → ℤ) (hm : ℤ) : Prop where
  way : ∀ n κ, K n = some κ → ∃ views rows, κ.Way C P views rows ∧ Field H C.g r0 C.D zs κ.E (h n) w κ.zr rows
  cover : ∀ u j, UK.In tw j u → ∃ n κ, K n = some κ ∧ κ.u = u ∧ i n = j
  rows : ∀ n κ, K n = some κ → match κ.u with
    | .mid => h n = hm ∧ ht false 0 = h n ∧ ht true 0 = h n + κ.len
    | .slab true _ => ht true (i n) = h n ∧ ht true (i n + 1) = h n + κ.len
    | .slab false _ => ht false (i n + 1) = h n ∧ ht false (i n) = h n + κ.len

/-- The board shows a position of the abstract game. -/
def Path.At (C : Ctx) (P : Path) (H : Board) (r0 : Bool → ℤ) (zs : List (Bool × ℤ)) (w : ℤ) (ht : Bool → ℕ → ℤ) (hm : ℤ)
    (b : Board) : Big → Prop
  | .meet v => Real H C.g r0 zs hm w (dist r0 C.D v) P.mid.k P.mid.l P.mid.X P.mid.Y b
  | .tow up m => Real H C.g r0 zs (ht up m.i) w (dist r0 C.D m.v) (P.gt up m.p).1 (P.gt up m.p).2 .home .home b

variable {C : Ctx} {P : Path} {tw : Bool → List Slab} {K : ℕ → Option Kit} {i : ℕ → ℕ} {ht : Bool → ℕ → ℤ} {hm : ℤ}
  {h : ℕ → ℤ}

/-- Labels of a unit. -/
def UK.Own (l : Lab) : UK → Prop
  | .mid => l = .meet ∨ ∃ up p, l = .at up 0 p
  | .slab up _ => ∃ d p, l = .at up d p ∧ d ≤ 1

/-- The labels at the two ends of a step. -/
theorem edge_labels {u : UK} {a b : Lab} {ef : Option Slab} (he : (a, ef, b) ∈ u.edges) : ∀ l ∈ [a, b], u.Own l := by
  unfold UK.Own
  cases u with
  | mid =>
    simp only [UK.edges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
    rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  | slab up k =>
    simp only [UK.edges, List.mem_append] at he
    rcases he with he | he | he | he | he <;> split_ifs at he <;>
      simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at he <;> obtain ⟨rfl, rfl, rfl⟩ := he <;> simp

theorem Real.off {g : Geo} {r : Bool → ℤ} {k : ℕ × ℕ} {l : Dif} {n : ℕ} {h h' : ℤ} (e : h' = h + n) :
    Real H g r0 zs h' w r k l .home .home b ↔ Real H g r0 zs h w r (k.1, k.2 + n) (l.up n) .home .home b := by
  rw [e]; exact Real.up.symm

/-- The same position, seen from the unit and seen from the whole board. -/
theorem Road.seen (R : Road C P tw H r0 zs w K h i ht hm) {n : ℕ} {κ : Kit} (hn : K n = some κ) {a : Lab}
    (ha : κ.u.Own a) {v : Cnt} {x : Big} (hx : a.big (i n) v = some x)
    (hi : κ.u = .mid → i n = 0) :
    P.At C H r0 zs w ht hm b x ↔ Real H C.g r0 zs (h n) w (dist r0 C.D v) (P.pos κ.u κ.len a).k (P.pos κ.u κ.len a).l
      (P.pos κ.u κ.len a).X (P.pos κ.u κ.len a).Y b := by
  have h1 := R.rows n κ hn
  unfold UK.Own at ha
  cases hu : κ.u with
  | mid =>
    rw [hu] at h1 ha
    simp only at h1 ha
    rcases ha with rfl | ⟨up, p, rfl⟩
    · obtain rfl := Option.some.inj hx
      simp only [Path.At, Path.pos]
      rw [h1.1]
    · obtain rfl := Option.some.inj hx
      simp only [Path.At, Path.pos, hi hu]
      refine Real.off ?_
      cases up <;> simp [UK.off, h1.2.1, h1.2.2]
  | slab up k =>
    rw [hu] at h1 ha
    simp only at ha
    obtain ⟨d, p, rfl, hd⟩ := ha
    obtain rfl := Option.some.inj hx
    simp only [Path.At, Path.pos]
    refine Real.off ?_
    interval_cases d <;> cases up <;> simp only at h1 <;> simp [UK.off, h1.1, h1.2]

/-- **White's way.** From every position of the abstract game that can lead to the mate, White wins on the board. -/
theorem Road.white {h' : ℕ} {Ru : List Rule} (hR : ∀ ρ ∈ Ru, 0 < ρ.b ∧ 0 < ρ.a) {n0 : ℕ}
    (R : Road C P (towers h' Ru) H r0 zs w K h i ht hm) (hmid : P.mid.X.main = true ∧ P.mid.Y.main = true) {x z : Big}
    (hz : Mate (towers h' Ru) z) (hxz : ReflTransGen (BigStep (towers h' Ru)) x z)
    (h0 : ReflTransGen (BigStep (towers h' Ru)) (.meet (n0, 0)) x) (hb : P.At C H r0 zs w ht hm b x) : WhiteWins b := by
  have hmain : ∀ u len a, (P.pos u len a).X.main = true ∧ (P.pos u len a).Y.main = true := by
    intro u len a
    cases a with
    | «at» up d p => exact ⟨rfl, rfl⟩
    | _ => exact hmid
  induction hxz using ReflTransGen.head_induction_on generalizing b with
  | refl =>
    obtain ⟨up, j, v, rfl, h1⟩ := hz
    obtain ⟨n, κ, h2, h3, h4⟩ := R.cover (.slab up .mate) j h1
    obtain ⟨views, rows, hW, S⟩ := R.way n κ h2
    obtain ⟨l, p, vi, V, s, t, h5, h6, h7, h8⟩ := hW.mate up h3
    rw [R.seen (a := .at up 0 .s) (v := v) h2 (by rw [h3]; exact ⟨0, .s, rfl, by omega⟩) (by rw [h4]; rfl)
      (by rw [h3]; simp)] at hb
    obtain ⟨pa, pb, hL⟩ := live_of (hmain _ _ _).1 (hmain _ _ _).2 hb
    obtain ⟨b', pa', pb', h9, h10⟩ := way_sound S hW.win l h5 (v := v) (v' := v) rfl hL
    obtain ⟨h11, -, h12⟩ := both_sound h7
    exact h10 (mate_leg S (dist_le _ _) (hW.win _ _ h6) h12 h11 h8 h9)
  | @head x y hxy _ ih =>
    obtain ⟨u, j, a, a', ef, v, v', h1, h2, h3, h4, h5⟩ := edges_complete hxy
    obtain ⟨n, κ, h6, rfl, h7⟩ := R.cover u j h1
    obtain ⟨views, rows, hW, S⟩ := R.way n κ h6
    have h8 := edge_labels h2
    have h9 : κ.u = .mid → i n = 0 := by intro e; rw [e] at h1; rw [h7]; exact h1
    rw [← h7] at h4 h5
    rw [R.seen h6 (h8 a (by simp)) h4 h9] at hb
    obtain ⟨l, h10⟩ := hW.ways _ h2 (not_dead hR h0 h1 h2 (by rw [← h7]; exact h4))
    obtain ⟨pa, pb, hL⟩ := live_of (hmain _ _ _).1 (hmain _ _ _).2 hb
    obtain ⟨b', pa', pb', h11, h12⟩ := way_sound S hW.win l h10 h3 hL
    refine h12 (ih (h0.tail hxy) ?_)
    rw [R.seen h6 (h8 a' (by simp)) h5 h9]
    exact h11.real

end InfiniteChess
