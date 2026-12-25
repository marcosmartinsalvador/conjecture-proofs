import conjectures.infinite_chess_undecidable.Ways

/-!
# White's plan, one leg at a time

A leg is a walk with the knights in one window, or one step of a queen. `leg_sound`: from the first position of a
leg White can force the second.
-/

namespace InfiniteChess

variable {H : Board} {g : Geo} {r0 : Bool → ℤ} {zs : List (Bool × ℤ)} {E : Pic} {h w : ℤ}

/-- The board without White's knights: these pieces never move. -/
def fr (H : Board) : Board := fun q => if H q = some (true, .knight) then none else H q

theorem fr_some {q : Square} {p : Piece} : fr H q = some p ↔ H q = some p ∧ p ≠ (true, .knight) := by
  unfold fr
  split_ifs with h1
  · rw [h1]
    constructor
    · intro h2; simp at h2
    · rintro ⟨h2, h3⟩; exact absurd (Option.some.inj h2).symm h3
  · exact ⟨fun h2 => ⟨h2, by rintro rfl; exact h1 h2⟩, fun h2 => h2.1⟩

/-- A position on White's way: both queens far away, and only knights have moved. -/
structure WP where
  k : ℕ × ℕ
  l : Dif
  X : QK
  Y : QK
  deriving DecidableEq

def loose (g : Geo) (E : Pic) (a b : ℕ) : Prop := a < g.m ∧ b < E.length ∧ (E.sq a b = 0 ∨ E.sq a b = 10)

instance (g : Geo) (E : Pic) (a b : ℕ) : Decidable (loose g E a b) := by unfold loose; infer_instance

def WP.Tame (g : Geo) (E : Pic) (p : WP) : Prop :=
  p.X.main = true ∧ p.Y.main = true ∧ loose g E p.k.1 p.k.2 ∧ ∀ d ∈ p.l, (d.2.2 = 0 ∨ d.2.2 = 10) ∧ loose g E d.1 d.2.1

instance (g : Geo) (E : Pic) (p : WP) : Decidable (p.Tame g E) := by unfold WP.Tame; infer_instance

theorem loose.sq (S : Site H g r0 zs E h w) {a b : ℕ} (h1 : loose g E a b) :
    H ((a : ℤ), (b : ℤ) + h) = none ∨ H ((a : ℤ), (b : ℤ) + h) = some (true, .knight) := by
  obtain ⟨h1, h2, h3⟩ := h1
  rw [S.fits a b h1 h2]
  rcases h3 with h3 | h3 <;> rw [h3]
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem frame_of (S : Site H g r0 zs E h w) {p : WP} (hp : p.Tame g E) {A B : Option Square}
    (hA : ∀ q, A = some q → H q = none) (hB : ∀ q, B = some q → H q = none) :
    Frame (fr H) (brd H h ((p.k.1, p.k.2, 6) :: p.l) A B) := by
  obtain ⟨-, -, hk, hl⟩ := hp
  have key : ∀ q c, Dif.look h ((p.k.1, p.k.2, 6) :: p.l) q = some c →
      (c = 0 ∨ c = 10 ∨ c = 6) ∧ (H q = none ∨ H q = some (true, .knight)) := by
    intro q c hc
    obtain ⟨d, h1, rfl, h2⟩ := Dif.look_mem hc
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact ⟨Or.inr (Or.inr h2.symm), hk.sq S⟩
    · obtain ⟨h3, h4⟩ := hl d h1
      rw [h2] at h3
      exact ⟨by tauto, h4.sq S⟩
  constructor
  · intro q x hx
    rw [fr_some] at hx
    unfold brd
    rw [ite_eq_right]
    · cases e : Dif.look h ((p.k.1, p.k.2, 6) :: p.l) q with
      | none => exact hx.1
      | some c =>
        exfalso
        rcases (key q c e).2 with h1 | h1 <;> rw [h1] at hx
        · simp at hx
        · exact hx.2 (Option.some.inj hx.1).symm
    · rintro (h1 | h1)
      · rw [hA q h1] at hx; simp at hx
      · rw [hB q h1] at hx; simp at hx
  · intro q kd hq hkd
    unfold brd at hq
    split_ifs at hq
    · simp at hq
    · cases e : Dif.look h ((p.k.1, p.k.2, 6) :: p.l) q with
      | none => rw [e] at hq; exact fr_some.2 ⟨hq, by simp⟩
      | some c =>
        rw [e] at hq
        exfalso
        rcases (key q c e).1 with rfl | rfl | rfl <;> simp [dec] at hq
        exact hkd hq.symm
  · intro q hq
    unfold brd at hq
    split_ifs at hq
    · simp at hq
    · cases e : Dif.look h ((p.k.1, p.k.2, 6) :: p.l) q with
      | none => rw [e] at hq; exact fr_some.2 ⟨hq, by simp⟩
      | some c =>
        rw [e] at hq
        exfalso
        rcases (key q c e).1 with rfl | rfl | rfl <;> simp [dec] at hq

/-- No black piece can come to the square `q`. -/
def Shut (F : Board) (q : Square) : Prop := ∀ u kd, F u = some (false, kd) →
  if kd = .pawn then q ≠ u + (0, -1) else ¬ Attacks F u q (false, kd)

/-- Everything White needs of the board, seen from one unit: `rows` are parts of rows (to the left up to a column, or
to the right from it) where Black cannot step in. -/
structure Field (H : Board) (g : Geo) (r0 : Bool → ℤ) (D : ℕ) (zs : List (Bool × ℤ)) (E : Pic) (h w : ℤ)
    (zr : List (Bool × ℕ)) (rows : List (Bool × ℕ × ℕ)) : Prop where
  site : Site H g r0 zs E h w
  wild : Wild H g r0 D zs w
  pos : 0 < D
  Dw : (D : ℤ) ≤ w
  low : ∀ z, H ((g.col z : ℤ) - sg z, sg z * (r0 z - 2 * D - 1)) = some (true, .pawn)
  cols : ∀ z y, Shut (fr H) ((g.col z : ℤ), y)
  rows : ∀ e ∈ rows, ∀ x : ℤ, (if e.1 then x ≤ e.2.2 else (e.2.2 : ℤ) ≤ x) → Shut (fr H) (x, (e.2.1 : ℤ) + h)
  zr : ∀ z : Bool, ∀ c : ℕ, c < E.length → (z, (c : ℤ) + h) ∈ zs → (z, c) ∈ zr

/-- White's window: its lines are columns, or rows where Black cannot step in. -/
def shutLine (rows : List (Bool × ℕ × ℕ)) (x : ℕ) (e : ℕ × LT) : Bool :=
  match e.2 with
  | .col _ _ => true
  | .row left c => rows.any fun r => r.1 = left ∧ r.2.1 = c ∧
      if left then x + e.1 % 32 + 2 ≤ r.2.2 else r.2.2 + 2 ≤ x + e.1 % 32
  | .blk _ _ _ => false

variable {D : ℕ} {zr : List (Bool × ℕ)} {rows : List (Bool × ℕ × ℕ)}

theorem Field.calm (S : Field H g r0 D zs E h w zr rows) {x y : ℕ} {ls : TLines} (hW : Win g E x y ls)
    (hl : ∀ e ∈ ls, shutLine rows x e = true) : Calm (fr H) ls.raw (corner h x y) where
  kinds := by
    intro q p hq
    obtain ⟨h1, h2⟩ := fr_some.1 hq
    exact ⟨h2, by rintro rfl; exact S.site.plain.queen q h1, by rintro rfl; exact S.site.plain.king q h1⟩
  lines := by
    intro l' hl' n q hq u kd hu
    obtain ⟨⟨i, l⟩, he, rfl⟩ := List.mem_map.1 hl'
    suffices hs : Shut (fr H) q from hs u kd hu
    obtain ⟨-, -, -, h4⟩ := hW.ok _ he
    have h5 := hl _ he
    simp only [pos_corner] at hq
    unfold shutLine at h5
    cases l with
    | col z up =>
      simp only at h4
      have : q = ((g.col z : ℤ), q.2) := by
        ext
        · rw [hq]; cases up <;> simp [LT.dir, vec, ← h4]
        · rfl
      rw [this]; exact S.cols z _
    | row left c =>
      simp only [List.any_eq_true, decide_eq_true_eq] at h4 h5
      obtain ⟨r, hr, h5, h6, h7⟩ := h5
      have : q = (q.1, (r.2.1 : ℤ) + h) := by
        ext
        · rfl
        · rw [hq]; cases left <;> simp [LT.dir, vec, h6, ← h4.1]
      rw [this]
      refine S.rows r hr _ ?_
      rw [h5, hq]
      cases left <;> simp [LT.dir, vec] at h7 ⊢ <;> omega
    | blk left c p => simp at h5

theorem Field.guard (S : Field H g r0 D zs E h w zr rows) (o : Square) : Guard (fr H) o := by
  refine Box.guard (c := g.c) ⟨fun q hq => ?_, fun q hq => S.site.king q (fr_some.1 hq).1⟩
  have h1 := S.site.box q hq
  unfold fr
  rw [h1, ite_eq_right]
  unfold boxVal
  split_ifs <;> simp

/-- Far out no black pawn attacks anything. -/
theorem Field.far_pawn (S : Field H g r0 D zs E h w zr rows) {q : Square}
    (hq : w + 1 < q.1 ∨ q.1 < -w - 1 ∨ w + 1 < q.2 ∨ q.2 < -w - 1) :
    ∀ u, fr H u = some (false, .pawn) → ¬ Attacks (fr H) u q (false, .pawn) := by
  intro u hu ha
  have h1 := (fr_some.1 hu).1
  rcases S.wild.rest u (by rw [h1]; simp) with h2 | ⟨z, hz, h2⟩ | ⟨z, h2⟩
  · rcases ha with ha | ha <;> rw [sub_eq_iff_eq_add] at ha <;> rw [ha] at hq <;>
      simp only [Prod.fst_add, Prod.snd_add, forward, Bool.false_eq_true, ↓reduceIte] at hq <;> omega
  · rw [h2, S.site.pawn z hz] at h1; simp at h1
  · rw [h2, S.low z] at h1; simp at h1

theorem main_far (S : Site H g r0 zs E h w) {z : Bool} {r : ℤ} (hr : r0 z ≤ r) {q : QK} (hq : q.main = true)
    (hrow : ∀ c ∈ q.rows, c < E.length) {p : Square} (hp : q.At g h w z r (some p)) :
    w + 1 < p.1 ∨ p.1 < -w - 1 ∨ w + 1 < p.2 ∨ p.2 < -w - 1 := by
  obtain ⟨l, hl⟩ := main_line (z := z) hq
  have h1 := S.w_pos
  have h2 := S.len
  have h3 := (S.wide z).mono hr
  have hn : q.Near h w := by
    cases q <;> simp [QK.main] at hq <;> simp only [QK.Near] <;> simp [QK.rows] at hrow <;> omega
  obtain ⟨d, h4, h5, h6, -⟩ := hp.far h3 hn hl
  have hd : 50 * w ≤ d := by
    have := h3.far
    have h7 : q.lvl = 6 := by cases q <;> simp [QK.main] at hq <;> rfl
    rw [h7, abs_le] at h4; push_cast at h4; omega
  rw [h5]
  cases l with
  | col z up => cases up <;> simp only [LT.pt, Bool.false_eq_true, ↓reduceIte] <;> omega
  | row left c => cases left <;> simp only [LT.pt, Bool.false_eq_true, ↓reduceIte] <;> omega
  | blk b c p => exact absurd rfl (h6 b c p)

end InfiniteChess
