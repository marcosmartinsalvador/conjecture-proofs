import conjectures.planar_layout_area.Dya
import conjectures.planar_layout_area.Leaf
import conjectures.planar_layout_area.Rider

/-! Contacts of tiles: the marks of the pieces on the border of a square. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

/-- the tiles -/
abbrev Tl (l g : ℝ) (B : Finset Dq) := {W : Dq // ∃ p, In l p ∧ tl l g B p = W}

variable {l g : ℝ} {B : Finset Dq}

/-- the tile lies in the square `Q` -/
def Und (l g : ℝ) (B : Finset Dq) (Q : Dq) (W : Tl l g B) : Prop := ∃ p, In l p ∧ Q.Mem l p ∧ tl l g B p = W.1

/-- all squares above `Q` are split -/
def Vis (l g : ℝ) (B : Finset Dq) (Q : Dq) : Prop := Q.Ins ∧ ∀ p, Q.Mem l p → ∀ j < Q.j, Spl l g B (at' l j p)

theorem Tl.mem (T : Til l g B) (W : Tl l g B) {p : ℝ × ℝ} (h : W.1.Mem l p) : In l p ∧ tl l g B p = W.1 := by
  obtain ⟨W, q, hq, rfl⟩ := W
  exact ⟨h.ins T.hl (T.tl_ins hq), T.tl_same hq h⟩

theorem Tl.uniq (T : Til l g B) {W V : Tl l g B} {p : ℝ × ℝ} (h : W.1.Mem l p) (h' : V.1.Mem l p) : W = V :=
  Subtype.ext ((W.mem T h).2.symm.trans (V.mem T h').2)

theorem Tl.ins (T : Til l g B) (W : Tl l g B) : W.1.Ins := by
  obtain ⟨W, q, hq, rfl⟩ := W; exact T.tl_ins hq

/-- a tile that meets a visited square lies in it -/
theorem Und.sub (T : Til l g B) {Q : Dq} (hQ : Vis l g B Q) {W : Tl l g B} (h : Und l g B Q W) {q : ℝ × ℝ} (hq : W.1.Mem l q) : Q.Mem l q := by
  obtain ⟨p, h1, h2, h3⟩ := h
  have hj : Q.j ≤ W.1.j := by
    by_contra hh
    have := hQ.2 p h2 W.1.j (by omega)
    rw [← h3, T.tl_at h1] at this
    exact T.tl_ns h1 this
  have hq' := (W.mem T hq).1
  rw [mem_iff T.hl hq'.1.1 hq'.2.1, ← h2.at T.hl]
  refine at_anc T.hl hj ?_
  rw [hq.at T.hl, ← h3, T.tl_at h1]

/-- a side of the first tile touches the second place, `none` is the outside; `VC` for vertical lines (first place on the left), `HC` for horizontal ones (first place below) -/
structure VC (p q : Option (Tl l g B)) (m : Mark) : Prop where
  ver : m.ver = true
  q0 : 0 < m.q
  a : match p with
    | some W => W.1.X l + W.1.sd l = m.x ∧ W.1.Y l ≤ m.y - m.q ∧ m.y + m.q ≤ W.1.Y l + W.1.sd l
    | none => m.x = 0
  b : match q with
    | some W => W.1.X l = m.x ∧ W.1.Y l ≤ m.y - m.q ∧ m.y + m.q ≤ W.1.Y l + W.1.sd l
    | none => m.x = l

structure HC (p q : Option (Tl l g B)) (m : Mark) : Prop where
  ver : m.ver = false
  q0 : 0 < m.q
  a : match p with
    | some W => W.1.Y l + W.1.sd l = m.y ∧ W.1.X l ≤ m.x - m.q ∧ m.x + m.q ≤ W.1.X l + W.1.sd l
    | none => m.y = 0
  b : match q with
    | some W => W.1.Y l = m.y ∧ W.1.X l ≤ m.x - m.q ∧ m.x + m.q ≤ W.1.X l + W.1.sd l
    | none => m.y = l

/-- the contact is on the side `s` of the first place -/
def Cn (p q : Option (Tl l g B)) (m : Mark) : Side → Prop
  | .L => VC q p m
  | .R => VC p q m
  | .B => HC q p m
  | .T => HC p q m

/-- the coordinate along the line -/
def Mark.t (m : Mark) : ℝ := if m.ver then m.y else m.x

def Dq.sq (l : ℝ) (Q : Dq) : Sq := ⟨Q.X l, Q.Y l, Q.sd l⟩

theorem X_nonneg (hl : 0 < l) (Q : Dq) : 0 ≤ Q.X l := by have := Q.sd_pos hl; unfold X; positivity
theorem Y_nonneg (hl : 0 < l) (Q : Dq) : 0 ≤ Q.Y l := by have := Q.sd_pos hl; unfold Y; positivity

theorem X_le (hl : 0 < l) {Q : Dq} (h : Q.Ins) : Q.X l + Q.sd l ≤ l ∧ Q.Y l + Q.sd l ≤ l := by
  have h2 : (0 : ℝ) < 2 ^ Q.j := by positivity
  have key : ∀ i : ℕ, i < 2 ^ Q.j → i * Q.sd l + Q.sd l ≤ l := by
    intro i hi
    have : (i : ℝ) + 1 ≤ 2 ^ Q.j := by exact_mod_cast hi
    unfold sd
    calc (i : ℝ) * (l / 2 ^ Q.j) + l / 2 ^ Q.j = (i + 1) * (l / 2 ^ Q.j) := by ring
      _ ≤ 2 ^ Q.j * (l / 2 ^ Q.j) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = l := by field_simp
  exact ⟨key _ h.1, key _ h.2⟩

/-- the corners of a tile in a square lie in the closed square -/
theorem Und.box (T : Til l g B) {Q : Dq} (hQ : Vis l g B Q) {W : Tl l g B} (h : Und l g B Q W) :
    Q.X l ≤ W.1.X l ∧ W.1.X l + W.1.sd l ≤ Q.X l + Q.sd l ∧ Q.Y l ≤ W.1.Y l ∧ W.1.Y l + W.1.sd l ≤ Q.Y l + Q.sd l := by
  have s0 := W.1.sd_pos T.hl
  have a := h.sub T hQ (q := (W.1.X l, W.1.Y l)) ⟨⟨le_rfl, by simpa using s0⟩, le_rfl, by simpa using s0⟩
  refine ⟨a.1.1, ?_, a.2.1, ?_⟩
  · by_contra hh
    have hh := not_le.1 hh
    have := h.sub T hQ (q := (Q.X l + Q.sd l, W.1.Y l)) ⟨⟨a.1.2.le, hh⟩, le_rfl, by simpa using s0⟩
    exact lt_irrefl _ this.1.2
  · by_contra hh
    have hh := not_le.1 hh
    have := h.sub T hQ (q := (W.1.X l, Q.Y l + Q.sd l)) ⟨⟨le_rfl, by simpa using s0⟩, a.2.2.le, hh⟩
    exact lt_irrefl _ this.2.2

/-- a contact between a tile in `Q` and a place outside is on the border of `Q` -/
theorem Cn.on (T : Til l g B) {Q : Dq} (hQ : Vis l g B Q) {W : Tl l g B} (h : Und l g B Q W) {q : Option (Tl l g B)} (hq : ∀ V, q = some V → ¬ Und l g B Q V) {m : Mark} {s : Side} (hC : Cn (some W) q m s) : On (Q.sq l) m s := by
  obtain ⟨b1, b2, b3, b4⟩ := h.box T hQ
  have qi := X_le T.hl hQ.1
  have x0 := X_nonneg T.hl Q
  have y0 := Y_nonneg T.hl Q
  have s0 := W.1.sd_pos T.hl
  have out : ∀ V, q = some V → ∀ p, Q.Mem l p → V.1.Mem l p → False := fun V hV p h1 h2 => hq V hV ⟨p, (V.mem T h2).1, h1, (V.mem T h2).2⟩
  cases s <;> obtain ⟨c1, c2, c3, c4⟩ := hC <;> unfold On Dq.sq <;> simp only at c3 c4 ⊢
  · refine ⟨c1, ?_, by linarith, by linarith⟩
    rw [← c4.1]
    rcases q with _ | V
    · simp only at c3; linarith
    · simp only at c3
      have v0 := V.1.sd_pos T.hl
      refine le_antisymm ?_ b1
      by_contra hh
      have hh := not_le.1 hh
      exact out V rfl (max (Q.X l) (V.1.X l), m.y) ⟨⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩, by simp only; linarith, by simp only; linarith⟩
        ⟨⟨le_max_right _ _, max_lt (by linarith) (by linarith)⟩, by simp only; linarith, by simp only; linarith⟩
  · refine ⟨c1, ?_, by linarith, by linarith⟩
    rw [← c3.1]
    rcases q with _ | V
    · simp only at c4; linarith
    · simp only at c4
      have v0 := V.1.sd_pos T.hl
      refine le_antisymm b2 ?_
      by_contra hh
      have hh := not_le.1 hh
      exact out V rfl (V.1.X l, m.y) ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
        ⟨⟨le_rfl, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
  · refine ⟨c1, ?_, by linarith, by linarith⟩
    rw [← c4.1]
    rcases q with _ | V
    · simp only at c3; linarith
    · simp only at c3
      have v0 := V.1.sd_pos T.hl
      refine le_antisymm ?_ b3
      by_contra hh
      have hh := not_le.1 hh
      exact out V rfl (m.x, max (Q.Y l) (V.1.Y l)) ⟨⟨by simp only; linarith, by simp only; linarith⟩, le_max_left _ _, max_lt (by linarith) (by linarith)⟩
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, le_max_right _ _, max_lt (by linarith) (by linarith)⟩
  · refine ⟨c1, ?_, by linarith, by linarith⟩
    rw [← c3.1]
    rcases q with _ | V
    · simp only at c4; linarith
    · simp only at c4
      have v0 := V.1.sd_pos T.hl
      refine le_antisymm b4 ?_
      by_contra hh
      have hh := not_le.1 hh
      exact out V rfl (m.x, V.1.Y l) ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, le_rfl, by simp only; linarith⟩

/-- contacts on the same line that overlap are equal -/
theorem VC.uniq (T : Til l g B) {p q p' q' : Option (Tl l g B)} {m m' : Mark} (h : VC p q m) (h' : VC p' q' m') (hx : m.x = m'.x) (hy : |m.y - m'.y| < m.q + m'.q) : p = p' ∧ q = q' := by
  obtain ⟨-, a2, a3, a4⟩ := h
  obtain ⟨-, b2, b3, b4⟩ := h'
  obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y, m.y - m.q ≤ y ∧ y < m.y + m.q ∧ m'.y - m'.q ≤ y ∧ y < m'.y + m'.q := by
    have := abs_lt.1 hy
    exact ⟨max (m.y - m.q) (m'.y - m'.q), le_max_left _ _, max_lt (by linarith) (by linarith), le_max_right _ _, max_lt (by linarith) (by linarith)⟩
  constructor
  · rcases p with _ | W <;> rcases p' with _ | V <;> simp only at a3 b3
    · rfl
    · have := V.1.sd_pos T.hl; have := X_nonneg T.hl V.1; linarith
    · have := W.1.sd_pos T.hl; have := X_nonneg T.hl W.1; linarith
    · have v0 := V.1.sd_pos T.hl; have w0 := W.1.sd_pos T.hl
      refine congrArg some (Tl.uniq T (p := (max (W.1.X l) (V.1.X l), y)) ⟨⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩, by simp only; linarith, by simp only; linarith⟩
        ⟨⟨le_max_right _ _, max_lt (by linarith) (by linarith)⟩, by simp only; linarith, by simp only; linarith⟩)
  · rcases q with _ | W <;> rcases q' with _ | V <;> simp only at a4 b4
    · rfl
    · have := V.1.sd_pos T.hl; have := (X_le T.hl (V.ins T)).1; linarith
    · have := W.1.sd_pos T.hl; have := (X_le T.hl (W.ins T)).1; linarith
    · have v0 := V.1.sd_pos T.hl; have w0 := W.1.sd_pos T.hl
      exact congrArg some (Tl.uniq T (p := (m.x, y)) ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩)

theorem HC.uniq (T : Til l g B) {p q p' q' : Option (Tl l g B)} {m m' : Mark} (h : HC p q m) (h' : HC p' q' m') (hx : m.y = m'.y) (hy : |m.x - m'.x| < m.q + m'.q) : p = p' ∧ q = q' := by
  obtain ⟨-, a2, a3, a4⟩ := h
  obtain ⟨-, b2, b3, b4⟩ := h'
  obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y, m.x - m.q ≤ y ∧ y < m.x + m.q ∧ m'.x - m'.q ≤ y ∧ y < m'.x + m'.q := by
    have := abs_lt.1 hy
    exact ⟨max (m.x - m.q) (m'.x - m'.q), le_max_left _ _, max_lt (by linarith) (by linarith), le_max_right _ _, max_lt (by linarith) (by linarith)⟩
  constructor
  · rcases p with _ | W <;> rcases p' with _ | V <;> simp only at a3 b3
    · rfl
    · have := V.1.sd_pos T.hl; have := Y_nonneg T.hl V.1; linarith
    · have := W.1.sd_pos T.hl; have := Y_nonneg T.hl W.1; linarith
    · have v0 := V.1.sd_pos T.hl; have w0 := W.1.sd_pos T.hl
      refine congrArg some (Tl.uniq T (p := (y, max (W.1.Y l) (V.1.Y l))) ⟨⟨by simp only; linarith, by simp only; linarith⟩, le_max_left _ _, max_lt (by linarith) (by linarith)⟩
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, le_max_right _ _, max_lt (by linarith) (by linarith)⟩)
  · rcases q with _ | W <;> rcases q' with _ | V <;> simp only at a4 b4
    · rfl
    · have := V.1.sd_pos T.hl; have := (X_le T.hl (V.ins T)).2; linarith
    · have := W.1.sd_pos T.hl; have := (X_le T.hl (W.ins T)).2; linarith
    · have v0 := V.1.sd_pos T.hl; have w0 := W.1.sd_pos T.hl
      exact congrArg some (Tl.uniq T (p := (y, m.y)) ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩)

end PlanarLayout
