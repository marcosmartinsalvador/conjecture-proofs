import conjectures.infinite_chess_undecidable.Black
import conjectures.infinite_chess_undecidable.Queen

/-!
# The planned steps of White's queens

From home on a row, across her column, on a second row, and home again: each step is one long diagonal, and nothing
stands on it.
-/

set_option linter.unusedSimpArgs false

namespace InfiniteChess

variable {H : Board} {g : Geo} {r0 : Bool → ℤ} {zs : List (Bool × ℤ)} {E : Pic} {h w : ℤ}

/-- The planned step of a queen to the line `e`. -/
def QK.next (z : Bool) : QK → LT → Option QK
  | .home, .row left c => if left = z then some (.l1 c) else none
  | .l1 c, .col z' up => if z' = z then (if up = z then some .home else some (.dn c)) else none
  | .dn c, .row left c' => if left = z then some (.l2 c c') else none
  | .l2 c c', .col z' up => if z' = z ∧ up = z then some (.sh c c') else none
  | _, _ => none

/-- Places on White's way. -/
def QK.main : QK → Bool
  | .home | .l1 _ | .dn _ | .l2 _ _ | .sh _ _ => true
  | _ => false

/-- What White needs of the board far away: pieces stand only near the tower, but for the pawns at the ends of rows and
the two pawns that stop a step below zero. The two queens never meet. -/
structure Wild (H : Board) (g : Geo) (r0 : Bool → ℤ) (D : ℕ) (zs : List (Bool × ℤ)) (w : ℤ) : Prop where
  rest : ∀ q, H q ≠ none → (-w ≤ q.1 ∧ q.1 ≤ w ∧ -w ≤ q.2 ∧ q.2 ≤ w) ∨ (∃ z ∈ zs, q = (zcol g r0 z, z.2)) ∨
    ∃ z, q = ((g.col z : ℤ) - sg z, sg z * (r0 z - 2 * D - 1))
  par : (g.s + r0 false + g.t + r0 true) % 2 = 1

theorem main_line {z : Bool} {q : QK} (h : q.main = true) : ∃ l, q.line z = some l := by
  cases q <;> simp [QK.main] at h <;> exact ⟨_, rfl⟩

theorem QK.At.main {z : Bool} {r : ℤ} {q : QK} {p : Square} (hq : q.main = true) (hp : q.At g h w z r (some p)) {l : LT}
    (hl : q.line z = some l) : p = l.pt g h (q.dist g h z r) := by
  cases q <;> simp [QK.main] at hq <;> obtain ⟨l', e1, e2⟩ := hp <;> rw [hl] at e1 <;> obtain rfl := Option.some.inj e1 <;>
    exact Option.some.inj e2

/-- A queen on White's way always stands on squares of one colour. -/
theorem main_par {z : Bool} {r : ℤ} {q : QK} {p : Square} (hq : q.main = true) (hp : q.At g h w z r (some p)) :
    (p.1 + p.2 - g.col z - r) % 2 = 0 := by
  obtain ⟨l, hl⟩ := main_line (z := z) hq
  rw [hp.main hq hl]
  cases q <;> simp [QK.main] at hq <;> simp only [QK.line, Option.some.injEq] at hl <;> subst hl <;>
    cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;> omega

/-- The rows of a place. -/
def QK.rows : QK → List ℕ
  | .l1 c | .dn c => [c]
  | .l2 c c' | .sh c c' => [c, c']
  | _ => []

/-- The way of a planned step. -/
theorem next_way (W : Wide g h w r) {z : Bool} {r0z : ℤ} {D : ℕ} {q q' : QK} {e : LT} (hn : q.next z e = some q')
    (hrow0 : ∀ c ∈ q.rows, (c : ℤ) + h ≤ w) (hrow : ∀ c ∈ q'.rows, (c : ℤ) + h ≤ w) {p p' : Square} (hp : q.At g h w z r (some p))
    (hp' : q'.At g h w z r (some p')) (hr : r0z ≤ r) (hD : 0 < D) (hD' : (D : ℤ) ≤ w) (hr0 : 100 * w ≤ r0z) (hpar : (r - r0z) % 2 = 0)
    (hsh : ∀ c c', q' = .sh c c' → r0z ≤ r + 2 * sg z * ((c' : ℤ) - c)) :
    ∃ d ∈ straight ∪ diagonal, ∃ n : ℕ, 0 < n ∧ p' = p + n • d ∧ ∀ m : ℕ, 0 < m → m < n →
      (w < (p + m • d).1 ∨ (p + m • d).1 < -w ∨ w < (p + m • d).2 ∨ (p + m • d).2 < -w) ∧
      ((p + m • d).1 + (p + m • d).2 - g.col z - r) % 2 = 0 ∧
      (∀ y, 0 ≤ y → y ≤ w → p + m • d ≠ ((g.col z : ℤ) - sg z * (r0z - sg z * y) - sg z, y)) ∧
      p + m • d ≠ ((g.col z : ℤ) - sg z, sg z * (r0z - 2 * D - 1)) ∧
      sg z * ((p + m • d).1 - g.col z) ≤ 0 := by
  have h1 := W.col_lt z
  have h2 := g.col_nonneg z
  have h3 := W.far
  have h4 := W.h0
  suffices key : ∃ (d1 d2 : ℤ) (n : ℕ), ((d1, d2) : Square) ∈ straight ∪ diagonal ∧ 0 < n ∧ (p'.1 = p.1 + n * d1 ∧ p'.2 = p.2 + n * d2) ∧
      ∀ m : ℤ, 0 < m → m < n → (w < p.1 + m * d1 ∨ p.1 + m * d1 < -w ∨ w < p.2 + m * d2 ∨ p.2 + m * d2 < -w) ∧
        (p.1 + m * d1 + (p.2 + m * d2) - g.col z - r) % 2 = 0 ∧
        (∀ y, 0 ≤ y → y ≤ w → ¬ (p.1 + m * d1 = (g.col z : ℤ) - sg z * (r0z - sg z * y) - sg z ∧ p.2 + m * d2 = y)) ∧
        ¬ (p.1 + m * d1 = (g.col z : ℤ) - sg z ∧ p.2 + m * d2 = sg z * (r0z - 2 * D - 1)) ∧
        sg z * (p.1 + m * d1 - g.col z) ≤ 0 by
    obtain ⟨d1, d2, n, hd, hn0, he, hm⟩ := key
    refine ⟨(d1, d2), hd, n, hn0, by ext <;> simp [he.1, he.2], fun m h5 h6 => ?_⟩
    obtain ⟨h7, h8, h9, h10, h11⟩ := hm m (by omega) (by omega)
    have e1 : p + m • ((d1, d2) : Square) = (p.1 + m * d1, p.2 + m * d2) := by
      ext <;> simp
    rw [e1]
    exact ⟨h7, h8, fun y hy hy' e => h9 y hy hy' (by rw [Prod.mk.injEq] at e; exact e), fun e => h10 (by
      rw [Prod.mk.injEq] at e; exact e), h11⟩
  have mk : ∀ N : ℤ, 0 < N → ∃ n : ℕ, (n : ℤ) = N := fun N hN => ⟨N.toNat, by omega⟩
  cases q with
  | home =>
    cases e with
    | row left c =>
      simp only [QK.next] at hn
      split_ifs at hn with h5
      have h5 := h5.symm
      subst h5
      obtain rfl := Option.some.inj hn
      have hc := hrow c (by simp [QK.rows])
      have e1 := hp.main rfl rfl
      have e2 := hp'.main rfl rfl
      obtain ⟨n, hn'⟩ := mk (r - sg z * (c + h)) (by cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] <;> omega)
      refine ⟨-sg z, -sg z, n, by cases z <;> decide, ?_, ?_, ?_⟩
      · cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] at hn' <;> omega
      · rw [e1, e2]
        cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] at hn' ⊢ <;> constructor <;> linarith
      · intro m h6 h7
        rw [e1]
        cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] at * <;>
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (rintro y - - ⟨h8, h9⟩; omega) | (rintro ⟨h8, h9⟩; omega) | skip
    | _ => simp [QK.next] at hn
  | l1 c =>
    cases e with
    | col z' up =>
      simp only [QK.next] at hn
      split_ifs at hn with h5 h8
      · have h5 := h5.symm
        subst h5
        have h8 := h8.symm
        subst h8
        obtain rfl := Option.some.inj hn
        have hc := hrow0 c (by simp [QK.rows])
        have e1 := hp.main rfl rfl
        have e2 := hp'.main rfl rfl
        obtain ⟨n, hn'⟩ := mk (r - sg z * (c + h)) (by cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] <;> omega)
        refine ⟨sg z, sg z, n, by cases z <;> decide, ?_, ?_, ?_⟩
        · cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] at hn' <;> omega
        · rw [e1, e2]
          cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] at hn' ⊢ <;> constructor <;> linarith
        · intro m h6 h7
          rw [e1]
          cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] at * <;>
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (rintro y - - ⟨h8, h9⟩; omega) | (rintro ⟨h8, h9⟩; omega) | skip
      · obtain rfl : up = !z := by cases up <;> cases z <;> simp_all
        have h5 := h5.symm
        subst h5
        obtain rfl := Option.some.inj hn
        have hc := hrow c (by simp [QK.rows])
        have e1 := hp.main rfl rfl
        have e2 := hp'.main rfl rfl
        obtain ⟨n, hn'⟩ := mk (r - sg z * (c + h)) (by cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] <;> omega)
        refine ⟨sg z, -sg z, n, by cases z <;> decide, ?_, ?_, ?_⟩
        · cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] at hn' <;> omega
        · rw [e1, e2]
          cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] at hn' ⊢ <;> constructor <;> linarith
        · intro m h6 h7
          rw [e1]
          cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] at * <;>
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (rintro y - - ⟨h8, h9⟩; omega) | (rintro ⟨h8, h9⟩; omega) | skip
    | _ => simp [QK.next] at hn
  | dn c =>
    cases e with
    | row left c' =>
      simp only [QK.next] at hn
      split_ifs at hn with h5
      have h5 := h5.symm
      subst h5
      obtain rfl := Option.some.inj hn
      have hc := hrow c (by simp [QK.rows])
      have hc' := hrow c' (by simp [QK.rows])
      have e1 := hp.main rfl rfl
      have e2 := hp'.main rfl rfl
      obtain ⟨n, hn'⟩ := mk (r + sg z * (c' - 2 * c - h)) (by cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] <;> omega)
      refine ⟨-sg z, sg z, n, by cases z <;> decide, ?_, ?_, ?_⟩
      · cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] at hn' <;> omega
      · rw [e1, e2]
        cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] at hn' ⊢ <;> constructor <;> linarith
      · intro m h6 h7
        rw [e1]
        cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] at * <;>
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (rintro y - - ⟨h8, h9⟩; omega) | (rintro ⟨h8, h9⟩; omega) | skip
    | _ => simp [QK.next] at hn
  | l2 c c' =>
    cases e with
    | col z' up =>
      simp only [QK.next] at hn
      split_ifs at hn with h5
      obtain ⟨h5, h8⟩ := h5
      have h5 := h5.symm
      subst h5
      have h8 := h8.symm
      subst h8
      obtain rfl := Option.some.inj hn
      have hc := hrow c (by simp [QK.rows])
      have hc' := hrow c' (by simp [QK.rows])
      have hs := hsh c c' rfl
      have e1 := hp.main rfl rfl
      have e2 := hp'.main rfl rfl
      obtain ⟨n, hn'⟩ := mk (r + sg z * (c' - 2 * c - h)) (by cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] <;> omega)
      refine ⟨sg z, sg z, n, by cases z <;> decide, ?_, ?_, ?_⟩
      · cases z <;> simp only [sg, Bool.false_eq_true, ↓reduceIte] at hn' <;> omega
      · rw [e1, e2]
        cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] at hn' ⊢ <;> constructor <;> linarith
      · intro m h6 h7
        rw [e1]
        cases z <;> simp only [LT.pt, QK.dist, sg, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte] at * <;>
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (rintro y - - ⟨h8, h9⟩; omega) | (rintro ⟨h8, h9⟩; omega) | skip
    | _ => simp [QK.next] at hn
  | _ => simp [QK.next] at hn

end InfiniteChess
