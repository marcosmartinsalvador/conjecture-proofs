import conjectures.infinite_chess_undecidable.Game

/-!
# Two small checks of the rules in `Statement.lean`

`mate_in_one`: White has rooks on the rows above and below Black's king, brings a third one on to the
king's own row, and wins. `bare_kings`: with the two kings alone White never wins.
-/

namespace InfiniteChess

theorem mem_of_ofList {l : List (Square × Piece)} {s : Square} {p : Piece} (h : ofList l s = some p) : (s, p) ∈ l := by
  induction l with
  | nil => simp [ofList] at h
  | cons x l ih =>
    unfold ofList at h ih
    rw [List.lookup_cons] at h
    by_cases e : (s == x.1) = true
    · rw [e] at h; have := eq_of_beq e; subst this; cases h; exact List.mem_cons_self
    · rw [Bool.not_eq_true] at e; rw [e] at h; exact List.mem_cons_of_mem _ (ih h)

/-- White: rooks on `(10,1)`, `(10,-1)`, `(12,5)`, the king on `(0,50)`; Black: the king on `(0,0)`. -/
def rooks : List (Square × Piece) :=
  [((0, 0), (false, .king)), ((10, 1), (true, .rook)), ((10, -1), (true, .rook)),
    ((12, 5), (true, .rook)), ((0, 50), (true, .king))]

/-- A rook on a row attacks every square of it, up to the next piece. -/
theorem rook_row {b : Board} {x y : ℤ} {n : ℕ} (hn : 0 < n) (h : ∀ m : ℕ, 0 < m → m < n → b (x - m, y) = none) :
    Attacks b (x, y) (x - n, y) (true, .rook) := by
  refine ⟨(-1, 0), by simp [straight], n, hn, by ext <;> simp [sub_eq_add_neg], fun m h0 h1 => ?_⟩
  have : ((x, y) : Square) + m • ((-1, 0) : Square) = (x - m, y) := by ext <;> simp [sub_eq_add_neg]
  rw [this]; exact h m h0 h1

theorem rooks_some {s : Square} {p : Piece} (h : move (ofList rooks) (12, 5) (12, 0) s = some p) :
    (s, p) ∈ ((((12, 0), (true, .rook)) :: rooks : List (Square × Piece))) := by
  unfold move at h
  by_cases h1 : s = (12, 0)
  · subst h1; rw [Function.update_self] at h
    have h3 : ofList rooks (12, 5) = some (true, .rook) := by decide
    rw [h3] at h; cases h; exact List.mem_cons_self
  · rw [Function.update_of_ne h1] at h
    by_cases h2 : s = (12, 5)
    · subst h2; simp at h
    · rw [Function.update_of_ne h2] at h
      exact List.mem_cons_of_mem _ (mem_of_ofList h)

theorem white_safe {b : Board} {k : Square} (hk : ∀ s, b s = some (true, .king) → s = k)
    (hb : ∀ s p, b s = some (false, p) → p = .king ∧ k - s ∉ straight ∪ diagonal) : ¬ InCheck b true := by
  rintro ⟨k', s, p, h1, h2, h3⟩
  obtain rfl := hk k' h1
  obtain ⟨rfl, h⟩ := hb s p h2
  exact h h3

/-- White, to move, brings the third rook to `(12,0)`: checkmate. -/
theorem mate_in_one : WhiteWins (ofList rooks) := by
  refine wins_mate _ (12, 5) (12, 0) ⟨.rook, by decide, fun k' => by
    have : ofList rooks (12, 0) = none := by decide
    rw [this]; simp, ?_, ?_⟩ ?_ ?_
  · rw [ite_eq_right (by decide)]
    refine ⟨(0, -1), by simp [straight], 5, by omega, by decide, fun m h0 h1 => ?_⟩
    interval_cases m <;> decide
  · refine white_safe (k := (0, 50)) (fun s h => ?_) fun s p h => ?_
    · have := rooks_some h; simpa [rooks] using this
    · have := rooks_some h
      simp only [rooks, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      have e : s = (0, 0) ∧ p = .king := by simpa using this
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨rfl, by decide⟩
  · refine ⟨(0, 0), (12, 0), .rook, by decide, by decide, ?_⟩
    refine rook_row (x := 12) (n := 12) (by omega) fun m h0 h1 => ?_
    interval_cases m <;> decide
  · rintro u v ⟨k, hk, -, ha, hc⟩
    have := rooks_some hk
    have e : u = (0, 0) ∧ k = .king := by simpa [rooks] using this
    obtain ⟨rfl, rfl⟩ := e
    rw [ite_eq_right (by decide)] at ha
    have ha : v - (0, 0) ∈ straight ∪ diagonal := ha
    have hv : v = v - (0, 0) := by ext <;> simp
    rw [hv] at hc
    generalize v - (0, 0) = w at ha hc
    apply hc
    have R (s : Square) (n : ℕ) (h1 : 0 < n) (h2 : w = (s.1 - n, s.2))
        (h3 : move (move (ofList rooks) (12, 5) (12, 0)) (0, 0) w w = some (false, .king))
        (h4 : move (move (ofList rooks) (12, 5) (12, 0)) (0, 0) w s = some (true, .rook))
        (h5 : ∀ m : ℕ, 0 < m → m < n → move (move (ofList rooks) (12, 5) (12, 0)) (0, 0) w (s.1 - m, s.2) = none) :
        InCheck (move (move (ofList rooks) (12, 5) (12, 0)) (0, 0) w) false :=
      ⟨w, s, .rook, h3, h4, by have := rook_row h1 h5; rwa [← h2] at this⟩
    simp only [straight, diagonal, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact R (12, 0) 11 (by omega) (by decide) (by decide) (by decide) fun m h0 h1 => by interval_cases m <;> decide
    · exact R (12, 0) 13 (by omega) (by decide) (by decide) (by decide) fun m h0 h1 => by interval_cases m <;> decide
    · exact R (10, 1) 10 (by omega) (by decide) (by decide) (by decide) fun m h0 h1 => by interval_cases m <;> decide
    · exact R (10, -1) 10 (by omega) (by decide) (by decide) (by decide) fun m h0 h1 => by interval_cases m <;> decide
    · exact R (10, 1) 9 (by omega) (by decide) (by decide) (by decide) fun m h0 h1 => by interval_cases m <;> decide
    · exact R (10, -1) 9 (by omega) (by decide) (by decide) (by decide) fun m h0 h1 => by interval_cases m <;> decide
    · exact R (10, 1) 11 (by omega) (by decide) (by decide) (by decide) fun m h0 h1 => by interval_cases m <;> decide
    · exact R (10, -1) 11 (by omega) (by decide) (by decide) (by decide) fun m h0 h1 => by interval_cases m <;> decide

/-- The two kings, on `w` (White) and `k` (Black), and nothing else. -/
def Kings (w k : Square) (b : Board) : Prop :=
  b w = some (true, .king) ∧ b k = some (false, .king) ∧ ∀ s, s ≠ w → s ≠ k → b s = none

theorem near_iff {d : Square} : d ∈ straight ∪ diagonal ↔ d ≠ 0 ∧ -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
  obtain ⟨x, y⟩ := d
  simp only [straight, diagonal, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq, Prod.mk_eq_zero]
  omega

theorem near_symm {a b : Square} (h : a - b ∈ straight ∪ diagonal) : b - a ∈ straight ∪ diagonal := by
  rw [near_iff] at h ⊢
  refine ⟨fun e => h.1 (sub_eq_zero.2 (sub_eq_zero.1 e).symm), ?_⟩
  have h := h.2
  simp only [Prod.fst_sub, Prod.snd_sub] at h ⊢; omega

theorem Kings.some {w k s : Square} {b : Board} {p : Piece} (h : Kings w k b) (hs : b s = some p) :
    (s = w ∧ p = (true, .king)) ∨ (s = k ∧ p = (false, .king)) := by
  by_cases h1 : s = w
  · subst h1; rw [h.1] at hs; cases hs; exact Or.inl ⟨rfl, rfl⟩
  · by_cases h2 : s = k
    · subst h2; rw [h.2.1] at hs; cases hs; exact Or.inr ⟨rfl, rfl⟩
    · rw [h.2.2 s h1 h2] at hs; cases hs

theorem Kings.check {w k : Square} {b : Board} (h : Kings w k b) (c : Bool) : InCheck b c ↔ w - k ∈ straight ∪ diagonal := by
  have sy : w - k ∈ straight ∪ diagonal ↔ k - w ∈ straight ∪ diagonal := ⟨near_symm, near_symm⟩
  constructor
  · rintro ⟨k', s, p, h1, h2, h3⟩
    rcases h.some h1 with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;> rcases h.some h2 with ⟨rfl, e2⟩ | ⟨rfl, e2⟩ <;> cases c <;> simp_all [Attacks]
  · intro hn
    cases c
    · exact ⟨k, w, .king, h.2.1, h.1, sy.1 hn⟩
    · exact ⟨w, k, .king, h.1, h.2.1, hn⟩

theorem Kings.white {w k v : Square} {b : Board} (h : Kings w k b) (hv : v ≠ k) (hw : w ≠ k) : Kings v k (move b w v) := by
  refine ⟨by rw [move, Function.update_self, h.1], ?_, fun s h1 h2 => ?_⟩
  · rw [move, Function.update_of_ne hv.symm, Function.update_of_ne hw.symm, h.2.1]
  · rw [move, Function.update_of_ne h1]
    by_cases h3 : s = w
    · rw [h3, Function.update_self]
    · rw [Function.update_of_ne h3, h.2.2 s h3 h2]

theorem Kings.black {w k v : Square} {b : Board} (h : Kings w k b) (hv : v ≠ w) (hw : w ≠ k) : Kings w v (move b k v) := by
  refine ⟨?_, by rw [move, Function.update_self, h.2.1], fun s h1 h2 => ?_⟩
  · rw [move, Function.update_of_ne hv.symm, Function.update_of_ne hw, h.1]
  · rw [move, Function.update_of_ne h2]
    by_cases h3 : s = k
    · rw [h3, Function.update_self]
    · rw [Function.update_of_ne h3, h.2.2 s h1 h3]

/-- With the two kings alone, on squares that are neither equal nor neighbours, White cannot win. -/
theorem bare_kings (w k : Square) (hw : w ≠ k) (hn : w - k ∉ straight ∪ diagonal) :
    ¬ WhiteWins (ofList [(w, (true, .king)), (k, (false, .king))]) := by
  intro h
  refine not_wins (fun b => ∃ w k : Square, w ≠ k ∧ w - k ∉ straight ∪ diagonal ∧ Kings w k b) ?_ _ h ⟨w, k, hw, hn, ?_, ?_, ?_⟩
  · rintro b ⟨w, k, hw, hn, hb⟩ s t ⟨q, h1, h2, h3, h4⟩
    rcases hb.some h1 with ⟨rfl, e⟩ | ⟨rfl, e⟩
    swap
    · simp at e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    rw [ite_eq_right (by decide)] at h3
    have h3 : t - s ∈ straight ∪ diagonal := h3
    have htk : t ≠ k := by rintro rfl; exact hn (near_symm h3)
    have hb' := hb.white htk hw
    rw [hb'.check, near_iff] at h4
    obtain ⟨d, hd, hd1⟩ : ∃ d ∈ straight ∪ diagonal, (2 ≤ t.1 - (k + d).1 ∨ 2 ≤ (k + d).1 - t.1 ∨ 2 ≤ t.2 - (k + d).2 ∨ 2 ≤ (k + d).2 - t.2) := by
      have h5 : ¬ (t.1 = k.1 ∧ t.2 = k.2) := fun h => htk (Prod.ext h.1 h.2)
      simp only [ne_eq, sub_eq_zero, htk, not_false_eq_true, true_and, Prod.fst_sub, Prod.snd_sub] at h4
      by_cases c1 : 2 ≤ t.1 - k.1
      · exact ⟨(-1, 0), by decide, by simp only [Prod.fst_add, Prod.snd_add]; omega⟩
      by_cases c2 : 2 ≤ k.1 - t.1
      · exact ⟨(1, 0), by decide, by simp only [Prod.fst_add, Prod.snd_add]; omega⟩
      by_cases c3 : 2 ≤ t.2 - k.2
      · exact ⟨(0, -1), by decide, by simp only [Prod.fst_add, Prod.snd_add]; omega⟩
      · exact ⟨(0, 1), by decide, by simp only [Prod.fst_add, Prod.snd_add]; omega⟩
    have hvt : k + d ≠ t := by rintro rfl; omega
    have hvk : k + d ≠ k := by intro e; rw [near_iff] at hd; exact hd.1 (by simpa using e)
    have hb2 := hb'.black hvt htk
    have hfar : t - (k + d) ∉ straight ∪ diagonal := by
      rw [near_iff]; simp only [Prod.fst_sub, Prod.snd_sub]; omega
    refine ⟨k, k + d, ⟨.king, hb'.2.1, fun k' => ?_, ?_, ?_⟩, t, k + d, hvt.symm, hfar, hb2⟩
    · rw [hb'.2.2 _ hvt hvk]; simp
    · rw [ite_eq_right (by decide)]; change k + d - k ∈ straight ∪ diagonal; rwa [add_sub_cancel_left]
    · rw [hb2.check]; exact hfar
  · simp [ofList]
  · have : (k == w) = false := by simpa using hw.symm
    simp [ofList, List.lookup, this]
  · intro s h1 h2
    have e1 : (s == w) = false := by simpa using h1
    have e2 : (s == k) = false := by simpa using h2
    simp [ofList, List.lookup, e1, e2]

end InfiniteChess
