import conjectures.boyer_moore_automaton.Text

/-! Reading `false` at every window end, and one round of the search. -/

namespace BoyerMoore
open Relation

variable {k T : ℕ}

/-- The window that ends at `e` is a state. -/
def Hit (k T : ℕ) (L : Txt) (e : ℤ) : Prop := win T L e ∈ States (pat k T)

/-- Everything known lies up to `n`, and the next window end after `n` that fits gives a state. -/
def Next (k T : ℕ) (L : Txt) (n : ℤ) : Prop :=
  (∀ y r, L y r → r ≤ n) ∧
    ∀ e, n < e → Ok k T L e → (∀ e', n < e' → e' < e → ¬ Ok k T L e') → Hit k T L e

theorem Next.skip {L : Txt} {n : ℤ} (h : Next k T L n) (hn : ¬ Ok k T L (n + 1)) :
    Next k T L (n + 1) := by
  refine ⟨fun y r hr => (h.1 y r hr).trans (by omega), fun e he hok hmin => ?_⟩
  refine h.2 e (by omega) hok fun e' h1 h2 => ?_
  rcases eq_or_lt_of_le (Int.add_one_le_of_lt h1) with h3 | h3
  · exact h3 ▸ hn
  · exact hmin e' h3 h2

theorem Next.read {L : Txt} {n : ℤ} (h : Next k T L n) (hn : Ok k T L (n + 1)) :
    Next k T (add L (n + 1) false) (n + 1) := by
  have h0 := h.2 (n + 1) (by omega) hn (fun e' h1 h2 => by omega)
  refine ⟨?_, fun e he hok hmin => ?_⟩
  · rintro y r (hr | ⟨-, hr⟩)
    · exact (h.1 y r hr).trans (by omega)
    · exact hr.le
  · refine ReflTransGen.tail h0 (step_move (fun y r hr => (h.1 y r hr).trans (by omega)) hn le_rfl
      (by omega) (fun y hy => ?_) (fun r h1 h2 => by omega) ?_ he hok hmin)
    · have := h.1 y _ hy; omega
    · simp [B]

/-- `L`, and `false` at the places of `S` after `N` and up to `n`. -/
def fill (L : Txt) (S : ℤ → Prop) (N n : ℤ) : Txt :=
  fun y r => L y r ∨ (y = false ∧ N < r ∧ r ≤ n ∧ S r)

/-- If the places of `S` are the ones that fit, then `false` is read at them. -/
theorem run {L : Txt} {S : ℤ → Prop} {N : ℤ} (h : Next k T L N) (t : ℕ)
    (hS : ∀ e, N < e → e ≤ N + t → (Ok k T (fill L S N (e - 1)) e ↔ S e)) :
    Next k T (fill L S N (N + t)) (N + t) := by
  induction t with
  | zero =>
    convert h using 1
    · ext y r; simp only [fill]
      constructor
      · rintro (h | ⟨-, h1, h2, -⟩)
        · exact h
        · omega
      · exact Or.inl
    · simp
  | succ t ih =>
    have ih := ih fun e h1 h2 => hS e h1 (by push_cast; omega)
    have h1 := hS (N + t + 1) (by omega) (by push_cast; omega)
    rw [show N + t + 1 - 1 = N + (t : ℤ) by ring] at h1
    rw [show N + ((t + 1 : ℕ) : ℤ) = N + t + 1 by push_cast; ring]
    by_cases hs : S (N + t + 1)
    · convert ih.read (h1.2 hs) using 1
      ext y r; simp only [fill, add]
      constructor
      · rintro (h | ⟨rfl, h2, h3, h4⟩)
        · exact Or.inl (Or.inl h)
        · rcases eq_or_lt_of_le h3 with h5 | h5
          · exact Or.inr ⟨rfl, h5⟩
          · exact Or.inl (Or.inr ⟨rfl, h2, by omega, h4⟩)
      · rintro ((h | ⟨rfl, h2, h3, h4⟩) | ⟨rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, h2, by omega, h4⟩
        · exact Or.inr ⟨rfl, by omega, le_rfl, hs⟩
    · convert ih.skip (fun h => hs (h1.1 h)) using 1
      ext y r; simp only [fill]
      constructor
      · rintro (h | ⟨rfl, h2, h3, h4⟩)
        · exact Or.inl h
        · refine Or.inr ⟨rfl, h2, ?_, h4⟩
          rcases eq_or_lt_of_le h3 with h5 | h5
          · exact (hs (h5 ▸ h4)).elim
          · omega
      · rintro (h | ⟨rfl, h2, h3, h4⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, h2, by omega, h4⟩

/-- What is known at the start of a round, the window ending at `0`: `false` at `-T - 4` if `o`, and
`false` at `3 + 8 j - T` for each `j` from `-1` to `k` with `x j`. -/
def old (k T : ℕ) (o : Prop) (x : ℤ → Prop) : Txt := fun y r =>
  y = false ∧ ((o ∧ r = -T - 4) ∨ ∃ j : ℤ, -1 ≤ j ∧ j ≤ k ∧ x j ∧ r = 3 + 8 * j - T)

/-- The start of a round of the first type: `true` is read at `0`, `-1`, `-2`. -/
def one (k T : ℕ) (o : Prop) (x : ℤ → Prop) : Txt :=
  add (add (add (old k T o x) 0 true) (-1) true) (-2) true

/-- The start of a round of the second type: `true` at `0`, `-1` and `false` at `-2`, `-3`. -/
def two (k T : ℕ) (o : Prop) (x : ℤ → Prop) : Txt :=
  add (add (add (add (old k T o x) 0 true) (-1) true) (-2) false) (-3) false

theorem old_le {o : Prop} {x : ℤ → Prop} (hT : 16 * k + 17 ≤ T) {y : Bool} {r : ℤ}
    (h : old k T o x y r) : r ≤ -14 := by
  rcases h with ⟨-, ⟨-, h⟩ | ⟨j, h1, h2, -, h⟩⟩ <;> omega

theorem old_ok {o : Prop} {x : ℤ → Prop} (hT : 16 * k + 17 ≤ T) : Ok k T (old k T o x) 0 := by
  rintro y r ⟨rfl, ⟨-, h⟩ | ⟨j, h1, h2, -, h⟩⟩ hr
  · simp only [Bool.false_eq_true, false_iff, B]; omega
  · simp only [Bool.false_eq_true, false_iff, B]; omega

theorem Ok.add {L : Txt} {e j : ℤ} {x : Bool} (h : Ok k T L e) (hx : x = true ↔ B k T (e - j)) :
    Ok k T (add L j x) e := by
  rintro y r (hy | ⟨rfl, rfl⟩) hr
  exacts [h y r hy hr, hx]

theorem next_one {o : Prop} {x : ℤ → Prop} (hT : 16 * k + 17 ≤ T)
    (h : Hit k T (old k T o x) 0) : Next k T (one k T o x) 0 := by
  have hl : ∀ y r, old k T o x y r → r ≤ -14 := fun y r => old_le hT
  refine ⟨?_, fun e he hok hmin => ?_⟩
  · rintro y r (((h | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩)
    · have := hl y r h; omega
    all_goals omega
  have s1 := step_hit (T := T) (k := k) (L := old k T o x) (e := 0) (j := 0)
    (x := true) (q := -5) le_rfl (by omega) (fun y hy => by have := hl _ _ hy; omega)
    (fun r _ _ => by omega) (by omega) (by omega) (fun y hy => by have := hl _ _ hy; omega)
  have s2 := step_hit (T := T) (k := k) (L := add (old k T o x) 0 true) (e := 0) (j := -1)
    (x := true) (q := -5) (by omega) (by omega)
    (by rintro y (hy | ⟨-, hy⟩)
        · have := hl _ _ hy; omega
        · omega)
    (fun r _ _ => ⟨true, Or.inr ⟨rfl, by omega⟩⟩) (by omega) (by omega)
    (by rintro y (hy | ⟨-, hy⟩)
        · have := hl _ _ hy; omega
        · omega)
  have ok2 : Ok k T (add (add (old k T o x) 0 true) (-1) true) 0 :=
    ((old_ok hT).add (by simp [B])).add (by simp [B])
  have s3 := step_move (T := T) (k := k) (L := add (add (old k T o x) 0 true) (-1) true) (e := 0)
    (j := -2) (x := true) (e' := e)
    (by rintro y r ((hy | ⟨-, hy⟩) | ⟨-, hy⟩)
        · have := hl _ _ hy; omega
        all_goals omega) ok2 (by omega) (by omega)
    (by rintro y ((hy | ⟨-, hy⟩) | ⟨-, hy⟩)
        · have := hl _ _ hy; omega
        all_goals omega)
    (fun r h1 h2 => by
      rcases eq_or_lt_of_le h2 with h3 | h3
      · exact ⟨true, Or.inl (Or.inr ⟨rfl, h3⟩)⟩
      · exact ⟨true, Or.inr ⟨rfl, by omega⟩⟩)
    (by simp only [B, true_iff]; omega) he hok hmin
  exact ((ReflTransGen.tail h s1).tail s2).tail s3

theorem next_two {o : Prop} {x : ℤ → Prop} (hT : 16 * k + 17 ≤ T)
    (h : Hit k T (old k T o x) 0) : Next k T (two k T o x) 0 := by
  have hl : ∀ y r, old k T o x y r → r ≤ -14 := fun y r => old_le hT
  refine ⟨?_, fun e he hok hmin => ?_⟩
  · rintro y r ((((h | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩)
    · have := hl y r h; omega
    all_goals omega
  have s1 := step_hit (T := T) (k := k) (L := old k T o x) (e := 0) (j := 0)
    (x := true) (q := -5) le_rfl (by omega) (fun y hy => by have := hl _ _ hy; omega)
    (fun r _ _ => by omega) (by omega) (by omega) (fun y hy => by have := hl _ _ hy; omega)
  have s2 := step_hit (T := T) (k := k) (L := add (old k T o x) 0 true) (e := 0) (j := -1)
    (x := true) (q := -5) (by omega) (by omega)
    (by rintro y (hy | ⟨-, hy⟩)
        · have := hl _ _ hy; omega
        · omega)
    (fun r _ _ => ⟨true, Or.inr ⟨rfl, by omega⟩⟩) (by omega) (by omega)
    (by rintro y (hy | ⟨-, hy⟩)
        · have := hl _ _ hy; omega
        · omega)
  have s3 := step_hit (T := T) (k := k) (L := add (add (old k T o x) 0 true) (-1) true) (e := 0)
    (j := -2) (x := false) (q := -5) (by omega) (by omega)
    (by rintro y ((hy | ⟨-, hy⟩) | ⟨-, hy⟩)
        · have := hl _ _ hy; omega
        all_goals omega)
    (fun r h1 h2 => by
      rcases eq_or_lt_of_le h2 with h3 | h3
      · exact ⟨true, Or.inl (Or.inr ⟨rfl, h3⟩)⟩
      · exact ⟨true, Or.inr ⟨rfl, by omega⟩⟩) (by omega) (by omega)
    (by rintro y ((hy | ⟨-, hy⟩) | ⟨-, hy⟩)
        · have := hl _ _ hy; omega
        all_goals omega)
  have ok3 : Ok k T (add (add (add (old k T o x) 0 true) (-1) true) (-2) false) 0 :=
    (((old_ok hT).add (by simp [B])).add (by simp [B])).add
      (by simp only [Bool.false_eq_true, false_iff, B]; omega)
  have s4 := step_move (T := T) (k := k)
    (L := add (add (add (old k T o x) 0 true) (-1) true) (-2) false) (e := 0)
    (j := -3) (x := false) (e' := e)
    (by rintro y r (((hy | ⟨-, hy⟩) | ⟨-, hy⟩) | ⟨-, hy⟩)
        · have := hl _ _ hy; omega
        all_goals omega) ok3 (by omega) (by omega)
    (by rintro y (((hy | ⟨-, hy⟩) | ⟨-, hy⟩) | ⟨-, hy⟩)
        · have := hl _ _ hy; omega
        all_goals omega)
    (fun r h1 h2 => by
      rcases eq_or_lt_of_le h2 with h3 | h3
      · exact ⟨true, Or.inl (Or.inl (Or.inr ⟨rfl, h3⟩))⟩
      · rcases eq_or_lt_of_le (Int.le_sub_one_of_lt h3) with h4 | h4
        · exact ⟨true, Or.inl (Or.inr ⟨rfl, by omega⟩)⟩
        · exact ⟨false, Or.inr ⟨rfl, by omega⟩⟩)
    (by simp [B]) he hok hmin
  exact (((ReflTransGen.tail h s1).tail s2).tail s3).tail s4

end BoyerMoore
