import conjectures.hibbard_deletion_coin.Arcs
import conjectures.hibbard_deletion_coin.Mirror

/-! The order round the circle is kept, so the arcs of the new keys are nested. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- There is a key at the place `q`. -/
def On (c : Fin n → Fin M) (q : ℤ) : Prop := c (slot n q) = lev n M q

/-- One update for one place. -/
def lmv (c : Fin n → Fin M) (p : Fin n × Bool × Fin M) (q : ℤ) : ℤ :=
  if slot n q = p.1 then q + sg p.2.1 * next c p.1 p.2.1 else q

/-- The way of a place round the circle. -/
def lrun (c : Fin n → Fin M) : List (Fin n × Bool × Fin M) → ℤ → ℤ
  | [], q => q
  | p :: l, q => lrun (update c p.1 p.2.2) l (lmv c p q)

lemma wrun_loc {ι : Type*} (out : ℤ → Bool) (l : List (Fin n × Bool × Fin M)) (i : ι) :
    ∀ (c : Fin n → Fin M) (s : ι → Walker), (wrun out c s l i).loc = lrun c l (s i).loc := by
  induction l with
  | nil => intro c s; rfl
  | cons p l ih =>
    intro c s
    simp only [wrun, lrun]
    rw [ih]
    congr 1
    unfold mv lmv Walker.go
    split_ifs <;> rfl

lemma On.shift {c : Fin n → Fin M} {q : ℤ} (h : On c q) (r : ℤ) : On c (q + n * M * r) := by
  unfold On; rw [slot_add_mul, lev_add_mul]; exact h

lemma on_key (c : Fin n → Fin M) (a : Fin n) : On c (pos a (c a)) := by
  unfold On; rw [slot_pos, lev_pos]

lemma On.eq {c : Fin n → Fin M} {q : ℤ} (h : On c q) :
    ∃ r : ℤ, q = pos (slot n q) (c (slot n q)) + n * M * r := by
  have h1 := pos_slot_lev (n := n) (M := M) q
  rw [← h] at h1
  obtain ⟨r, hr⟩ := h1
  exact ⟨-r, by linarith⟩

/-- There is no key before the next one. -/
lemma On.next_min (hn : 2 ≤ n) {c : Fin n → Fin M} {q : ℤ} (h : On c q) (b : Bool) {y : ℕ} (h1 : 1 ≤ y)
    (h2 : y < next c (slot n q) b) : ¬ On c (q + sg b * y) := by
  obtain ⟨r, hr⟩ := h.eq
  obtain ⟨-, -, -, h4⟩ := dist_first hn c (pos (slot n q) (c (slot n q))) b
  have h5 := h4 y h1 h2
  intro h6
  apply h5
  have h7 := h6.shift (-r)
  rwa [show q + sg b * y + n * M * -r = pos (slot n q) (c (slot n q)) + sg b * y by
    conv_lhs => rw [hr]
    ring] at h7

lemma On.next_on (hn : 2 ≤ n) {c : Fin n → Fin M} {q : ℤ} (h : On c q) (b : Bool) :
    On c (q + sg b * next c (slot n q) b) ∧ slot n (q + sg b * next c (slot n q) b) ≠ slot n q := by
  obtain ⟨r, hr⟩ := h.eq
  obtain ⟨g1, g2⟩ := hopTo_spec hn c (slot n q) b
  have e : q + sg b * next c (slot n q) b = hopTo c (slot n q) b + n * M * r := by
    unfold hopTo; linarith
  rw [e]
  refine ⟨On.shift g1 r, ?_⟩
  rw [slot_add_mul]; exact g2

lemma next_pos (hn : 2 ≤ n) (c : Fin n → Fin M) (j : Fin n) (b : Bool) :
    1 ≤ next c j b ∧ next c j b < n * M := by
  obtain ⟨h1, h2, -, -⟩ := dist_first hn c (pos j (c j)) b
  exact ⟨h1, h2⟩

/-- Places after a key are at or after the next key. -/
lemma On.next_le (hn : 2 ≤ n) {c : Fin n → Fin M} {q q' : ℤ} (h : On c q) (h' : On c q') (hq : q < q') :
    q + next c (slot n q) true ≤ q' := by
  by_contra h1
  push Not at h1
  refine h.next_min hn true (y := (q' - q).toNat) (by omega) (by omega) ?_
  have : q + sg true * (q' - q).toNat = q' := by simp only [sg, ite_true]; omega
  rwa [this]

lemma On.le_next (hn : 2 ≤ n) {c : Fin n → Fin M} {q q' : ℤ} (h : On c q) (h' : On c q') (hq : q' < q) :
    q' ≤ q - next c (slot n q) false := by
  by_contra h1
  push Not at h1
  refine h.next_min hn false (y := (q - q').toNat) (by omega) (by omega) ?_
  have : q + sg false * (q - q').toNat = q' := by simp [sg]; omega
  rwa [this]

/-- After an update a place is at a key that was there before. -/
lemma lmv_on (hn : 2 ≤ n) {c : Fin n → Fin M} {q : ℤ} (h : On c q) (p : Fin n × Bool × Fin M) :
    On (update c p.1 p.2.2) (lmv c p q) ∧ slot n (lmv c p q) ≠ p.1 := by
  have h1 : On c (lmv c p q) ∧ slot n (lmv c p q) ≠ p.1 := by
    unfold lmv
    by_cases hs : slot n q = p.1
    · rw [ite_eq_left hs, ← hs]; exact h.next_on hn _
    · rw [ite_eq_right hs]; exact ⟨h, hs⟩
  refine ⟨?_, h1.2⟩
  unfold On; rw [update_of_ne h1.2]; exact h1.1

lemma lmv_mono (hn : 2 ≤ n) {c : Fin n → Fin M} {q q' : ℤ} (h : On c q) (h' : On c q') (hq : q ≤ q')
    (p : Fin n × Bool × Fin M) : lmv c p q ≤ lmv c p q' := by
  rcases hq.eq_or_lt with rfl | hq
  · exact le_rfl
  unfold lmv
  have g1 := h.next_le hn h' hq
  have g2 := h'.le_next hn h hq
  obtain ⟨j, b, v⟩ := p
  by_cases hs : slot n q = j
  · by_cases hs' : slot n q' = j
    · simp only [hs, hs', ite_true]; omega
    · rw [hs] at g1
      simp only [hs, hs', ite_true, ite_false]
      cases b <;> simp [sg] <;> omega
  · by_cases hs' : slot n q' = j
    · rw [hs'] at g2
      simp only [hs, hs', ite_true, ite_false]
      cases b <;> simp [sg] <;> omega
    · simp only [hs, hs', ite_false]; omega

lemma lmv_shift (c : Fin n → Fin M) (p : Fin n × Bool × Fin M) (q r : ℤ) :
    lmv c p (q + n * M * r) = lmv c p q + n * M * r := by
  unfold lmv; rw [slot_add_mul]; split_ifs <;> ring

lemma lrun_on (hn : 2 ≤ n) (l : List (Fin n × Bool × Fin M)) : ∀ {c : Fin n → Fin M} {q : ℤ}, On c q →
    On (crun c l) (lrun c l q) := by
  induction l with
  | nil => intro c q h; exact h
  | cons p l ih => intro c q h; exact ih (lmv_on hn h p).1

lemma lrun_mono (hn : 2 ≤ n) (l : List (Fin n × Bool × Fin M)) : ∀ {c : Fin n → Fin M} {q q' : ℤ},
    On c q → On c q' → q ≤ q' → lrun c l q ≤ lrun c l q' := by
  induction l with
  | nil => intro c q q' _ _ h; exact h
  | cons p l ih =>
    intro c q q' h h' hq
    exact ih (lmv_on hn h p).1 (lmv_on hn h' p).1 (lmv_mono hn h h' hq p)

lemma lrun_shift (l : List (Fin n × Bool × Fin M)) : ∀ (c : Fin n → Fin M) (q r : ℤ),
    lrun c l (q + n * M * r) = lrun c l q + n * M * r := by
  induction l with
  | nil => intro c q r; rfl
  | cons p l ih => intro c q r; simp only [lrun]; rw [lmv_shift, ih]

lemma lrun_append (l l' : List (Fin n × Bool × Fin M)) : ∀ (c : Fin n → Fin M) (q : ℤ),
    lrun c (l ++ l') q = lrun (crun c l) l' (lrun c l q) := by
  induction l with
  | nil => intro c q; rfl
  | cons p l ih => intro c q; simp only [List.cons_append, lrun, crun]; rw [ih]

/-- The key in slot `a` and its two neighbours are at keys, and there is no other key between them. -/
lemma lo3_on (hn : 2 ≤ n) (c : Fin n → Fin M) (a : Fin n) :
    (∀ i, On c (lo3 c a i)) ∧ lo3 c a 0 < lo3 c a 1 ∧ lo3 c a 1 < lo3 c a 2 ∧
      lo3 c a 2 ≤ lo3 c a 0 + n * M ∧
      ∀ q, On c q → slot n q ≠ a → q ≤ lo3 c a 0 ∨ lo3 c a 2 ≤ q := by
  have h0 := on_key c a
  have hs : slot n (pos a (c a)) = a := slot_pos _ _
  have h1 := h0.next_on hn true
  have h2 := h0.next_on hn false
  rw [hs] at h1 h2
  obtain ⟨p1, p2⟩ := next_pos hn c a true
  obtain ⟨p3, p4⟩ := next_pos hn c a false
  have e0 : lo3 c a 0 = pos a (c a) - next c a false := by simp [lo3, sg]; ring
  have e1 : lo3 c a 1 = pos a (c a) := rfl
  have e2 : lo3 c a 2 = pos a (c a) + next c a true := by simp [lo3, sg]
  have hall : ∀ q, On c q → slot n q ≠ a → q ≤ lo3 c a 0 ∨ lo3 c a 2 ≤ q := by
    intro q hq hqa
    rcases lt_trichotomy q (pos a (c a)) with h | h | h
    · have := h0.le_next hn hq h
      rw [hs] at this; exact Or.inl (by rw [e0]; exact this)
    · rw [h, hs] at hqa; exact absurd rfl hqa
    · have := h0.next_le hn hq h
      rw [hs] at this; exact Or.inr (by rw [e2]; exact this)
  refine ⟨fun i => ?_, by rw [e0, e1]; omega, by rw [e1, e2]; omega, ?_, hall⟩
  · fin_cases i
    · exact h2.1
    · exact h0
    · exact h1.1
  · have h3 := (h2.1).shift 1
    have h4 : lo3 c a 0 + n * M = pos a (c a) + sg false * next c a false + n * M * 1 := by
      simp [lo3]
    have h5 := h0.next_le hn h3 (by
      have : (next c a false : ℤ) < n * M := by exact_mod_cast p4
      simp only [sg, Bool.false_eq_true, ite_false]; linarith)
    rw [hs] at h5
    rw [h4, e2]; exact h5

/-- The slot of update number `i`. -/
def sl (l : List (Fin n × Bool × Fin M)) (i : ℕ) : Fin n := (l.getD i (0, true, 0)).1

/-- The places, at the end, of the key that is new in update `i` and of its two neighbours. -/
def bs (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) (i : ℕ) (m : Fin 3) : ℤ :=
  lrun (crun c (l.take (i + 1))) (l.drop (i + 1)) (lo3 (crun c (l.take (i + 1))) (sl l i) m)

lemma split_at {l : List (Fin n × Bool × Fin M)} {i : ℕ} (hi : i < l.length) :
    ∃ p : Fin n × Bool × Fin M, p.1 = sl l i ∧ l.take (i + 1) = l.take i ++ [p] ∧
      l.drop i = p :: l.drop (i + 1) := by
  refine ⟨l[i], ?_, ?_, ?_⟩
  · unfold sl; simp [hi]
  · rw [List.take_succ_eq_append_getElem hi]
  · exact List.drop_eq_getElem_cons hi

lemma bs_order (hn : 2 ≤ n) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) (i : ℕ) :
    (∀ m, On (crun c l) (bs c l i m)) ∧ bs c l i 0 ≤ bs c l i 1 ∧ bs c l i 1 ≤ bs c l i 2 ∧
      bs c l i 2 ≤ bs c l i 0 + n * M := by
  obtain ⟨h1, h2, h3, h4, -⟩ := lo3_on hn (crun c (l.take (i + 1))) (sl l i)
  refine ⟨fun m => ?_, lrun_mono hn _ (h1 0) (h1 1) h2.le, lrun_mono hn _ (h1 1) (h1 2) h3.le, ?_⟩
  · have := lrun_on hn (l.drop (i + 1)) (h1 m)
    rwa [← crun_append, List.take_append_drop] at this
  · have h5 := lrun_mono hn (l.drop (i + 1)) (h1 2) ((h1 0).shift 1) (by rw [mul_one]; exact h4)
    rw [lrun_shift, mul_one] at h5
    exact h5

/-- An older key is not between the neighbours of a newer one. -/
lemma bs_out (hn : 2 ≤ n) (c : Fin n → Fin M) (l : List (Fin n × Bool × Fin M)) {j k : ℕ} (hjk : j < k)
    (hk : k < l.length) (m : Fin 3) (r : ℤ) :
    bs c l j m + n * M * r ≤ bs c l k 0 ∨ bs c l k 2 ≤ bs c l j m + n * M * r := by
  obtain ⟨p, hp1, hp2, hp3⟩ := split_at hk
  obtain ⟨h1, -, -, -, h5⟩ := lo3_on hn (crun c (l.take (k + 1))) (sl l k)
  set q0 := lrun (crun c (l.take (j + 1))) ((l.take k).drop (j + 1))
    (lo3 (crun c (l.take (j + 1))) (sl l j) m) with hq0
  have e1 : l.take (j + 1) ++ (l.take k).drop (j + 1) = l.take k := by
    have : l.take (j + 1) = (l.take k).take (j + 1) := by
      rw [List.take_take, min_eq_left (by omega)]
    rw [this, List.take_append_drop]
  have hon : On (crun c (l.take k)) q0 := by
    have := lrun_on hn ((l.take k).drop (j + 1))
      ((lo3_on hn (crun c (l.take (j + 1))) (sl l j)).1 m)
    rwa [← crun_append, e1] at this
  obtain ⟨g1, g2⟩ := lmv_on hn hon p
  set q1 := lmv (crun c (l.take k)) p q0 with hq1
  have e2 : crun c (l.take (k + 1)) = update (crun c (l.take k)) p.1 p.2.2 := by
    rw [hp2, crun_append]; rfl
  have e3 : bs c l j m = lrun (crun c (l.take (k + 1))) (l.drop (k + 1)) q1 := by
    unfold bs
    have : l.drop (j + 1) = (l.take k).drop (j + 1) ++ (p :: l.drop (k + 1)) := by
      rw [← hp3]
      conv_lhs => rw [← List.take_append_drop k l]
      rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    rw [this, lrun_append, ← hq0, ← crun_append, e1, e2]
    rfl
  rw [← e2] at g1
  rw [hp1] at g2
  rw [e3, ← lrun_shift]
  rcases h5 (q1 + n * M * r) (g1.shift r) (by rw [slot_add_mul]; exact g2) with h | h
  · exact Or.inl (lrun_mono hn _ (g1.shift r) (h1 0) h)
  · exact Or.inr (lrun_mono hn _ (h1 2) (g1.shift r) h)

end Coin
