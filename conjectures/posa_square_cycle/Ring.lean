import conjectures.posa_square_cycle.Long
import conjectures.posa_square_cycle.T1b

/-!
**The path lemma.** Two square paths `A` and `B`, each with at least two points, and a set `S` outside
both that is dense enough for a square cycle, or a square path, on all of `S`: they can be joined to
one square path `A, M, B` with nearly all points of `S` in `M`.
-/

namespace Posa

open Finset Classical

/-- a place in `A` and a place in `B` that are close on a circle -/
theorem close_pair {A B : ℕ → ℕ} {q a b : ℕ} (hA : ∀ t, A (t + q) = A t) (hB : ∀ t, B (t + q) = B t)
    (A1 : ∀ t, A t ≤ 1) (B1 : ∀ t, B t ≤ 1) (ha : a ≤ ∑ t ∈ range q, A t)
    (hb : b ≤ ∑ t ∈ range q, B t) (ha0 : 1 ≤ a) (hb0 : 1 ≤ b) :
    ∃ i t, B i = 1 ∧ A (i + t) = 1 ∧ t < q ∧ (t = 0 ∨ t + a + b ≤ q + 1) := by
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at ha; omega
    · exact h
  have one : ∀ (C : ℕ → ℕ) (n : ℕ), 1 ≤ n → n ≤ ∑ t ∈ range q, C t → (∀ t, C t ≤ 1) → ∃ i, C i = 1 := by
    intro C n h1 h2 h3
    by_contra hcon
    push Not at hcon
    have : ∑ t ∈ range q, C t = 0 := sum_eq_zero fun t _ => by have := h3 t; have := hcon t; omega
    omega
  obtain ⟨j0, hj0⟩ := one A a ha0 ha A1
  obtain ⟨i0, hi0⟩ := one B b hb0 hb B1
  have per : ∀ (n t : ℕ), A (t + n * q) = A t := by
    intro n; induction n with
    | zero => intro t; simp
    | succ n ih => intro t; rw [Nat.succ_mul, ← add_assoc, hA, ih]
  have hex : ∃ t, ∃ i, B i = 1 ∧ A (i + t) = 1 := by
    refine ⟨j0 + i0 * q - i0, i0, hi0, ?_⟩
    have : i0 ≤ i0 * q := Nat.le_mul_of_pos_right _ hq
    rw [show i0 + (j0 + i0 * q - i0) = j0 + i0 * q by omega, per, hj0]
  set t := Nat.find hex with ht
  obtain ⟨i, h1, h2⟩ := Nat.find_spec hex
  rw [← ht] at h2
  have hmin : ∀ r < t, ¬ ∃ i, B i = 1 ∧ A (i + r) = 1 := fun r hr => Nat.find_min hex hr
  have htq : t < q := by
    by_contra hcon
    refine hmin (t - q) (by omega) ⟨i, h1, ?_⟩
    rw [← hA, show i + (t - q) + q = i + t by omega]; exact h2
  refine ⟨i, t, h1, h2, htq, ?_⟩
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · exact Or.inl h0
  right
  have disj : ∀ r, A r + B r ≤ 1 := by
    intro r
    have := A1 r; have := B1 r
    by_contra hcon
    exact hmin 0 h0 ⟨r, by omega, by simp only [add_zero]; omega⟩
  have gap : ∀ r, 1 ≤ r → r < t → A (i + r) + B (i + r) = 0 := by
    intro r hr1 hr2
    have h3 : A (i + r) ≠ 1 := fun h => hmin r hr2 ⟨i, h1, h⟩
    have h4 : B (i + r) ≠ 1 := fun h => hmin (t - r) (by omega) ⟨i + r, h, by
      rw [show i + r + (t - r) = i + t by omega]; exact h2⟩
    have := A1 (i + r); have := B1 (i + r); omega
  have s1 : ∑ r ∈ range q, (A (i + r) + B (i + r)) = ∑ r ∈ range q, A r + ∑ r ∈ range q, B r := by
    rw [← sum_add_distrib]
    exact sum_period (g := fun r => A r + B r)
      (fun r => by rw [hA, hB]) i
  obtain ⟨n, hn⟩ : ∃ n, q = (n + 1) + (q - t) ∧ t = n + 1 := ⟨t - 1, by omega, by omega⟩
  have s2 : ∑ r ∈ range q, (A (i + r) + B (i + r)) ≤ 1 + (q - t) := by
    rw [hn.1, sum_range_add, sum_range_succ']
    have e1 : ∑ r ∈ range n, (A (i + (r + 1)) + B (i + (r + 1))) = 0 :=
      sum_eq_zero fun r hr => gap _ (by omega) (by have := mem_range.1 hr; omega)
    have e2 := sum_le_sum (s := range (q - t)) (g := fun _ => 1)
      (f := fun r => A (i + (n + 1 + r)) + B (i + (n + 1 + r))) fun r _ => disj _
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at e2
    have e3 := disj (i + 0)
    omega
  omega

variable {V : Type*} {G : SimpleGraph V}

/-- one more overlap: two square paths joined by three edges -/
theorem sqP_join {A B : List V} {a1 a2 x y : V} (hA : SqP G (A ++ [a1, a2])) (hB : SqP G (x :: y :: B))
    (h1 : G.Adj a1 x) (h2 : G.Adj a2 x) (h3 : G.Adj a2 y) :
    SqP G (A ++ [a1, a2] ++ x :: y :: B) := by
  have h4 := sqP_snoc hA h1 h2
  have h5 : SqP G ((A ++ [a1]) ++ [a2, x]) := by simpa using h4
  have h6 : G.Adj x y := by
    cases B with
    | nil => simpa using hB
    | cons z B => exact hB.1
  have h7 := sqP_snoc h5 h3 h6
  have h8 : SqP G ((A ++ [a1, a2]) ++ [x, y]) := by simpa using h7
  exact sqP_glue _ x y B h8 hB

/-- the misses of `a1` once and of `a2` twice -/
noncomputable def miss (G : SimpleGraph V) (g : ℕ → V) (a1 a2 : V) (t : ℕ) : ℕ :=
  (if G.Adj a1 (g t) then 0 else 1) + 2 * (if G.Adj a2 (g t) then 0 else 1)

theorem ring_path {q : ℕ} {g : ℕ → V} (hg : CycF G q g) {A B : List V} {a1 a2 b2 b1 : V}
    (hA : SqP G (A ++ [a1, a2])) (hB : SqP G (b2 :: b1 :: B)) {s s' : ℕ}
    (hs : ∑ t ∈ range q, miss G g a1 a2 t ≤ s) (hs' : ∑ t ∈ range q, miss G g b1 b2 t ≤ s')
    (h1 : s < q) (h2 : s' < q) (h3 : s + s' + 3 ≤ 2 * q) :
    ∃ i m, m ≤ q ∧ 2 ≤ m ∧ (m = q ∨ 2 * q ≤ m + s + s' + 1) ∧
      SqP G (A ++ [a1, a2] ++ (seg g i m ++ b2 :: b1 :: B)) := by
  set X : ℕ → ℕ := fun t => if G.Adj a1 (g (t + 2)) ∧ G.Adj a2 (g (t + 2)) ∧ G.Adj a2 (g (t + 3))
    then 1 else 0 with hX
  set Y : ℕ → ℕ := fun t => if G.Adj b2 (g t) ∧ G.Adj b2 (g (t + 1)) ∧ G.Adj b1 (g (t + 1))
    then 1 else 0 with hY
  have per := hg.per
  have pX : ∀ t, X (t + q) = X t := fun t => by
    simp only [hX, show t + q + 2 = t + 2 + q by ring, show t + q + 3 = t + 3 + q by ring, per]
  have pY : ∀ t, Y (t + q) = Y t := fun t => by
    simp only [hY, show t + q + 1 = t + 1 + q by ring, per]
  have sh : ∀ (C : ℕ → ℕ) (n : ℕ), (∀ t, C (t + q) = C t) →
      ∑ t ∈ range q, C (t + n) = ∑ t ∈ range q, C t := by
    intro C n hC
    rw [← sum_period hC n]; exact sum_congr rfl fun t _ => by rw [add_comm]
  have p1 : ∀ (v : V) t, (if G.Adj v (g (t + q)) then 0 else 1) = (if G.Adj v (g t) then 0 else 1) :=
    fun v t => by rw [per]
  have cX : q - s ≤ ∑ t ∈ range q, X t := by
    have e : ∑ t ∈ range q, 1 ≤ ∑ t ∈ range q, (X t + ((if G.Adj a1 (g (t + 2)) then 0 else 1) +
        (if G.Adj a2 (g (t + 2)) then 0 else 1) + (if G.Adj a2 (g (t + 3)) then 0 else 1))) := by
      refine sum_le_sum fun t _ => ?_
      by_cases e1 : G.Adj a1 (g (t + 2)) <;> by_cases e2 : G.Adj a2 (g (t + 2)) <;>
        by_cases e3 : G.Adj a2 (g (t + 3)) <;> simp [hX, e1, e2, e3]
    have e4 := sh (fun t => if G.Adj a1 (g t) then 0 else 1) 2 (p1 a1)
    have e5 := sh (fun t => if G.Adj a2 (g t) then 0 else 1) 2 (p1 a2)
    have e6 := sh (fun t => if G.Adj a2 (g t) then 0 else 1) 3 (p1 a2)
    simp only [sum_add_distrib, e4, e5, e6, sum_const, card_range, smul_eq_mul, mul_one] at e
    simp only [miss, sum_add_distrib, ← mul_sum] at hs
    omega
  have cY : q - s' ≤ ∑ t ∈ range q, Y t := by
    have e : ∑ t ∈ range q, 1 ≤ ∑ t ∈ range q, (Y t + ((if G.Adj b2 (g t) then 0 else 1) +
        (if G.Adj b2 (g (t + 1)) then 0 else 1) + (if G.Adj b1 (g (t + 1)) then 0 else 1))) := by
      refine sum_le_sum fun t _ => ?_
      by_cases e1 : G.Adj b2 (g t) <;> by_cases e2 : G.Adj b2 (g (t + 1)) <;>
        by_cases e3 : G.Adj b1 (g (t + 1)) <;> simp [hY, e1, e2, e3]
    have e5 := sh (fun t => if G.Adj b2 (g t) then 0 else 1) 1 (p1 b2)
    have e6 := sh (fun t => if G.Adj b1 (g t) then 0 else 1) 1 (p1 b1)
    simp only [sum_add_distrib, e5, e6, sum_const, card_range, smul_eq_mul, mul_one] at e
    simp only [miss, sum_add_distrib, ← mul_sum] at hs'
    omega
  obtain ⟨j, t, g1, g2, g3, g4⟩ := close_pair pX pY (fun t => by simp only [hX]; split_ifs <;> omega)
    (fun t => by simp only [hY]; split_ifs <;> omega) cX cY (by omega) (by omega)
  simp only [hY, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at g1
  simp only [hX, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at g2
  obtain ⟨n, hn⟩ : ∃ n, q - t = n + 2 := ⟨q - t - 2, by omega⟩
  refine ⟨j + t + 2, q - t, by omega, by omega, by omega, ?_⟩
  have e1 : seg g (j + t + 2) (q - t) = g (j + t + 2) :: g (j + t + 3) :: seg g (j + t + 4) n := by
    rw [hn, seg_succ, seg_succ]
  have e2 : seg g (j + t + 2) (q - t) = seg g (j + t + 2) n ++ [g (j + q), g (j + 1 + q)] := by
    rw [hn, seg_add, seg_succ, seg_succ, seg_zero, show j + t + 2 + n = j + q by omega,
      show j + q + 1 = j + 1 + q by omega]
  have e3 : SqP G (seg g (j + t + 2) (q - t)) := sqP_seg hg.adj1 hg.adj2 _ _
  have e4 : SqP G (seg g (j + t + 2) (q - t) ++ b2 :: b1 :: B) := by
    rw [e2] at e3 ⊢
    exact sqP_join e3 hB (by rw [per]; exact g1.1.symm) (by rw [per]; exact g1.2.1.symm)
      (by rw [per]; exact g1.2.2.symm)
  rw [e1] at e4 ⊢
  simp only [List.cons_append] at e4 ⊢
  exact sqP_join hA e4 g2.1 g2.2.1 g2.2.2

/-- the same with a square path instead of a cycle -/
theorem line_path {q : ℕ} {P : ℕ → V} (p1 : ∀ i, i + 1 < q → G.Adj (P i) (P (i + 1)))
    (p2 : ∀ i, i + 2 < q → G.Adj (P i) (P (i + 2))) {A B : List V} {a1 a2 b2 b1 : V}
    (hA : SqP G (A ++ [a1, a2])) (hB : SqP G (b2 :: b1 :: B)) {s s' : ℕ}
    (hs : ∑ t ∈ Ico 0 q, miss G P a1 a2 t ≤ s) (hs' : ∑ t ∈ Ico 0 q, miss G P b1 b2 t ≤ s')
    (h1 : s + 2 ≤ q) (h2 : s' + 2 ≤ q) :
    ∃ i m M, i + m ≤ q ∧ 2 ≤ m ∧ 2 * q ≤ 2 * m + s + s' ∧ (M = seg P i m ∨ M = (seg P i m).reverse) ∧
      SqP G (A ++ [a1, a2] ++ (M ++ b2 :: b1 :: B)) := by
  -- one direction
  have up : ∀ (A B : List V) (a1 a2 b2 b1 : V), SqP G (A ++ [a1, a2]) → SqP G (b2 :: b1 :: B) →
      ∀ i n, i + n + 2 ≤ q → G.Adj a1 (P i) → G.Adj a2 (P i) → G.Adj a2 (P (i + 1)) →
      G.Adj b2 (P (i + n)) → G.Adj b2 (P (i + n + 1)) → G.Adj b1 (P (i + n + 1)) →
      SqP G (A ++ [a1, a2] ++ (seg P i (n + 2) ++ b2 :: b1 :: B)) := by
    intro A B a1 a2 b2 b1 hA hB i n hn x1 x2 x3 y1 y2 y3
    have e1 : seg P i (n + 2) = P i :: P (i + 1) :: seg P (i + 2) n := by rw [seg_succ, seg_succ]
    have e2 : seg P i (n + 2) = seg P i n ++ [P (i + n), P (i + n + 1)] := by
      rw [seg_add, seg_succ, seg_succ, seg_zero]
    have e3 : SqP G (seg P i (n + 2)) := sqP_seg' p1 p2 _ _ (by omega)
    have e4 : SqP G (seg P i (n + 2) ++ b2 :: b1 :: B) := by
      rw [e2] at e3 ⊢
      exact sqP_join e3 hB y1.symm y2.symm y3.symm
    rw [e1] at e4 ⊢
    simp only [List.cons_append] at e4 ⊢
    exact sqP_join hA e4 x1 x2 x3
  have fnd : ∀ (v v' : V) (s : ℕ), ∑ t ∈ Ico 0 q, miss G P v v' t ≤ s → s + 2 ≤ q →
      ∃ i j, i + 1 < q ∧ j + 1 < q ∧ G.Adj v (P i) ∧ G.Adj v' (P i) ∧ G.Adj v' (P (i + 1)) ∧
        G.Adj v (P (j + 1)) ∧ G.Adj v' (P (j + 1)) ∧ G.Adj v' (P j) ∧ i + q ≤ s + j + 2 := by
    intro v v' s hs hq
    obtain ⟨i, j, _, a2, a3, a4, a5, _, a7, a8, a9, a10, a11⟩ :=
      ends (fun i => if G.Adj v (P i) then 0 else 1) (fun i => if G.Adj v' (P i) then 0 else 1)
        q 0 q (by omega) (by simp only [miss] at hs; omega)
    simp only [ite_eq_left_iff, one_ne_zero, imp_false, not_not] at a3 a4 a5 a8 a9 a10
    simp only [miss] at hs
    exact ⟨i, j, a2, a7, a3, a4, a5, a8, a9, a10, by omega⟩
  obtain ⟨i, j, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := fnd a1 a2 s hs h1
  obtain ⟨i', j', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := fnd b1 b2 s' hs' h2
  rcases le_total (j + i) (j' + i') with hle | hle
  · obtain ⟨n, hn⟩ : ∃ n, j' = i + n := ⟨j' - i, by omega⟩
    subst hn
    exact ⟨i, n + 2, _, by omega, by omega, by omega, Or.inl rfl,
      up A B a1 a2 b2 b1 hA hB i n (by omega) f3 f4 f5 g8 g7 g6⟩
  · obtain ⟨n, hn⟩ : ∃ n, j = i' + n := ⟨j - i', by omega⟩
    subst hn
    refine ⟨i', n + 2, _, by omega, by omega, by omega, Or.inr rfl, ?_⟩
    have hA' : SqP G (a2 :: a1 :: A.reverse) := by simpa using sqP_reverse hA
    have hB' : SqP G (B.reverse ++ [b1, b2]) := by simpa using sqP_reverse hB
    have := sqP_reverse (up B.reverse A.reverse b1 b2 a2 a1 hB' hA' i' n (by omega) g3 g4 g5 f8 f7 f6)
    simpa using this

end Posa
