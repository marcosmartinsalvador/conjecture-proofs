import conjectures.posa_square_cycle.Bound

/-!
Tight points: a point outside an optimal square cycle on `3m+1` points that sees `2m+1` of them.
Its row is `111 0 (110)..(110)`. Exchanging it for the point at a zero gives an optimal cycle again.
-/

namespace Posa

open Finset

variable {V : Type*} {G : SimpleGraph V} {c m q : ℕ} {f : ℕ → V} {x : V}

/-- the row of a tight point, read from place `q+1` on -/
structure Shape (G : SimpleGraph V) (f : ℕ → V) (m q : ℕ) (x : V) : Prop where
  one : G.Adj x (f (q + 1))
  two : G.Adj x (f (q + 2))
  three : G.Adj x (f (q + 3))
  zero : ∀ i < m, ¬ G.Adj x (f (q + 4 + 3 * i))
  a : ∀ i, i + 1 < m → G.Adj x (f (q + 4 + 3 * i + 1))
  b : ∀ i, i + 1 < m → G.Adj x (f (q + 4 + 3 * i + 2))

theorem Opt.tight_shape (hC : Opt G c f) (hx : ∀ t, f t ≠ x) (hc : c = 3 * m + 1)
    (ht : deg G c f x = 2 * m + 1) : ∃ q, Shape G f m q x := by
  have hc3 := hC.three
  set v : ℕ → ℤ := fun t => 3 * (row G f x t : ℤ) - 2 with hv
  have hval : ∀ t, (row G f x t = 1 ∧ v t = 1) ∨ (row G f x t = 0 ∧ v t = -2) := by
    intro t
    have := row_le (G := G) (f := f) x t
    simp only [hv]
    omega
  have hper : ∀ t, v (t + c) = v t := fun t => by simp only [hv, row_per hC.toCycF]
  have hr : walk v c = 1 := by
    have : walk v c = 3 * (deg G c f x : ℤ) - 2 * c := by
      simp only [walk, hv, deg, sum_sub_distrib, ← mul_sum]
      push_cast; simp; ring
    rw [this]; omega
  have hle : ∀ t, v t ≤ 1 := fun t => by rcases hval t with h | h <;> omega
  obtain ⟨a, _, haW, hav, hge⟩ := last_up (t₀ := 0) (m := 0) (by omega : 0 < c) hper (by omega) hle
    (by simp [walk])
  have step : ∀ t, walk v (t + 1) = walk v t + v t := walk_succ v
  have hone : ∀ t, v t = 1 → G.Adj x (f t) := fun t h => by
    rcases hval t with h' | h'
    · exact row_one.1 h'.1
    · omega
  have hzero : ∀ t, v t ≠ 1 → ¬ G.Adj x (f t) := fun t h => by
    rcases hval t with h' | h'
    · omega
    · exact row_zero.1 h'.1
  have hfour : ∀ t, v t = 1 → v (t + 1) = 1 → v (t + 2) = 1 → v (t + 3) = 1 → False :=
    fun t h0 h1 h2 h3 => hC.no_four hx t (hone _ h0) (hone _ h1) (hone _ h2) (hone _ h3)
  have e1 := step a
  have e2 := step (a + 1)
  have e3 := step (a + 2)
  have e4 := step (a + 3)
  simp only [add_assoc, Nat.reduceAdd] at e1 e2 e3 e4
  have g2 := hge (a + 2) (by omega)
  have g3 := hge (a + 3) (by omega)
  have g4 := hge (a + 4) (by omega)
  have v1 : v (a + 1) = 1 := by rcases hval (a + 1) with h | h <;> omega
  have v2 : v (a + 2) = 1 := by rcases hval (a + 2) with h | h <;> omega
  have v3 : v (a + 3) = -2 := by
    rcases hval (a + 3) with h | h
    · exact absurd h.2 (fun h => hfour a hav v1 v2 h)
    · exact h.2
  have hend : walk v (a + c) = 1 := by rw [walk_per hper, haW, hr]; rfl
  obtain ⟨p, hp⟩ : ∃ p, p + 1 = a + c := ⟨a + c - 1, by omega⟩
  have sh : ∀ m, v (p + 1 + m) = v (a + m) := by
    intro m; rw [hp, show a + c + m = a + m + c by ring, hper]
  have main : ∀ j, j + 1 ≤ m → walk v (a + 4 + 3 * j) = 1 ∧
      (∀ i ≤ j, v (a + 3 + 3 * i) = -2) ∧
      (∀ i < j, v (a + 3 + 3 * i + 1) = 1 ∧ v (a + 3 + 3 * i + 2) = 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by simp only [Nat.mul_zero, Nat.add_zero]; omega, ?_, ?_⟩
      · intro i hi; obtain rfl : i = 0 := by omega
        simpa using v3
      · intro i hi; omega
    | succ j ih =>
      intro hjm
      obtain ⟨i2, i3, i4⟩ := ih (by omega)
      have s1 := step (a + 4 + 3 * j)
      have s2 := step (a + 4 + 3 * j + 1)
      have s3 := step (a + 4 + 3 * j + 2)
      simp only [add_assoc, Nat.reduceAdd] at s1 s2 s3 i2
      have q1 := hge (a + (4 + (3 * j + 1))) (by omega)
      have q2 := hge (a + (4 + (3 * j + 2))) (by omega)
      have w1 : v (a + (4 + 3 * j)) = 1 := by rcases hval (a + (4 + 3 * j)) with h | h <;> omega
      have w2 : v (a + (4 + (3 * j + 1))) = 1 := by
        rcases hval (a + (4 + (3 * j + 1))) with h | h <;> omega
      have i4' : ∀ i < j + 1, v (a + 3 + 3 * i + 1) = 1 ∧ v (a + 3 + 3 * i + 2) = 1 := by
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact i4 i h
        · exact ⟨by convert w1 using 2; ring, by convert w2 using 2; ring⟩
      have w3 : v (a + (4 + (3 * j + 2))) = -2 := by
        rcases hval (a + (4 + (3 * j + 2))) with h | h
        swap
        · exact h.2
        exfalso
        by_cases hj : 7 + 3 * j < c
        · refine hC.no_fk hx p j hj (hone _ ?_) (hone _ ?_) (hone _ ?_) (fun i hi => hzero _ ?_)
            (fun i hi => hone _ ?_) (fun i hi => hone _ ?_) (hone _ ?_)
          · rw [show p + 1 = p + 1 + 0 by ring, sh]; exact hav
          · rw [show p + 2 = p + 1 + 1 by ring, sh]; exact v1
          · rw [show p + 3 = p + 1 + 2 by ring, sh]; exact v2
          · rw [show p + 4 + 3 * i = p + 1 + (3 + 3 * i) by ring, sh, ← add_assoc, i3 i hi]; omega
          · rw [show p + 4 + 3 * i + 1 = p + 1 + (3 + 3 * i + 1) by ring, sh]
            simpa only [add_assoc] using (i4' i (by omega)).1
          · rw [show p + 4 + 3 * i + 2 = p + 1 + (3 + 3 * i + 2) by ring, sh]
            simpa only [add_assoc] using (i4' i (by omega)).2
          · rw [show p + 4 + 3 * j + 3 = p + 1 + (4 + (3 * j + 2)) by ring, sh]; exact h.2
        · rw [show c = 4 + (3 * j + 3) by omega] at hend
          omega
      refine ⟨?_, fun i hi => ?_, i4'⟩
      · rw [show a + 4 + 3 * (j + 1) = a + (4 + (3 * j + 3)) by ring]; omega
      · rcases Nat.le_succ_iff.1 hi with h | rfl
        · exact i3 i h
        · rw [show a + 3 + 3 * (j + 1) = a + (4 + (3 * j + 2)) by ring]; exact w3
  obtain ⟨-, i3, i4⟩ := main (m - 1) (by omega)
  refine ⟨p, hone _ ?_, hone _ ?_, hone _ ?_, fun i hi => hzero _ ?_, fun i hi => hone _ ?_,
    fun i hi => hone _ ?_⟩
  · rw [show p + 1 = p + 1 + 0 by ring, sh]; exact hav
  · rw [show p + 2 = p + 1 + 1 by ring, sh]; exact v1
  · rw [show p + 3 = p + 1 + 2 by ring, sh]; exact v2
  · rw [show p + 4 + 3 * i = p + 1 + (3 + 3 * i) by ring, sh, ← add_assoc, i3 i (by omega)]; omega
  · rw [show p + 4 + 3 * i + 1 = p + 1 + (3 + 3 * i + 1) by ring, sh]
    simpa only [add_assoc] using (i4 i (by omega)).1
  · rw [show p + 4 + 3 * i + 2 = p + 1 + (3 + 3 * i + 2) by ring, sh]
    simpa only [add_assoc] using (i4 i (by omega)).2

/-- places far away -/
theorem Shape.wrap (hC : CycF G c f) (hc : c = 3 * m + 1) (hm : 1 ≤ m) (h : Shape G f m q x) :
    ¬ G.Adj x (f q) := by
  have := h.zero (m - 1) (by omega)
  rwa [show q + 4 + 3 * (m - 1) = q + c by omega, hC.per] at this

/-- `x` sees the two places before and the two places after a zero -/
theorem Shape.around (hC : CycF G c f) (hc : c = 3 * m + 1) (h : Shape G f m q x)
    {i : ℕ} (hi : i < m) : G.Adj x (f (q + 2 + 3 * i)) ∧ G.Adj x (f (q + 2 + 3 * i + 1)) ∧
      G.Adj x (f (q + 2 + 3 * i + 3)) ∧ G.Adj x (f (q + 2 + 3 * i + 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases i with
    | zero => exact h.two
    | succ i => convert h.a i (by omega) using 2; ring
  · cases i with
    | zero => exact h.three
    | succ i => convert h.b i (by omega) using 2; ring
  · by_cases h1 : i + 1 < m
    · convert h.a i h1 using 2; ring
    · rw [show q + 2 + 3 * i + 3 = q + 1 + c by omega, hC.per]; exact h.one
  · by_cases h1 : i + 1 < m
    · convert h.b i h1 using 2; ring
    · rw [show q + 2 + 3 * i + 4 = q + 2 + c by omega, hC.per]; exact h.two

theorem Shape.swap_cyc (hC : CycF G c f) (hx : ∀ t, f t ≠ x) (hc : c = 3 * m + 1) (hm : 2 ≤ m)
    (h : Shape G f m q x) {i : ℕ} (hi : i < m) : CycF G c (swap c f (q + 4 + 3 * i) x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.around hC hc hi
  have := swap_cycF hC (by omega) hx h1 h2 h3 h4
  rwa [show q + 2 + 3 * i + 2 = q + 4 + 3 * i by ring] at this

/-- on 7 points the 4-chords are the 3-chords -/
theorem chords_seven {g : ℕ → V} (hg : ∀ t, g (t + 7) = g t) : chords G 7 4 g = chords G 7 3 g := by
  classical
  have h1 := sum_period (c := 7) (g := fun t => if G.Adj (g t) (g (t + 3)) then 1 else 0) (fun t => by
    simp only [show t + 7 + 3 = t + 3 + 7 by ring, hg]) 4
  rw [chords, chords, ← h1]
  refine sum_congr rfl fun t _ => ?_
  rw [show 4 + t + 3 = t + 7 by ring, hg, add_comm 4 t]
  simp only [G.adj_comm]

theorem Shape.sep (hC : Opt G c f) (hx : ∀ t, f t ≠ x) (hc : c = 3 * m + 1) (hm : 2 ≤ m)
    (h : Shape G f m q x) :
    (∀ i, i + 1 < m → ¬ G.Adj (f (q + 4 + 3 * i)) (f (q + 4 + 3 * i + 3))) ∧
      G.Adj (f (q + 1)) (f (q + 4)) ∧ ¬ G.Adj (f q) (f (q + 4)) := by
  classical
  obtain ⟨hN, -⟩ := hC.fk_core hx q (m - 2) (by omega) h.one h.two h.three
    (fun i hi => h.zero i (by omega)) (fun i hi => h.a i (by omega)) (fun i hi => h.b i (by omega))
  have h14 : G.Adj (f (q + 1)) (f (q + 4)) := by
    by_contra hno
    have e3 := chords_swap' hC.toCycF (q + 1) x (m := 3) (by omega) (by omega)
    have hopt := (hC.opt _ (h.swap_cyc hC.toCycF hx hc hm (i := 0) (by omega))).1
    have n1 := hN 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at n1 hopt
    rw [show q + 1 + 3 = q + 4 by ring, show q + 1 + 2 * 3 = q + 4 + 3 by ring, ite_eq_right n1,
      ite_eq_right hno, ite_eq_left h.one.symm] at e3
    omega
  exact ⟨fun i hi => hN i (by omega), h14,
    hC.no_04 hx q (by omega) h.two h.three (h.a 0 (by omega)) (h.b 0 (by omega)) h14⟩

/-- **The exchanged cycle is optimal again.** -/
theorem Shape.swap_opt (hC : Opt G c f) (hx : ∀ t, f t ≠ x) (hc : c = 3 * m + 1) (hm : 2 ≤ m)
    (h : Shape G f m q x) {i : ℕ} (hi : i < m) : Opt G c (swap c f (q + 4 + 3 * i) x) := by
  classical
  obtain ⟨hN, h14, h04⟩ := h.sep hC hx hc hm
  have hcyc := h.swap_cyc hC.toCycF hx hc hm hi
  have hopt := hC.opt _ hcyc
  have hz0 := h.wrap hC.toCycF hc (by omega)
  -- the last zero and the first one
  have hlast : i + 1 = m → f (q + 4 + 3 * i) = f q := fun h1 => by
    rw [show q + 4 + 3 * i = q + c by omega, hC.per]
  have e3 := chords_swap' hC.toCycF (q + 1 + 3 * i) x (m := 3) (by omega) (by omega)
  rw [show q + 1 + 3 * i + 3 = q + 4 + 3 * i by ring,
    show q + 1 + 3 * i + 2 * 3 = q + 4 + 3 * i + 3 by ring] at e3
  have k3 : chords G c 3 (swap c f (q + 4 + 3 * i) x) = chords G c 3 f := by
    have hl : G.Adj (f (q + 1 + 3 * i)) (f (q + 4 + 3 * i)) ↔ G.Adj (f (q + 1 + 3 * i)) x := by
      cases i with
      | zero => exact ⟨fun _ => h.one.symm, fun _ => h14⟩
      | succ i =>
        rw [show q + 1 + 3 * (i + 1) = q + 4 + 3 * i by ring,
          show q + 4 + 3 * (i + 1) = q + 4 + 3 * i + 3 by ring]
        exact ⟨fun h' => absurd h' (hN i hi), fun h' => absurd h'.symm (h.zero i (by omega))⟩
    have hr' : G.Adj (f (q + 4 + 3 * i)) (f (q + 4 + 3 * i + 3)) → G.Adj x (f (q + 4 + 3 * i + 3)) := by
      by_cases h1 : i + 1 < m
      · exact fun h' => absurd h' (hN i h1)
      · intro _
        rw [show q + 4 + 3 * i + 3 = q + 3 + c by omega, hC.per]; exact h.three
    simp only [hl] at e3
    by_cases h1 : G.Adj (f (q + 4 + 3 * i)) (f (q + 4 + 3 * i + 3))
    · rw [ite_eq_left h1, ite_eq_left (hr' h1)] at e3; omega
    · rw [ite_eq_right h1] at e3; omega
  have k4 : chords G c 4 (swap c f (q + 4 + 3 * i) x) = chords G c 4 f := by
    by_cases h7 : c = 7
    · subst h7
      rw [chords_seven hcyc.per, chords_seven hC.per, k3]
    have e4 := chords_swap' hC.toCycF (q + 3 * i) x (m := 4) (by omega) (by omega)
    rw [show q + 3 * i + 4 = q + 4 + 3 * i by ring,
      show q + 3 * i + 2 * 4 = q + 4 + 3 * i + 4 by ring] at e4
    have hle := hopt.2 k3
    -- at one of the two sides the chord is missing when `x` misses it
    have hl : G.Adj (f (q + 3 * i)) (f (q + 4 + 3 * i)) → G.Adj (f (q + 3 * i)) x := by
      cases i with
      | zero => intro h'; exact absurd h' h04
      | succ i =>
        intro _
        have := (h.around hC.toCycF hc hi).2.1
        have h3 := (h.around hC.toCycF hc (i := i) (by omega)).2.1
        rw [show q + 2 + 3 * i + 1 = q + 3 * (i + 1) by ring] at h3
        exact h3.symm
    have hr' : G.Adj (f (q + 4 + 3 * i)) (f (q + 4 + 3 * i + 4)) → G.Adj x (f (q + 4 + 3 * i + 4)) := by
      by_cases h1 : i + 1 < m
      · intro _
        have := (h.around hC.toCycF hc (i := i + 1) h1).2.2.1
        rwa [show q + 2 + 3 * (i + 1) + 3 = q + 4 + 3 * i + 4 by ring] at this
      · intro h'
        rw [hlast (by omega), show q + 4 + 3 * i + 4 = q + 4 + c by omega, hC.per] at h'
        exact absurd h' h04
    have l1 : (if G.Adj (f (q + 3 * i)) (f (q + 4 + 3 * i)) then 1 else 0)
        ≤ (if G.Adj (f (q + 3 * i)) x then 1 else 0) := by
      by_cases h1 : G.Adj (f (q + 3 * i)) (f (q + 4 + 3 * i))
      · rw [ite_eq_left h1, ite_eq_left (hl h1)]
      · rw [ite_eq_right h1]; exact Nat.zero_le _
    have l2 : (if G.Adj (f (q + 4 + 3 * i)) (f (q + 4 + 3 * i + 4)) then 1 else 0)
        ≤ (if G.Adj x (f (q + 4 + 3 * i + 4)) then 1 else 0) := by
      by_cases h1 : G.Adj (f (q + 4 + 3 * i)) (f (q + 4 + 3 * i + 4))
      · rw [ite_eq_left h1, ite_eq_left (hr' h1)]
      · rw [ite_eq_right h1]; exact Nat.zero_le _
    omega
  exact ⟨hcyc, hC.longest, fun g hg => by rw [k3, k4]; exact hC.opt g hg⟩

/-- the shape is fixed by two zeros four places apart -/
theorem Shape.unique {u : V} {q' : ℕ} (hC : CycF G c f) (hc : c = 3 * m + 1) (hm : 2 ≤ m)
    (h : Shape G f m q' u) (h0 : ¬ G.Adj u (f q)) (h4 : ¬ G.Adj u (f (q + 4))) :
    Shape G f m q u := by
  obtain ⟨d, hd, e⟩ : ∃ d < c, ∀ j, f (q + j) = f (q' + d + j) := by
    refine ⟨(q + (c - q' % c)) % c, Nat.mod_lt _ (by omega), fun j => ?_⟩
    rw [← hC.mod (q + j), ← hC.mod (q' + _ + j)]
    congr 1
    have h1 : q' % c < c := Nat.mod_lt _ (by omega)
    have h2 := Nat.div_add_mod q' c
    have h3 := Nat.div_add_mod (q + (c - q' % c)) c
    set r := (q + (c - q' % c)) % c
    have : q' + r + j + c * ((q + (c - q' % c)) / c) = q + j + c * (q' / c + 1) := by
      rw [mul_add, mul_one]; omega
    calc (q + j) % c = (q + j + c * (q' / c + 1)) % c := by rw [Nat.add_mul_mod_self_left]
      _ = _ := by rw [← this, Nat.add_mul_mod_self_left]
  by_cases hd0 : d = 0
  · subst hd0
    have e' : ∀ j, f (q + j) = f (q' + j) := fun j => by rw [e j, add_zero]
    refine ⟨?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [e']; exact h.one
    · rw [e']; exact h.two
    · rw [e']; exact h.three
    · rw [add_assoc, e', ← add_assoc]; exact h.zero i hi
    · rw [add_assoc, add_assoc, e', ← add_assoc, ← add_assoc]; exact h.a i hi
    · rw [add_assoc, add_assoc, e', ← add_assoc, ← add_assoc]; exact h.b i hi
  · exfalso
    have e0 := e 0
    simp only [add_zero] at e0
    rw [e0] at h0
    rw [e 4] at h4
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ ∃ i, d = 4 + 3 * i ∨ d = 4 + 3 * i + 1 ∨ d = 4 + 3 * i + 2 := by
      by_cases h1 : d ≤ 3
      · omega
      · right; right; right; exact ⟨(d - 4) / 3, by omega⟩
    rcases hcases with rfl | rfl | rfl | ⟨i, rfl | rfl | rfl⟩
    · exact h0 h.one
    · exact h0 h.two
    · exact h0 h.three
    · apply h4
      by_cases h1 : i + 2 < m
      · convert h.a (i + 1) h1 using 2; ring
      · rw [show q' + (4 + 3 * i) + 4 = q' + 1 + c by omega, hC.per]; exact h.one
    · apply h0
      have := h.a i (by omega)
      rwa [show q' + 4 + 3 * i + 1 = q' + (4 + 3 * i + 1) by ring] at this
    · apply h0
      have := h.b i (by omega)
      rwa [show q' + 4 + 3 * i + 2 = q' + (4 + 3 * i + 2) by ring] at this

/-- **If every exchanged point is tight too, all of them have the same row.** -/
theorem Shape.all (hC : Opt G c f) (hx : ∀ t, f t ≠ x) (hc : c = 3 * m + 1) (hm : 2 ≤ m)
    (h : Shape G f m q x)
    (ht : ∀ i < m, deg G c (swap c f (q + 4 + 3 * i) x) (f (q + 4 + 3 * i)) = 2 * m + 1) :
    ∀ i < m, Shape G (swap c f (q + 4 + 3 * i) x) m q (f (q + 4 + 3 * i)) := by
  obtain ⟨hN, h14, h04⟩ := h.sep hC hx hc hm
  have hout : ∀ i < m, ∀ t, swap c f (q + 4 + 3 * i) x t ≠ f (q + 4 + 3 * i) := by
    intro i hi t
    unfold swap
    split_ifs with h1
    · exact (hx _).symm
    · intro h2
      apply h1
      rw [← hC.mod t, ← hC.mod (q + 4 + 3 * i)] at h2
      have l1 : t % c < c := Nat.mod_lt _ (by omega)
      have l2 : (q + 4 + 3 * i) % c < c := Nat.mod_lt _ (by omega)
      rcases lt_trichotomy (t % c) ((q + 4 + 3 * i) % c) with h3 | h3 | h3
      · exact absurd h2 (hC.inj _ _ h3 (by omega))
      · exact h3
      · exact absurd h2.symm (hC.inj _ _ h3 (by omega))
  have key : ∀ i < m, ¬ G.Adj (f (q + 4 + 3 * i)) (swap c f (q + 4 + 3 * i) x q) →
      ¬ G.Adj (f (q + 4 + 3 * i)) (swap c f (q + 4 + 3 * i) x (q + 4)) →
      Shape G (swap c f (q + 4 + 3 * i) x) m q (f (q + 4 + 3 * i)) := by
    intro i hi h1 h2
    have hO := h.swap_opt hC hx hc hm hi
    obtain ⟨q', hq'⟩ := hO.tight_shape (hout i hi) hc (ht i hi)
    exact hq'.unique hO.toCycF hc hm h1 h2
  -- the first and the last zero
  have s0 := key 0 (by omega) (by
    rw [swap_ne x (by omega) (by omega) (by omega)]; exact fun h' => h04 h'.symm) (by
    simp only [Nat.mul_zero, Nat.add_zero]; rw [swap_self]; exact fun h' => h.zero 0 (by omega) h'.symm)
  have s1 := key (m - 1) (by omega) (by
    have : swap c f (q + 4 + 3 * (m - 1)) x q = x := by
      rw [show q + 4 + 3 * (m - 1) = q + c by omega]; simp [swap]
    rw [this]; exact fun h' => h.zero (m - 1) (by omega) h'.symm) (by
    rw [swap_ne x (by omega) (by omega) (by omega), show q + 4 + 3 * (m - 1) = q + c by omega, hC.per]
    exact h04)
  intro i hi
  by_cases i0 : i = 0
  · subst i0; exact s0
  by_cases i1 : i = m - 1
  · subst i1; exact s1
  refine key i hi ?_ ?_
  · have := s1.zero i hi
    rw [swap_ne x (by omega) (by omega) (by omega), show q + 4 + 3 * (m - 1) = q + c by omega,
      hC.per] at this
    rw [swap_ne x (by omega) (by omega) (by omega)]
    exact fun h' => this h'.symm
  · have := s0.zero i hi
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [swap_ne x (by omega) (by omega) (by omega)] at this
    rw [swap_ne x (by omega) (by omega) (by omega)]
    exact fun h' => this h'.symm

end Posa
