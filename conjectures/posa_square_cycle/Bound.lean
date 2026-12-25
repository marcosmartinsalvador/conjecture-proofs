import conjectures.posa_square_cycle.Fk

/-!
Counting: a point outside an optimal square cycle on `c` points sees at most `(2c+1)/3` of them.
-/

namespace Posa

open Finset

variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}

open Classical in
/-- 1 if `x` sees place `t`, else 0 -/
noncomputable def row (G : SimpleGraph V) (f : ℕ → V) (x : V) (t : ℕ) : ℕ :=
  if G.Adj x (f t) then 1 else 0

/-- the number of places seen by `x` -/
noncomputable def deg (G : SimpleGraph V) (c : ℕ) (f : ℕ → V) (x : V) : ℕ :=
  ∑ t ∈ range c, row G f x t

theorem row_one {x : V} {t : ℕ} : row G f x t = 1 ↔ G.Adj x (f t) := by simp [row]
theorem row_zero {x : V} {t : ℕ} : row G f x t = 0 ↔ ¬ G.Adj x (f t) := by simp [row]
theorem row_le (x : V) (t : ℕ) : row G f x t ≤ 1 := by unfold row; split_ifs <;> omega

theorem row_per (hC : CycF G c f) (x : V) (t : ℕ) : row G f x (t + c) = row G f x t := by
  have e : f (t + c) = f t := hC.per t
  unfold row
  by_cases h : G.Adj x (f t)
  · rw [ite_eq_left h, ite_eq_left (e ▸ h)]
  · rw [ite_eq_right h, ite_eq_right (e ▸ h)]

/-- **The chord bound.** -/
theorem Opt.bound (hC : Opt G c f) {x : V} (hx : ∀ t, f t ≠ x) :
    3 * deg G c f x ≤ 2 * c + 1 := by
  by_contra hlt
  push Not at hlt
  have hc3 := hC.three
  set v : ℕ → ℤ := fun t => 3 * (row G f x t : ℤ) - 2 with hv
  have hval : ∀ t, (row G f x t = 1 ∧ v t = 1) ∨ (row G f x t = 0 ∧ v t = -2) := by
    intro t
    have := row_le (G := G) (f := f) x t
    simp only [hv]
    omega
  have hper : ∀ t, v (t + c) = v t := fun t => by simp only [hv, row_per hC.toCycF]
  have hr : walk v c = 3 * (deg G c f x : ℤ) - 2 * c := by
    simp only [walk, hv, deg, sum_sub_distrib, ← mul_sum]
    push_cast; simp; ring
  have hr2 : 2 ≤ walk v c := by rw [hr]; omega
  have hle : ∀ t, v t ≤ 1 := fun t => by rcases hval t with h | h <;> omega
  obtain ⟨a, _, haW, hav, hge⟩ := last_up (t₀ := 0) (m := 0) (by omega : 0 < c) hper (by omega) hle
    (by simp [walk])
  -- one step of the walk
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
  -- the value just before the pattern comes back
  have hback : 4 ≤ walk v (a + c - 1) := by
    have h1 := step (a + c - 1)
    rw [show a + c - 1 + 1 = a + c by omega, walk_per hper, haW] at h1
    have h2 : v (a + c - 1) = -2 := by
      rcases hval (a + c - 1) with h | h
      · refine absurd h.2 (fun h => hfour (a + c - 1) h ?_ ?_ ?_)
        · rw [show a + c - 1 + 1 = a + c by omega, hper]; exact hav
        · rw [show a + c - 1 + 2 = a + 1 + c by omega, hper]; exact v1
        · rw [show a + c - 1 + 3 = a + 2 + c by omega, hper]; exact v2
      · exact h.2
    omega
  -- the pattern goes on for ever
  have main : ∀ j, (∀ m, m ≤ 4 + 3 * j → walk v (a + m) ≤ 3) ∧ walk v (a + 4 + 3 * j) = 1 ∧
      (∀ i ≤ j, v (a + 3 + 3 * i) = -2) ∧
      (∀ i < j, v (a + 3 + 3 * i + 1) = 1 ∧ v (a + 3 + 3 * i + 2) = 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun m hm => ?_, by simp only [Nat.mul_zero, Nat.add_zero]; omega, ?_, ?_⟩
      · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · simp only [Nat.add_zero]; omega
        all_goals omega
      · intro i hi; obtain rfl : i = 0 := by omega
        simpa using v3
      · intro i hi; omega
    | succ j ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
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
        · obtain ⟨p, hp⟩ : ∃ p, p + 1 = a + c := ⟨a + c - 1, by omega⟩
          have sh : ∀ m, v (p + 1 + m) = v (a + m) := by
            intro m; rw [hp, show a + c + m = a + m + c by ring, hper]
          refine hC.no_fk hx p j hj (hone _ ?_) (hone _ ?_) (hone _ ?_) (fun i hi => hzero _ ?_)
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
        · have hcase : c - 1 ≤ 4 + 3 * j ∨ c - 1 = 4 + 3 * j + 1 ∨ c - 1 = 4 + 3 * j + 2 := by omega
          rw [show a + c - 1 = a + (c - 1) by omega] at hback
          rcases hcase with h' | h' | h'
          · have := i1 _ h'; omega
          · rw [h', add_assoc] at hback; omega
          · rw [h', add_assoc] at hback; omega
      refine ⟨fun m hm => ?_, ?_, fun i hi => ?_, i4'⟩
      · have : m ≤ 4 + 3 * j ∨ m = 4 + (3 * j + 1) ∨ m = 4 + (3 * j + 2) ∨ m = 4 + (3 * j + 3) := by
          omega
        rcases this with h | rfl | rfl | rfl
        · exact i1 m h
        all_goals omega
      · rw [show a + 4 + 3 * (j + 1) = a + (4 + (3 * j + 3)) by ring]; omega
      · rcases Nat.le_succ_iff.1 hi with h | rfl
        · exact i3 i h
        · rw [show a + 3 + 3 * (j + 1) = a + (4 + (3 * j + 2)) by ring]; exact w3
  have := (main c).1 (c - 1) (by omega)
  rw [show a + c - 1 = a + (c - 1) by omega] at hback
  omega

end Posa
