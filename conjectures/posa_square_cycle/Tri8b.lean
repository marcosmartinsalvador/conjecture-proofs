import conjectures.posa_square_cycle.Tri8

/-!
Three joined points outside a longest square cycle on `c ≥ 7` places see at most `15c/8` places
together.
-/

namespace Posa

open Finset

variable {V : Type*} {G : SimpleGraph V} {c : ℕ} {f : ℕ → V}

namespace Win

theorem Inf.sub {p : ℕ → V} {m q t : ℕ} (h : Inf G f 3 p m t) (hq : q &&& m = q) : Inf G f 3 p q t := by
  intro b hb
  apply h b
  rw [← hq, Nat.testBit_and, Bool.and_eq_true] at hb
  exact hb.2

theorem Inf.shr {p : ℕ → V} {m t : ℕ} (h : Inf G f 3 p m t) : Inf G f 3 p (m >>> 3) (t + 1) := by
  intro b hb
  rw [Nat.testBit_shiftRight] at hb
  have := h _ hb
  rwa [show (3 + b) % 3 = b % 3 by omega, show t + (3 + b) / 3 = t + 1 + b / 3 by omega] at this

theorem Inf.shl {p : ℕ → V} {m t s : ℕ} (h : Inf G f 3 p (m <<< (3 * s)) t) : Inf G f 3 p m (t + s) := by
  intro b hb
  have := h (3 * s + b) (by rw [Nat.testBit_shiftLeft]; simp [hb])
  rwa [show (3 * s + b) % 3 = b % 3 by omega, show t + (3 * s + b) / 3 = t + s + b / 3 by omega] at this

theorem chk_one {i a : ℕ} (hi : i < NS) (ha : a < 8) : chk1 i a = true := by
  have h := chk_all
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.ble_eq] at h
  have hn : NS = 2019 := rfl
  have := h (i / 64) (by omega) (i % 64) (by omega) a ha
  rw [show 64 * (i / 64) + i % 64 = i by omega] at this
  rcases this with h | h
  · omega
  · exact h

/-- the column of place `s` as a number -/
noncomputable def col (G : SimpleGraph V) (f p : ℕ → V) (s : ℕ) : ℕ :=
  row G f (p 0) s + 2 * row G f (p 1) s + 4 * row G f (p 2) s

theorem col_lt (p : ℕ → V) (s : ℕ) : col G f p s < 8 := by
  have h0 := row_le (G := G) (f := f) (p 0) s
  have h1 := row_le (G := G) (f := f) (p 1) s
  have h2 := row_le (G := G) (f := f) (p 2) s
  unfold col; omega

theorem pop_col (p : ℕ → V) (s : ℕ) :
    pop (col G f p s) = row G f (p 0) s + row G f (p 1) s + row G f (p 2) s := by
  have h0 := row_le (G := G) (f := f) (p 0) s
  have h1 := row_le (G := G) (f := f) (p 1) s
  have h2 := row_le (G := G) (f := f) (p 2) s
  unfold pop col; omega

theorem col_bit (p : ℕ → V) (s i : ℕ) (h : (col G f p s).testBit i = true) :
    i < 3 ∧ G.Adj (p i) (f s) := by
  have h0 := row_le (G := G) (f := f) (p 0) s
  have h1 := row_le (G := G) (f := f) (p 1) s
  have h2 := row_le (G := G) (f := f) (p 2) s
  have hi : i < 3 := by
    by_contra hcon
    rw [Nat.testBit_lt_two_pow] at h
    · exact absurd h (by simp)
    · calc _ < 2 ^ 3 := col_lt p s
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨hi, row_one.1 ?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
  unfold col at h
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · norm_num at h; omega
  · norm_num at h; omega
  · norm_num at h; omega

theorem Inf.add {p : ℕ → V} {m t : ℕ} (h : Inf G f 3 p m t) :
    Inf G f 3 p (m ||| (col G f p (t + 6) <<< 18)) t := by
  intro b hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact h b hb
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
    have := col_bit p _ _ hb.2
    rw [show b % 3 = b - 18 by omega, show t + b / 3 = t + 6 by omega]
    exact this.2

theorem ml_seven : (ML.all fun x => Nat.ble x.2.1 7) = true := by decide

theorem ml_get (q : ℕ) : (ML.getD q (0, 0, [])).2.1 ≤ 7 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : q < ML.length
  · rw [List.getElem?_eq_getElem h]
    have := List.all_eq_true.1 ml_seven _ (List.getElem_mem h)
    exact Nat.le_of_ble_eq_true this
  · rw [List.getElem?_eq_none (by omega)]; simp

theorem mv_ok {q : ℕ} (hq : q < NP) : ∃ m s w P, w ≤ 7 ∧ okp 3 m w P = true ∧ m <<< (3 * s) = mv q := by
  have h := chkm_true
  rw [List.all_eq_true] at h
  have := h q (List.mem_range.2 hq)
  simp only [chkm, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨_, _, _, _, ml_get q, this.1, this.2⟩

theorem steps (hC : Opt G c f) (hc : 7 ≤ c) {p : ℕ → V}
    (hp : ∀ i j, i < 3 → j < 3 → i ≠ j → G.Adj (p i) (p j)) (ho : ∀ i < 3, ∀ t, f t ≠ p i) (t : ℕ) :
    ∃ i < NS, Inf G f 3 p (ent i % 2 ^ 18) t ∧
      8 * ∑ s ∈ range t, pop (col G f p (s + 6)) + ent i / 2 ^ 18 ≤ 15 * t + ent 0 / 2 ^ 18 := by
  induction t with
  | zero =>
    refine ⟨0, by decide, ?_, by simp⟩
    have : ent 0 % 2 ^ 18 = 0 := by decide +kernel
    rw [this]; intro b hb; simp at hb
  | succ t ih =>
    obtain ⟨i, hi, h1, h2⟩ := ih
    have h3 := chk_one hi (col_lt (G := G) (f := f) p (t + 6))
    have h4 := h1.add
    unfold chk1 at h3
    simp only at h3
    split_ifs at h3 with h5
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.ble_eq] at h3
      refine ⟨_, h3.1.1, h4.shr.sub h3.1.2, ?_⟩
      rw [sum_range_succ]
      have := h3.2
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
      obtain ⟨m, s, w, P, g0, g1, g2⟩ := mv_ok h3.1
      have h6 := h4.sub h3.2
      rw [← g2] at h6
      exact (okp_sound hC hp ho (g0.trans hc) g1 h6.shl).elim

end Win

/-- **The triangle bound.** -/
theorem Opt.tri15 (hC : Opt G c f) (hc : 7 ≤ c) {x y z : V} (hx : ∀ t, f t ≠ x) (hy : ∀ t, f t ≠ y)
    (hz : ∀ t, f t ≠ z) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    8 * (deg G c f x + deg G c f y + deg G c f z) ≤ 15 * c := by
  let p : ℕ → V := fun i => if i = 0 then x else if i = 1 then y else z
  have hp : ∀ i j, i < 3 → j < 3 → i ≠ j → G.Adj (p i) (p j) := by
    intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> simp_all [p, G.adj_comm]
  have ho : ∀ i < 3, ∀ t, f t ≠ p i := by
    intro i hi t
    interval_cases i <;> simp [p, hx, hy, hz]
  obtain ⟨i, -, -, h⟩ := Win.steps hC hc hp ho (c * 28)
  have h0 : Win.ent 0 / 2 ^ 18 = 27 := by decide +kernel
  set g : ℕ → ℕ := fun s => row G f x s + row G f y s + row G f z s with hg
  have hgp : ∀ t, g (t + c) = g t := fun t => by simp only [hg, row_per hC.toCycF]
  have h1 : ∀ s, Win.pop (Win.col G f p s) = g s := fun s => by rw [Win.pop_col]; rfl
  have h2 : ∀ n, ∑ s ∈ range (c * n), g (s + 6) = n * ∑ s ∈ range c, g s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul]
      congr 1
      rw [← sum_period hgp (c * n + 6)]
      exact sum_congr rfl fun s _ => by congr 1; ring
  simp only [h1, h2, h0] at h
  have h3 : ∑ s ∈ range c, g s = deg G c f x + deg G c f y + deg G c f z := by
    simp only [hg, sum_add_distrib]; rfl
  rw [h3] at h
  omega

end Posa
